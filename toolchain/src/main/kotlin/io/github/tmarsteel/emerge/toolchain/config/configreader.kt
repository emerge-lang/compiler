package io.github.tmarsteel.emerge.toolchain.config

import com.fasterxml.jackson.core.JsonParseException
import com.fasterxml.jackson.core.JsonParser
import com.fasterxml.jackson.core.JsonProcessingException
import com.fasterxml.jackson.databind.DeserializationContext
import com.fasterxml.jackson.databind.DeserializationFeature
import com.fasterxml.jackson.databind.JsonDeserializer
import com.fasterxml.jackson.databind.JsonMappingException
import com.fasterxml.jackson.databind.KeyDeserializer
import com.fasterxml.jackson.databind.PropertyNamingStrategies
import com.fasterxml.jackson.databind.deser.std.StringDeserializer
import com.fasterxml.jackson.databind.exc.InvalidNullException
import com.fasterxml.jackson.databind.exc.MismatchedInputException
import com.fasterxml.jackson.databind.exc.UnrecognizedPropertyException
import com.fasterxml.jackson.databind.module.SimpleModule
import com.fasterxml.jackson.dataformat.yaml.YAMLMapper
import com.fasterxml.jackson.module.kotlin.MissingKotlinParameterException
import com.fasterxml.jackson.module.kotlin.registerKotlinModule
import com.github.ajalt.mordant.rendering.Whitespace
import com.github.ajalt.mordant.terminal.Terminal
import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.Diagnostic
import compiler.lexer.DiskLexerSourceFile
import compiler.lexer.MemoryLexerSourceFile
import compiler.lexer.SourceSet
import compiler.lexer.Span
import compiler.lexer.lex
import compiler.parser.grammar.ModuleOrPackageName
import compiler.parser.grammar.rule.MatchingResult
import compiler.parser.grammar.rule.matchAgainst
import io.github.tmarsteel.emerge.common.CanonicalElementName
import java.nio.file.Path
import java.nio.file.Paths
import kotlin.io.path.exists
import kotlin.io.path.isRegularFile
import kotlin.io.path.readText
import kotlin.reflect.KClass

private val configObjectMapper = YAMLMapper().also {
    it.registerKotlinModule()
    it.registerModule(ConfigModule)
    it.propertyNamingStrategy = PropertyNamingStrategies.KEBAB_CASE
    it.enable(DeserializationFeature.FAIL_ON_UNKNOWN_PROPERTIES)
}

private object ConfigModule : SimpleModule("EmergeToolchainConfigs") {
    private fun readResolve(): Any = ConfigModule

    val pathsRelativeTo = ScopedValue.newInstance<Path>()

    init {
        addDeserializer(Path::class.java, object : JsonDeserializer<Path>()  {
            override fun deserialize(parser: JsonParser, ctxt: DeserializationContext?): Path? {
                val string = parser.text ?: return null
                val path = Paths.get(string)
                return if (path.isAbsolute) path else pathsRelativeTo.get().resolve(path).normalize()
            }
        })
        addDeserializer(CanonicalElementName.Package::class.java, object : JsonDeserializer<CanonicalElementName.Package>() {
            override fun deserialize(p: JsonParser, ctxt: DeserializationContext): CanonicalElementName.Package {
                val location = p.currentTokenLocation()
                val asString = StringDeserializer.instance.deserialize(p, ctxt)
                try {
                    return parseModuleName(asString)
                } catch (ex: InvalidModuleNameException) {
                    throw JsonParseException(p, ex.message, location, ex)
                }
            }
        })
        addKeyDeserializer(CanonicalElementName.Package::class.java, object : KeyDeserializer() {
            override fun deserializeKey(key: String, ctxt: DeserializationContext): Any = try {
                parseModuleName(key)
            } catch (ex: InvalidModuleNameException) {
                throw JsonMappingException.from(ctxt, ex.message, ex)
            }
        })
    }
}

class InvalidModuleNameException(name: String, reason: Diagnostic?) : RuntimeException(
    "$name is not a valid name for a module" + (reason?.let { ": ${it.message}" } ?: "")
)

/** @throws InvalidModuleNameException */
fun parseModuleName(name: String): CanonicalElementName.Package {
    val sourceFile = MemoryLexerSourceFile("module name", CanonicalElementName.Package(listOf("cli")), name)
    val lexDiagnosis = CollectingDiagnosis()
    val tokens = lex(sourceFile, lexDiagnosis)
    lexDiagnosis.findings.firstOrNull { it.severity >= Diagnostic.Severity.ERROR }?.let { throw InvalidModuleNameException(name, it) }
    when (val parseResult = matchAgainst(tokens, ModuleOrPackageName)) {
        is MatchingResult.Error -> throw InvalidModuleNameException(name, parseResult.diagnostic)
        is MatchingResult.Success -> return CanonicalElementName.Package(parseResult.item.names.map { it.value })
            // the parser stops after the name, without an error if there is more
            .takeIf { it.toString() == name }
            ?: throw InvalidModuleNameException(name, null)
    }
}

/**
 * @param options with the names and values that they have in a config file
 * @throws JsonMappingException if [cclass] doesn't have one of the options, or the value isn't valid
 */
fun <C : Any> parseOptionsAsConfig(options: Map<String, String>, cclass: KClass<C>): C {
    lateinit var config: C
    try {
        ScopedValue.where(ConfigModule.pathsRelativeTo, Path.of("").toAbsolutePath()).run {
            config = configObjectMapper.convertValue(options, cclass.java)
        }
    } catch (ex: IllegalArgumentException) {
        throw ex.cause as? JsonMappingException ?: ex
    }
    return config
}

fun <C : Any> Path.parseAsConfig(cclass: KClass<C>): C {
    val selfAbsolute = this.toAbsolutePath()
    require(exists()) { "config file $this not found" }
    require(isRegularFile()) { "$this must be a regular file"}
    try {
        lateinit var config: C
        ScopedValue.where(ConfigModule.pathsRelativeTo, selfAbsolute.parent).run {
            config = configObjectMapper.readValue(selfAbsolute.toFile(), cclass.java)
        }
        return config
    } catch (ex: JsonProcessingException) {
        throw ConfigParseException(
            selfAbsolute,
            cclass,
            ex.location.lineNr.toUInt(),
            ex.location.columnNr.toUInt(),
            ex,
        )
    }
}
inline fun <reified C : Any> Path.parseAsConfig(): C = parseAsConfig(C::class)

class ConfigParseException(
    val file: Path,
    val configKClass: KClass<*>,
    val sourceLineNumber: UInt,
    val sourceColumnNumber: UInt,
    override val cause: Throwable,
) : RuntimeException(cause) {
    fun illustrate(to: Terminal) {
        val sourceSet = SourceSet(file.parent, CanonicalElementName.Package(listOf("__config")))
        val sourceFile = DiskLexerSourceFile(sourceSet, file, file.readText())
        val span = Span(sourceFile, sourceLineNumber, sourceColumnNumber, sourceLineNumber, sourceColumnNumber, false)
        val pathRef: List<JsonMappingException.Reference>?
        val message: String
        when (val localCause = cause) {
            is MissingKotlinParameterException -> {
                pathRef = localCause.path.dropLast(1)
                message = "Missing property ${localCause.path.last().fieldName}"
            }
            is InvalidNullException if localCause.targetType == ProjectConfig.Executable::class.java -> {
                pathRef = localCause.path
                message = "Missing property module"
            }
            is UnrecognizedPropertyException -> {
                pathRef = localCause.path
                message = "Unknown property ${localCause.path.last().fieldName}; ${localCause.messageSuffix}"
            }
            is MismatchedInputException if localCause.targetType?.let(Map::class.java::isAssignableFrom) == true -> {
                pathRef = localCause.path
                message = "Expected names with a value for each (name: value)"
            }
            is JsonMappingException -> {
                pathRef = localCause.path
                message = localCause.originalMessage
            }
            else -> {
                message = localCause.message ?: "<no message>"
                pathRef = null
            }
        }
        var fullMessage = "[ERROR] $message\n\n"
        if (pathRef != null) {
            fullMessage += "at ${pathRef.pathReferenceInYAMLNotation}\n"
        }
        fullMessage += "in $span\n"

        to.print(
            message = fullMessage,
            whitespace = Whitespace.PRE,
            stderr = true,
        )
    }
}

private val List<JsonMappingException.Reference>.pathReferenceInYAMLNotation: String get() {
    val sb = StringBuilder()
    var isFirst = true
    for (element in this) {
        if (element.fieldName != null) {
            if (!isFirst) {
                sb.append('.')
            }

            sb.append(element.fieldName)
        } else {
            sb.append('[')
            sb.append(element.index.toString())
            sb.append(']')
        }

        isFirst = false
    }

    return sb.toString()
}