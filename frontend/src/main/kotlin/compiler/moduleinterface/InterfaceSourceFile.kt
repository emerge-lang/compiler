package compiler.moduleinterface

import compiler.lexer.LexerSourceFile
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrSourceFile
import io.github.tmarsteel.emerge.common.CanonicalElementName
import java.io.IOException
import java.nio.file.Path
import kotlin.io.path.readBytes
import kotlin.io.path.readText

/**
 * Takes the place of a source file for the declarations that were read from a module interface. The [Span]s in it hold the
 * index of the location instead of a line number; [locate] finds out where that is.
 */
class InterfaceSourceFile internal constructor(
    override val packageName: CanonicalElementName.Package,
    private val locations: SourceLocations,
) : LexerSourceFile {
    override val name = "interface of $packageName"
    override val content = ""
    override val asBackendIr = object : IrSourceFile {
        override val path = Path.of(packageName.toString())
    }

    internal val spanOfUnknownLocation = Span(this, 0u, 0u, 0u, 0u)
    internal fun spanOfLocation(index: Int): Span {
        val lineNumber = index.toUInt() + 1u
        return Span(this, lineNumber, 0u, lineNumber, 0u)
    }

    /**
     * @return the location in the source code that [span], which is in this file, stands for. A location in a file
     * without content if the source code is not available.
     */
    fun locate(span: Span): Span {
        require(span.sourceFile === this)
        return locations.find(span.fromLineNumber.toInt() - 1)?.copy(generated = span.generated) ?: span
    }

    override fun toString() = name
}

/** @param owner a package or a base type */
internal fun hiddenName(owner: CanonicalElementName, name: String) = "$owner::$name"

/** What [ModuleInterfaceWriter] wrote to [ModuleInterfaceWriter.Result.locationsFile]; reads it when first needed */
internal class SourceLocations(private val file: Path, private val compilerVersion: String) {
    private class Content(val locations: List<Span>, val hiddenNames: Set<String>)

    /** whether anything was looked up in the file, even if it turned out to be missing */
    var isUsed: Boolean = false
        private set

    /** empty if the file is missing or not usable, as it isn't essential */
    private val content: Content by lazy {
        isUsed = true
        try {
            read(InputBuffer(file.readBytes()))
        } catch (_: IOException) {
            null
        } catch (_: InvalidModuleInterfaceException) {
            null
        } ?: Content(emptyList(), emptySet())
    }

    private fun read(data: InputBuffer): Content? {
        if (data.u32() != LOCATIONS_MAGIC || data.text() != compilerVersion) {
            return null
        }

        val files = data.list { LocatedSourceFile(data.text(), CanonicalElementName.Package(data.text().split('.'))) }
        val locations = data.list {
            val sourceFile = files.getOrNull(data.u32()) ?: throw InvalidModuleInterfaceException("the file is corrupt")
            Span(sourceFile, data.u32().toUInt(), data.u32().toUInt(), data.u32().toUInt(), data.u32().toUInt())
        }
        return Content(locations, data.list(data::text).toSet())
    }

    /** see [hiddenName] */
    val hiddenNames: Set<String> get() = content.hiddenNames

    fun find(index: Int): Span? = content.locations.getOrNull(index)
}

/** A source file of a module that is compiled already; it could be on another machine */
private class LocatedSourceFile(
    private val path: String,
    override val packageName: CanonicalElementName.Package,
) : LexerSourceFile {
    override val content: String by lazy {
        try {
            Path.of(path).readText()
        } catch (_: IOException) {
            ""
        } catch (_: java.nio.file.InvalidPathException) {
            ""
        }
    }
    override val name = path.substringAfterLast('/').substringAfterLast('\\')
    override val asBackendIr = object : IrSourceFile {
        // like content: the path was valid where it was written, which is not necessarily the case here
        override val path by lazy {
            try {
                Path.of(this@LocatedSourceFile.path)
            } catch (_: java.nio.file.InvalidPathException) {
                Path.of(name)
            }
        }
    }
    override fun toString() = path
}
