package compiler.moduleinterface

import compiler.lexer.LexerSourceFile
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrSourceFile
import io.github.tmarsteel.emerge.common.CanonicalElementName
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.nio.file.Path
import kotlin.io.path.isRegularFile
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
        return locations.find(span.fromLineNumber.toInt() - 1, packageName)?.copy(generated = span.generated) ?: span
    }

    override fun toString() = name
}

private const val SIZE_OF_LOCATION = 5 * 4

/** @param owner a package or a base type */
internal fun hiddenName(owner: CanonicalElementName, name: String) = "$owner::$name"

/** Lazily reads what [ModuleInterfaceWriter] wrote to [ModuleInterfaceWriter.Result.locationsFile] */
internal class SourceLocations(private val file: Path) {
    private val data: ByteBuffer? by lazy {
        file
            .takeIf { it.isRegularFile() }
            ?.let { ByteBuffer.wrap(it.readBytes()).order(ByteOrder.LITTLE_ENDIAN) }
            ?.takeIf { it.limit() >= 8 && it.getInt() == LOCATIONS_MAGIC && it.getInt() == INTERFACE_FORMAT_VERSION }
    }

    private fun ByteBuffer.readStrings(): List<String> = List(getInt()) {
        val bytes = ByteArray(getInt())
        get(bytes)
        String(bytes, Charsets.UTF_8)
    }

    /** second: where the locations start */
    private val pathsAndLocationsOffset: Pair<List<String>, Int> by lazy {
        val localData = data!!.duplicate().order(ByteOrder.LITTLE_ENDIAN)
        Pair(localData.readStrings(), localData.position())
    }

    /** see [hiddenName] */
    val hiddenNames: Set<String> by lazy {
        val localData = data?.duplicate()?.order(ByteOrder.LITTLE_ENDIAN) ?: return@lazy emptySet()
        val locationsOffset = pathsAndLocationsOffset.second
        localData.position(locationsOffset + 4 + localData.getInt(locationsOffset) * SIZE_OF_LOCATION)
        localData.readStrings().toSet()
    }

    private val sourceFiles = HashMap<Int, LocatedSourceFile>()

    fun find(index: Int, packageName: CanonicalElementName.Package): Span? {
        val localData = data ?: return null
        val (paths, locationsOffset) = pathsAndLocationsOffset
        val nLocations = localData.getInt(locationsOffset)
        if (index !in 0 until nLocations) {
            return null
        }

        val offset = locationsOffset + 4 + index * SIZE_OF_LOCATION
        val sourceFile = sourceFiles.computeIfAbsent(localData.getInt(offset)) { LocatedSourceFile(paths[it], packageName) }
        return Span(
            sourceFile,
            localData.getInt(offset + 4).toUInt(),
            localData.getInt(offset + 8).toUInt(),
            localData.getInt(offset + 12).toUInt(),
            localData.getInt(offset + 16).toUInt(),
        )
    }
}

/** A source file of a module that is compiled already; it could be on another machine */
private class LocatedSourceFile(
    private val path: String,
    override val packageName: CanonicalElementName.Package,
) : LexerSourceFile {
    override val content: String by lazy {
        try {
            Path.of(path).readText()
        } catch (_: java.io.IOException) {
            ""
        } catch (_: java.nio.file.InvalidPathException) {
            ""
        }
    }
    override val name = path.substringAfterLast('/').substringAfterLast('\\')
    override val asBackendIr = object : IrSourceFile {
        override val path = Path.of(this@LocatedSourceFile.path)
    }
    override fun toString() = path
}
