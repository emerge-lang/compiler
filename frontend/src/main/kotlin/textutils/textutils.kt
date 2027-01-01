package textutils

import java.util.Locale

fun String.indentByFromSecondLine(n: Int, what: String = " "): String {
    val lines = lines()

    val buf = StringBuilder()
    buf.append(lines.first())
    buf.append('\n')

    if (lines.size > 1) {
        for (line in lines.subList(1, lines.size)) {
            buf.append(what.repeat(n))
            buf.append(line)
            buf.append("\n")
        }
    }

    return buf.toString()
}

fun String.assureEndsWith(suffix: Char): String {
    if (endsWith(suffix)) {
        return this
    }

    return this + suffix
}

fun String.capitalizeFirst(): String {
    return this.replaceFirstChar { if (it.isLowerCase()) it.titlecase(Locale.ENGLISH) else it.toString() }
}