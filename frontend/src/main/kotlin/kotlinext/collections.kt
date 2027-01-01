package kotlinext

operator fun <T> Array<T>.get(range: IntRange): Iterable<T> = asList()[range]

operator fun <T> Collection<T>.get(range: IntRange): List<T> {
    if (range.first < 0 || range.last < 0) throw IllegalArgumentException("Range first and last must be >= 0")

    if (range.first > size - 1 || range.last > size - 1) {
        throw ArrayIndexOutOfBoundsException()
    }

    val list = ArrayList<T>(range.last - range.first + 1)
    val iterator = iterator()

    for (i in 0 .. range.first - 1) iterator.next()
    for (i in range) {
        list.add(iterator.next())
    }
    return list
}

/**
 * Returns distinct elements from the collection whose selected properties
 * are equal.
 */
fun <T, E> Iterable<T>.duplicatesBy(selector: (T) -> E): Map<E, Set<T>> {
    val uniques = mutableMapOf<E, T>()
    val duplicates = mutableMapOf<E, MutableSet<T>>()

    for (t in this) {
        val e = selector(t)
        val existing = uniques.putIfAbsent(e, t) ?: continue
        duplicates.compute(e) { _, duplicatesOfE ->
            val resultValue: MutableSet<T> = duplicatesOfE ?: mutableSetOf(existing)
            resultValue.add(t)
            resultValue
        }
    }

    return duplicates
}