package compiler.compiler.binding.type

import compiler.binding.type.BoundTypeReference
import compiler.compiler.negative.useValidModule

/**
 * A hand-picked set of types to test properties of the type system on, in pairs and triples. [TypeSpace] generates
 * more types from the same declarations. The types are resolved inside of `Ctx`, so they can refer to its type
 * parameters.
 */
internal object TypeGrid {
    /** the declarations the types of the grid refer to */
    val moduleSource = """
        interface A {}
        interface B {}
        interface C : A {}
        interface D : C & B {}
        interface Ord<T> {}
        class N : Ord<N> {}
        class M : Ord<A> & A {}
        class Box<E> {}
        class H<X> {}
        interface Duo<K, V> {}
        interface Seq<E> {}
        class IntSeq : Seq<A> {}
        class Nest<E> : Seq<Box<E>> {}
        class Swap<K, V> : Duo<V, K> {}
        token interface Tok {}
        token class Clk : Tok & A {}
        interface Shp : NonToken {}
        class Pl : Shp & A {}
        class Dep<K, V : Seq<K>> {}
        class Slf<X : Ord<X>> {}
        class Ctx<P, Q : A, R : A?, F : Ord<in F>, S : Seq<out P>, T : A & B, U : R> {}
    """.trimIndent()

    val swCtx = useValidModule(moduleSource)

    /** the type parameters of `Ctx`, with their bounds */
    val ctxBounds = listOf("P" to "Any?", "Q" to "A", "R" to "A?", "F" to "Ord<in F>", "S" to "Seq<out P>", "T" to "A & B", "U" to "R")

    val ctxParameters = ctxBounds.map { it.first }.toSet()

    val types: List<Pair<String, BoundTypeReference>> = listOf(
        "A", "mut A", "const A", "own A", "A?", "mut A?",
        "B", "const B?",
        "C", "mut C", "own C?",
        "N", "mut N", "Ord<N>", "Ord<in N>",
        "Any", "Any?", "mut Any", "own Nothing", "own Nothing?", "read Nothing", "mut Nothing?",
        "Box<A>", "Box<C>", "Box<in A>", "Box<out A>", "Box<in C>", "Box<out C>", "Box<mut A>", "Box<A?>", "mut Box<out A>?",
        "Box<A & B>", "Box<out A & Q>", "Box<own Nothing>", "Box<read Nothing>", "Box<out const Nothing>",
        "P", "P?", "P!", "mut P", "Q", "const Q", "Q?", "R", "R!", "R?", "read R", "mut R?",
        "F", "F?", "mut F", "Ord<in F>",
        "Box<P>", "Box<P?>", "Box<out Q>", "Box<R!>", "Box<R?>", "Box<mut R>", "Box<F>",
        "A & B", "mut A & B", "A? & B?", "C & Q", "Q & B", "A & B & Q", "A & P", "mut A & R", "B & F", "A? & R?",
        // intersections where the components keep their own nullability
        "A? & P", "P & R",
        // subtyping through multiple supertypes, and through parameterized ones
        "D", "mut D", "D?", "const D", "M", "mut M", "M?",
        "Seq<A>", "Seq<out A>", "Seq<in C>", "Seq<C>", "IntSeq", "mut IntSeq", "IntSeq?",
        "Nest<A>", "Nest<C>", "Nest<P>", "Nest<out Q>",
        "Seq<Box<A>>", "Seq<out Box<out A>>", "Seq<Box<P>>", "Seq<in Box<C>>", "Seq<P>", "Seq<out P>", "Seq<out R>",
        "Duo<A, B>", "Duo<B, A>", "Duo<out A, in B>", "Duo<in B, out A>", "Duo<P, Q>", "Duo<in P, out R?>",
        "Duo<A? & P, F>", "Duo<Box<P>, out Box<Q>>", "Duo<A, B>?",
        "Swap<A, B>", "Swap<B, A>", "Swap<C, P>", "Swap<out A, in B>", "mut Swap<A, B>",
        "const Any", "own Any", "read Any?", "const Any?",
        // nested type arguments, and variance on type parameters
        "Box<Box<A>>", "Box<Box<out A>>", "Box<out Box<A>>", "Box<out Box<out A>>", "Box<in Box<A>>", "Box<Box<in C>>",
        "Box<Box<P?>>", "Box<out Box<P>>", "Box<Box<R>>", "Box<in Box<out Q>>", "Box<Box<A? & P>>",
        "Ord<in P>", "Ord<in R?>", "Ord<out Q>", "Ord<P>", "Ord<out P?>",
        "Box<in P>", "Box<out P>", "Box<in R>", "Box<out R?>", "Box<in Q?>", "Box<out P!>", "Box<in mut P>", "Box<out const Q>",
        "Box<in A?>", "Box<out A?>", "Box<in mut A>", "Box<out own C>", "Box<Any?>", "Box<out Any?>", "Box<in Any>",
        "Box<in A>?", "Box<out P>?", "Box<P>?",
        // F-bounded
        "F!", "const F", "own F", "read F", "Box<in F>", "Box<out F>", "Box<F?>",
        "Ord<F>", "Ord<out F>", "Ord<in F?>", "Ord<in F>?", "Box<Ord<in F>>", "Ord<in Ord<in F>>",
        // Nothing in variant type arguments and intersections
        "Box<in own Nothing>", "Box<out own Nothing>", "Box<Nothing?>", "Box<in Nothing?>", "Box<out Nothing?>",
        "own Nothing & A", "read Nothing & P", "Nothing? & A?", "Nothing? & P",
        "Box<own Nothing & A>", "Box<out Nothing? & P>",
        // intersections with three or more components, of disjoint classes and of type parameters
        "A? & R? & P", "mut A & Q & F", "A & B & P", "A? & B? & P", "P & R & A?", "Q & F & B", "C & B & P",
        "mut A & mut B & Q", "const A & B", "own A & Q", "A & Box<A>", "N & A", "N & Box<A>", "Box<A> & Box<C>",
        "A? & C?", "A? & Q?", "Q? & B?", "P? & A?", "R! & B", "P! & A", "mut P & A", "F & N", "F & A", "F? & A?",
        "F & Q", "Q & R", "P & F", "P & Q", "R & B?", "R? & B?", "mut R & mut B?",
        "N & M", "N? & M?", "N & M & P", "Box<P> & N", "D & Q", "mut D & P", "D? & R?", "D? & P",
        // in-variant type arguments of unrelated types; the closest common supertype has to intersect these
        "Box<in B>", "Box<in N>", "Box<in M>", "Box<in D>", "Box<in N?>", "Seq<in A>", "Seq<in B>", "Ord<in A>", "Ord<in M>",
        "Duo<in A, in B>", "Duo<in A, out B>", "Duo<P, P>", "Duo<in Q, in R>", "Swap<in P, out Q>", "Swap<P, Q>",
        "Box<in Box<in A>>", "Box<in Box<in P>>", "Box<out Box<in P?>>", "Box<in Ord<in F>>", "Ord<in Ord<in N>>",
        "Box<in T>", "Box<in S>", "Box<in U>", "Box<in R!>", "Box<out U?>", "Ord<in U>", "Box<in A? & B?>",
        // intersections in type arguments
        "Box<in A & B>", "Box<out A? & P>", "Box<A? & P>", "Box<in A? & P>", "Box<out P & R>", "Box<P & R>", "Box<in P & R>",
        "Box<A? & B?>", "Box<out A? & B?>", "Box<in Q & B>", "Box<F & A>", "Box<in mut A & B>", "Box<out C & Q>",
        "Box<A? & R? & P>",
        // type parameters bounded by another (S, U) and by an intersection (T)
        "S", "S?", "mut S", "S!", "Box<S>", "Box<out S>", "S & B", "Seq<out P> & S",
        "T", "T?", "mut T", "T!", "T & Q", "Box<out T>", "Box<T>",
        "U", "U!", "U?", "mut U", "U & R", "A? & U", "Box<U>", "Box<in U!>", "U & P", "U & T",
        // tokens (Tok, Clk) and non-tokens (NonToken, Shp, Pl). All the types above may be either, except for the
        // classes and the const types
        "Tok", "mut Tok", "own Tok", "Tok?", "Clk", "mut Clk", "own Clk", "Tok & A",
        "NonToken", "mut NonToken", "NonToken?", "Shp", "own Shp", "const Shp", "Pl", "mut Pl", "own Pl",
        "A & NonToken", "own A & NonToken", "P & NonToken", "own Q & NonToken",
        "Box<Clk>", "own Box<Clk>", "Box<out Tok>", "Box<in Clk>", "Box<Pl>", "own Box<Pl>", "Box<out NonToken>", "own Box<A>",
        // wildcards: they are `out` the bound of the type parameter, with the other type arguments substituted (Dep),
        // and `out Any?` where the bound refers to the parameter itself (Slf); and types that must be assignable to them
        "Box<*>", "Seq<*>", "Duo<A, *>", "Duo<*, *>", "Box<Box<*>>",
        "Dep<A, *>", "Dep<C, *>", "Dep<*, *>", "Dep<P, *>", "Dep<A, *>?", "mut Dep<A, *>", "Box<Dep<A, *>>",
        "Dep<A, IntSeq>", "Dep<A, Seq<A>>", "Dep<C, Seq<C>>", "Dep<A, out Seq<C>>", "Dep<P, Seq<P>>", "Dep<out A, *>",
        "Slf<*>", "Slf<N>", "mut Slf<N>", "Slf<out Ord<N>>", "Box<Slf<*>>",
        // unions of classes and interfaces, nullable, with different mutabilities, with intersections, of type
        // parameters, of tokens and non-tokens, as type arguments, and together with the other kinds of types
        "A | B", "B | A", "mut A | B", "mut A | mut B", "const A | mut B", "A | B?", "A? | B?", "A | B | C", "C | B",
        "N | M", "N | A", "A | N?", "mut N | M", "D | M", "Box<A> | Box<C>", "Box<out A> | Box<C>", "IntSeq | Seq<A>",
        "A & B | C", "A & B | N", "A | P", "P | Q", "A | R", "Q | mut B", "A | own Nothing", "A | Any", "read Nothing | own Nothing",
        "Tok | A", "Clk | Pl", "NonToken | Pl", "mut Tok | Shp", "A | F", "T | Q", "U | B",
        "Box<A | B>", "Box<out A | B>", "Box<in A | B>", "Box<A | B?>", "Box<out N | M>", "Seq<A | B>", "Box<P | Q>", "Box<out A | P>",
        "Box<A> | A", "A | Box<in A>",
    ).map { it to swCtx.parseTypeIn("Ctx", it) }

    /**
     * Bindings for the type parameters of `Ctx`, each within its bound. They are chosen to cover different
     * mutabilities and nullabilities.
     */
    val instantiations = listOf(
        "Ctx<mut A, mut C, A?, N, Seq<mut A>, D, A?>",
        "Ctx<const A, C, mut C, mut N, Seq<out const A>, const D, mut C>",
        "Ctx<A?, const A, const C?, const N, Seq<A?>, D, const C?>",
        "Ctx<own C, own C, own Nothing?, own N, Seq<own C>, own D, own Nothing?>",
        "Ctx<mut Box<A>?, mut A, mut A?, N, Seq<mut Box<A>?>, mut D, mut C?>",
        "Ctx<A & B, D, A? & B?, M, Seq<D>, A & B, D?>",
        "Ctx<read Nothing, own Nothing, read Nothing?, N, own Nothing, own Nothing, own Nothing?>",
        "Ctx<own Nothing, mut D, A? & B?, mut M, Seq<own Nothing>, D & C, own Nothing>",
        "Ctx<Box<in A> & B, M, mut M?, const M, Seq<Box<in A> & B>, mut D, mut M>",
        "Ctx<Box<A>, C & B, D?, N, Nest<A>, D, D>",
        "Ctx<A, mut M, mut A?, N, IntSeq, D, mut M?>",
        "Ctx<A | N, C | M, C | M?, N, Seq<A | N>, D, mut M?>",
        "Ctx<mut A | const N?, mut C | const D, const C | mut M, mut N, IntSeq | Seq<mut A>, D | mut D, const C | own Nothing>",
    ).map { it to swCtx.parseType(it).inherentTypeBindings }
}
