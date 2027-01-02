package compiler.binding.context

import compiler.InternalCompilerError
import compiler.ast.expression.AstSharedValueExpression
import compiler.binding.BoundExecutable
import compiler.binding.BoundLoop
import compiler.binding.BoundVariable
import compiler.binding.SemanticallyAnalyzable
import compiler.binding.basetype.BaseTypeField
import compiler.binding.basetype.BoundMixinStatement
import compiler.binding.basetype.DestructorCodeGenerator
import compiler.binding.context.effect.CallFrameExit
import compiler.binding.context.effect.EphemeralStateClass
import compiler.binding.context.effect.LoopJump
import compiler.binding.context.effect.SideEffect
import compiler.binding.context.effect.SingletonEphemeralStateClass
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.mixinNotAllowed
import compiler.util.TakeWhileAndNextIterator.Companion.takeWhileAndNext
import compiler.util.takeWhileIsInstance
import io.github.tmarsteel.emerge.backend.api.ir.IrVariableDeclaration
import java.util.IdentityHashMap
import java.util.SequencedSet

/**
 * A [CTContext] that is also associated with an execution scope. All code that actually _does_
 * stuff lives in an [ExecutionScopedCTContext]; Pure [CTContext] is for declaration-only situations.
 */
interface ExecutionScopedCTContext : CTContext {
    /**
     * Whether this scope marks the boundary of a scope. A scope in this sense is a collection of
     * [BoundExecutable]s at which's end the deferred code will be executed by default.
     */
    val isScopeBoundary: Boolean

    /**
     * Whether this scope marks the root of a function. Deferred statements further up in the
     * tree of [CTContext]s will not be executed when this scope (or any of its child scopes)
     * exit.
     *
     * [isFunctionRoot] implies [isScopeBoundary]
     */
    val isFunctionRoot: Boolean

    /**
     * true for all contexts that introduce a new exception handling boundary (a try block). For now
     * that is only [TryBlockExecutionScopedCTContext].
     */
    val isTryContext: Boolean

    /**
     * true iff this context or any of its parents has [isTryContext] = `true`
     */
    val isInTryContext: Boolean

    /**
     * @return Whether this context contains the given variable. Only parent contexts up to and including the
     *         given `boundary` will be searched.
     */
    fun containsWithinBoundary(variable: BoundVariable, boundary: CTContext): Boolean

    /**
     * like [getRepetitionBehaviorRelativeTo] given the direct parent.
     */
    val repetitionRelativeToParent: Repetition

    /**
     * How often code in `this` [ExecutionScopedCTContext] may get executed __relative to__ [indirectParent].
     * @param indirectParent must be the direct or an indirect parent of `this`
     */
    fun getRepetitionBehaviorRelativeTo(indirectParent: CTContext): Repetition

    /**
     * `this` if it is a [LoopExecutionScopedCTContext], otherwise the closest parent that is; `null` if there is none.
     * This is the loop that a `break` or `continue` in this context refers to.
     */
    val innermostLoopContext: LoopExecutionScopedCTContext<*>?

    /**
     * If [isScopeBoundary], `this`, otherwise the closest parent that [isScopeBoundary].
     */
    val parentScopeContext: ExecutionScopedCTContext?

    /**
     * The value that `$` refers to in this context, see [IndexExecutionScopedCTContext]
     */
    val indexedValue: AstSharedValueExpression?

    /**
     * @return code that has been deferred in _this very_ [ExecutionScopedCTContext], in the **reverse** order
     * of how it was added to [MutableExecutionScopedCTContext.addDeferredCode].
     */
    fun getContextLocalDeferredCode(): Sequence<DeferrableExecutable>

    /**
     * @return all code that has been deferred in this [ExecutionScopedCTContext]s scope, in the
     * **reverse** order of how it was added to [addDeferredCode].
     */
    fun getScopeLocalDeferredCode(): Sequence<DeferrableExecutable>

    /**
     * If there is a parent context that has [isTryContext] = `true`, returns all deferred code up to and including
     * that context, in the **reverse** order of how it was added to [addDeferredCode].
     * If there is no parent context marked with [isTryContext], returns an empty sequence.
     */
    fun getExceptionHandlingLocalDeferredCode(): Sequence<DeferrableExecutable>

    /**
     * If there is a parent context that has [isTryContext] = `true`, returns an empty sequence. This range must
     * be covered by using the return value of [getExceptionHandlingLocalDeferredCode].
     * Otherwise, returns all deferred code starting with the parent context of the one that has [isTryContext] = `true`
     * up to the next parent with [isFunctionRoot] = `true`, in the **reverse** order of how it was added
     * via [addDeferredCode].
     */
    fun getDeferredCodeForThrow(): Sequence<DeferrableExecutable>

    /**
     * For a throwable that passes by the `catch` (an `emerge.core.Error`), and so leaves the function though it is
     * thrown inside a `try` block: all the deferred code that [getExceptionHandlingLocalDeferredCode] does not cover.
     * That is the code that was deferred in the parent of the closest context with [isTryContext] = `true`, up to and
     * including the next parent with [isFunctionRoot] = `true`, in the **reverse** order of how it was added
     * via [addDeferredCode]. If there is no context marked with [isTryContext], this is the same as [getDeferredCodeForThrow].
     */
    fun getDeferredCodeForUncatchableThrow(): Sequence<DeferrableExecutable>

    /**
     * @param loop the loop which is exited or continued; currently must be the [LoopExecutionScopedCTContext.loopNode]
     * of [innermostLoopContext]
     */
    fun getDeferredCodeForBreakOrContinue(loop: BoundLoop<*>): Sequence<DeferrableExecutable>

    /**
     * @return all code that has been deferred in this scope and all of its parent [ExecutionScopedCTContext]s up until
     * the [isFunctionRoot] context, in the **reverse** order of how it was added to
     * [addDeferredCode].
     */
    fun getFunctionDeferredCode(): Sequence<DeferrableExecutable>

    /**
     * Intended to be called solely by [BoundMixinStatement] during [SemanticallyAnalyzable.semanticAnalysisPhase2].
     * Registers this mixin in the parent class context.
     * @param type the type of the mixed-in object
     * @return the backing field in which to store the reference to the delegate during the objects lifetime.
     * `null` iff the mixin is not legal in this context. In that case, the reason has been added to [diagnosis]
     * by [registerMixin].
     */
    fun registerMixin(mixinStatement: BoundMixinStatement, type: BoundTypeReference, diagnosis: Diagnosis): MixinRegistration?

    /**
     * Adds code to be returned from [getScopeLocalDeferredCode] and [getFunctionDeferredCode]
     */
    fun addDeferredCode(code: DeferrableExecutable)

    /**
     * Only during IR generation: until [removeTemporaryDeferredCode] is called, [code] is part of the deferred code of
     * this context, added after all other. See [holdingTemporaries].
     */
    fun addTemporaryDeferredCode(code: DeferrableExecutable)

    /**
     * @param code has been given to [addTemporaryDeferredCode], and not been removed yet
     */
    fun removeTemporaryDeferredCode(code: DeferrableExecutable)

    /**
     * The IR object resembling this scope; throws an exception unless [isScopeBoundary].
     * This object is included into IR by [compiler.binding.BoundCodeChunk].
     */
    val irScope: IrVariableDeclaration.Scope

    /**
     * @see [ExecutionScopedCTContext.repetitionRelativeToParent]
     */
    enum class Repetition(
        /** whether code in this context could execute more than once */
        val mayRepeat: Boolean,
    ) {
        /** for simple, linear code inside a function */
        EXACTLY_ONCE(false),
        /** for branches of IF */
        MAYBE(false),
        /** loop bodies that cannot be proven at compile time to execute at least once */
        ZERO_OR_MORE(true),
        /** loop bodies that **can** be proven at compile time to execute at least once, e.g. do-while loop bodies */
        ONCE_OR_MORE(true),
        ;
    }

    interface MixinRegistration {
        /**
         * To be called during IR generation.
         * @return the field where the mixin can store the reference to the mixed-in object.
         */
        fun obtainField(): BaseTypeField

        fun addDestructingAction(action: DestructorCodeGenerator)
    }
}

open class MutableExecutionScopedCTContext protected constructor(
    parentContext: CTContext,
    final override val isScopeBoundary: Boolean,
    final override val isFunctionRoot: Boolean,
    override val repetitionRelativeToParent: ExecutionScopedCTContext.Repetition,
) : MutableCTContext(parentContext), ExecutionScopedCTContext, EphemeralStateStep {
    init {
        if (isFunctionRoot) {
            require(isScopeBoundary) { "Invariant violated" }
        }
    }

    /**
     * The context of the code that is executed before the code in this one, if this one is for code inside a function
     * or initializer; `null` for the outermost context of these, and for that of a file.
     *
     * There is one such context for almost every statement and expression, each derived from the one before it. So code
     * that looks for something in the parents has to do that in a loop: recursion would take an amount of stack that
     * depends on the length of the function.
     */
    private val previousCodeContext: MutableExecutionScopedCTContext? = if (isFunctionRoot) null else {
        (parentContext as? ExecutionScopedCTContext)?.withoutJoins as? MutableExecutionScopedCTContext
    }

    /** `this` and its [previousCodeContext]s, starting with `this`. */
    private val codeContexts: Sequence<MutableExecutionScopedCTContext> get() = generateSequence(this) { it.previousCodeContext }

    /** The last one of [codeContexts]. */
    private val outermostCodeContext: MutableExecutionScopedCTContext = previousCodeContext?.outermostCodeContext ?: this

    /** code inside a function cannot declare types, functions, type parameters, imports, ... */
    override val declarationsParentContext: CTContext get() = if (outermostCodeContext === this) parentContext else outermostCodeContext

    private val hierarchy: Sequence<CTContext> = generateSequence(this as CTContext) {
        when (it) {
            is MutableCTContext -> it.parentContext
            is JoinExecutionScopedCTContext -> it.delegate
            else -> null
        }
    }

    /**
     * The contexts that join the effects of branches, loops and invocations delegate to the context before those, so they
     * claim to be the root of a scope, function or `try` when it is that context that is one. Code looking for these
     * needs the actual one: it is where the variables and the deferred code of the scope are.
     */
    private val executionScopedHierarchyWithoutJoins: Sequence<ExecutionScopedCTContext> = hierarchy
        .filterIsInstance<ExecutionScopedCTContext>()
        .filter { it !is JoinExecutionScopedCTContext }

    override val indexedValue: AstSharedValueExpression?
        get() {
            val expiredIndexedValues = ArrayList<AstSharedValueExpression>()
            for (context in hierarchy) {
                when (context) {
                    is AfterIndexExecutionScopedCTContext -> expiredIndexedValues.add(context.valueIndexedBefore)
                    is IndexExecutionScopedCTContext -> if (expiredIndexedValues.none { it === context.valueIndexedHere }) {
                        return context.valueIndexedHere
                    }
                }
            }

            return null
        }

    override val parentScopeContext: ExecutionScopedCTContext? by lazy {
        val parent = executionScopedHierarchyWithoutJoins.drop(1)
            .firstOrNull { it.isScopeBoundary }

        if (parent == null) {
            check(isScopeBoundary) {
                "This is an edge ${ExecutionScopedCTContext::class.simpleName} (topmost level), must be a scope boundary. But ${this::isScopeBoundary.name} is false."
            }
        }
        parent
    }

    private val parentFunctionContext: ExecutionScopedCTContext? by lazy {
        val parent = executionScopedHierarchyWithoutJoins.drop(1)
            .firstOrNull { it.isFunctionRoot }

        if (parent == null) {
            check(isFunctionRoot) {
                "This is an edge ${ExecutionScopedCTContext::class.simpleName} (topmost level), must be a function root. But ${this::isFunctionRoot} is false."
            }
        }
        parent
    }

    /**
     * the closest context with [isTryContext] = `true`; that is `this` for the first statement of a `try` block
     */
    private val closestTryContext: ExecutionScopedCTContext? by lazy {
        executionScopedHierarchyWithoutJoins
            .firstOrNull { it.isTryContext }
    }

    protected val parentLoopContext: LoopExecutionScopedCTContext<*>? by lazy {
        hierarchy.drop(1)
            .filterIsInstance<LoopExecutionScopedCTContext<*>>()
            .firstOrNull()
    }
    override val innermostLoopContext: LoopExecutionScopedCTContext<*>? get() = parentLoopContext

    override val isTryContext = false
    override val isInTryContext get() = closestTryContext != null

    private var localDeferredCode: ArrayList<DeferrableExecutable>? = null

    override fun addDeferredCode(code: DeferrableExecutable) {
        if (localDeferredCode == null) {
            localDeferredCode = ArrayList()
        }
        localDeferredCode!!.add(code)
    }

    // not addDeferredCode: the context of a file doesn't support that, but there are temporaries in global initializers, too
    override fun addTemporaryDeferredCode(code: DeferrableExecutable) {
        val deferredCode = localDeferredCode ?: ArrayList<DeferrableExecutable>().also { localDeferredCode = it }
        deferredCode.add(code)
    }

    override fun removeTemporaryDeferredCode(code: DeferrableExecutable) {
        // mostly the last one, but not always: a statement can start to hold a temporary while an invocation in it holds its arguments
        val index = localDeferredCode?.indexOfLast { it === code } ?: -1
        check(index >= 0) { "this code is not deferred in this context" }
        localDeferredCode!!.removeAt(index)
    }

    private fun getDeferredCodeUpToIncluding(boundary: CTContext): Sequence<DeferrableExecutable> {
        return hierarchy
            .takeWhileAndNext { it !== boundary }
            .flatMap {
                (it as? MutableExecutionScopedCTContext)?.localDeferredCode?.asReversed() ?: emptyList()
            }
    }

    override fun getContextLocalDeferredCode(): Sequence<DeferrableExecutable> {
        return (localDeferredCode ?: emptyList()).asReversed().asSequence()
    }

    override fun getScopeLocalDeferredCode(): Sequence<DeferrableExecutable> {
        if (isScopeBoundary) {
            return getContextLocalDeferredCode()
        }

        return getDeferredCodeUpToIncluding(parentScopeContext ?: this)
    }

    override fun getExceptionHandlingLocalDeferredCode(): Sequence<DeferrableExecutable> {
        closestTryContext
            ?.let { return getDeferredCodeUpToIncluding(it) }

        return emptySequence()
    }

    override fun getDeferredCodeForThrow(): Sequence<DeferrableExecutable> {
        if (closestTryContext != null) {
            return emptySequence()
        }

        return getFunctionDeferredCode()
    }

    override fun getDeferredCodeForUncatchableThrow(): Sequence<DeferrableExecutable> {
        val tryContext = closestTryContext ?: return getFunctionDeferredCode()
        val functionContext = parentFunctionContext ?: this
        return hierarchy
            .dropWhile { it !== tryContext }
            .drop(1)
            .takeWhileAndNext { it !== functionContext }
            .flatMap {
                (it as? MutableExecutionScopedCTContext)?.localDeferredCode?.asReversed() ?: emptyList()
            }
    }

    override fun getDeferredCodeForBreakOrContinue(loop: BoundLoop<*>): Sequence<DeferrableExecutable> {
        val loopContext = innermostLoopContext
        check(loopContext != null)
        check(loopContext.loopNode === loop)

        return getDeferredCodeUpToIncluding(loopContext)
    }

    override fun getFunctionDeferredCode(): Sequence<DeferrableExecutable> {
        return getDeferredCodeUpToIncluding(parentFunctionContext ?: this)
    }

    override val irScope: IrVariableDeclaration.Scope by lazy {
        check(isScopeBoundary)

        IrLexicalVariableScopeImpl()
    }

    fun addVariable(boundVariable: BoundVariable) {
        if (boundVariable.context !in hierarchy) {
            throw InternalCompilerError("Cannot add a variable that has been bound to a different context")
        }

        _variables[boundVariable.name] = boundVariable
    }

    /** `null` until the first side effect is tracked, as for most contexts there is none */
    private var sideEffectsBySubjectAndClass: MutableMap<Any, MutableMap<EphemeralStateClass<*, *, *>, SequencedSet<SideEffect<*>>>>? = null
    fun trackSideEffect(effect: SideEffect<*>) {
        val bySubject = sideEffectsBySubjectAndClass
            ?: IdentityHashMap<Any, MutableMap<EphemeralStateClass<*, *, *>, SequencedSet<SideEffect<*>>>>().also { sideEffectsBySubjectAndClass = it }
        val byEffectClass = bySubject.computeIfAbsent(effect.subject) { HashMap() }
        val effectList = byEffectClass.computeIfAbsent(effect.stateClass) { LinkedHashSet() }
        effectList.add(effect)
    }

    override val ephemeralStatePredecessor: CTContext get() = parentContext
    override val mayAffectEphemeralState: Boolean get() = sideEffectsBySubjectAndClass != null

    override fun <Subject : Any, State> advanceEphemeralState(
        stateOfPredecessor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State = applySelfEffects(stateOnEntry(stateOfPredecessor, stateClass, subject), stateClass, subject)

    override fun <Subject : Any, State> getEphemeralState(stateClass: EphemeralStateClass<Subject, State, *>, subject: Subject): State {
        return computeEphemeralState(stateClass, subject)
    }

    /**
     * @param stateFromParent the state as of the end of the parent context
     * @return the state when entering this context, before the [SideEffect]s tracked on this context
     */
    protected open fun <Subject : Any, State> stateOnEntry(
        stateFromParent: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State = stateFromParent

    override fun <Subject : Any, State> getEphemeralStateRelativeTo(
        ancestor: CTContext,
        stateInAncestor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State {
        return computeEphemeralStateRelativeTo(ancestor, stateInAncestor, stateClass, subject)
    }

    private fun <Subject : Any, State> applySelfEffects(parentState: State, stateClass: EphemeralStateClass<Subject, State, *>, subject: Subject): State {
        val selfEffects = sideEffectsBySubjectAndClass?.get(subject)?.get(stateClass) ?: return parentState

        // trackSideEffect is responsible for the type safety!
        @Suppress("UNCHECKED_CAST")
        selfEffects as Iterable<SideEffect<Subject>>
        @Suppress("UNCHECKED_CAST")
        stateClass as EphemeralStateClass<Subject, State, in SideEffect<Subject>>

        return selfEffects.fold(parentState, stateClass::fold)
    }

    override fun resolveVariable(name: String, fromOwnFileOnly: Boolean): BoundVariable? {
        codeContexts.firstNotNullOfOrNull { it._variables[name] }?.let { return it }

        val fromImport = if (fromOwnFileOnly) null else {
            outermostCodeContext.imports
                .asSequence()
                .mapNotNull { it.getVariableOfName(name) }
                .firstOrNull()
        }

        return fromImport ?: outermostCodeContext.parentContext.resolveVariable(name, fromOwnFileOnly)
    }

    override fun containsWithinBoundary(variable: BoundVariable, boundary: CTContext): Boolean {
        for (context in codeContexts) {
            if (context._variables.containsValue(variable)) return true
            if (context === boundary) return false
        }

        return (outermostCodeContext.parentContext as? ExecutionScopedCTContext)?.containsWithinBoundary(variable, boundary) ?: false
    }

    override fun getRepetitionBehaviorRelativeTo(indirectParent: CTContext): ExecutionScopedCTContext.Repetition {
        return hierarchy
            .takeWhileIsInstance<ExecutionScopedCTContext>()
            .takeWhile { it != indirectParent }
            .map { it.repetitionRelativeToParent }
            .fold(ExecutionScopedCTContext.Repetition.EXACTLY_ONCE) { carry, repetition ->
                when (carry) {
                    ExecutionScopedCTContext.Repetition.EXACTLY_ONCE -> repetition
                    ExecutionScopedCTContext.Repetition.MAYBE -> when(repetition) {
                        ExecutionScopedCTContext.Repetition.EXACTLY_ONCE -> ExecutionScopedCTContext.Repetition.MAYBE
                        ExecutionScopedCTContext.Repetition.MAYBE -> ExecutionScopedCTContext.Repetition.MAYBE
                        ExecutionScopedCTContext.Repetition.ZERO_OR_MORE -> ExecutionScopedCTContext.Repetition.ZERO_OR_MORE
                        ExecutionScopedCTContext.Repetition.ONCE_OR_MORE -> ExecutionScopedCTContext.Repetition.ZERO_OR_MORE
                    }
                    ExecutionScopedCTContext.Repetition.ONCE_OR_MORE -> when(repetition) {
                        ExecutionScopedCTContext.Repetition.EXACTLY_ONCE -> carry
                        ExecutionScopedCTContext.Repetition.MAYBE -> ExecutionScopedCTContext.Repetition.ZERO_OR_MORE
                        ExecutionScopedCTContext.Repetition.ONCE_OR_MORE -> ExecutionScopedCTContext.Repetition.ONCE_OR_MORE
                        ExecutionScopedCTContext.Repetition.ZERO_OR_MORE -> ExecutionScopedCTContext.Repetition.ZERO_OR_MORE
                    }
                    ExecutionScopedCTContext.Repetition.ZERO_OR_MORE -> when(repetition) {
                        ExecutionScopedCTContext.Repetition.EXACTLY_ONCE -> carry
                        ExecutionScopedCTContext.Repetition.MAYBE -> ExecutionScopedCTContext.Repetition.ZERO_OR_MORE
                        ExecutionScopedCTContext.Repetition.ONCE_OR_MORE -> ExecutionScopedCTContext.Repetition.ZERO_OR_MORE
                        ExecutionScopedCTContext.Repetition.ZERO_OR_MORE -> ExecutionScopedCTContext.Repetition.ZERO_OR_MORE
                    }
                }
            }
    }

    override fun registerMixin(mixinStatement: BoundMixinStatement, type: BoundTypeReference, diagnosis: Diagnosis): ExecutionScopedCTContext.MixinRegistration? {
        val nextContext = declarationsParentContext
        if (nextContext !is ExecutionScopedCTContext) {
            diagnosis.mixinNotAllowed(mixinStatement)
            return null
        }

        return nextContext.registerMixin(mixinStatement, type, diagnosis)
    }

    override fun toString(): String {
        var str = "MutExecCT["
        if (parentContext is ExecutionScopedCTContext) {
            str += "nested"
        } else {
            str += "root"
        }

        if (isFunctionRoot) {
            str += ", functionRoot"
        } else if (isScopeBoundary) {
            str += ", scopeBoundary"
        }

        str += "]"

        return str
    }

    companion object {
        fun functionRootIn(parentContext: CTContext): MutableExecutionScopedCTContext {
            return MutableExecutionScopedCTContext(parentContext, isScopeBoundary = true, isFunctionRoot = true, repetitionRelativeToParent = ExecutionScopedCTContext.Repetition.EXACTLY_ONCE)
        }

        fun deriveNewScopeFrom(
            parentContext: ExecutionScopedCTContext,
            repetitionRelativeToParent: ExecutionScopedCTContext.Repetition = ExecutionScopedCTContext.Repetition.EXACTLY_ONCE
        ): MutableExecutionScopedCTContext {
            return MutableExecutionScopedCTContext(parentContext, isScopeBoundary = true, isFunctionRoot = false, repetitionRelativeToParent)
        }

        fun <LoopNode : BoundLoop<*>> deriveNewLoopScopeFrom(
            parentContext: ExecutionScopedCTContext,
            isGuaranteedToExecuteAtLeastOnce: Boolean,
            getBoundLoopNode: () -> LoopNode,
        ): LoopExecutionScopedCTContext<LoopNode> {
            return LoopExecutionScopedCTContext(parentContext, isGuaranteedToExecuteAtLeastOnce, getBoundLoopNode)
        }

        fun deriveFrom(parentContext: ExecutionScopedCTContext): MutableExecutionScopedCTContext {
            return MutableExecutionScopedCTContext(parentContext, isScopeBoundary = false, isFunctionRoot = false, repetitionRelativeToParent = ExecutionScopedCTContext.Repetition.EXACTLY_ONCE)
        }

        /**
         * Like [deriveFrom], but the code in the new context may or may not be executed, e.g. the right-hand side
         * of `and`.
         */
        fun deriveConditionalFrom(parentContext: ExecutionScopedCTContext): MutableExecutionScopedCTContext {
            return MutableExecutionScopedCTContext(parentContext, isScopeBoundary = false, isFunctionRoot = false, repetitionRelativeToParent = ExecutionScopedCTContext.Repetition.MAYBE)
        }
    }
}

/**
 * A context whose ephemeral state derives from that of another one, its [ephemeralStatePredecessor]. As there is a
 * context for almost every statement and expression, the predecessors have to be visited in a loop, not recursively;
 * that is what [computeEphemeralState] and [computeEphemeralStateRelativeTo] do.
 */
private interface EphemeralStateStep : CTContext {
    val ephemeralStatePredecessor: CTContext

    /** if `false`, [advanceEphemeralState] currently returns the state it is given, for all state classes and subjects */
    val mayAffectEphemeralState: Boolean get() = true

    /** @return the state in this context, given the state in [ephemeralStatePredecessor] */
    fun <Subject : Any, State> advanceEphemeralState(
        stateOfPredecessor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State
}

/** implements [CTContext.getEphemeralState] */
private fun <Subject : Any, State> EphemeralStateStep.computeEphemeralState(
    stateClass: EphemeralStateClass<Subject, State, *>,
    subject: Subject,
): State {
    val steps = ArrayList<EphemeralStateStep>()
    var context: CTContext = this
    while (context is EphemeralStateStep) {
        if (context.mayAffectEphemeralState) {
            steps.add(context)
        }
        context = context.ephemeralStatePredecessor
    }

    return steps.advanceAll(context.getEphemeralState(stateClass, subject), stateClass, subject)
}

/** implements [CTContext.getEphemeralStateRelativeTo] */
private fun <Subject : Any, State> EphemeralStateStep.computeEphemeralStateRelativeTo(
    ancestor: CTContext,
    stateInAncestor: State,
    stateClass: EphemeralStateClass<Subject, State, *>,
    subject: Subject,
): State {
    if (this !== ancestor && ephemeralStatePredecessor === ancestor) {
        return advanceEphemeralState(stateInAncestor, stateClass, subject)
    }

    val steps = ArrayList<EphemeralStateStep>()
    var context: CTContext = this
    while (context !== ancestor && context is EphemeralStateStep) {
        if (context.mayAffectEphemeralState) {
            steps.add(context)
        }
        context = context.ephemeralStatePredecessor
    }

    val initialState = if (context === ancestor) stateInAncestor else context.getEphemeralState(stateClass, subject)
    return steps.advanceAll(initialState, stateClass, subject)
}

/** @receiver the steps to take after [initialState], the last one first */
private fun <Subject : Any, State> List<EphemeralStateStep>.advanceAll(
    initialState: State,
    stateClass: EphemeralStateClass<Subject, State, *>,
    subject: Subject,
): State {
    var state = initialState
    for (index in lastIndex downTo 0) {
        state = this[index].advanceEphemeralState(state, stateClass, subject)
    }
    return state
}

/**
 * A context that joins the effects of branches, loops or invocations. Except for the ephemeral state, it is the same as
 * [delegate].
 *
 * Joins can directly follow each other, e.g. for consecutive invocations without arguments. So that calls don't have to
 * pass through all of them, implementations must delegate to [withoutJoins] of [delegate].
 */
private interface JoinExecutionScopedCTContext : ExecutionScopedCTContext, EphemeralStateStep {
    val delegate: ExecutionScopedCTContext

    /** the closest [delegate] that isn't a join itself */
    val delegateWithoutJoins: ExecutionScopedCTContext
}

private val ExecutionScopedCTContext.withoutJoins: ExecutionScopedCTContext
    get() = if (this is JoinExecutionScopedCTContext) delegateWithoutJoins else this

private fun EphemeralStateClass<*, *, *>.shouldJoinOnlyBranchesThatCompleteNormally(
    context: ExecutionScopedCTContext,
    isTryCatchJoin: Boolean = false,
): Boolean {
    if (!joinsOnlyBranchesThatCompleteNormally) {
        return false
    }
    if (joinsOnlyBranchesThatCompleteNormallyInTryContext) {
        return true
    }
    return !isTryCatchJoin && !context.isInTryContext
}

/**
 * Models the context after a conditional branch, where the branch may or may not be taken at runtime.
 * Information from [whenNotTaken] is definitely available and [SideEffect]s from [atEndOfBranch] are considered
 * using [EphemeralStateClass.combineMaybe].
 */
class SingleBranchJoinExecutionScopedCTContext(
    private val beforeBranch: ExecutionScopedCTContext,
    private val atEndOfBranch: ExecutionScopedCTContext,
    /**
     * The context of the path where the branch is not taken, e.g. after the condition of an `if` without `else` was
     * false. Must be [beforeBranch] or derived from it.
     */
    private val whenNotTaken: ExecutionScopedCTContext = beforeBranch,
) : ExecutionScopedCTContext by beforeBranch.withoutJoins, JoinExecutionScopedCTContext {
    override val delegate get() = beforeBranch
    override val delegateWithoutJoins = beforeBranch.withoutJoins
    override val ephemeralStatePredecessor get() = beforeBranch

    override fun <Subject : Any, State> getEphemeralState(stateClass: EphemeralStateClass<Subject, State, *>, subject: Subject): State {
        return computeEphemeralState(stateClass, subject)
    }

    override fun <Subject : Any, State> getEphemeralStateRelativeTo(
        ancestor: CTContext,
        stateInAncestor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State {
        return computeEphemeralStateRelativeTo(ancestor, stateInAncestor, stateClass, subject)
    }

    override fun <Subject : Any, State> advanceEphemeralState(
        stateOfPredecessor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State {
        val stateWhenNotTaken = whenNotTaken.getEphemeralStateRelativeTo(beforeBranch, stateOfPredecessor, stateClass, subject)
        if (stateClass.shouldJoinOnlyBranchesThatCompleteNormally(beforeBranch) && !atEndOfBranch.canCompleteNormally(beforeBranch)) {
            return stateWhenNotTaken
        }

        val stateAfterBranch = atEndOfBranch.getEphemeralStateRelativeTo(beforeBranch, stateOfPredecessor, stateClass, subject)
        return stateClass.combineMaybe(stateWhenNotTaken, stateAfterBranch)
    }
}

/**
 * Models the context after a conditional branch where there are many choices, and it is guaranteed that
 * one of them is taken.
 * Information from [beforeBranch] is definitely available and [SideEffect]s from [atEndOfBranches] are considered
 * using [EphemeralStateClass.combineExclusiveBranches]
 */
class MultiBranchJoinExecutionScopedCTContext(
    private val beforeBranch: ExecutionScopedCTContext,
    private val atEndOfBranches: Iterable<ExecutionScopedCTContext>,
    private val isTryCatchJoin: Boolean = false,
) : ExecutionScopedCTContext by beforeBranch.withoutJoins, JoinExecutionScopedCTContext {
    override val delegate get() = beforeBranch
    override val delegateWithoutJoins = beforeBranch.withoutJoins
    override val ephemeralStatePredecessor get() = beforeBranch

    override fun <Subject : Any, State> getEphemeralState(stateClass: EphemeralStateClass<Subject, State, *>, subject: Subject): State {
        return computeEphemeralState(stateClass, subject)
    }

    override fun <Subject : Any, State> getEphemeralStateRelativeTo(
        ancestor: CTContext,
        stateInAncestor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State {
        return computeEphemeralStateRelativeTo(ancestor, stateInAncestor, stateClass, subject)
    }

    override fun <Subject : Any, State> advanceEphemeralState(
        stateOfPredecessor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State {
        var branches = atEndOfBranches.asSequence()
        if (stateClass.shouldJoinOnlyBranchesThatCompleteNormally(beforeBranch, isTryCatchJoin)) {
            branches = branches.filter { it.canCompleteNormally(beforeBranch) }
            if (branches.none()) {
                // the code after is unreachable
                return stateOfPredecessor
            }
        }

        return branches
            .map { it.getEphemeralStateRelativeTo(beforeBranch, stateOfPredecessor, stateClass, subject) }
            .reduce(stateClass::combineExclusiveBranches)
    }
}

/**
 * @receiver the context at the end of a branch
 * @return whether the code after the branch can be reached through it: `false` iff it is guaranteed to return, throw,
 * terminate the program, or to `break` or `continue`. The states at a `break` or `continue` reach the code after the
 * loop through [LoopExitJoinExecutionScopedCTContext] instead.
 */
private fun ExecutionScopedCTContext.canCompleteNormally(beforeBranch: ExecutionScopedCTContext): Boolean {
    // relative to beforeBranch: computing the state from the start of the function at every join of branches is very slow
    if (getEphemeralStateRelativeTo(beforeBranch, CallFrameExit.initialState, CallFrameExit, SingletonEphemeralStateClass.Subject).isGuaranteedToReturnThrowOrTerminate) {
        return false
    }

    return !getEphemeralStateRelativeTo(beforeBranch, LoopJump.initialState, LoopJump, SingletonEphemeralStateClass.Subject).isGuaranteedToJump
}

/**
 * Models the context after a loop. The code after it is reached from [beforeLoop] (the body may not run at all; for a
 * `do-while` loop, that is a simplification), from [atEndOfBody] (the end of the last iteration) and from each `break`
 * and `continue` in [loopContext] (a `continue` leads to the check whether to run another iteration).
 *
 * For an [EphemeralStateClass.joinsOnlyBranchesThatCompleteNormally], the states at the `break`s and `continue`s are
 * not part of the state at [atEndOfBody], so they are joined in here. For all other state classes they are.
 */
class LoopExitJoinExecutionScopedCTContext(
    private val beforeLoop: ExecutionScopedCTContext,
    private val atEndOfBody: ExecutionScopedCTContext,
    private val loopContext: LoopExecutionScopedCTContext<*>,
) : ExecutionScopedCTContext by beforeLoop.withoutJoins, JoinExecutionScopedCTContext {
    override val delegate get() = beforeLoop
    override val delegateWithoutJoins = beforeLoop.withoutJoins
    override val ephemeralStatePredecessor get() = beforeLoop

    override fun <Subject : Any, State> getEphemeralState(stateClass: EphemeralStateClass<Subject, State, *>, subject: Subject): State {
        return computeEphemeralState(stateClass, subject)
    }

    override fun <Subject : Any, State> getEphemeralStateRelativeTo(
        ancestor: CTContext,
        stateInAncestor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State {
        return computeEphemeralStateRelativeTo(ancestor, stateInAncestor, stateClass, subject)
    }

    override fun <Subject : Any, State> advanceEphemeralState(
        stateOfPredecessor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State {
        val exits = if (stateClass.shouldJoinOnlyBranchesThatCompleteNormally(beforeLoop)) {
            listOf(atEndOfBody).filter { it.canCompleteNormally(beforeLoop) } + loopContext.jumpOrigins
        } else {
            listOf(atEndOfBody)
        }

        val stateAtExit = exits
            .map { it.getEphemeralStateRelativeTo(beforeLoop, stateOfPredecessor, stateClass, subject) }
            .reduceOrNull(stateClass::combineExclusiveBranches)
            ?.let { stateClass.combineMaybe(stateOfPredecessor, it) }
            ?: stateOfPredecessor

        return stateClass.exitLoop(stateOfPredecessor, stateAtExit)
    }
}

/**
 * Models the context after an invocation has returned. [afterArguments] must be (an indirect child of)
 * [beforeInvocation]. The [SideEffect]s that happened between the two, while evaluating the arguments, are
 * considered using [EphemeralStateClass.endInvocation].
 */
class InvocationJoinExecutionScopedCTContext(
    private val beforeInvocation: ExecutionScopedCTContext,
    private val afterArguments: ExecutionScopedCTContext,
) : ExecutionScopedCTContext by afterArguments.withoutJoins, JoinExecutionScopedCTContext {
    override val delegate get() = afterArguments
    override val delegateWithoutJoins = afterArguments.withoutJoins
    override val ephemeralStatePredecessor get() = beforeInvocation

    override fun <Subject : Any, State> getEphemeralState(stateClass: EphemeralStateClass<Subject, State, *>, subject: Subject): State {
        return computeEphemeralState(stateClass, subject)
    }

    override fun <Subject : Any, State> getEphemeralStateRelativeTo(
        ancestor: CTContext,
        stateInAncestor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State {
        return computeEphemeralStateRelativeTo(ancestor, stateInAncestor, stateClass, subject)
    }

    override fun <Subject : Any, State> advanceEphemeralState(
        stateOfPredecessor: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State {
        val stateAfterArguments = afterArguments.getEphemeralStateRelativeTo(beforeInvocation, stateOfPredecessor, stateClass, subject)
        return stateClass.endInvocation(stateOfPredecessor, stateAfterArguments)
    }
}

class LoopExecutionScopedCTContext<LoopNode : BoundLoop<*>>(
    parent: CTContext,
    isGuaranteedToExecuteAtLeastOnce: Boolean,
    private val getBoundLoopNode: () -> LoopNode,
) : MutableExecutionScopedCTContext(
    parent,
    true,
    false,
    if (isGuaranteedToExecuteAtLeastOnce) {
        ExecutionScopedCTContext.Repetition.ONCE_OR_MORE
    } else {
        ExecutionScopedCTContext.Repetition.ZERO_OR_MORE
    }
) {
    override val isTryContext = false
    val loopNode: LoopNode by lazy(getBoundLoopNode)

    override val innermostLoopContext: LoopExecutionScopedCTContext<*> get() = this

    private val _jumpOrigins = ArrayList<ExecutionScopedCTContext>()
    private var jumpOriginsQueried = false

    /**
     * The contexts right before each `break` and `continue` of this loop. See [trackJump].
     */
    val jumpOrigins: List<ExecutionScopedCTContext>
        get() {
            jumpOriginsQueried = true
            return _jumpOrigins
        }

    /**
     * Tracks a `break` or `continue` of this loop, from the context [from] right before it; the code after the loop
     * can be reached from there.
     *
     * Must be called before [jumpOrigins] is queried, so in [compiler.binding.SemanticallyAnalyzable.semanticAnalysisPhase1]:
     * the body of a loop completes phase 1 before its phase 2 starts.
     */
    fun trackJump(from: ExecutionScopedCTContext) {
        if (jumpOriginsQueried) {
            throw InternalCompilerError("The jumps of this loop have already been queried, cannot track another one")
        }
        _jumpOrigins.add(from)
    }

    // because of stateOnEntry
    override val mayAffectEphemeralState: Boolean get() = true

    /** the closest loop that encloses this one, if any */
    val outerLoopContext: LoopExecutionScopedCTContext<*>? get() = parentLoopContext

    private val sideEffectsInBodyBySubjectAndClass: MutableMap<Any, MutableMap<EphemeralStateClass<*, *, *>, SequencedSet<SideEffect<*>>>> by lazy { IdentityHashMap() }
    private val stateClassesQueriedOnEntry: MutableSet<EphemeralStateClass<*, *, *>> = HashSet()

    /**
     * Tracks a [SideEffect] that code in the body of this loop may have. Iterations can follow each other, so at the
     * start of each iteration, the effect may already have happened in a previous one; see [stateOnEntry]. That is
     * the back edge of the loop, which the [SideEffect]s tracked inside the body don't model.
     *
     * Must be called before the state of [SideEffect.stateClass] is queried on this context, so in
     * [compiler.binding.SemanticallyAnalyzable.semanticAnalysisPhase1]: the body of a loop completes phase 1 before
     * its phase 2 starts.
     */
    fun trackSideEffectInBody(effect: SideEffect<*>) {
        if (effect.stateClass in stateClassesQueriedOnEntry) {
            throw InternalCompilerError("${effect.stateClass} has already been queried on this loop context, cannot track $effect in the body anymore")
        }

        val byEffectClass = sideEffectsInBodyBySubjectAndClass.computeIfAbsent(effect.subject) { HashMap() }
        byEffectClass.computeIfAbsent(effect.stateClass) { LinkedHashSet() }.add(effect)

        // the body of the outer loop contains this one
        outerLoopContext?.trackSideEffectInBody(effect)
    }

    override fun <Subject : Any, State> stateOnEntry(
        stateFromParent: State,
        stateClass: EphemeralStateClass<Subject, State, *>,
        subject: Subject,
    ): State {
        stateClassesQueriedOnEntry.add(stateClass)
        val effectsInBody = sideEffectsInBodyBySubjectAndClass[subject]?.get(stateClass) ?: return stateFromParent

        // trackSideEffectInBody is responsible for the type safety!
        @Suppress("UNCHECKED_CAST")
        effectsInBody as Iterable<SideEffect<Subject>>
        @Suppress("UNCHECKED_CAST")
        stateClass as EphemeralStateClass<Subject, State, in SideEffect<Subject>>

        val stateAfterPreviousIteration = effectsInBody.fold(stateFromParent, stateClass::fold)
        return stateClass.combineMaybe(stateFromParent, stateAfterPreviousIteration)
    }
}

class TryBlockExecutionScopedCTContext(
    parent: CTContext,
) : MutableExecutionScopedCTContext(
    parent,
    isScopeBoundary = true,
    isFunctionRoot = false,
    ExecutionScopedCTContext.Repetition.MAYBE,
) {
    override val isTryContext = true
}

/**
 * The context of an index expression, e.g. `i` in `array[i]`: here, `$` refers to the size of [valueIndexedHere].
 */
class IndexExecutionScopedCTContext(
    parent: ExecutionScopedCTContext,
    val valueIndexedHere: AstSharedValueExpression,
) : MutableExecutionScopedCTContext(
    parent,
    isScopeBoundary = false,
    isFunctionRoot = false,
    ExecutionScopedCTContext.Repetition.EXACTLY_ONCE,
)

/**
 * The context after the index expressions of [valueIndexedBefore]. Binding them derives contexts from
 * [IndexExecutionScopedCTContext], so all code bound after them has one as an ancestor; this context ends its effect.
 */
class AfterIndexExecutionScopedCTContext(
    parent: ExecutionScopedCTContext,
    val valueIndexedBefore: AstSharedValueExpression,
) : MutableExecutionScopedCTContext(
    parent,
    isScopeBoundary = false,
    isFunctionRoot = false,
    ExecutionScopedCTContext.Repetition.EXACTLY_ONCE,
)
