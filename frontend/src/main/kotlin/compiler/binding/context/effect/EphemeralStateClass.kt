package compiler.binding.context.effect

import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext

/**
 * Models knowledge about a certain kind/class of runtime state of a [Subject]. E.g. initialization of a variable
 * @param Subject the runtime state that is being reasoned about is associated to this value, e.g. a variable
 * @param State this type holds the information about the runtime state in one particular [ExecutionScopedCTContext]
 * (as in: at one particular point in time). E.g. whether a variable is initialized at a certain point in the code.
 * @param Effect the type of all effects that can affect this runtime state
 */
interface EphemeralStateClass<Subject : Any, State, Effect : SideEffect<Subject>> {
    /**
     * The state of this effect when no influencing actions have been tracked. E.g. a variable starts out
     * uninitialized until an action is recorded that initializes it.
     */
    fun getInitialState(subject: Subject): State

    /**
     * Given a previous state [state] and an effect [effect] that happens in that state, returns
     * the state of the subject after the effect has been applied
     */
    fun fold(state: State, effect: Effect): State

    /**
     * Given a previous state [state] and a new state [advancedMaybe] that _may_ have manifested through
     * [fold], returns a new state that encodes that information if necessary.
     *
     * Simplistically: restrictive information/constraints is retained from [advancedMaybe] whereas permissive
     * information/constraint relieves should not be retained from [advancedMaybe].
     */
    fun combineMaybe(state: State, advancedMaybe: State): State

    /**
     * Given two states of this effect, returns a new state that contains only information that be safely deducted
     * from both states. It may also contain the information that some effects _may_ have occurred, but aren't guaranteed
     * to (a superposition, basically).
     *
     * Simplistically: restrictive information/constraints is retained from both states whereas permissive information
     * or constraint relieves are only retained if present in both states.
     */
    fun combineExclusiveBranches(stateOne: State, stateTwo: State): State

    /**
     * Given the state [beforeInvocation] from right before an invocation starts evaluating its arguments, and the state
     * [afterArguments] after all arguments have been evaluated, returns the state after the invoked function has
     * returned.
     *
     * Simplistically: information that is only valid for the duration of the invocation (e.g. borrows of the arguments)
     * is reverted to [beforeInvocation], everything else is retained from [afterArguments].
     */
    fun endInvocation(beforeInvocation: State, afterArguments: State): State = afterArguments

    /**
     * Given the state [beforeLoop] from right before a loop, and the state [atExit] where the code after the loop
     * continues, returns the state after the loop. Like [endInvocation], for information that is only valid inside
     * the loop.
     */
    fun exitLoop(beforeLoop: State, atExit: State): State = atExit

    /**
     * If `true`, the contexts after branches (e.g. after an `if`) only consider the states at the end of the branches
     * that can complete normally; a branch that is guaranteed to return, throw, terminate the program, `break` or
     * `continue` never reaches the code after. E.g. after `if isNull(v) { return }`, only the path where `isNull(v)` is
     * false continues. The states at a `break` or `continue` reach the code after the loop instead, see
     * [compiler.binding.context.LoopExitJoinExecutionScopedCTContext].
     *
     * Must be `false` for states about how code exits (e.g. [CallFrameExit]).
     */
    val joinsOnlyBranchesThatCompleteNormally: Boolean get() = false

    /**
     * Whether [joinsOnlyBranchesThatCompleteNormally] also applies within a `try` region and at the join after
     * `try`/`catch`. A state whose effects on throwing paths can be observed by a catch block may override this to
     * `false`.
     */
    val joinsOnlyBranchesThatCompleteNormallyInTryContext: Boolean
        get() = joinsOnlyBranchesThatCompleteNormally
}

abstract class SingletonEphemeralStateClass<State, Effect : SingletonEphemeralStateClass.SingletonEffect> :
    EphemeralStateClass<SingletonEphemeralStateClass.Subject, State, Effect> {
    final override fun getInitialState(subject: Subject): State = initialState

    abstract val initialState: State

    object Subject

    abstract class SingletonEffect(override val stateClass: SingletonEphemeralStateClass<*, *>) : SideEffect<Subject> {
        final override val subject = Subject
    }

    companion object {
        @JvmStatic
        fun <State> CTContext.getEphemeralState(stateClass: SingletonEphemeralStateClass<State, *>): State {
            return getEphemeralState(stateClass, Subject)
        }
    }
}