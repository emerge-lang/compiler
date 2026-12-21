package compiler.binding.context.effect

import compiler.InternalCompilerError
import compiler.ast.VariableOwnership
import compiler.ast.type.TypeMutability
import compiler.binding.BoundVariable
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundIdentifierExpression
import compiler.binding.expression.ValueUsage
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.borrowedVariableCaptured
import compiler.diagnostic.freezingInLoop
import compiler.diagnostic.frozenVariableUsedAsMutable
import compiler.diagnostic.lifetimeEndingCaptureInLoop
import compiler.diagnostic.simultaneousIncompatibleBorrows
import compiler.diagnostic.variableUsedAfterLifetime
import compiler.lexer.Span

object VariableLifetime : EphemeralStateClass<BoundVariable, VariableLifetime.State, VariableLifetime.Effect> {
    override fun getInitialState(subject: BoundVariable): State {
        if (subject.typeAtDeclarationTime?.mutability == TypeMutability.OWN) {
            return State.AliveOwn
        }

        return State.Untracked
    }

    override fun fold(state: State, effect: Effect): State {
        return when (effect) {
            is Effect.ValueCaptured -> {
                if (state is State.AliveOwn && !effect.asReadReference) {
                    State.Dead(effect.subject, effect.capturedAt, invocationPending = effect.byInvocationArgument)
                } else {
                    state
                }
            }
            is Effect.NewValueAssigned -> return getInitialState(effect.subject)
            is Effect.Frozen -> when (state) {
                is State.AliveOwn,
                is State.AliveOwnWithActiveBorrow -> State.Frozen(effect.frozenAt)
                is State.Untracked,
                is State.Dead,
                is State.Frozen -> state
            }
            is Effect.BorrowStarted -> when (state) {
                is State.Untracked,
                is State.Dead,
                is State.Frozen -> state
                is State.AliveOwn -> State.AliveOwnWithActiveBorrow(
                    effect.withMutability,
                    effect.borrowStartedAt,
                    false,
                )
                is State.AliveOwnWithActiveBorrow -> State.AliveOwnWithActiveBorrow(
                    state.withMutability.intersect(effect.withMutability),
                    state.borrowStartedAt,
                    false,
                )
            }
        }
    }

    override fun endInvocation(beforeInvocation: State, afterArguments: State): State {
        return when (afterArguments) {
            // the borrows started for the arguments end when the invoked function returns; the ones from
            // before the invocation remain active, as they may belong to an enclosing invocation
            is State.AliveOwn,
            is State.AliveOwnWithActiveBorrow -> beforeInvocation as? State.AliveOwnWithActiveBorrow ?: State.AliveOwn
            // captures by the arguments remain in effect; the ones made by this invocation take effect now
            is State.Dead -> if (afterArguments.invocationPending && (beforeInvocation as? State.Dead)?.invocationPending != true) {
                afterArguments.copy(invocationPending = false)
            } else {
                afterArguments
            }
            is State.Untracked,
            is State.Frozen -> afterArguments
        }
    }

    override fun combineMaybe(state: State, advancedMaybe: State): State {
        return when (state) {
            is State.Untracked -> {
                check(advancedMaybe is State.Untracked) { "variables cannot suddenly become tracked" }
                state
            }
            is State.AliveOwn -> when (advancedMaybe) {
                is State.Untracked -> throw InternalCompilerError("this should be impossible, variables cannot suddenly become tracked")
                is State.AliveOwn -> state
                is State.AliveOwnWithActiveBorrow -> state.maybe()
                is State.Dead -> advancedMaybe.maybe()
                // what may be frozen must be treated as frozen
                is State.Frozen -> advancedMaybe
            }
            is State.AliveOwnWithActiveBorrow -> when (advancedMaybe) {
                is State.Dead -> advancedMaybe.maybe()
                is State.Untracked -> state.maybe()
                is State.AliveOwn -> state.maybe()
                is State.AliveOwnWithActiveBorrow -> state
                is State.Frozen -> advancedMaybe
            }
            is State.Dead -> state
            is State.Frozen -> when (advancedMaybe) {
                is State.Dead -> advancedMaybe.maybe()
                else -> state
            }
        }
    }

    override fun combineExclusiveBranches(stateOne: State, stateTwo: State): State {
        return when (stateOne) {
            is State.Untracked -> {
                check(stateTwo is State.Untracked) { "variables cannot suddenly become tracked" }
                stateOne
            }
            is State.AliveOwn -> when (stateTwo) {
                is State.Untracked -> throw InternalCompilerError("this should be impossible, variables cannot suddenly become tracked")
                is State.AliveOwn -> stateOne
                is State.AliveOwnWithActiveBorrow -> stateTwo.maybe()
                is State.Dead -> stateTwo.maybe()
                // what may be frozen must be treated as frozen
                is State.Frozen -> stateTwo
            }
            is State.AliveOwnWithActiveBorrow -> when (stateTwo) {
                is State.Untracked -> throw InternalCompilerError("this should be impossible, variables cannot suddenly become tracked")
                is State.AliveOwn -> stateOne.maybe()
                is State.AliveOwnWithActiveBorrow -> stateOne
                is State.Dead -> stateTwo.maybe()
                is State.Frozen -> stateTwo
            }
            is State.Dead -> when (stateTwo) {
                is State.Untracked -> throw InternalCompilerError("this should be impossible, variables cannot suddenly become tracked")
                is State.AliveOwn -> stateOne.maybe()
                is State.AliveOwnWithActiveBorrow -> stateOne.maybe()
                is State.Dead -> stateOne.copy(invocationPending = stateOne.invocationPending && stateTwo.invocationPending)
                is State.Frozen -> stateOne.maybe()
            }
            is State.Frozen -> when (stateTwo) {
                is State.Untracked -> throw InternalCompilerError("this should be impossible, variables cannot suddenly become tracked")
                is State.Dead -> stateTwo.maybe()
                else -> stateOne
            }
        }
    }

    /**
     * to be invoked by [BoundIdentifierExpression.ReferringVariable]; will verify whether the [usage] is
     * semantically valid in the [stateBeforeUsage], and issue [compiler.diagnostic.Diagnostic]s as necessary.
     * @see State.handleUsage
     */
    fun handleUsage(
        stateBeforeUsage: State,
        subject: BoundIdentifierExpression.ReferringVariable,
        usage: ValueUsage,
        repetition: ExecutionScopedCTContext.Repetition,
        diagnosis: Diagnosis,
    ): Effect? {
        // a borrowed variable must never outlive the borrow, regardless of its mutability or lifetime state
        if (subject.variable.ownershipAtDeclarationTime == VariableOwnership.BORROWED && usage.usageOwnership == VariableOwnership.CAPTURED) {
            diagnosis.borrowedVariableCaptured(subject.variable, subject.span)
            return null
        }

        return stateBeforeUsage.handleUsage(subject, usage, repetition, diagnosis)
    }

    sealed interface State {
        fun maybe(): State = this

        /**
         * to be invoked by [VariableLifetime.handleUsage]; will verify whether the [usage] is
         * semantically valid in the current [State], and issue [compiler.diagnostic.Diagnostic]s as necessary.
         * @param repetition repetition of the usage relative to the variable declaration; see [compiler.binding.context.ExecutionScopedCTContext.getRepetitionBehaviorRelativeTo].
         * @return an effect that needs to be propagated to [compiler.binding.context.MutableExecutionScopedCTContext.trackSideEffect]
         * to resemble the effects of the [usage]; or `null` if not needed.
         */
        fun handleUsage(
            subject: BoundIdentifierExpression.ReferringVariable,
            usage: ValueUsage,
            repetition: ExecutionScopedCTContext.Repetition,
            diagnosis: Diagnosis
        ): Effect?

        /**
         * No lifetime tracking is done, it lives for the entirety of its scope
         */
        data object Untracked : State {
            override fun handleUsage(subject: BoundIdentifierExpression.ReferringVariable, usage: ValueUsage, repetition: ExecutionScopedCTContext.Repetition, diagnosis: Diagnosis): Effect? {
                return null
            }
        }

        data object AliveOwn : State {
            override fun handleUsage(subject: BoundIdentifierExpression.ReferringVariable, usage: ValueUsage, repetition: ExecutionScopedCTContext.Repetition, diagnosis: Diagnosis): Effect? {
                if (!usage.createsReference) {
                    return null
                }

                if (usage.freezes) {
                    if (repetition.mayRepeat) {
                        diagnosis.freezingInLoop(subject)
                    }
                    return Effect.Frozen(subject.variable, subject.span)
                }

                return when (usage.usageOwnership) {
                    VariableOwnership.BORROWED -> Effect.BorrowStarted(subject.variable, usage.usedWithMutabilityForAliasing, subject.span)
                    VariableOwnership.CAPTURED -> {
                        if (repetition.mayRepeat) {
                            diagnosis.lifetimeEndingCaptureInLoop(subject)
                        }
                        Effect.ValueCaptured(subject.variable, usage.isHarmlessReadReference && !usage.capturesIntoIsolatedGraph, subject.span, usage.isInvocationArgument)
                    }
                }
            }
        }

        data class AliveOwnWithActiveBorrow(
            val withMutability: TypeMutability,
            val borrowStartedAt: Span,
            val maybe: Boolean = false,
        ) : State {
            override fun maybe() = if (maybe) this else AliveOwnWithActiveBorrow(withMutability, borrowStartedAt, maybe = true)

            override fun handleUsage(subject: BoundIdentifierExpression.ReferringVariable, usage: ValueUsage, repetition: ExecutionScopedCTContext.Repetition, diagnosis: Diagnosis): Effect? {
                if (!usage.createsReference) {
                    return null
                }

                return when (usage.usageOwnership) {
                    VariableOwnership.CAPTURED -> {
                        diagnosis.borrowedVariableCaptured(subject.variable, subject.span)
                        null
                    }
                    VariableOwnership.BORROWED -> if (usage.usedWithMutabilityForAliasing.mayBeAliasedWith(this.withMutability)) {
                        if (usage.freezes) {
                            if (repetition.mayRepeat) {
                                diagnosis.freezingInLoop(subject)
                            }
                            Effect.Frozen(subject.variable, subject.span)
                        } else {
                            Effect.BorrowStarted(subject.variable, usage.usedWithMutabilityForAliasing, subject.span)
                        }
                    } else {
                        diagnosis.simultaneousIncompatibleBorrows(subject.variable, borrowStartedAt, this.withMutability, subject.span, usage.usedWithMutability)
                        null
                    }
                }
            }
        }

        /**
         * The value was used as `const`, so something may hold on to it as `const` now: it must not be changed any
         * more, nor handed out as `own`; see [ValueUsage.freezes].
         */
        data class Frozen(
            val frozenAt: Span,
        ) : State {
            override fun handleUsage(subject: BoundIdentifierExpression.ReferringVariable, usage: ValueUsage, repetition: ExecutionScopedCTContext.Repetition, diagnosis: Diagnosis): Effect? {
                if (usage.createsReference && usage.usedWithMutabilityForAliasing.isMutable) {
                    diagnosis.frozenVariableUsedAsMutable(subject, this)
                }
                return null
            }
        }

        data class Dead(
            val variable: BoundVariable,
            val lifetimeEndedAt: Span,
            val maybe: Boolean = false,
            /**
             * The value was captured by an argument to an invocation whose arguments are still being evaluated. The
             * invoked function takes the value over only once it is called, so until then, the value is still there to
             * be read from; see [ValueUsage.createsReference].
             */
            val invocationPending: Boolean = false,
        ) : State {
            override fun maybe() = if (maybe) this else copy(maybe = true)

            override fun handleUsage(subject: BoundIdentifierExpression.ReferringVariable, usage: ValueUsage, repetition: ExecutionScopedCTContext.Repetition, diagnosis: Diagnosis): Effect? {
                if (invocationPending && !usage.createsReference) {
                    return null
                }

                when (usage.usageOwnership) {
                    VariableOwnership.BORROWED -> {
                        diagnosis.variableUsedAfterLifetime(subject, this)
                    }
                    VariableOwnership.CAPTURED -> if (repetition.mayRepeat) {
                        diagnosis.lifetimeEndingCaptureInLoop(subject)
                    } else {
                        diagnosis.variableUsedAfterLifetime(subject, this)
                    }
                }

                return null
            }
        }
    }

    sealed interface Effect : SideEffect<BoundVariable> {
        override val stateClass: EphemeralStateClass<*, *, *> get() = VariableLifetime

        data class ValueCaptured(
            override val subject: BoundVariable,
            /**
             * whether the capturing reference is a `read` one for certain, see [ValueUsage.isUsedAsReadReference]. Only
             * such a capture leaves an `own` value `own`.
             */
            val asReadReference: Boolean,
            val capturedAt: Span,
            /**
             * whether the capture is by an argument to an invocation, see [ValueUsage.isInvocationArgument]. The
             * capture then takes effect at the end of the invocation, see [endInvocation].
             */
            val byInvocationArgument: Boolean,
        ) : Effect

        data class NewValueAssigned(
            override val subject: BoundVariable
        ) : Effect

        /** see [State.Frozen] */
        data class Frozen(
            override val subject: BoundVariable,
            val frozenAt: Span,
        ) : Effect

        data class BorrowStarted(
            override val subject: BoundVariable,
            val withMutability: TypeMutability,
            val borrowStartedAt: Span,
        ) : Effect
    }
}