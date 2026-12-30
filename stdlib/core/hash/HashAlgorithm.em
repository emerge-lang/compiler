package emerge.core.hash

import emerge.core.safemath.{plusModulo, timesModulo}
import emerge.core.hash.{Hashable, HashState}

export interface HashAlgorithm<R> : const Any {
    export fn newState(self) -> own HashState<R>
}

export fn hashWith<R : const Any>(self: Hashable, algo: HashAlgorithm<R>) -> R {
    state: mut HashState<R> = algo.newState()
    state.add(self)
    return state.hashValue
}

export class PolynomialRollingHash : HashAlgorithm<UWord> {
    initial: UWord = init
    factor: UWord = init

    private nothrow constructor {}

    export override fn newState(self) -> own PolynomialRollingHashState = PolynomialRollingHashState(self.initial, self.factor)

    export fn default() -> own PolynomialRollingHash = PolynomialRollingHash(1, 59)
    export fn newState(self, initial: UWord, factor: UWord) -> own PolynomialRollingHashState = PolynomialRollingHashState(initial, factor)
}

export class PolynomialRollingHashState : HashState<UWord> {
    private var value: UWord = init
    private factor: UWord = init

    export override fn addRaw(self: mut _, v: UWord) {
        set self.value = self.value.timesModulo(self.factor).plusModulo(v)
    }

    export override fn addRawNull(self: mut _) {
        self.addRaw(43)
    }

    export override get fn hashValue(self) -> UWord = self.value
}