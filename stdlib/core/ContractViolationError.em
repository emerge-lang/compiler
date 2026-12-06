package emerge.core

export class ContractViolationError : Error {
    private _msg: String = init

    export nothrow constructor {
        mixin ThrowableTrait(self._msg)
    }
}