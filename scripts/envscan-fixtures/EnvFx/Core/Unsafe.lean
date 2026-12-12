/-! Envscan fixture: an `unsafe` definition. -/
unsafe def EnvFx.peekPtr (n : Nat) : USize := ptrAddrUnsafe n
