/-! Envscan fixture: a hand-written `unsafe` constant named like a compiler twin. -/
def EnvFx.twin (n : Nat) : Nat := n
unsafe def EnvFx.twin._unsafe_rec (n : Nat) : Nat := n
