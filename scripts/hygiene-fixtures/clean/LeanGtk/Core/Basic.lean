/-!
# Clean fixture: forbidden words only in comments and strings

IO, partial, unsafe, extern, implemented_by, axiom, sorry, panic!, unreachable!, get!, xs[i]!,
native_decide, decide +native, Float, bv_decide, skipKernelTC. /- nested: sorry IO -/ still a comment.
-/
namespace Clean

-- line comment: partial def f := sorry; xs.head!; Float
/-- Docstring mentioning `IO` and `get!` and `axiom`. -/
def greeting (n : Nat) : String := s!"sorry, IO {n} panic! Float xs[0]! get!"

/-- Raw strings and char literals are blanked too. -/
def raw : String := r#"unsafe "extern" native_decide"# ++ "esc \" sorry"

def bang : Char := '!'
def quote' : Char := '\''

/-- Boolean negation, `!=` and `≠` are not accessors. -/
def ne (a b : Nat) : Bool := !(a == b) && a != b && !decide (a = b)

/-- Primes and identifiers that only contain forbidden words. -/
def partialSum (h' : Nat) (ioCount : Nat) : Nat := h' + ioCount

/-- Bounded indexing and `getD` are fine. -/
def at0 (xs : Array Nat) : Nat := xs[0]?.getD 0 + xs.getD 1 0

/-- Interpolation macros `m!`, `f!` are allowed. -/
def fmt (n : Nat) : String := toString n

theorem two : 1 + 1 = 2 := by decide

#print axioms two

end Clean
