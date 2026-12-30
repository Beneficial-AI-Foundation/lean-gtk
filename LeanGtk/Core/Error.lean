import LeanGtk.Core.Limits

/-!
# Errors

The toolkit's error type (Plan.md §3.7): every failure in the verified tree, from a limit
being exceeded to malformed bytes from an untrusted peer, is a value of `LeanGtk.Error`, never
a crash, an unbounded loop or silent truncation. `LeanGtk.Result α` is `Except Error α`.

`Limits.check` is the one way to test a value against a limit of `LeanGtk.Limits`: it
returns `.ok ()` exactly when the value is within the limit (`Limits.check_eq_ok_iff`) and
otherwise a `limitExceeded` error naming the limit, the value and the bound.
Later tasks may add constructors; keep every one documented and `DecidableEq`.
-/

namespace LeanGtk

/-- A failure in the verified tree (Plan.md §3.7). Every constructor carries enough data to
say what went wrong; none carries a closure, so errors compare with `DecidableEq`. -/
inductive Error where
  /-- `value` exceeds the limit `kind`, whose active bound is `bound`. -/
  | limitExceeded (kind : LimitKind) (value bound : Nat)
  /-- Untrusted input from `source` (e.g. `"font"`, `"png"`, `"x11"`) is malformed at byte
  `offset`: `message` says how. -/
  | malformed (source : String) (offset : Nat) (message : String)
  /-- A well-formed input uses a feature the toolkit does not implement. -/
  | unsupported (what : String)
  /-- A caller passed an argument outside a function's domain. -/
  | invalidArgument (what : String)
  /-- A looked-up item (resource, node, glyph, atom, …) does not exist. -/
  | notFound (what : String)
  /-- A peer (display server, D-Bus, …) named by `source` broke its protocol: `message`
  says how. -/
  | protocol (source : String) (message : String)
  /-- A field for a secret, such as a password, refused a text. This says neither why nor how long the
  text was, because everybody who sees the error would learn it. -/
  | secretRefused
  deriving DecidableEq, Repr, Inhabited

namespace Error

/-- A one-line human-readable message. -/
def toMessage : Error → String
  | limitExceeded kind value bound =>
    s!"limit exceeded: {kind} is {value}, limit {bound}"
  | malformed source offset message => s!"malformed {source} at byte {offset}: {message}"
  | unsupported what => s!"unsupported: {what}"
  | invalidArgument what => s!"invalid argument: {what}"
  | notFound what => s!"not found: {what}"
  | protocol source message => s!"{source} protocol error: {message}"
  | secretRefused => "a field for a secret refused a text"

instance : ToString Error := ⟨toMessage⟩

end Error

/-- The result of a fallible computation in the verified tree. -/
abbrev Result (α : Type) := Except Error α

namespace Limits

/-- `.ok ()` if `value` is within the limit `kind` of `l` (`value ≤ l.get kind`), otherwise
`Error.limitExceeded kind value (l.get kind)`. -/
def check (l : Limits) (kind : LimitKind) (value : Nat) : Result Unit :=
  if value ≤ l.get kind then .ok () else .error (.limitExceeded kind value (l.get kind))

/-- `check` succeeds exactly when the value is within the limit. -/
theorem check_eq_ok_iff (l : Limits) (kind : LimitKind) (value : Nat) :
    l.check kind value = .ok () ↔ value ≤ l.get kind := by
  unfold check
  by_cases h : value ≤ l.get kind <;> simp [h]

/-- When `check` fails, the error names the limit, the value and the bound, and the value
really exceeds the bound. -/
theorem check_eq_error {l : Limits} {kind : LimitKind} {value : Nat} {e : Error}
    (h : l.check kind value = .error e) :
    e = .limitExceeded kind value (l.get kind) ∧ l.get kind < value := by
  unfold check at h
  by_cases hv : value ≤ l.get kind
  · simp [hv] at h
  · simp [hv] at h
    exact ⟨h.symm, by omega⟩

end Limits

end LeanGtk
