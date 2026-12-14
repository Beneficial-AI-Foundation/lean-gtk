import LeanGtk.Event.SecureAction
import LeanGtk.Core.Error

/-!
# Internal drag and drop (Plan.md §4.6 H-4, §4.11 C-1 and C-4)

The app layer calls `start` only for a successfully issued `startDrag` command.
Run `step` with each validated event and the pre-event grab, and `repair`
on presentation. A target sees only the format before completion. File-list
negotiation uses the same target check but needs its own URI decoder.
-/

namespace LeanGtk.DragDrop

variable {μ : Type} {lim : Limits}

/-- Only format metadata is available during negotiation. -/
inductive Format where
  | text
  | files
  deriving DecidableEq, Repr

/-- Accept a particular format at one live appearance of a retained node. -/
abbrev Accept := Lifecycle.Owner → Format → Bool

/-- Resolve the foremost visible owner in the current presentation. Disabled
layers, decorations, ambiguous IDs and rejecting owners block targets behind
them. Drop-only nodes need no tap handler. -/
def front (ctx : Grab.Context μ lim) (p : Point) : Option Lifecycle.Owner :=
  SecureAction.candidate { ctx with accept := fun _ => true } (some p)

/-- Query a live target at a point without disclosing any data. Recheck on
release, regardless of any earlier hover or protocol negotiation. -/
def targetAt (ctx : Grab.Context μ lim) (accept : Accept) (format : Format)
    (p : Point) : Option Lifecycle.Owner :=
  match front ctx p with
  | none => none
  | some owner => if accept owner format then some owner else none

/-- Success requires both current geometry and an explicit format match. -/
theorem targetAt_some (ctx : Grab.Context μ lim) (accept : Accept) (format : Format)
    (p : Point) (owner : Lifecycle.Owner) (h : targetAt ctx accept format p = some owner) :
    front ctx p = some owner ∧ accept owner format = true := by
  unfold targetAt at h
  split at h <;> simp_all
  grind

/-- Internal text is valid UTF-8 by type. Reject embedded NUL and enforce
the byte limit independently of codepoint count. -/
structure Payload (lim : Limits) where
  text : String
  bounded : text.utf8ByteSize ≤ lim.clipboard
  valid : text.contains '\x00' = false
  deriving DecidableEq, Repr

/-- Validate before retaining anything in the drag state. -/
def Payload.check (lim : Limits) (text : String) : Result (Payload lim) :=
  if h : text.utf8ByteSize ≤ lim.clipboard then
    if hz : text.contains '\x00' = false then .ok ⟨text,h,hz⟩
    else .error (.invalidArgument "embedded NUL in dropped text")
  else .error (.limitExceeded .clipboard text.utf8ByteSize lim.clipboard)

/-- Reject oversized bytes before decoding, with no lossy replacement. -/
def Payload.decode (lim : Limits) (bytes : ByteArray) : Result (Payload lim) := do
  lim.check .clipboard bytes.size
  let some text := String.fromUTF8? bytes
    | throw (.malformed "drag text" 0 "invalid UTF-8")
  check lim text

/-- A pending transfer belongs to the initiating button and source lifetime. -/
structure Pending (lim : Limits) where
  source : Grab.Token
  payload : Payload lim
  deriving DecidableEq, Repr

/-- A window pointer can carry at most one pending transfer. -/
abbrev State (lim : Limits) := Option (Pending lim)

/-- The only payload-bearing notification to the application. -/
structure Drop (lim : Limits) where
  source : Lifecycle.Owner
  target : Lifecycle.Owner
  position : Point
  payload : Payload lim
  deriving DecidableEq, Repr

/-- Revalidate the press against the current session, clips and enabled state. -/
def live (ctx : Grab.Context μ lim) (grab : Grab.State μ lim) : Option Grab.Token :=
  Grab.token (Grab.repair ctx grab).state

/-- Arm a checked command only during a live primary press. On error the
caller keeps the existing transfer. -/
def start (ctx : Grab.Context μ lim) (grab : Grab.State μ lim) (s : State lim)
    (text : String) : Result (State lim) := do
  if s.isSome then throw (.invalidArgument "drag already active")
  let some token := live ctx grab | throw (.invalidArgument "drag requires a live press")
  if token.button != ctx.primary then throw (.invalidArgument "drag requires primary button")
  return some ⟨token, ← Payload.check lim text⟩

/-- Losing the source, including a new birth at the same address, cancels. -/
def repair (ctx : Grab.Context μ lim) (grab : Grab.State μ lim) (s : State lim) : State lim :=
  s.filter fun d => live ctx grab == some d.source && d.source.button == ctx.primary

private def cancel (e : Event) : Bool :=
  e.raw.resets || match e.raw with
  | .key k => k.down && k.logical == .escape
  | .pointer { action := .leave, .. } => true
  | _ => false

/-- Advance on one validated event. A matching release consumes the drag
even when synthetic, outside or rejected. Chords do not complete it. -/
def step (ctx : Grab.Context μ lim) (accept : Accept) (grab : Grab.State μ lim)
    (s : State lim) (e : Event) : State lim × Option (Drop lim) :=
  match repair ctx grab s with
  | none => (none,none)
  | some d =>
    if cancel e then (none,none)
    else
      match e.raw with
      | .pointer p =>
        if p.action = .up d.source.button then
          if e.synthetic then (none,none)
          else
            match targetAt ctx accept .text p.position with
            | some owner => (none,some ⟨d.source.owner,owner,p.position,d.payload⟩)
            | none => (none,none)
        else (some d,none)
      | _ => (some d,none)

/-- A delivery is for this primary release over the accepting foremost owner,
with exactly the pending validated payload, and consumes that pending drag. -/
theorem completed (ctx : Grab.Context μ lim) (accept : Accept) (grab : Grab.State μ lim)
    (s : State lim) (e : Event) (out : Drop lim) (h : (step ctx accept grab s e).2 = some out) :
    (step ctx accept grab s e).1 = none ∧
    (∃ d p, s = some d ∧ live ctx grab = some d.source ∧ d.source.button = ctx.primary ∧
      e = ⟨.pointer p,false⟩ ∧ p.action = .up ctx.primary ∧ p.position = out.position ∧
      d.source.owner = out.source ∧ d.payload = out.payload) ∧
    front ctx out.position = some out.target ∧ accept out.target .text = true ∧
    out.payload.text.utf8ByteSize ≤ lim.clipboard ∧ out.payload.text.contains '\x00' = false := by
  cases e with
  | mk raw synthetic =>
    unfold step at h ⊢
    split <;> simp_all
    rename_i d hd
    have props : s = some d ∧ live ctx grab = some d.source ∧ d.source.button = ctx.primary := by
      cases s <;> simp [repair] at hd ⊢
      grind
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all
    subst out
    rename_i owner heq
    have ht := targetAt_some _ _ _ _ _ heq
    have hv := d.payload.valid
    have hb := d.payload.bounded
    simp_all

end LeanGtk.DragDrop
