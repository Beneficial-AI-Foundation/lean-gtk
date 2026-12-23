import LeanGtk.App.Route
import LeanGtk.Backend.X11.Translate

/-! # Input under a pointer that does not move (Plan.md §4.6 H-3, H-4, H-8, §4.10 B-6) -/

namespace LeanGtk.Spec
open X11 X11.Translate

/-- PRIMARY SPEC
H-3, B-6. Motion is never lost while the pointer has not left the window. Take any X11
messages after a window opened, among them any changes of the keyboard focus. If the server
has reported the pointer inside and not outside since, then a real MotionNotify is the last
event of its validated batch, at its own position. -/
def resting_pointer_motion : Prop :=
  ∀ (lim : Limits) (s : State) (v : Validator.State) (msgs : List Client.Message)
      (n : Nat) (seq : Option UInt16) (hint : Bool) (p : Wire.EventLocation),
    s.presence = .away →
    let last := msgs.foldl (init := (s,v)) fun (s,v) msg =>
      let b := step lim s msg
      (b.state,(Validator.run lim v b.events).state)
    let now := last.1
    now.presence ≠ .away →
    now.window.kind = .window → now.window.birth ≤ n → p.event = now.window.id →
      let b := step lim now (.window now.window n ⟨6,false,seq,.motion hint p true⟩)
      b.state.presence = .inside ∧
      ∃ mods, (Validator.run lim last.2 b.events).events.getLast? =
        some ⟨RawEvent.clamp lim (.pointer ⟨.move,now.position p,mods,some p.time⟩),false⟩

/-- PRIMARY SPEC
B-6, H-3, H-8. A real EnterNotify brings the pointer into the window. A real loss of the
keyboard focus is translated to that event alone. It does not send the pointer away, and it
reports no pointer input that did not happen, so it starts no dwell time. -/
def resting_pointer_focus : Prop :=
  ∀ (lim : Limits) (s : State) (n : Nat) (seq : Option UInt16),
    s.window.kind = .window → s.window.birth ≤ n →
    (∀ detail mode p focus, p.event = s.window.id → detail ≠ 2 →
      (step lim s (.window s.window n
        ⟨7,false,seq,.crossing true detail mode p true focus⟩)).state.presence = .inside) ∧
    ∀ detail mode, detail ≠ 2 → mode ≠ 1 → mode ≠ 2 →
      let b := step lim s (.window s.window n ⟨10,false,seq,.focus false s.window.id detail mode⟩)
      b.state.presence = (if s.presence = .away then .away else .lapsed) ∧
      b.events = [.window (.focus false)]

/-- PRIMARY SPEC
H-4, H-8. A press needs no earlier enter or move. In any window state without a held press or
a drag, the press goes to the foremost target under its own position. A protected target
still needs the approval of the gate, which observes this position at this time and decides
as before. No press can reach a protected ancestor. -/
def resting_pointer_press : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Route.Config μ lim α) (s : Route.State μ lim α)
      (now : Instant) (root : LaidOut μ lim) (p q : PointerEvent) (b : UInt8)
      (r : Grab.Recipient μ lim),
    s.root = some root → s.grab = none → s.transfer = none →
    p.action = .down b → b ∉ s.stream.held →
    RawEvent.clamp lim (.pointer p) = .pointer q →
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    let time := (s.activation.tick lim now).now
    let gate := cfg.observe s.gate ctx time (some q.position)
    let owner := Grab.token (Route.native cfg s now (.pointer p)).state.grab
    Grab.pick ctx q.position = some r →
      ((∀ a ∈ r.target.ancestors, cfg.secure a.id = false) →
        (cfg.secure r.target.id = true → cfg.permit gate ctx time r.target q.position = true) →
        owner = some ⟨r.owner,b⟩) ∧
      ((∃ a ∈ r.target.ancestors, cfg.secure a.id = true) → owner = none) ∧
      (cfg.secure r.target.id = true → cfg.permit gate ctx time r.target q.position = false →
        owner = none)

end LeanGtk.Spec
