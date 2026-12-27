import LeanGtk.Spec.Correctness.X11Xkb

/-! # Proofs for XKB on the X11 connection (Plan.md §4.10 B-3, B-6) -/

namespace LeanGtk.Proofs
open X11 X11.Wire X11.Client

/-- `Client.State.notice_iff` under `Client.State.route`. -/
theorem x11_xkb_notice : Spec.x11_xkb_notice := by
  intro lim s e n k
  rw [← s.notice_iff e n k]
  constructor
  · intro ok
    unfold State.route at ok
    split at ok
    · rename_i core
      split at ok <;> cases ok
      exact ⟨core,by assumption⟩
    · rename_i other
      rw [ok] at other
      exact absurd ok (s.routeCore_ne_keyboard e n k)
  · rintro ⟨core,found⟩
    simp only [State.route,core,found]

/-- `Client.State.issue_apart` and `Client.State.receive_apart`. -/
theorem x11_xkb_apart : Spec.x11_xkb_apart := by
  refine ⟨fun _ s op auth tag w other ok => s.issue_apart {} op auth tag w other ok,?_,
    fun _ s r n ok => (s.receive_apart r).1 n ok⟩
  intro _ s t r next msg ok
  have apart := (s.receive_apart r).2 t msg next ok
  cases msg <;> exact apart

/-- The state without XKB is a fixed point of every packet. -/
theorem x11_xkb_off : Spec.x11_xkb_off := by
  intro _ s off
  have same : {s with xkb := {}} = s := by rw [← off]
  refine ⟨fun e => ?_,fun r t msg next ok => s.receive_off t r next msg off ok,
    fun ext op auth tag w ok => s.issue_off ext op auth tag w off ok,?_⟩
  · have := s.route_off e
    rwa [same] at this
  · rintro m keys mods rfl
    simp only [MultiSession.State.table?,MultiSession.State.coreTable?,off]
    rfl

/-- Read the answer, then the receiver around the connection. -/
theorem x11_xkb_refused : Spec.x11_xkb_refused := by
  refine ⟨fun _ s t r next d ok version selected no =>
    s.receive_refused t r next d ok version selected no,?_⟩
  intro _ s u r next d err ext read bad named same
  have own : s.unkeyed d = true := (s.unkeyed_iff d).2 ⟨err,ext,bad,named,same⟩
  exact ⟨{u with closed := false},
    by simp only [State.receiveKeyed,read,own,bind,Except.bind,pure,Except.pure,↓reduceIte],
    rfl,rfl,rfl,rfl⟩

/-- `MultiSession.State.receiveBatches_keyboard`. -/
theorem x11_xkb_reload : Spec.x11_xkb_reload :=
  fun _ s t r msg batches next ok alive live =>
    s.receiveBatches_keyboard t r next msg batches ok alive live

/-- `Client.State.issue_ready`. -/
theorem x11_xkb_ready : Spec.x11_xkb_ready :=
  fun _ s op auth tag w ok before ext after => s.issue_ready op auth tag w ok before ext after

end LeanGtk.Proofs
