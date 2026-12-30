import LeanGtk.App.LoginHost.End

/-! # A cut that the profile forbids, in two runs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

A restricted program does an input with `Restricted.cutInput`. It is `Runtime.receiveInput`, but for a cut that the profile
forbids. Such a cut never comes from the password field.

No running code uses this module. -/

namespace LeanGtk.Windows.Restricted

open _root_.LeanGtk.Runtime (receiveInput)

variable {σ μ ε ρ : Type} {lim : Limits}

/-- A key that types is no cut. -/
private theorem uncut {α : Type} (s : Route.State μ lim α) {k : KeyEvent} (typed : Route.types k = true) :
    Route.cutTarget? s k = none := by
  have none : Route.fieldChord k = none := by
    simp only [Route.types,Bool.and_eq_true,Bool.not_eq_true'] at typed
    unfold Route.fieldChord TextField.shortcut
    split
    · simp [typed.1.1.1,typed.1.2,guard]
    · rfl
  unfold Route.cutTarget?
  rw [none]
  rfl

/-- The two halves of `cutInput`. -/
private theorem cutInput_eq (cfg : Profile) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (k : KeyEvent)
    (denied : Capability.clipboardWrite ∉ cfg.policy.grants) :
    cutInput cfg p s (.native (.key k)) =
      if (Route.cutTarget? s.dispatchHost.route k).isSome then
        let r := Route.call (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route (.refused s.dispatchHost.clock.now k)
        {Host.enqueueTransactions {s.dispatchHost with route := r.state} r.emissions with
          errors := r.errors,events := r.events,clips := r.clips}
      else receiveInput p s (.native (.key k)) := by
  unfold cutInput deniedCut? Route.call
  rw [ite_eq_right denied]
  dsimp only
  split
  · rename_i none
    split at none
    · cases none
    · rename_i no
      rw [ite_eq_right (by rw [no]; exact Bool.false_ne_true)]
  · rename_i r some
    split at some
    · rename_i f hit
      cases some
      rw [ite_eq_left (by rw [hit]; rfl)]
      split
      · rename_i g again
        cases hit.symm.trans again
        rfl
      · rename_i no
        cases hit.symm.trans no
    · cases some

variable {r : μ → μ → Prop} {s t : Runtime.State σ μ lim}

/-- **`Restricted.cutInput`** -/
theorem cutInput_alike [Unicode.LineEndsAlone] (refl : ∀ m, r m m) (profile : Profile) {p q : Program σ μ ε ρ}
    (effects : ∀ id x, p.onEffect id x = q.onEffect id x) (same : s.Alike r t)
    (quiet : s.cfg.host.Discreet s.subscriptions) (ready : s.host.route.Ready (Route.Speaks lim r))
    (every : t.host.route.Every (Route.Speaks lim r)) {i j : HostInput μ ρ}
    (inputs : Host.InputAlike r s.host.route t.host.route i j) :
    (cutInput profile p s i).Alike r (cutInput profile q t j) ∧
      (cutInput profile p s i).events.map Event.kind = (cutInput profile q t j).events.map Event.kind := by
  have usual := Runtime.receiveInput_alike refl effects same quiet ready every inputs
  refine ⟨?_,by rw [(cutInput_spec profile p s i).1,(cutInput_spec profile q t j).1]; exact usual.2⟩
  by_cases granted : Capability.clipboardWrite ∈ profile.policy.grants
  · have plain (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (i : HostInput μ ρ) :
        cutInput profile p s i = receiveInput p s i := by simp [cutInput,deniedCut?,granted]
    rw [plain,plain]
    exact usual.1
  have hosts := Runtime.dispatchHost_alike same
  have key {k l : KeyEvent} (other : k = l ∨ Route.types k = true ∧ Route.types l = true)
      (usual : (receiveInput p s (.native (.key k))).Alike r (receiveInput q t (.native (.key l)))) :
      (cutInput profile p s (.native (.key k))).Alike r (cutInput profile q t (.native (.key l))) := by
    rw [cutInput_eq _ _ _ _ granted,cutInput_eq _ _ _ _ granted]
    rcases other with rfl | ⟨left,right⟩
    · rw [Route.cutTarget_alike hosts.route k]
      split
      · have armed : s.dispatchHost.route.Ready (Route.Speaks lim r) :=
          Route.call_ready ready (.drag s.stagedDrag) trivial (cfg := Host.routing s.cfg.host [])
        have out := Route.call_alike refl quiet.blind quiet.unread quiet.focus quiet.deaf hosts.route armed (every.arm t.stagedDrag)
          (.refused s.dispatchHost.clock.now k)
        have cfg : s.cfg = t.cfg := same.part (·.cfg)
        have subs : s.subscriptions = t.subscriptions := same.part (·.subscriptions)
        rw [← cfg,← subs,← hosts.clock]
        exact {Host.routed_alike hosts out fun _ => [] with}
      · exact usual
    · rw [uncut _ left,uncut _ right]
      exact usual
  cases inputs with
  | native event =>
    cases event with
    | same _ elsewhere =>
      rename_i e
      cases e with
      | key k => exact key (.inl rfl) usual.1
      | _ => simpa [cutInput,deniedCut?,granted] using usual.1
    | release k up => exact key (k.other.imp_right fun h => ⟨h.1,h.2.1⟩) usual.1
    | press _ _ k _ => exact key (k.other.imp_right fun h => ⟨h.1,h.2.1⟩) usual.1
    | text => simpa [cutInput,deniedCut?,granted] using usual.1
  | pasted | retry => simpa [cutInput,deniedCut?,granted] using usual.1
  | same i event paste =>
    cases i with
    | native e => exact absurd rfl (event e)
    | _ => simpa [cutInput,deniedCut?,granted] using usual.1

end LeanGtk.Windows.Restricted
