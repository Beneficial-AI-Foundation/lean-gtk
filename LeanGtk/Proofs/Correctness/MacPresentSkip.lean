import LeanGtk.Spec.Correctness.MacPresentSkip
import LeanGtk.Proofs.Correctness.MacPresent

/-! # A publication that changes no pixel is not presented (Plan.md §4.10 B-8, §4.3 R-4; docs/macos-frames-plan.md §5.2)

What concerns the private state of the loop is proved next to it, in `Backend/Mac/Loop.lean`. -/

namespace LeanGtk.Proofs
open Mac Mac.Backend

variable {σ μ ε ρ : Type} {lim : Limits}

/-- A frame is left out exactly if it changed nothing and is not the first. -/
theorem mac_present_due : Spec.mac_present_due := by
  intro σ μ ε ρ τ lim
  refine ⟨fun s n b o out one h => ?_,fun s t act owed unchecked h => s.plan_shows t owed unchecked act h⟩
  obtain ⟨frames,none_,some_⟩ := s.install_due n b o out one h
  refine ⟨frames,none_,fun op only => ?_⟩
  obtain ⟨f,pixels,damage,width,height,owed,unchanged⟩ := some_ op only
  refine ⟨f,pixels,damage,width,height,fun due => ?_,fun shown empty => ?_⟩
  · have d : f.due s.stats.frames = true := by simpa [Loop.Frame.due,damage] using due
    simpa [d] using And.intro owed unchanged
  · have d : f.due s.stats.frames = false := by simp [Loop.Frame.due,damage,shown,empty]
    simpa [d] using And.intro owed unchanged

/-! ## The backend

`commit`, `accept`, `choose`, `restore` and the function that a window runs for a turn are private in
`Backend/Mac/Backend.lean`. These local macros name them, so that no new public name is needed. -/

local macro:max "hidden% " f:ident : term => return ⟨(Lean.mkIdent
  ((((((Lean.Name.mkSimple "_private").str "LeanGtk").str "Backend").str "Mac").str "Backend").num 0 ++
    `LeanGtk.Mac.Backend ++ f.getId)).raw⟩

local macro "open_hidden " f:ident h:ident : tactic => do
  let f := Lean.mkIdent
    ((((((Lean.Name.mkSimple "_private").str "LeanGtk").str "Backend").str "Mac").str "Backend").num 0 ++
      `LeanGtk.Mac.Backend ++ f.getId)
  `(tactic| unfold $f at $h:ident)

/-- Every turn of the window is one of the runtime of this program. -/
private def Runs (p : Program σ μ ε ρ) (s : Mac.Backend.State σ μ ε ρ lim) : Prop :=
  ∃ mode, hidden% State.advance s = fun rt e cs => Runtime.stepWith mode p rt e cs

/-- What a turn that began with the front `old` hands over. -/
private def Handed (old : Option (Runtime.Cache lim)) (r : Mac.Backend.State σ μ ε ρ lim × Backend.Output μ ε) : Prop :=
  ∀ out op, r.2.outputs = #[out] → op ∈ out.present → ∃ new, r.1.runtime.front = some new ∧
    new.surface.w ≠ 0 ∧ new.surface.h ≠ 0 ∧ op = ⟨new.surface.bounds,.rgba,new.surface.bytes⟩ ∧
    (r.1.damage.IsEmpty → ∃ c, old = some c ∧ new.surface = c.surface)

/-- Nothing of a picture differs where the damage is empty. -/
private theorem same_picture {old : Option Surface} {new : Surface} {ops : Array PresentOp}
    (w : new.w ≠ 0) (h : new.h ≠ 0)
    (covers : ∀ shown, (∀ c, old = some c → c.w ≠ 0 → c.h ≠ 0 → shown = some c) →
      Wayland.Shm.Covers shown new (Surfaces.damage old new ops))
    (empty : (Surfaces.damage old new ops).IsEmpty) : ∃ c, old = some c ∧ new = c := by
  have full : ¬ new.bounds.IsEmpty := by
    simp only [GRect.IsEmpty,Surface.bounds]
    omega
  cases old with
  | none => exact absurd empty full
  | some c =>
    refine ⟨c,rfl,?_⟩
    have cover := covers (some c) (fun _ e _ _ => e)
    by_cases size : c.w = new.w ∧ c.h = new.h
    · refine (Surface.ext_chanAt size.1 size.2 fun x y k hk => ?_).symm
      by_cases inb : new.InB x y
      · obtain ⟨x0,x1,y0,y1⟩ := inb
        have e := cover c rfl size.1 size.2 x.toNat y.toNat (by omega) (by omega)
          (GRect.isEmpty_iff _ |>.1 empty _) k hk
        rwa [Int.toNat_of_nonneg x0,Int.toNat_of_nonneg y0] at e
      · rw [Surface.chanAt_of_not_inB inb,Surface.chanAt_of_not_inB (by
          simp only [Surface.InB] at inb ⊢; omega)]
    · simp only [Surfaces.damage,size,↓reduceIte] at empty
      exact absurd empty full

/-- The same for the front that a runtime step leaves behind. -/
private theorem handed_same {old : Option (Runtime.Cache lim)} {new : Surface} {ops : Array PresentOp}
    (w : new.w ≠ 0) (h : new.h ≠ 0)
    (cover : ∀ shown, (∀ c, old = some c → c.surface.w ≠ 0 → c.surface.h ≠ 0 → shown = some c.surface) →
      new.w ≠ 0 → new.h ≠ 0 → Wayland.Shm.Covers shown new (Surfaces.damage (old.map (·.surface)) new ops))
    (empty : (Surfaces.damage (old.map (·.surface)) new ops).IsEmpty) :
    ∃ c, old = some c ∧ new = c.surface := by
  obtain ⟨_,has,same⟩ := same_picture w h
    (fun shown was => cover shown (fun c e => was _ (by rw [e]; rfl)) w h) empty
  obtain ⟨c,e,rfl⟩ := Option.map_eq_some_iff.1 has
  exact ⟨c,e,same⟩

private theorem restore_front (rt : Runtime.State σ μ lim) (previous) (drained : Bool) :
    (hidden% restore rt previous drained).1.front = rt.front := by
  generalize e : hidden% restore rt previous drained = x
  open_hidden restore e
  subst e
  repeat' split
  all_goals rfl

set_option maxHeartbeats 2000000 in
private theorem commit_handed (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : Mac.Backend.State σ μ ε ρ lim) (runs : hidden% State.advance s = fun rt e cs => Runtime.stepWith mode p rt e cs)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) (r : Mac.Backend.State σ μ ε ρ lim × Backend.Output μ ε)
    (h : hidden% commit s (Runtime.stepWith mode p s.runtime e cs).1 (Runtime.stepWith mode p s.runtime e cs).2 = .ok r) :
    Runs p r.1 ∧ Handed s.runtime.front r := by
  have covers := mac_present_runtime mode p s.runtime e cs
  generalize Runtime.stepWith mode p s.runtime e cs = x at h covers
  obtain ⟨rt,out⟩ := x
  dsimp only at h covers
  replace h := (hidden% commit_split h).2
  open_hidden settle h
  cases shown : out.published with
  | false =>
    cases menu : s.services.menu <;> cases reader : s.services.accessibility <;>
      simp only [shown,menu,reader,bind,Except.bind,pure,Except.pure,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h
    all_goals repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         refine ⟨⟨mode,runs⟩,fun o op one mem => ?_⟩
         cases one
         exact absurd mem (Array.not_mem_empty _))
  | true =>
    obtain ⟨b,front,cover⟩ := covers shown
    cases menu : s.services.menu <;> cases reader : s.services.accessibility <;>
      simp only [shown,front,menu,reader,bind,Except.bind,pure,Except.pure,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h
    all_goals repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         refine ⟨⟨mode,runs⟩,fun o op one mem => ?_⟩
         cases one
         first
           | exact absurd mem (Array.not_mem_empty _)
           | (cases Array.mem_singleton.1 mem
              have w : b.surface.w ≠ 0 ∧ b.surface.h ≠ 0 := by simp_all
              refine ⟨b,(restore_front rt _ _).trans front,w.1,w.2,rfl,fun empty => ?_⟩
              exact handed_same w.1 w.2 cover empty))

private theorem advance_handed (p : Program σ μ ε ρ) (s : Mac.Backend.State σ μ ε ρ lim) (runs : Runs p s)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) (r : Mac.Backend.State σ μ ε ρ lim × Backend.Output μ ε)
    (h : hidden% commit s (hidden% State.advance s s.runtime e cs).1
      (hidden% State.advance s s.runtime e cs).2 = .ok r) : Runs p r.1 ∧ Handed s.runtime.front r := by
  obtain ⟨mode,same⟩ := runs
  rw [same] at h
  exact commit_handed p mode s same e cs r h

private theorem choose_front (s s' : Mac.Backend.State σ μ ε ρ lim) (msg : μ) (e : HostInput μ ρ)
    (h : hidden% choose s msg = .ok (s',e)) :
    hidden% State.advance s' = hidden% State.advance s ∧ s'.runtime.front = s.runtime.front := by
  open_hidden choose h
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl,rfl⟩)

set_option maxHeartbeats 2000000 in
private theorem accept_front (s s' : Mac.Backend.State σ μ ε ρ lim) (input e : HostInput μ ρ)
    (h : hidden% accept s input = .ok (s',e)) :
    hidden% State.advance s' = hidden% State.advance s ∧ s'.runtime.front = s.runtime.front := by
  open_hidden accept h
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl,rfl⟩)
    | (have c := choose_front _ _ _ _ h; exact c)

private theorem step_handed (p : Program σ μ ε ρ) (s : Mac.Backend.State σ μ ε ρ lim)
    (runs : Runs p s) (input : HostInput μ ρ) (r : Mac.Backend.State σ μ ε ρ lim × Backend.Output μ ε)
    (h : step s input = .ok r) : Runs p r.1 ∧ Handed s.runtime.front r := by
  simp only [step,bind,Except.bind] at h
  split at h
  · contradiction
  · rename_i x a
    obtain ⟨s',e⟩ := x
    obtain ⟨same,front⟩ := accept_front _ s' input e a
    have k := advance_handed p s' (by unfold Runs; rw [same]; exact runs) e _ r h
    rw [front] at k
    exact k

private theorem turn_handed (p : Program σ μ ε ρ) (s : Mac.Backend.State σ μ ε ρ lim) (runs : Runs p s)
    (r : Mac.Backend.State σ μ ε ρ lim × Backend.Output μ ε) (t : s.Turn r) :
    Runs p r.1 ∧ Handed s.runtime.front r := by
  have given : ∀ e, s.give e = .ok r → Runs p r.1 ∧ Handed s.runtime.front r := by
    intro e h
    exact advance_handed p (s.refusing []) runs _ _ r h
  cases t with
  | step input h => exact step_handed p s runs input r h
  | deliver msg h =>
    simp only [State.deliver,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (have k := step_handed p (s.hosted (Host.enqueue s.runtime.host [msg]).state) runs .pump r h; exact k)
  | tell on h => exact advance_handed p (s.refusing []) runs _ _ r h
  | give e h => exact given e h
  | write text h =>
    unfold State.write at h
    split at h
    · exact given _ h
    · contradiction
  | paste ticket text h =>
    unfold State.paste at h
    split at h
    · exact advance_handed p (s.refusing []) runs _ _ r h
    · contradiction

private theorem commit_runs (p : Program σ μ ε ρ) (s : Mac.Backend.State σ μ ε ρ lim) (runs : Runs p s)
    (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (r : Mac.Backend.State σ μ ε ρ lim × Backend.Output μ ε) (h : hidden% commit s rt out = .ok r) :
    Runs p r.1 := by
  replace h := (hidden% commit_split h).2
  open_hidden settle h
  cases shown : out.published <;> cases menu : s.services.menu <;> cases reader : s.services.accessibility <;>
    simp only [shown,menu,reader,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h
  all_goals repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact runs)

private theorem live_runs (p : Program σ μ ε ρ) (s : Mac.Backend.State σ μ ε ρ lim) (live : Spec.MacLive p s) :
    Runs p s := by
  induction live with
  | start cfg geometry mode now services r h =>
    simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (rename_i x done _
         have k := commit_runs p _ ⟨mode,rfl⟩ _ _ x done
         cases h
         exact k)
  | turn s r _ t ih => exact (turn_handed p s ih r t).1

/-- A frame with empty damage is the picture of the front before. -/
theorem mac_present_same : Spec.mac_present_same := by
  intro σ μ ε ρ lim p s r out op live t one mem empty
  obtain ⟨new,front,_,_,rfl,same⟩ := (turn_handed p s (live_runs p s live) r t).2 out op one mem
  obtain ⟨old,was,e⟩ := same empty
  exact ⟨old,new,was,front,e,by rw [e],rfl,by rw [e]⟩

end LeanGtk.Proofs
