import LeanGtk.Spec.Security.FieldClipboard

/-! # Proofs of `LeanGtk.Spec.Security.FieldClipboard` (Plan.md §4.6 H-10, §4.9 X-6, §4.11 C-1)

The work about the router is done beside its code. -/

namespace LeanGtk.Proofs

open LeanGtk.Route

variable {μ ε : Type} {lim : Limits}

private theorem passes (a : Activation.State) (token : UserActivation) (text : String)
    (ok : a.accepts lim token = true) :
    Cmd.execute lim a (.clipboardWrite token text : Cmd μ ε) =
      .ok (.privileged token (.clipboardWrite text)) := by
  simp [Cmd.execute,ok]

-- Writes with good tokens at the head of a command stream are all carried out.
private theorem carried (a : Activation.State) (session : Lifecycle.Session μ)
    (clips : List Route.Clip) (rest : List (Cmd μ ε)) (s : Commands.State μ lim)
    (good : ∀ token text, .write token text ∈ clips → a.accepts lim token = true)
    (token : UserActivation) (text : String) (mem : .write token text ∈ clips) :
    ⟨.clipboardWrite token text,.privileged token (.clipboardWrite text)⟩ ∈
      (Commands.run a session s ((clips.filterMap fun
        | .write token text => some (.clipboardWrite token text)
        | .read _ => none) ++ rest)).records := by
  induction clips generalizing s with
  | nil => cases mem
  | cons c cs ih =>
    have more := fun t x m => good t x (List.mem_cons_of_mem c m)
    cases c with
    | read _ => exact ih s more (by simpa using mem)
    | write t x =>
    have ok := good t x List.mem_cons_self
    have one : Commands.issue a session none s (.clipboardWrite t x : Cmd μ ε) =
        some (s,.privileged t (.clipboardWrite x)) := by
      simp [Commands.issue,Cmd.check,passes a t x ok]
    rw [List.filterMap_cons]
    dsimp only
    rw [List.cons_append,Commands.run_cons,one]
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih s more mem)

/-- The token comes from `Activation.State.minted`, and no event follows in the same input. -/
theorem field_copy_gate : Spec.field_copy_gate := by
  constructor
  · intro μ α ε lim cfg s now raw token text mem
    obtain ⟨before,e,after,events,genuine,issued,ok⟩ := batch_clips cfg s now raw token text mem
    exact ⟨before,e,after,events,genuine,issued,passes _ _ _ ok⟩
  · intro σ μ ε ρ lim mode p s raw token text mem
    exact List.mem_append_left _ <| carried _ _ _ _ _ (fun t x m => native_clips _ _ _ raw t x m) token text mem

/-- A concealed view makes its field secret, and a secret field answers no key for copy or cut. -/
theorem field_copy_secret : Spec.field_copy_secret := by
  intro μ α lim cfg s now
  constructor
  · intro t raw at' hidden
    exact native_secret cfg s now raw (s.concealed_secret t at' hidden)
  · intro f live secret
    refine ⟨fun raw => native_secret cfg s now raw fun g other => ?_,fun k action chord other settled =>
      native_field_idle cfg s now k action f chord live settled other (.inl secret)⟩
    rw [live] at other
    cases other
    exact secret

/-- The key is consumed without any answer. -/
theorem field_copy_empty : Spec.field_copy_empty := by
  intro μ α lim cfg s now f k action live chord other settled empty
  exact native_field_idle cfg s now k action f chord live settled other (.inr empty)

/-- One write is added to an output that is otherwise that of an unheard key. -/
theorem field_copy_once : Spec.field_copy_once := by
  intro μ α lim cfg s now f k live chord settled shown chosen
  exact native_field_copy cfg s now k f chord live settled shown chosen

/-- The new text is a part of the old one, so it always fits. -/
theorem field_cut_once : Spec.field_cut_once := by
  intro μ α lim cfg s now f k live chord settled shown chosen
  exact native_field_cut cfg s now k f chord live settled shown chosen

/-- Only a Compose sequence can end. -/
theorem field_copy_composing : Spec.field_copy_composing := by
  intro μ α lim cfg s now f k action live chord busy
  exact native_field_composing cfg s now k action f chord live busy

/-- The new branch is taken only for a clipboard key with a live field. -/
theorem field_keys_same : Spec.field_keys_same := by
  constructor
  · intro μ α lim cfg s now
    exact ⟨native_ordinary cfg s now,batch_ordinary cfg s now,fun _ => rfl⟩
  · intro σ μ ε ρ lim p s e other
    cases e with
    | native raw =>
      show (native _ (s.host.route.arm s.stagedDrag) _ raw).clips = []
      rw [native_ordinary _ _ _ raw fun k eq => by
        rw [State.arm_liveField]
        exact other k (congrArg _ eq)]
      rfl
    | scale value =>
      unfold Runtime.receiveInput Runtime.State.heed
      dsimp only
      repeat' split
      all_goals rfl
    | clock now => exact Host.clock_clips ..
    | pasted ticket text => exact (pasted_activation _ _ ticket text).2
    | _ => rfl

end LeanGtk.Proofs
