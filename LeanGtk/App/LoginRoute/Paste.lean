import LeanGtk.App.LoginRoute.Base

/-! # The answer to a paste in two runs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.route)

The general part is in `App/LoginRoute/Base.lean`. No running code uses this module. -/

namespace LeanGtk.Route

variable {μ α : Type} {lim : Limits}

/-- **`Route.pasted`.** -/
theorem pasted_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
    {s t : State μ lim α} (same : s.Alike t) (left : s.Every (Speaks lim r)) (right : t.Every (Speaks lim r))
    {ticket : Nat} {x y : String} (paste : PasteAlike s t ticket x y) :
    (pasted cfg s ticket x).Alike r (pasted cfg t ticket y) := by
  have after := same.answered
  have pasting : s.pasting = t.pasting := same.part (·.pasting)
  have live := live_alike after
  have line := fun f (h : ({s with pasting := none} : State μ lim α).liveField = some f) =>
    live_lined (P := Speaks lim r) (K := fun _ => True) (s := {s with pasting := none}) (by exact left) h
  have line' := fun f (h : ({t with pasting := none} : State μ lim α).liveField = some f) =>
    live_lined (P := Speaks lim r) (K := fun _ => True) (s := {t with pasting := none}) (by exact right) h
  have own := fun f (h : ({s with pasting := none} : State μ lim α).liveField = some f) =>
    live_every (P := Speaks lim r) (K := fun _ => True) (s := {s with pasting := none}) (by exact left) h
  obtain ⟨hidden,other⟩ := paste
  unfold State.awaits State.secretField at hidden other
  change (match s.pasting,({s with pasting := none} : State μ lim α).liveField with
    | some p,some f => p.ticket == ticket && f.owner == p.owner && !f.text.composing
    | _,_ => false) = true → _ at hidden other
  unfold pasted
  rw [← pasting,blind.handler]
  cases asked : s.pasting with
  | none => exact .quiet same
  | some p =>
    dsimp only
    split
    · exact .quiet same
    rename_i ticketed
    have ticketed : (p.ticket == ticket) = true := by simpa using ticketed
    generalize lf : ({s with pasting := none} : State μ lim α).liveField = F at *
    generalize lg : ({t with pasting := none} : State μ lim α).liveField = G at *
    change s.liveField = _ at lf
    change t.liveField = _ at lg
    rw [asked] at hidden other
    rw [lf,lg] at hidden
    rw [lf] at other
    cases live with
    | none => exact .quiet after
    | @some f g h =>
      dsimp only
      rw [← h.owner,← h.composing]
      split
      · exact .quiet after
      rename_i wanted
      have wants : (p.ticket == ticket && f.owner == p.owner && !f.text.composing) = true := by
        simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not,Bool.not_eq_true] at wanted
        simp [ticketed,wanted.1,wanted.2]
      have views := own f rfl
      -- What follows if both fields take the paste.
      have taken {m n : FieldText lim} (states : (({s with pasting := none} : State μ lim α).setField f.owner m).Alike
            (({t with pasting := none} : State μ lim α).setField f.owner n))
          (quiet : (f.text.buffer.text == m.buffer.text && !f.text.secret) =
            (g.text.buffer.text == n.buffer.text && !g.text.secret))
          (says : ∀ k, f.target.handlers.onChange = some k → r (k m.buffer.text) (k n.buffer.text)) :
          Output.Alike r
            {state := ({s with pasting := none} : State μ lim α).setField f.owner m,
             emissions := if f.text.buffer.text == m.buffer.text && !f.text.secret then [] else
               EventDispatch.emissions (EventDispatch.run f.target (.changed m.buffer.text) EventDispatch.controls)}
            {state := ({t with pasting := none} : State μ lim α).setField f.owner n,
             emissions := if g.text.buffer.text == n.buffer.text && !g.text.secret then [] else
               EventDispatch.emissions (EventDispatch.run g.target (.changed n.buffer.text) EventDispatch.controls)} := by
        refine ⟨states,?_,rfl,rfl⟩
        dsimp only
        rw [quiet]
        split
        · exact ⟨rfl,fun _ _ _ no => by cases no⟩
        · exact told_alike h.target says
      have equal (same_text : f.text = g.text) (same_paste : x = y) : Output.Alike r
          (match f.text.guarded (do lim.check .clipboard x.utf8ByteSize; f.text.paste x) with
            | .error err => {state := {s with pasting := none}, errors := [err]}
            | .ok next =>
              let emissions := if f.text.buffer.text == next.buffer.text && !f.text.secret then [] else
                EventDispatch.emissions (EventDispatch.run f.target (.changed next.buffer.text) EventDispatch.controls)
              {state := ({s with pasting := none} : State μ lim α).setField f.owner next, emissions})
          (match g.text.guarded (do lim.check .clipboard y.utf8ByteSize; g.text.paste y) with
            | .error err => {state := {t with pasting := none}, errors := [err]}
            | .ok next =>
              let emissions := if g.text.buffer.text == next.buffer.text && !g.text.secret then [] else
                EventDispatch.emissions (EventDispatch.run g.target (.changed next.buffer.text) EventDispatch.controls)
              {state := ({t with pasting := none} : State μ lim α).setField f.owner next, emissions}) := by
        subst same_paste
        rw [← same_text]
        cases f.text.guarded (do lim.check .clipboard x.utf8ByteSize; f.text.paste x) with
        | error e => exact .quiet after
        | ok next =>
          have := taken (m := next) (n := next) (after.setField _ _) (by rw [same_text]) fun _ _ => refl _
          rw [← same_text] at this
          exact this
      rcases h.text with ⟨c,d,l,l',alike⟩ | ⟨e,l,l'⟩
      · cases secret : c.input.secret with
        | false =>
          exact equal (by rw [l,l',alike.plain secret]) (other wants (by simp [l,secret]))
        | true =>
          have secret' : d.input.secret = true := alike.hidden ▸ secret
          obtain ⟨size,shape⟩ := hidden wants c d (by simp [l,secret]) (by simp [l',secret'])
          have lined := line f rfl
          have lined' := line' g rfl
          rcases paste_same alike secret size shape with ⟨e,p,q⟩ | ⟨m,n,p,q,new⟩
          · rw [l,l',p,q]; exact .quiet after
          · have left_line : (FieldText.line m).Lined := FieldText.Lined.pasted (l ▸ lined) p
            have right_line : (FieldText.line n).Lined := FieldText.Lined.pasted (l' ▸ lined') q
            have := taken (m := .line m) (n := .line n) (after.typed (.some new))
              (by simp [l,l',FieldText.secret,secret,secret'])
              (new.says refl (views _ (.head _)) left_line right_line)
            rw [l,l'] at this ⊢
            rw [p,q]
            exact this
      · exact equal (by rw [l,l']) (other wants (by simp [l]))

end LeanGtk.Route
