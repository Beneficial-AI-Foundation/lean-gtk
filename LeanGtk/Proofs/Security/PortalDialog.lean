import LeanGtk.Spec.Security.PortalDialog

/-! # The file dialog of the desktop portal (Plan.md §4.10 B-1 and B-2, §4.11 C-3) -/

namespace LeanGtk.Proofs
open Portal.FileChooser DBus DBus.Wire

/-- What the client writes is a message that the codec reads back. -/
private theorem written {lim : Limits} {c : Client.State lim} {w : Client.Write lim}
    {owner path iface member : String} {body : List Wire.Value}
    (ok : c.call {
      destination := owner,path := path,interface := some iface
      member := member,signature := "ssa{sv}",body := body} = .ok w) :
    ∃ m, Message.decode lim w.bytes = .ok m ∧ m.kind = 1 ∧ m.serial = w.serial ∧ m.body = body ∧
      m.fields = [Message.field 8 "g" (.atom (.signature "ssa{sv}")),
        Message.field 2 "s" (.atom (.string iface)),Message.field 1 "o" (.atom (.objectPath path)),
        Message.field 3 "s" (.atom (.string member)),Message.field 6 "s" (.atom (.string owner))] := by
  simp only [Client.State.call,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals
    rename_i encoded
    exact ⟨_,(Message.encoded encoded).2.2,rfl,rfl,rfl,rfl⟩

/-- The options depend only on the dialog and the token (B-2). -/
theorem portal_dialog_call : Spec.portal_dialog_call := by
  intro lim owner caller token parent d version r ok
  obtain ⟨_,_,call,title,zero,types,folder⟩ := prepare_ok ok
  refine ⟨title,zero,types,folder,fun bus c w sent => ?_⟩
  rw [call] at sent
  obtain ⟨m,read,kind,serial,body,fields⟩ := written sent
  refine ⟨m,(options d token).tail,read,kind,serial,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Export.text,fields]; rfl
  · rw [Export.text,fields]; rfl
  · rw [Export.text,fields]; cases d.mode <;> rfl
  · rw [Export.text,fields]; rfl
  · rw [Export.text,fields]; rfl
  · rw [body]; rfl
  · intro h; simp [options,h]
  · intro h t; simp [options,h,t]
  · intro h t; exact ⟨" ".intercalate (d.types.map ("*." ++ ·)),by simp [options,filter,h,t]⟩

private theorem outcome_dialog (lim : Limits) (d : DialogRequest) (body : List Wire.Value) :
    ((∃ g, outcome lim d body = .selected g ∧ g.dialog = d ∧ g.path.utf8ByteSize ≤ lim.clipboard) ∨
      outcome lim d body = .cancelled d ∨ ∃ reason, outcome lim d body = .failed d reason) := by
  unfold outcome
  split
  · split
    · split
      · rename_i g ok
        obtain ⟨_,_,_,_,size,same,_⟩ := chosen_ok ok
        exact .inl ⟨g,rfl,same,size⟩
      · exact .inr (.inr ⟨_,rfl⟩)
    · split
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨_,rfl⟩)
  · exact .inr (.inr ⟨_,rfl⟩)

private theorem outcome_cancelled (lim : Limits) (d : DialogRequest) (body : List Wire.Value) :
    outcome lim d body = .cancelled d ↔ ∃ results, body = [.atom (.uint32 1),.dict results] := by
  constructor
  · intro h
    unfold outcome at h
    split at h
    · split at h
      · split at h <;> contradiction
      · split at h
        · rename_i code results _ one
          exact ⟨results,by rw [one]⟩
        · contradiction
    · contradiction
  · rintro ⟨results,rfl⟩
    rfl

private theorem outcome_failed (lim : Limits) (d : DialogRequest) (body : List Wire.Value)
    (h : ¬ ∃ code results, body = [.atom (.uint32 code),.dict results] ∧ (code = 0 ∨ code = 1)) :
    ∃ reason, outcome lim d body = .failed d reason := by
  unfold outcome
  split
  · rename_i code results
    have zero : code ≠ 0 := fun e => h ⟨code,results,rfl,.inl e⟩
    have one : code ≠ 1 := fun e => h ⟨code,results,rfl,.inr e⟩
    rw [ite_eq_right zero,ite_eq_right one]
    exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

private theorem answer_signal (lim : Limits) (p : Pending) (sender : String) (m : Message) :
    p.answer lim (.signal sender m) =
      if p.rule.accepts sender m then some (outcome lim p.dialog m.body) else none := rfl

/-- The codec bounds the message, and the outcome is total (B-1). -/
theorem portal_dialog_decode : Spec.portal_dialog_decode := by
  intro lim p sender b m ok
  refine ⟨Message.decode_ok ok,?_,fun c h => ?_⟩
  · rw [answer_signal]
    cases p.rule.accepts sender m <;> simp
  · rw [answer_signal] at h
    split at h <;> try contradiction
    cases h
    rcases outcome_dialog lim p.dialog m.body with ⟨g,eq,same,size⟩ | eq | ⟨_,eq⟩ <;> rw [eq]
    · exact ⟨same,fun _ e => by cases e; exact size⟩
    · exact ⟨rfl,nofun⟩
    · exact ⟨rfl,nofun⟩

/-- Follow the dialog and the signal from the call to the grant (C-3). -/
theorem portal_dialog_grant : Spec.portal_dialog_grant := by
  intro lim limits owner caller token parent d version r serial reply event p g prepared confirmed answered
  obtain ⟨dialog,rule,_⟩ := prepare_ok prepared
  obtain ⟨dialog',rule'⟩ := r.confirm_ok confirmed
  rw [dialog] at dialog'
  rw [rule] at rule'
  cases event <;> try contradiction
  rename_i sender m
  rw [answer_signal] at answered
  split at answered <;> try contradiction
  rename_i accepted
  have eq := Option.some.inj answered
  unfold outcome at eq
  split at eq <;> try contradiction
  rename_i code results body
  split at eq
  · rename_i zero
    split at eq <;> try contradiction
    rename_i g' ok
    cases eq
    obtain ⟨uri,single,path,valid,_,same,type,file⟩ := chosen_ok ok
    rw [dialog'] at same type file
    rw [rule'] at accepted
    simp only [Session.Rule.accepts,Bool.and_eq_true,beq_iff_eq,Option.isNone_some,Bool.false_or]
      at accepted
    obtain ⟨⟨⟨⟨⟨⟨kind,from_⟩,_⟩,iface⟩,member⟩,handle⟩,_⟩ := accepted
    refine ⟨same,m,results,uri,by rw [from_],kind,handle,iface,member,by rw [body,zero],single,path,valid,
      type,file,fun mode types => ?_⟩
    exact d.allows_extension _ type mode types
  · split at eq <;> contradiction

/-- The three outcomes and when each is given (C-3). -/
theorem portal_dialog_outcomes : Spec.portal_dialog_outcomes := by
  intro lim p sender m accepted
  refine ⟨outcome lim p.dialog m.body,by rw [answer_signal,ite_eq_left accepted],?_,
    outcome_cancelled _ _ _,outcome_failed _ _ _⟩
  rcases outcome_dialog lim p.dialog m.body with ⟨g,eq,same,_⟩ | h | h
  · exact .inl ⟨g,eq,same⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

end LeanGtk.Proofs
