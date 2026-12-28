import LeanGtk.Spec.Security.WaylandClipboard

/-! # Proofs about copy and paste in the Wayland backend (Plan.md §4.10 B-7, §4.11 C-1)

What a turn does is proved next to the private state, in `Backend/Wayland/Backend.lean`: `step_ordinary`
and its companions, and `pasted_ends`.
-/

namespace LeanGtk.Proofs
open Wayland
open Wayland.DataDevice (Turn Cause)

variable {lim : Limits}

private theorem endOffer_quiet {r : Registry.State lim} {o : Option DataDevice.Offer}
    {v : Registry.State lim × List DataDevice.Request} (ok : DataDevice.endOffer r o = .ok v) :
    ∀ d h n, .setSelection d h n ∉ v.2 := by
  cases o with
  | none => cases ok; simp
  | some =>
    simp only [DataDevice.endOffer,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> cases ok
    simp

private theorem endSource_quiet {r : Registry.State lim} {o : Option (DataDevice.Source lim)}
    {v : Registry.State lim × List DataDevice.Request} (ok : DataDevice.endSource r o = .ok v) :
    ∀ d h n, .setSelection d h n ∉ v.2 := by
  cases o with
  | none => cases ok; simp
  | some =>
    simp only [DataDevice.endSource,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> cases ok
    simp

private theorem endDevice_quiet {r : Registry.State lim} {o : Option DataDevice.Device}
    {v : Registry.State lim × List DataDevice.Request} (ok : DataDevice.endDevice r o = .ok v) :
    ∀ d h n, .setSelection d h n ∉ v.2 := by
  cases o with
  | none => cases ok; simp
  | some =>
    simp only [DataDevice.endDevice,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> cases ok
    split <;> simp

/-- What one step of the clipboard objects means for the selection of the program. -/
private def Honest (s : DataDevice.State lim) (c : Cause lim) (state : DataDevice.State lim)
    (requests : List DataDevice.Request) : Prop :=
  (∀ d h n, .setSelection d h n ∈ requests → ∃ p, c = .copy p n) ∧
  ∀ a, state.source = some a → (∃ n, c = .copy a.payload n) ∨ s.source = some a

private theorem name_source {s t : DataDevice.State lim} {id : UInt32} {o : Option DataDevice.Offer}
    (ok : s.name id = .ok (t,o)) : t.source = s.source := by
  unfold DataDevice.State.name at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem follow_honest {s : DataDevice.State lim} {r : Registry.State lim} {f : Wire.Frame}
    {o : DataDevice.Step lim} (ok : s.follow r f = .ok o) : Honest s (.frame f) o.state o.requests := by
  have none_ {a b : DataDevice.State lim} (h : b.source = a.source) :
      Honest a (.frame f) b [] := ⟨by simp,fun x hx => .inr (h ▸ hx)⟩
  unfold DataDevice.State.follow at ok
  split at ok
  · split at ok <;> cases ok
    exact none_ rfl
  split at ok
  · simp only [DataDevice.State.onDevice,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact none_ rfl)
      | (cases ok
         refine ⟨fun d h n mem => absurd mem (endOffer_quiet ‹_› d h n),fun x hx => .inr ?_⟩
         first
           | exact hx
           | (rw [← name_source ‹_›]; exact hx))
  split at ok
  · simp only [DataDevice.State.onOffer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact none_ rfl)
  split at ok <;> try contradiction
  simp only [DataDevice.State.onSource,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact none_ rfl)
    | (cases ok; exact ⟨by simp,by simp⟩)

private theorem act_honest {s : DataDevice.State lim} {r : Registry.State lim} {c : Cause lim}
    {out : DataDevice.Output lim} (ok : s.act r c = .ok out) :
    Honest s c out.state out.requests := by
  cases c with
  | frame f =>
    simp only [DataDevice.State.act,DataDevice.State.receive,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rw [(DataDevice.Step.write_ok ok).1]
    exact follow_honest ‹_›
  | bind | attach | read =>
    simp only [DataDevice.State.act,DataDevice.State.bind,DataDevice.State.attach,DataDevice.State.read,
      bind,Except.bind] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (rw [(DataDevice.Step.write_ok ok).1]; exact ⟨by simp,fun a h => .inr h⟩)
  | unfocus =>
    simp only [DataDevice.State.act,DataDevice.State.unfocus,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rw [(DataDevice.Step.write_ok ok).1]
    exact ⟨fun d h n mem => absurd mem (endOffer_quiet ‹_› d h n),fun a h => .inr h⟩
  | release =>
    simp only [DataDevice.State.act,DataDevice.State.release,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i a
    split at ok <;> try contradiction
    rename_i b
    split at ok <;> try contradiction
    rename_i c
    split at ok <;> try contradiction
    rename_i d
    split at ok <;> try contradiction
    rename_i e
    rw [(DataDevice.Step.write_ok ok).1]
    refine ⟨fun x h n mem => ?_,by simp⟩
    simp only [List.mem_append] at mem
    rcases mem with (((m | m) | m) | m) | m
    · exact absurd m (endOffer_quiet a x h n)
    · exact absurd m (endOffer_quiet b x h n)
    · exact absurd m (endOffer_quiet c x h n)
    · exact absurd m (endSource_quiet d x h n)
    · exact absurd m (endDevice_quiet e x h n)
  | copy p serial =>
    simp only [DataDevice.State.act,DataDevice.State.copy,bind,Except.bind] at ok
    split at ok <;> try contradiction
    split at ok
    · rw [(DataDevice.Step.write_ok ok).1]
      exact ⟨by simp,fun a h => .inl ⟨serial,by cases h; rfl⟩⟩
    · split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i gone
      rw [(DataDevice.Step.write_ok ok).1]
      refine ⟨fun d h n mem => ?_,fun a h => .inl ⟨serial,by cases h; rfl⟩⟩
      have no := endSource_quiet gone d h n
      simp only [DataDevice.offeredTypes,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        List.mem_cons,reduceCtorEq,false_or] at mem
      rcases mem with same | mem
      · cases same; exact ⟨p,rfl⟩
      · exact absurd mem no

/-- A whole history: only copies ask for the selection, and the text at the end is the last one or the one
from before. -/
private theorem course_honest {d e : Session.Desk lim} {ys : List (Turn lim)}
    (course : Session.Course d ys e) :
    (∀ y ∈ ys, ∀ x h n, .setSelection x h n ∈ y.requests → ∃ p, y.cause = .copy p n) ∧
    ∀ a, e.clipboard.source = some a →
      a.payload ∈ ys.filterMap Session.copied ∨ ∃ b, d.clipboard.source = some b ∧ b.payload = a.payload := by
  induction course with
  | refl => exact ⟨by simp,fun a h => .inr ⟨a,h,rfl⟩⟩
  | aside _ _ ih | sit _ _ _ ih | rise _ _ _ _ ih => exact ih
  | act _ c ok _ ih =>
    have k := act_honest ok
    refine ⟨fun y mem => ?_,fun a h => ?_⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact ih.1 y mem
      · cases List.mem_singleton.mp mem
        exact k.1
    · rw [List.filterMap_append,List.mem_append]
      rcases k.2 a h with ⟨n,rfl⟩ | h
      · exact .inl (.inr (by simp [Session.copied]))
      · exact (ih.2 a h).imp .inl id

private theorem copied_course {s t : Session lim} {texts : List (Clipboard.Payload lim)}
    (h : Backend.Copied s t texts) :
    ∃ ys, Session.Course s.desk ys t.desk ∧ (ys.filterMap Session.copied).Sublist texts := by
  obtain ⟨xs,u,run,sub,last⟩ := h
  obtain ⟨ys,course,less⟩ := Session.run_copies run
  rcases last with rfl | last
  · exact ⟨ys,course,less.trans sub⟩
  · obtain ⟨⟨zs,more,quiet⟩,_⟩ := Session.finish_quiet last
    refine ⟨_,course.trans more,?_⟩
    rw [List.filterMap_append,quiet,List.append_nil]
    exact less.trans sub

/-- What such a history means for the text that the program offers. -/
theorem copied_gate {s t : Session lim} {texts : List (Clipboard.Payload lim)} (h : Backend.Copied s t texts) :
    (∃ ys, Session.Course s.desk ys t.desk ∧
      (∀ y ∈ ys, ∀ x a n, .setSelection x a n ∈ y.requests → ∃ p, y.cause = .copy p n) ∧
      (ys.filterMap Session.copied).Sublist texts) ∧
    ∀ a, t.clipboard.source = some a → a.payload ∈ texts ∨
      ∃ b, s.clipboard.source = some b ∧ b.payload = a.payload := by
  obtain ⟨ys,course,sub⟩ := copied_course h
  have k := course_honest course
  exact ⟨⟨ys,course,k.1,sub⟩,fun a has => (k.2 a has).imp (fun mem => sub.subset mem) id⟩

/-- Each turn is a history of the session, and only `Session.copy` copies. -/
theorem wayland_copy_gate : Spec.wayland_copy_gate := by
  intro σ μ ε ρ lim s t out input bytes result ok
  have h : Backend.Copied s.session t.session (Backend.approvals t out) := by
    rcases ok with ok | ok | ok | ok
    · exact (Backend.step_ordinary ok).1
    · exact (Backend.keymap_ordinary ok).1
    · exact (Backend.served_ordinary ok).1
    · exact (Backend.pasted_ends ok).1
  obtain ⟨history,offered⟩ := copied_gate h
  refine ⟨history,fun payload mem => ?_,offered⟩
  · unfold Backend.approvals at mem
    split at mem
    · rename_i ledger here
      obtain ⟨r,inside,yes⟩ := List.mem_filterMap.mp mem
      obtain ⟨o,among,inside⟩ := List.mem_flatMap.mp inside
      refine ⟨ledger,here,o,Array.mem_toList_iff.mp among,r,inside,?_⟩
      unfold Backend.approved at yes
      split at yes
      · rename_i act text eq
        cases wrote : Clipboard.write lim ledger act text with
        | error => simp [wrote,Except.toOption] at yes
        | ok p =>
          simp only [wrote,Except.toOption,Option.some.injEq] at yes
          subst yes
          exact ⟨act,text,eq,wrote,Clipboard.write_ok _ _ _ _ wrote⟩
      · cases yes
    · cases mem

/-- `Backend.pasted` is the only function that takes the text of a read. -/
theorem wayland_paste_checked : Spec.wayland_paste_checked := by
  intro σ μ ε ρ lim s
  refine ⟨fun result t out ok => ?_,fun input bytes t out ok => ?_,fun ticket text => ?_⟩
  · rcases (Backend.pasted_ends ok).2 with ⟨no,outputs,same,_⟩ | ⟨why,later,_,failed,outputs,same,refused⟩ |
      ⟨reader,rt,bytes,payload,has,runtime,read,made,outputs⟩
    · exact .inr ⟨outputs,same,by simp [no]⟩
    · exact .inr ⟨outputs,same,fun _ => ⟨why,later,failed,refused⟩⟩
    · exact .inl ⟨reader,rt,bytes,payload,has,runtime,read,made,Clipboard.decode_bytes _ _ made,outputs⟩
  · rcases ok with ok | ok | ok
    · exact (Backend.step_ordinary ok).2
    · exact (Backend.keymap_ordinary ok).2
    · exact (Backend.served_ordinary ok).2
  · exact Backend.step_pasted s ticket text

/-- By the two cases of `Backend.reply`. -/
theorem wayland_paste_ticket : Spec.wayland_paste_ticket := by
  intro σ μ ε ρ lim s t out rt bytes payload runtime made ok
  have ends (reader) (has : s.reader = some reader) :
      out.outputs = #[Backend.passed (s.turn rt (Backend.reply reader payload)).2] := by
    rcases (Backend.pasted_ends ok).2 with ⟨no,_⟩ | ⟨_,_,_,failed,_⟩ |
      ⟨r,rt',bytes',payload',has',runtime',read,made',outputs⟩
    · simp [no] at has
    · simp [Except.bind,made] at failed
    · cases read
      cases runtime.symm.trans runtime'
      cases has.symm.trans has'
      cases made.symm.trans made'
      exact outputs
  exact ⟨fun ticket has => ends _ has,fun deliver has => ends _ has,fun p deliver =>
    ⟨Host.offer_order rt.host _,rfl⟩⟩

end LeanGtk.Proofs
