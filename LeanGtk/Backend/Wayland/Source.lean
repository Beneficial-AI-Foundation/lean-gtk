import LeanGtk.Backend.Wayland.Session

/-! # Wayland clipboard source preservation (Plan.md §4.10 B-7, review/PLAN.md §3c)

A quiet session cannot create or replace a clipboard source. Sending a text
requires a matching live source and a supported format.
-/

namespace LeanGtk.Wayland
namespace DataDevice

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
def Honest (s : DataDevice.State lim) (c : Cause lim) (state : DataDevice.State lim)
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

/-- Source and selection provenance at one data-device transition. -/
theorem act_honest {s : DataDevice.State lim} {r : Registry.State lim} {c : Cause lim}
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
      rename_i gone
      split at ok <;> try contradiction
      rw [(DataDevice.Step.write_ok ok).1]
      refine ⟨fun d h n mem => ?_,fun a h => .inl ⟨serial,by cases h; rfl⟩⟩
      have no := endSource_quiet gone d h n
      simp only [DataDevice.offeredTypes,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        List.mem_cons,reduceCtorEq,false_or] at mem
      rcases mem with same | mem
      · cases same; exact ⟨p,rfl⟩
      · exact absurd mem no

end DataDevice

variable {lim : Limits}

/-- A course without a copy can lose a source, but every surviving
source is exactly the same object, including its serial and payload. -/
theorem Session.Course.quiet_source {d e : Session.Desk lim} {ys : List (DataDevice.Turn lim)}
    (course : Session.Course d ys e) (no : ys.filterMap Session.copied = [])
    {source : DataDevice.Source lim} (live : e.clipboard.source = some source) :
    d.clipboard.source = some source := by
  induction course with
  | refl => exact live
  | aside _ _ ih | sit _ _ _ ih | rise _ _ _ _ ih => exact ih no live
  | act _ c ok _ ih =>
    rw [List.filterMap_append,List.append_eq_nil_iff] at no
    rcases (DataDevice.act_honest ok).2 source live with ⟨n,rfl⟩ | same
    · simp [Session.copied] at no
    · exact ih no.1 same

/-- Every accepted sink request addresses a live source of the given
payload. Late sends and unsupported formats cannot select a sink. -/
theorem Session.sink_source {s : Session lim} {frame : Wire.Frame}
    {payload : Clipboard.Payload lim} (ok : s.ancillary frame = .ok (some (.sink payload))) :
    ∃ source, s.clipboard.source = some source ∧ source.payload = payload ∧
      source.handle.id = frame.objectId ∧ (s.client.registry.resolve source.handle).isSome ∧
      frame.opcode = 1 ∧ ∃ type fd, type ∈ DataDevice.offeredTypes ∧
        Wire.Arguments.unpack lim s.client.registry.endian
          ⟨frame.objectId,frame.opcode,[.string false,.fd]⟩ frame =
          .ok [.string (some type),.fd fd] := by
  simp only [Session.ancillary,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i order got
    cases order <;> try simp at ok
    rename_i order
    cases order <;> simp at ok
    subst payload
    simp only [DataDevice.State.descriptor,bind,Except.bind,pure,Except.pure] at got
    repeat' split at got
    all_goals try simp at got
    rename_i x lookup test _ step read
    have op := test.2
    simp only [DataDevice.State.onSource,op,bind,Except.bind,pure,Except.pure] at read
    split at read <;> try contradiction
    split at read <;> try contradiction
    cases read
    simp only [DataDevice.State.answer] at got
    repeat' split at got
    all_goals try simp at got
    rename_i slot _ _ source owner supported
    cases got
    obtain ⟨has,checks⟩ := Option.filter_eq_some_iff.mp owner
    rw [Bool.and_eq_true] at checks
    refine ⟨source,has,rfl,eq_of_beq checks.1,checks.2,op,_,slot,supported,?_⟩
    rw [op]
    assumption
  · split at ok <;> try contradiction
    rename_i opt _
    cases opt <;> simp at ok

/-! ## How many selection requests a history makes -/

/-- The number of `set_selection` requests in a history of the clipboard. -/
def Session.selections (ys : List (DataDevice.Turn lim)) : Nat :=
  (ys.flatMap (·.requests)).countP (!·.other)

/-- Two histories after each other make the requests of both. -/
theorem Session.selections_append (xs ys : List (DataDevice.Turn lim)) :
    Session.selections (xs ++ ys) = Session.selections xs + Session.selections ys := by
  simp [selections]

/-- A history without a copy makes no selection request. -/
theorem Session.Course.quiet_selections {d e : Session.Desk lim} {ys : List (DataDevice.Turn lim)}
    (course : Session.Course d ys e) (no : ys.filterMap Session.copied = []) :
    Session.selections ys = 0 := by
  induction course with
  | refl => rfl
  | aside _ _ ih | sit _ _ _ ih | rise _ _ _ _ ih => exact ih no
  | act _ c ok _ ih =>
    rw [List.filterMap_append,List.append_eq_nil_iff] at no
    rw [selections_append,ih no.1,Nat.zero_add]
    simp only [selections,List.flatMap_singleton,List.countP_eq_zero]
    intro x mem
    cases x with
    | setSelection a h n =>
      obtain ⟨p,rfl⟩ := (DataDevice.act_honest ok).1 a h n mem
      simp [Session.copied] at no
    | _ => simp [DataDevice.Request.other]

/-- A copy makes one selection request if it has a mark, and none if it has no mark. -/
theorem Session.copy_selections {s t : Session lim} {payload : Clipboard.Payload lim}
    (ok : s.copy payload = .ok (.done t)) :
    ∃ ys, Session.Course s.desk ys t.desk ∧
      Session.selections ys = (s.copyLocated payload).2.toList.length := by
  obtain ⟨_,serial,out,has,num,made,rfl⟩ := Session.copy_done ok
  refine ⟨_,(Session.Course.refl s.desk).act (.copy payload serial) made nofun,?_⟩
  have mark : (s.copyLocated payload).2 =
      DataDevice.locate s.display.size out.requests out.packets.toList := by
    have dev : ∃ d, s.clipboard.device = some d := by
      cases e : s.clipboard.device with
      | some d => exact ⟨d,rfl⟩
      | none => simp [DataDevice.State.copy,e] at made
    obtain ⟨d,dev⟩ := dev
    have answer := Session.copyLocated_answer s payload
    rw [ok] at answer
    simp only [Session.copyLocated,dev,has,num,Option.bind_some,made] at answer ⊢
    revert answer
    split
    · intro no; cases no
    · intro _; rfl
  rw [mark]
  rcases DataDevice.State.copy_frame made s.display with
      ⟨_,_,_,none_,_,at_,_⟩ | ⟨_,_,_,at_,_,_,_,_,_,_,_,all⟩
  · rw [at_]; simp [selections,none_]
  · rw [at_]
    simp [selections,all,DataDevice.offeredTypes,DataDevice.Request.other,List.countP_map,
      Function.comp_def]

end LeanGtk.Wayland
