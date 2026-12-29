import LeanGtk.Backend.IBus.Service
import LeanGtk.Backend.DBus.PumpHistory

/-! # Runs of an IBus connection (Plan.md §4.10 B-1, B-6; docs/readers-ibus.md)

`Pump.History.Reachable` holds the states of a connection from its start, for any bytes and any steps of the
application. For them the origin of each output is a whole message in the bytes that were received.
-/

namespace LeanGtk.IBus.Service
open DBus

variable {lim : Limits} {address : DBus.Address} {client : String} {uid : UInt32}

/-- One connection of the service. -/
abbrev Link (lim : Limits) := Pump.State (State lim) Input Output lim

/-- The composition of every open connection holds the limits. -/
theorem reachable_good {s : Link lim} (run : Pump.History.Reachable (config lim address client) uid s)
    (live : s.closed = false) : s.model.Good := by
  cases name : s.uniqueName with
  | none =>
    rw [run.initial live name]
    intro p shown
    cases shown
  | some name' =>
    exact run.registered_induction name State.Good (fun _ ok => start_good ok)
      (fun _ h tag serial => h.issued tag serial) (fun _ h _ _ ok => h.application ok)
      (fun _ h _ _ _ ok => h.receive ok)

/-- The origin of what a step says: the first message in the unread bytes, whole, from the owner of the context of now and
accepted by its reader. -/
def Origin (s : Link lim) (i : Pump.Input Input) (out : Pump.Output (State lim) Input Output lim) : Prop :=
  ∃ chunk wire r sender m t c e, Pump.History.Feeding s i chunk ∧ s.SessionIs wire ∧
    wire.feed chunk = .ok r ∧ r.event = .signal sender m ∧
    (∃ b start stop, wire.unread ++ chunk = b.extract start b.size ∧
      DBus.Wire.Message.scan lim b start = .ok (.done m stop) ∧ r.state.unread = b.extract stop b.size) ∧
    s.model.Hears t c sender ∧ c.signal lim m = .ok (some e) ∧ out.messages = s.model.outputs t e

/-- Each step of a connection says nothing, or exactly what one accepted signal says. -/
theorem step_origin {s : Link lim} {i : Pump.Input Input} {out : Pump.Output (State lim) Input Output lim}
    (run : Pump.History.Reachable (config lim address client) uid s) (ok : Pump.step s i = .ok out) :
    (Mute out.messages ∨ Origin s i out) ∧ ∀ o ∈ out.messages, o.Says → o.Bounded lim := by
  have both : Mute out.messages ∨ Origin s i out := by
    cases run.transition ok with
    | silent _ _ _ none_ => rw [none_]; exact .inl fun _ h => by simp at h
    | startup _ _ _ _ _ _ _ _ called commit => rw [commit.messages]; exact .inl (start_mute called)
    | application _ _ called commit => rw [commit.messages]; exact .inl (State.application_mute called)
    | retired _ _ _ _ _ _ _ _ _ msgs => rw [msgs]; exact .inl (State.disconnected_mute s.model)
    | @receive chunk wire r t d feeding is fed _ _ _ _ called commit =>
      by_cases quiet : Mute d.messages
      · rw [commit.messages]; exact .inl quiet
      obtain ⟨sender,m,t,c,e,event,hears,_,read,says⟩ := State.receive_says called quiet
      obtain ⟨b,start,stop,bytes,scan,rest,_⟩ := Session.State.feed_signal fed event
      exact .inr ⟨chunk,wire,r,sender,m,t,c,e,feeding,is,fed,event,⟨b,start,stop,bytes,scan,rest⟩,hears,read,
        commit.messages.trans says⟩
  refine ⟨both,fun o m says => ?_⟩
  rcases both with quiet | ⟨_,_,_,_,_,t,c,e,_,_,_,_,_,_,read,eq⟩
  · exact (quiet o m says).elim
  · rw [eq] at m
    exact (reachable_good run (Pump.History.step_open ok)).outputs t
      (IBus.Wire.Context.signal_iff.mp read).2.choose_spec.2.2 o m

end LeanGtk.IBus.Service
