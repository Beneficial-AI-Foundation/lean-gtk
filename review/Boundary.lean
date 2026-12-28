import LeanGtk.Proofs.Privacy.AudioFootprint
import LeanGtk.Widgets.SecureField
import LeanGtk.App.Cmd

/-! # Examples for the safety review (Plan.md §4, X-6, C-1, C-2 and M-9)

Run from the repository root with lake env lean review/Boundary.lean.
These examples concern values returned by pure functions. They perform no IO. -/
open LeanGtk

-- A legal binding can make the edit itself the application message.
example (initial edit : String) :
    ((SecureField "Password" (⟨initial, id⟩ : Binding String String)).one.handlers.onChange.map
      (fun send => send edit)) = some (Field.singleLine edit) := rfl

-- A read request passes command dispatch for every activation ledger.
example (lim : Limits) (s : Activation.State) :
    Cmd.execute lim s (Cmd.clipboardRead id : Cmd String Empty) =
      .ok (.builtin (.clipboardRead id)) := rfl

-- The same accepted token works for arbitrary text at this gate.
example (lim : Limits) (s : Activation.State) (t : UserActivation)
    (h : s.accepts lim t = true) (text : String) :
    Cmd.execute lim s (Cmd.clipboardWrite t text : Cmd String Empty) =
      .ok (.privileged t (.clipboardWrite text)) := by
  simp [Cmd.execute, h]

-- An application-defined request can carry any string, regardless of activation.
example (lim : Limits) (s : Activation.State) (value : String) :
    Cmd.execute lim s (Cmd.app value : Cmd Unit String) = .ok (.app value) := rfl

open LeanGtk.Pulse.Wire

/-- Every successfully encoded packet that decodes as control excludes
PulseAudio's create-record-stream opcode 5 at the command position. -/
theorem review_pulse_no_record_request (lim : Limits) (p : Request.Packet)
    (b payload : ByteArray) (encoded : p.encode lim = .ok b)
    (control : Frame.decode lim b = .ok (.control payload)) :
    b.extract 20 25 ≠ Spec.Parts.smallWord 5 := by
  rcases Proofs.pulse_closed_commands.1 lim p b encoded with
    ⟨_, _, n, hn, head⟩ | ⟨_, _, _, _, audio⟩
  · rw [head]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> subst n <;> decide +kernel
  · rw [control] at audio
    cases audio

#print axioms review_pulse_no_record_request
