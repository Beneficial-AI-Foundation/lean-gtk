import LeanGtk.Audio.Voices
import LeanGtk.Backend.Audio.Mac
import LeanGtk.Backend.Pulse.Client

/-! # Loops over sound (Plan.md §4.1 S-4, S-6, §4.15 M-5, M-6, M-7, review/PLAN.md §7c, 7c.rec.audio)

How many rounds the loops over wave files, voices, packets of the sound server and replies of a sound device can
take, and that each fixed number of rounds is enough. The walk over the chunks of a wave file has its bound in
`wav_decode_work_bounded`. That a compiled loop uses no stack for each round is read from the compiler's output by
`Tests/Core/Recursion.lean`. -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
S-4, S-6, M-7. What the sound server sends at once is cut into packets by one pass that gives exactly the packets of
the simple definition. Each packet takes at least 21 bytes of what was received, also an empty or useless one. So
the number of packets handled in one step, and the incomplete rest, are together bounded by what was kept
before, which is less than `Limits.audioReply` + 20 bytes, and by what has just arrived. This holds for every
state and all bytes, also where the stream turns out to be malformed. -/
def sound_packets_bounded : Prop :=
  ∀ (lim : Limits) (κ : Type) (s : Pulse.Client.State lim κ) (input : ByteArray),
    let received := s.buffer ++ input
    let cut := Pulse.Client.scanFrom lim received 0 []
    cut = Pulse.Client.frames lim received ∧
    received.size < lim.audioReply + 20 + input.size ∧
    21 * cut.1.length ≤ received.size ∧
    ∀ rest, cut.2 = .ok rest → 21 * cut.1.length + rest.size ≤ received.size

/-- PRIMARY SPEC
S-4, M-6. The loop over the values of a packet gets as many rounds as the packet has bytes. That is enough: more
rounds give the same values or the same error, from every place in a packet. A value has no other values inside it
except the entries of a property list, which hold bytes only, so nothing here nests. -/
def sound_value_rounds_suffice : Prop :=
  ∀ (r : Bytes.Reader) (before : List Pulse.Wire.Value) (more : Nat),
    Pulse.Wire.Value.readSeq (r.remaining + more) r before = Pulse.Wire.Value.readSeq r.remaining r before

/-- PRIMARY SPEC
S-4, M-7. A command to a sound device can have a reply, and the reply can lead to more commands. Three levels of
this are enough: with any larger number the machine ends in the same state after the same calls of the device. So
one request or advance, as the driver carries it out with `Audio.Mac.run`, leaves no reply unanswered. This
holds for every device whose replies belong to the command that was given, and in every lawful monad. -/
def sound_reply_rounds_suffice : Prop :=
  ∀ {lim : Limits} {m : Type → Type} [Monad m] [LawfulMonad m] (exec : Audio.Mac.Command → m (Option Audio.Mac.Input)),
    (∀ c, ∃ reply : m (Option {i : Audio.Mac.Input // c.Answers i}),
      exec c = (fun r => r.map Subtype.val) <$> reply) →
    ∀ (st : Audio.Mac.State lim) (more : Nat),
      (∀ commands, Audio.Mac.carry exec (3 + more) st commands = Audio.Mac.carry exec 3 st commands) ∧
      ∀ i, Audio.Mac.run exec st i = (do
        let s := st.step i
        let next ← Audio.Mac.carry exec (3 + more) s.state s.commands
        return {s with state := next, commands := []})

/-- PRIMARY SPEC
S-4, S-6, M-5. One request for sound reads a bounded number of frames from the clips, all voices together: at most
64 for each voice and each frame asked for, with at most `Limits.audioVoices` voices and `Limits.audioQueue` frames.
This does not depend on the clips. A loop over a clip of one frame needs one round for each frame that it reads, and
no clip needs more. -/
def voices_work_bounded : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec) (p : Audio.Voices lim s) (n : Nat) (o : Audio.Pcm × Audio.Voices lim s),
    p.render n = .ok o →
      (p.list.map fun v => v.reads n).sum ≤ 64 * n * p.count ∧
      64 * n * p.count ≤ 64 * lim.audioQueue * lim.audioVoices

end LeanGtk.Spec
