import LeanGtk.Audio.Wav

/-!
# Clips (Plan.md §4.15 M-4, §5.10)

A `Clip lim` is a finished sound in memory: a buffer whose format is in scope
(`Spec.Valid lim`) and whose bytes are within `lim.audioClip`. Both facts are part of the
type, so a voice pool can play any clip without checking it again.

* `Clip.ofWav lim bytes` decodes the bytes of a WAV file. They are untrusted: the decoder is
  total and bounded (`Audio/Wav.lean`). The toolkit opens no file; the app supplies the bytes.
* `Clip.ofPcm lim p` checks a buffer the app has.
* `Clip.ofSamples lim s xs` and `Clip.tabulate lim s n g` build a sound from integers, for
  example a tone. They check the size before they build anything.

An empty clip is allowed; it plays as nothing.
-/

namespace LeanGtk.Audio

/-- A finished sound in memory, within the limits. -/
@[ext] structure Clip (lim : Limits) where
  /-- The sound. -/
  pcm : Pcm
  /-- Its format is in scope. -/
  valid : pcm.spec.Valid lim
  /-- Its bytes are within the limit for clips. -/
  size_le : pcm.bytes.size ≤ lim.audioClip

namespace Clip

/-- Clips are equal exactly when their buffers are. -/
instance {lim : Limits} : DecidableEq (Clip lim) := fun a b =>
  decidable_of_iff (a.pcm = b.pcm) ⟨Clip.ext, fun h => h ▸ rfl⟩

/-- The frames in the clip. -/
def frames {lim : Limits} (c : Clip lim) : Nat := c.pcm.frames

/-- A buffer as a clip, unchanged. Refused: a format out of scope (as in `Spec.check`) and
more bytes than `lim.audioClip`. -/
def ofPcm (lim : Limits) (p : Pcm) : Result (Clip lim) :=
  if hv : p.spec.Valid lim then
    if hs : p.bytes.size ≤ lim.audioClip then .ok ⟨p, hv, hs⟩
    else .error (.limitExceeded .audioClip p.bytes.size lim.audioClip)
  else
    match Spec.check lim p.spec with
    | .error e => .error e
    | .ok _ => .error (Spec.rateTooLow p.spec.rate)

/-- `ofPcm` accepts exactly the buffers in scope and within the limit, unchanged. -/
theorem ofPcm_eq_ok_iff (lim : Limits) (p : Pcm) (c : Clip lim) :
    ofPcm lim p = .ok c ↔ p.spec.Valid lim ∧ p.bytes.size ≤ lim.audioClip ∧ c.pcm = p := by
  unfold ofPcm
  by_cases hv : p.spec.Valid lim
  · by_cases hs : p.bytes.size ≤ lim.audioClip
    · simp only [hv, hs, ↓reduceDIte, Except.ok.injEq, true_and]
      exact ⟨fun h => h ▸ rfl, fun h => Clip.ext h.symm⟩
    · simp [hv, hs]
  · simp only [hv, ↓reduceDIte, false_and, iff_false]
    split <;> simp

/-- The sound of a WAV file, from its bytes. The bytes are untrusted: anything but a
well-formed file within the limits is an error. -/
def ofWav (lim : Limits) (b : ByteArray) : Result (Clip lim) :=
  match h : Wav.decode lim b with
  | .error e => .error e
  | .ok p => .ok ⟨p, (Wav.decode_ok h).2.1, by
      obtain ⟨h1, _, _, _, h2, _⟩ := Wav.decode_ok h
      omega⟩

/-- `ofWav` is the WAV decoder: every file it accepts is a clip, with the same buffer. -/
theorem ofWav_eq_ok_iff (lim : Limits) (b : ByteArray) (c : Clip lim) :
    ofWav lim b = .ok c ↔ Wav.decode lim b = .ok c.pcm := by
  unfold ofWav
  split
  · next e h => simp [h]
  · next p h =>
    constructor
    · intro e; rw [← Except.ok.inj e]; exact h
    · intro e; exact congrArg _ (Clip.ext (Except.ok.inj (h.symm.trans e)))

/-- `ofWav` fails with the error of the decoder. -/
theorem ofWav_eq_error_iff (lim : Limits) (b : ByteArray) (e : Error) :
    ofWav lim b = .error e ↔ Wav.decode lim b = .error e := by
  unfold ofWav
  split
  · next e' h => simp [h]
  · next p h => simp [h]

/-- A clip of `n` frames whose sample of frame `f` and channel `c` is `g f c`, saturated and
encoded in the format of `s`. The format and the size are checked before `g` is asked for
anything. -/
def tabulate (lim : Limits) (s : Spec) (n : Nat) (g : Nat → Nat → Int) : Result (Clip lim) :=
  match lim.check .audioClip (s.bytesOfFrames n) with
  | .error e => .error e
  | .ok () =>
    match Spec.check lim s with
    | .error e => .error e
    | .ok _ => ofPcm lim (Pcm.ofFn s n g)

/-- `tabulate` succeeds exactly when the format is in scope and the size within the limit. -/
theorem tabulate_eq_ok_iff (lim : Limits) (s : Spec) (n : Nat) (g : Nat → Nat → Int)
    (c : Clip lim) : tabulate lim s n g = .ok c ↔
      s.Valid lim ∧ s.bytesOfFrames n ≤ lim.audioClip ∧ c.pcm = Pcm.ofFn s n g := by
  have hsz : (Pcm.ofFn s n g).bytes.size = s.bytesOfFrames n := by
    rw [Pcm.size_eq, Pcm.frames_ofFn]; rfl
  unfold tabulate
  by_cases hs : s.bytesOfFrames n ≤ lim.audioClip
  · rw [(lim.check_eq_ok_iff .audioClip _).mpr hs]
    by_cases hv : s.Valid lim
    · rw [Spec.check_of_valid hv]
      simp only [ofPcm_eq_ok_iff, hsz]
      rfl
    · obtain ⟨e, he⟩ := (Spec.check_eq_error_iff lim s).mpr hv
      rw [he]; simp [hv]
  · have he : lim.check .audioClip (s.bytesOfFrames n) =
        .error (.limitExceeded .audioClip (s.bytesOfFrames n) lim.audioClip) := by
      have hs' : ¬ s.bytesOfFrames n ≤ lim.get .audioClip := hs
      unfold Limits.check
      simp only [hs', ↓reduceIte]
      rfl
    rw [he]; simp [hs]

/-- A clip from samples in stream order: frame by frame, channel by channel. Each value is
saturated and encoded in the format of `s`. Refused before anything is built: a format out
of scope, a size above `lim.audioClip`, and samples that end inside a frame. -/
def ofSamples (lim : Limits) (s : Spec) (xs : List Int) : Result (Clip lim) :=
  match lim.check .audioClip (xs.length * s.format.width) with
  | .error e => .error e
  | .ok () =>
    match Spec.check lim s with
    | .error e => .error e
    | .ok _ =>
      if h : xs.length % s.channels.count = 0 then ofPcm lim (Pcm.ofSamples s xs h)
      else .error (Pcm.partialFrame s (xs.length * s.format.width))

end Clip

end LeanGtk.Audio
