import LeanGtk.Proofs.Correctness.Resample
import LeanGtk.Proofs.Stability.AudioQueue
import LeanGtk.Proofs.Stability.AudioSession
import LeanGtk.Spec.Stability.AudioKeptBounds

/-! # Proofs of `Spec/Stability/AudioKeptBounds` (Plan.md §4.1 S-7, §4.15 M-3, M-5, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs
open Audio

/-- Each queue holds at most twice its cap, and a session has at most `audioStreams` of them. -/
theorem audio_queues_bounded : Spec.audio_queues_bounded := by
  intro lim s
  have one (e : Session.Entry lim) : e.stream.queue.heldBytes ≤ 8 * lim.audioQueue := by
    have held := (audio_queue_memory_is_bounded lim _ e.stream.queue).2.2
    have cap := e.stream.queue.cap_le
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 cap) e.stream.spec.frameBytes_le_four
    omega
  have all (xs : List (Session.Entry lim)) :
      (xs.map fun e => e.stream.queue.heldBytes).sum ≤ xs.length * (8 * lim.audioQueue) := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      have := one e
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact Nat.le_trans (all _) (Nat.mul_le_mul_right _ (audio_session_is_bounded lim s).1)

private theorem frames_bytes (p : Pcm) {n : Nat} (h : p.frames ≤ 64 * n) : p.bytes.size ≤ 256 * n := by
  rw [Pcm.size_eq,Audio.Spec.bytesOfFrames]
  have := Nat.mul_le_mul h p.spec.frameBytes_le_four
  omega

/-- A conversion keeps the frames, and a voice reads at most 64 of them for each one that it gives. -/
theorem audio_copies_bounded : Spec.audio_copies_bounded := by
  refine ⟨fun p ch fmt => ?_,fun lim kind rate p q ok => ?_,fun lim s pool v mem => ?_⟩
  · rw [Pcm.size_eq,Pcm.size_eq,Pcm.frames_convert,Audio.Spec.bytesOfFrames,Audio.Spec.bytesOfFrames]
    have small := (p.convert ch fmt).spec.frameBytes_le_four
    have pos := p.spec.frameBytes_pos
    have a := Nat.mul_le_mul_left p.frames small
    have b := Nat.mul_le_mul_left p.frames pos
    omega
  · obtain ⟨spec,frames,_⟩ := resample_buffer lim kind rate p q ok
    have fits := ((resample_buffer_bounded lim kind rate p).1.mp ⟨q,ok⟩).2.2
    rw [Pcm.size_eq_frames_channels_width,frames,spec]
    exact fits
  · have good := pool.good v mem
    refine ⟨good.ready_lt,good.size_le,fun n => ?_⟩
    have few := Voice.reads_le good n
    exact ⟨frames_bytes _ (by rw [Pcm.frames_cycle]; exact few),
      frames_bytes _ (by rw [Pcm.frames_convert,Pcm.frames_cycle]; exact few)⟩

end LeanGtk.Proofs
