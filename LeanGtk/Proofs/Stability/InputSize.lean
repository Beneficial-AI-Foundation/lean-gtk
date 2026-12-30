import LeanGtk.Spec.Stability.InputSize
import LeanGtk.Core.Bytes.Lemmas

/-! # Proofs about the size of what a caller or a display gives (Plan.md §4.1 S-6, S-7) -/

namespace LeanGtk.Proofs
open Bytes Png

private theorem chunk_fits {input tag data : ByteArray} {pos : Nat} (lt : pos < input.size)
    (ok : Chunks.readChunk input pos = .ok (tag,data)) : pos + 12 + data.size ≤ input.size := by
  simp only [Chunks.readChunk,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i x hx
  obtain ⟨n,r1⟩ := x
  have a := (Reader.u32be_step hx).remaining
  simp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i y hy
  obtain ⟨t,r2⟩ := y
  have b := (Reader.bytesN_step hy).remaining
  simp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i z hz
  obtain ⟨d,r3⟩ := z
  have c := (Reader.bytesN_step hz).remaining
  have size := (Reader.bytesN_ok hz).1
  simp only at ok
  split at ok <;> try contradiction
  rename_i w hw
  obtain ⟨crc,r4⟩ := w
  have e := (Reader.bytesN_step hw).remaining
  simp only at ok
  split at ok <;> try contradiction
  cases ok
  have room : (Reader.ofBytesAt input pos "png").remaining = input.size - pos := by
    simp only [Reader.remaining,Reader.ofBytesAt]; omega
  omega

private theorem rest_fits (input : ByteArray) (pos : Nat) (s : Chunks) (stage : Chunks.Stage) (seen : Bool)
    (c : Chunks) (ok : Chunks.readRest input pos s stage seen = .ok c) :
    c.idat.size + pos ≤ s.idat.size + input.size ∧ c.w = s.w ∧ c.h = s.h := by
  fun_induction Chunks.readRest input pos s stage seen
  all_goals try contradiction
  all_goals
    have fits := chunk_fits (by assumption) (by assumption)
    try cases ok
  all_goals first
    | (rename_i ih; have := ih ok; simp +zetaDelta only [ByteArray.size_append] at this; exact ⟨by omega,this.2⟩)
    | exact ⟨by omega,rfl,rfl⟩

private theorem header_sides {lim : Limits} {data : ByteArray} {s : Chunks} (ok : Chunks.header lim data = .ok s) :
    s.idat.size = 0 ∧ s.w ≤ lim.imageSide ∧ s.h ≤ lim.imageSide := by
  simp only [Chunks.header,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat (split at ok <;> try contradiction)
  all_goals
    cases ok
    refine ⟨rfl,?_,?_⟩ <;> exact (Limits.check_eq_ok_iff lim .imageSide _).mp (by assumption)

/-- Each chunk of the image data lies in the file behind the one before it. -/
theorem png_input_kept : Spec.png_input_kept := by
  intro lim input c ok
  simp only [parseChunks,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat (split at ok <;> try contradiction)
  rename_i s hs
  obtain ⟨none,w,h⟩ := header_sides hs
  obtain ⟨a,b,d⟩ := rest_fits _ _ _ _ _ _ ok
  exact ⟨by omega,by omega,by omega⟩

/-- An accepted part leaves a reader within the limit. A frame of Wayland has its size in sixteen bits. -/
theorem display_parts_copied : Spec.display_parts_copied := by
  refine ⟨fun lim r parts => ?_,fun lim e b start => ⟨fun n ok => ?_,fun f next ok => ?_⟩⟩
  · induction parts generalizing r with
    | nil => simp [Spec.x11Copied]
    | cons part parts ih =>
      rw [Spec.x11Copied]
      split
      · rename_i next ok
        have rest := ih next
        unfold X11.Client.append at ok
        split at ok <;> try contradiction
        cases ok
        have := r.stop_le_size
        simp only [Reader.ofBytes,ByteArray.size_append,ByteArray.size_extract,Reader.remaining,
          List.length_cons,Nat.succ_mul] at *
        omega
      · omega
  · exact Wayland.Wire.Frame.scan_need ok
  · have := Wayland.Wire.Frame.scan_progress ok
    simp only [Wayland.Wire.Frame.Progress,Wayland.Wire.Frame.Header.Valid] at this
    omega

end LeanGtk.Proofs
