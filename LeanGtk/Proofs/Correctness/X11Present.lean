import LeanGtk.Spec.Correctness.X11Present
import LeanGtk.Proofs.Correctness.X11Graphics

/-! # X11 upload correctness (Plan.md §4.10 B-8, §4.3 R-10) -/

namespace LeanGtk.Proofs
open X11.Present X11.Wire

private theorem payload_eq {lim : Limits} {t : Target} {op : PresentOp} {cs : Array Chunk}
    {i : Nat} (h : Covers lim t op cs i) : Spec.x11Payload cs = collect cs := by
  induction h with
  | empty => rfl
  | @push cs i c prev pos progress slice wire ih =>
    obtain ⟨_,_,_,_,len,header,_,bytes⟩ := x11_put_image lim t.caps 2 t.drawable t.gc
      c.width c.height c.x c.y 0 t.depth c.pixels c.packet wire
    unfold Spec.x11Payload collect at ih ⊢
    rw [Array.foldl_push, Array.foldl_push, ih]
    simp only [Spec.packetPixels, header, bytes]

/-- Chain the packet suffix law with consecutive byte slices from the native blit. -/
theorem x11_present : Spec.x11_present := by
  intro lim t op cs h
  obtain ⟨valid, cover⟩ := encode_covers _ _ _ _ h
  refine ⟨valid, cover, cover.decode, ?_⟩
  rw [payload_eq cover, cover.collect_eq, ← valid.2.2, ByteArray.extract_zero_size]

/-- Relate each dirty device pixel to the precise four bytes extracted from the packets. -/
theorem x11_present_damage : Spec.x11_present_damage := by
  intro lim t s d cs hp h
  have frames : (Presentation.upload t.format s d = #[] → cs = #[]) ∧
      (∀ op ∈ Presentation.upload t.format s d, Spec.X11Sent lim t op cs) := by
    unfold X11.Present.damage at h
    unfold Presentation.upload
    dsimp only at h ⊢
    split at h
    · rename_i he
      simp [he, ← Except.ok.inj h]
    · rename_i hn
      simp [hn]
      exact x11_present _ _ _ _ h
  refine ⟨frames.1, frames.2, ?_⟩
  intro x y hin hd
  obtain ⟨op, mem, rect, _, packed⟩ := Presentation.upload_covers t.format s d x y hin hd
  have he := (frames.2 op mem).2.2.2.trans packed
  refine ⟨op, mem, rect, he, ?_⟩
  intro x0 y0 w k hk
  obtain ⟨_, channel, inside⟩ := Surface.rectBytes_spec t.format s op.rect hp
  have hx : (x.toNat : Int) = x := Int.toNat_of_nonneg hin.1
  have hy : (y.toNat : Int) = y := Int.toNat_of_nonneg hin.2.2.1
  obtain ⟨xlo,xhi,ylo,yhi⟩ := (inside x.toNat y.toNat).mpr (by
    rw [hx,hy]
    exact ⟨rect,hin⟩)
  rw [he, channel (x.toNat-x0) (y.toNat-y0) k (by unfold x0; omega) (by unfold y0; omega) hk,
      Nat.add_sub_of_le xlo, Nat.add_sub_of_le ylo, hx, hy]

end LeanGtk.Proofs
