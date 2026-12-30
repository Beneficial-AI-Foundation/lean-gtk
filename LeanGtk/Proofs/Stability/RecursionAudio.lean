import LeanGtk.Proofs.Correctness.MacAudio
import LeanGtk.Proofs.Correctness.Voices
import LeanGtk.Spec.Stability.RecursionAudio

/-! # Proofs of the bounds on loops over sound (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c) -/

namespace LeanGtk.Proofs
open Pulse.Wire (Value)

private theorem frames_size (lim : Limits) (b : ByteArray) :
    21 * (Pulse.Client.frames lim b).1.length ≤ b.size ∧
      ∀ rest, (Pulse.Client.frames lim b).2 = .ok rest →
        21 * (Pulse.Client.frames lim b).1.length + rest.size ≤ b.size := by
  fun_induction Pulse.Client.frames lim b with
  | case1 => simp
  | case2 b n h => simp
  | case3 b f n h more ih =>
    obtain ⟨d, -, -, -, -, -, h1, h2, -⟩ := Pulse.Wire.Frame.scan_progress h
    rw [ByteArray.size_extract, Nat.min_self] at ih
    simp only [List.length_cons, more] at *
    refine ⟨by have := ih.1; omega, fun rest hr => ?_⟩
    have := ih.2 rest hr
    omega

/-- Each step of `Frame.scan` takes a descriptor of 20 bytes and a payload that is not empty. -/
theorem sound_packets_bounded : Spec.sound_packets_bounded := by
  intro lim κ s input received cut
  have e : cut = Pulse.Client.frames lim received := by
    show Pulse.Client.scanFrom _ _ _ _ = _
    rw [Pulse.Client.scanFrom_eq _ _ _ _ (Nat.zero_le _), ByteArray.extract_zero_size]
    rfl
  have small := s.small
  refine ⟨e, ?_, ?_⟩
  · show (s.buffer ++ input).size < _
    rw [ByteArray.size_append]
    omega
  · rw [e]
    exact frames_size lim received

private theorem readSeq_more (more : Nat) : ∀ (n : Nat) (r : Bytes.Reader) (before : List Value),
    r.remaining ≤ n → Value.readSeq (n + more) r before = Value.readSeq n r before := by
  intro n
  induction n with
  | zero =>
    intro r before h
    have ended : r.atEnd = true := by
      simp only [Bytes.Reader.atEnd, decide_eq_true_eq]
      unfold Bytes.Reader.remaining at h
      omega
    cases more with
    | zero => rfl
    | succ k => simp only [Value.readSeq, ended, ↓reduceIte]
  | succ n ih =>
    intro r before h
    rw [show n + 1 + more = n + more + 1 by omega, Value.readSeq, Value.readSeq]
    split
    · rfl
    · split
      · rfl
      · rename_i v s hv
        refine ih s _ ?_
        have := (Value.read_ok hv).1.remaining
        have := Value.wireSize_pos v
        omega

/-- Each value takes at least its tag byte. -/
theorem sound_value_rounds_suffice : Spec.sound_value_rounds_suffice :=
  fun r before more => readSeq_more more r.remaining r before (Nat.le_refl _)

private theorem foldlM_same {m : Type → Type} [Monad m] {α β : Type} {f g : β → α → m β} :
    ∀ (xs : List α) (b : β), (∀ x ∈ xs, ∀ b, f b x = g b x) → xs.foldlM f b = xs.foldlM g b
  | [], _, _ => rfl
  | x :: xs, b, h => by
    rw [List.foldlM_cons, List.foldlM_cons, h x List.mem_cons_self]
    exact congrArg _ (funext fun b => foldlM_same xs b fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem carry_more {lim : Limits} {m : Type → Type} [Monad m] [LawfulMonad m]
    (exec : Audio.Mac.Command → m (Option Audio.Mac.Input))
    (own : ∀ c, ∃ reply : m (Option {i : Audio.Mac.Input // c.Answers i}),
      exec c = (fun r => r.map Subtype.val) <$> reply) (more : Nat) :
    ∀ (n : Nat) (st : Audio.Mac.State lim) (cs : List Audio.Mac.Command), (∀ c ∈ cs, c.rank ≤ n) →
      Audio.Mac.carry exec (n + more) st cs = Audio.Mac.carry exec n st cs := by
  intro n
  induction n with
  | zero =>
    intro st cs h
    have none : cs = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
      have := h c hc
      have := (audio_mac_replies_come_to_an_end.1 c).1
      omega
    subst none
    cases more <;> rfl
  | succ n ih =>
    intro st cs h
    rw [show n + 1 + more = n + more + 1 by omega, Audio.Mac.carry, Audio.Mac.carry]
    refine foldlM_same cs st fun c hc st => ?_
    obtain ⟨reply, e⟩ := own c
    rw [e, bind_map_left, bind_map_left]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | none => rfl
    | some i =>
      refine ih _ _ fun c' hc' => ?_
      have := audio_mac_replies_come_to_an_end.2 lim st c i.val i.property c' hc'
      have := h c hc
      omega

/-- By `audio_mac_replies_come_to_an_end`: the rank falls with each level. -/
theorem sound_reply_rounds_suffice : Spec.sound_reply_rounds_suffice := by
  intro lim m _ _ exec own st more
  have all : ∀ (st : Audio.Mac.State lim) cs, Audio.Mac.carry exec (3 + more) st cs = Audio.Mac.carry exec 3 st cs :=
    fun st cs => carry_more exec own more 3 st cs fun c _ => (audio_mac_replies_come_to_an_end.1 c).2
  exact ⟨all st,fun i => by simp only [Audio.Mac.run,all]⟩

private theorem sum_le {α : Type} (f : α → Nat) (k : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ k) → (xs.map f).sum ≤ k * xs.length
  | [], _ => by simp
  | x :: xs, h => by
    have := h x List.mem_cons_self
    have := sum_le f k xs fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- By `voices_pool_bounded` for each voice. -/
theorem voices_work_bounded : Spec.voices_work_bounded := by
  intro lim s p n o h
  have pool := voices_pool_bounded lim s p
  have most : n ≤ lim.audioQueue := ((Audio.Voices.render_eq_ok_iff p n o).mp h).1
  exact ⟨sum_le _ _ p.list fun v hv => (pool.2.2.2 v hv).2.2.2 n,
    Nat.mul_le_mul (Nat.mul_le_mul_left 64 most) pool.1⟩

end LeanGtk.Proofs
