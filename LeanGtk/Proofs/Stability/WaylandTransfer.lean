import LeanGtk.Spec.Stability.WaylandTransfer

/-! # Clipboard transfers on Wayland: proofs (Plan.md §4.10 B-7) -/

namespace LeanGtk.Proofs
open Clipboard (Payload)
open Wayland.Transfer Spec.WaylandTransfer

variable {lim : Limits}

/-- Every way one step of a read can go. -/
private theorem read_step (r : Incoming lim) (now : Nat) (e : Incoming.Event) :
    match r.step now e with
    | .more next => now < r.latest ∧ next.latest = r.latest ∧ next.bytes = r.bytes ++ got e
    | .done text => now < r.latest ∧ e = .stop ∧ text = r.bytes
    | .refused why => (r.latest ≤ now ∧ why = late) ∨ (now < r.latest ∧ (e = .failed why ∨
        ∃ chunk, e = .bytes chunk ∧ lim.clipboard < r.bytes.size + chunk.size ∧
          why = .limitExceeded .clipboard (r.bytes.size + chunk.size) lim.clipboard)) := by
  obtain ⟨bytes,latest,bounded⟩ := r
  unfold Incoming.step
  by_cases over : latest ≤ now
  · simp [over]
  · have early : now < latest := by omega
    cases e with
    | bytes chunk =>
      by_cases fits : bytes.size + chunk.size ≤ lim.clipboard
      · simp [over,fits,early,got]
      · simp [over,fits,early]; omega
    | stop | failed | idle => simp [over,early,got]

/-- A read that is still open has seen no late time and lost no byte; a finished one ended by
the end of the pipe. -/
private theorem read_history (r : Incoming lim) (history : List (Nat × Incoming.Event)) :
    match readAll r history with
    | .more next => next.latest = r.latest ∧ next.bytes = r.bytes ++ received history ∧
        ∀ x ∈ history, x.1 < r.latest
    | .done text => ∃ before now after, history = before ++ (now,.stop) :: after ∧
        text = r.bytes ++ received before
    | .refused _ => True := by
  induction history generalizing r with
  | nil => simp [readAll,received]
  | cons x rest ih =>
    obtain ⟨now,e⟩ := x
    have one := read_step r now e
    simp only [readAll]
    cases result : r.step now e with
    | refused => trivial
    | done text =>
      simp only [result] at one
      obtain ⟨_,rfl,rfl⟩ := one
      exact ⟨[],now,rest,rfl,by simp [received]⟩
    | more next =>
      simp only [result] at one
      obtain ⟨early,same,bytes⟩ := one
      have later := ih next
      dsimp only
      cases final : readAll next rest with
      | refused => trivial
      | done text =>
        simp only [final] at later
        obtain ⟨before,t,after,rfl,rfl⟩ := later
        exact ⟨(now,e) :: before,t,after,rfl,by simp [received,bytes,ByteArray.append_assoc]⟩
      | more last =>
        simp only [final] at later
        obtain ⟨h,b,times⟩ := later
        refine ⟨h.trans same,by simp [b,bytes,received,ByteArray.append_assoc],?_⟩
        simpa [early,same] using times

/-- Every way one step of a write can go, with the bytes the pipe took. -/
private theorem write_step (o : Outgoing lim) (now : Nat) (e : Outgoing.Event) :
    match o.step now e with
    | .more next => now < o.latest ∧ next.latest = o.latest ∧ next.payload = o.payload ∧
        ∃ count, next.offset = o.offset + count ∧
          put o e = o.payload.bytes.extract o.offset (o.offset + count)
    | .done _ => now < o.latest ∧ e = .wrote o.remaining ∧
        put o e = o.payload.bytes.extract o.offset o.payload.bytes.size
    | .refused why => (o.latest ≤ now ∧ why = late) ∨ (now < o.latest ∧ (e = .failed why ∨
        ∃ count, e = .wrote count ∧ o.remaining < count)) := by
  have inside := o.inside
  unfold Outgoing.step
  by_cases over : o.latest ≤ now
  · simp [over]
  · have early : now < o.latest := by omega
    cases e with
    | wrote count =>
      by_cases fits : o.offset + count ≤ o.payload.bytes.size
      · by_cases all : o.offset + count = o.payload.bytes.size
        · have : count = o.remaining := by unfold Outgoing.remaining; omega
          simp [over,early,all,put,← this]
        · simp [over,early,fits,all,put]
      · have : o.remaining < count := by unfold Outgoing.remaining; omega
        simp [over,early,fits,this]
    | failed => simp [over,early]
    | idle => simp [over,early,put]

private theorem write_open (o : Outgoing lim) (history : List (Nat × Outgoing.Event))
    (last : Outgoing lim) (h : (writeAll o history).2 = .more last) :
    last.latest = o.latest ∧ ∀ x ∈ history, x.1 < o.latest := by
  induction history generalizing o with
  | nil => simp only [writeAll,Step.more.injEq] at h; simp [h]
  | cons x rest ih =>
    obtain ⟨now,e⟩ := x
    have one := write_step o now e
    simp only [writeAll] at h
    cases result : o.step now e with
    | refused | done => simp [result] at h
    | more next =>
      simp only [result] at one h
      have later := ih next h
      exact ⟨later.1.trans one.2.1,by simpa [one.1,one.2.1] using later.2⟩

/-- The bytes at the front and those from the offset are the bytes up to the new place. -/
private theorem join (b : ByteArray) {i j : Nat} (h : i ≤ j) :
    b.extract 0 i ++ b.extract i j = b.extract 0 j :=
  (ByteArray.extract_eq_extract_append_extract i (Nat.zero_le i) h).symm

/-- What was written before and what the history adds is a prefix of the text. -/
private theorem write_prefix (o : Outgoing lim) (history : List (Nat × Outgoing.Event)) :
    (∃ n, o.payload.bytes.extract 0 o.offset ++ (writeAll o history).1 =
      o.payload.bytes.extract 0 n) ∧
    match (writeAll o history).2 with
    | .more last => last.payload = o.payload ∧
        o.payload.bytes.extract 0 o.offset ++ (writeAll o history).1 =
          o.payload.bytes.extract 0 last.offset
    | .done _ => o.payload.bytes.extract 0 o.offset ++ (writeAll o history).1 = o.payload.bytes
    | .refused _ => True := by
  induction history generalizing o with
  | nil => simpa [writeAll] using ⟨o.offset,rfl⟩
  | cons x rest ih =>
    obtain ⟨now,e⟩ := x
    have one := write_step o now e
    simp only [writeAll]
    cases result : o.step now e with
    | refused =>
      refine ⟨?_,trivial⟩
      cases e with
      | wrote count => exact ⟨o.offset + count,join _ (by omega)⟩
      | failed | idle => exact ⟨o.offset,by simp [put]⟩
    | done =>
      simp only [result] at one
      have whole : o.payload.bytes.extract 0 o.offset ++ put o e = o.payload.bytes := by
        rw [one.2.2,join _ o.inside,ByteArray.extract_zero_size]
      exact ⟨⟨o.payload.bytes.size,by rw [whole,ByteArray.extract_zero_size]⟩,whole⟩
    | more next =>
      simp only [result] at one
      obtain ⟨_,_,same,count,place,bytes⟩ := one
      have later := ih next
      have front : o.payload.bytes.extract 0 o.offset ++ (put o e ++ (writeAll next rest).1) =
          next.payload.bytes.extract 0 next.offset ++ (writeAll next rest).1 := by
        rw [← ByteArray.append_assoc,bytes,join _ (by omega),same,place]
      dsimp only
      rw [front,← same]
      exact later

/-- The bounds are fields of the states; an operation at the bound refuses. -/
theorem wayland_transfer_bounded : Spec.wayland_transfer_bounded := by
  intro lim μ
  refine ⟨fun r => ⟨r.bounded,fun now e text h => ?_⟩,
    fun s => ⟨s.bounded,s.distinct,fun key payload now => ?_⟩,
    fun w => ⟨w.bounded,fun reader => ?_,?_⟩⟩
  · have one := read_step r now e
    simp only [h] at one
    exact one.2.2 ▸ r.bounded
  · have most := s.bounded
    unfold Sinks.add
    by_cases room : s.entries.length < 8
    · by_cases fresh : key ∈ s.entries.map (·.1)
      · rw [dite_eq_left room,dite_eq_right (not_not_intro fresh)]; exact .inr fresh
      · rw [dite_eq_left room,dite_eq_left fresh]; exact ⟨room,rfl⟩
    · rw [dite_eq_right room]; exact .inl (by omega)
  · have most := w.bounded
    unfold Waiting.add
    by_cases room : w.readers.length < 16
    · simp [room]
    · simp [room]; omega
  · obtain ⟨readers,_⟩ := w
    cases readers <;> simp [Waiting.next]

/-- Induction over the history for one transfer; the rest reads the operations of the list. -/
theorem wayland_transfer_ends : Spec.wayland_transfer_ends := by
  intro lim
  refine ⟨fun _ => ⟨rfl,rfl⟩,fun _ _ => rfl,read_step,read_history,fun o now e => ?_,write_open,
    fun s t key now e ended h => s.step_find t key now e ended h,fun s now => ⟨?_,?_⟩,fun s => ?_⟩
  · have one := write_step o now e
    cases result : o.step now e with
    | more => simp only [result] at one; exact ⟨one.1,one.2.1⟩
    | done => simp only [result] at one; exact ⟨one.1,one.2.1⟩
    | refused => simpa only [result] using one
  · intro x
    simp [Sinks.expire,Outgoing.expired]
  · intro key
    simp [Sinks.expire,Outgoing.expired]
  · unfold Sinks.earliest
    cases least : (s.entries.map (·.2.latest)).min? with
    | none => simpa using least
    | some t =>
      obtain ⟨mem,all⟩ := List.min?_eq_some_iff.mp least
      exact ⟨by simpa using mem,fun x hx => all _ (List.mem_map_of_mem hx)⟩

/-- A new write starts with nothing written. -/
theorem wayland_sink_prefix : Spec.wayland_sink_prefix := by
  intro lim payload now history
  have h := write_prefix (.start payload now) history
  have none_yet : (Outgoing.start payload now).payload.bytes.extract 0
      (Outgoing.start payload now).offset = .empty := ByteArray.extract_same
  simp only [none_yet,ByteArray.empty_append] at h
  obtain ⟨⟨n,bytes⟩,rest⟩ := h
  refine ⟨⟨payload.bytes.extract n payload.bytes.size,?_⟩,rest⟩
  rw [bytes]
  change payload.bytes.extract 0 n ++ _ = _
  by_cases inside : n ≤ payload.bytes.size
  · rw [join _ inside,ByteArray.extract_zero_size]
  · have nothing : payload.bytes.extract n payload.bytes.size = .empty :=
      ByteArray.extract_eq_empty_iff.mpr (by omega)
    rw [nothing,ByteArray.append_empty]
    simpa [Nat.max_eq_left (by omega : payload.bytes.size ≤ n)] using
      ByteArray.extract_zero_max_size (a := payload.bytes) (i := n)

end LeanGtk.Proofs
