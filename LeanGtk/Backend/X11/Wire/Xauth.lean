import LeanGtk.Backend.X11.Wire.Types

/-! # Pure Xauthority record decoding (Plan.md §3.4, §4.10 B-1)

Records use big-endian 16-bit lengths independently of the connection byte order.
All four payloads are opaque, unpadded byte sequences. No path lookup or display
selection occurs here. The streaming fold need not retain previous records.
-/

namespace LeanGtk.X11.Wire.Xauth

open Bytes

/-- One record. Avoid printing opaque fields in diagnostics. -/
structure Record where
  family : UInt16
  address : ByteArray
  number : ByteArray
  name : ByteArray
  data : ByteArray

/-- Total payload copied to represent one record. -/
def Record.payload (x : Record) : Nat :=
  x.address.size + x.number.size + x.name.size + x.data.size

private def field : Decoder ByteArray := fun r =>
  match r.u16be with
  | .error e => .error e
  | .ok (n,s) => s.bytesN n.toNat

private theorem field_step {r s : Reader} {x : ByteArray} (h : field r = .ok (x,s)) :
    r.Step (2 + x.size) s := by
  unfold field at h
  split at h
  · contradiction
  next n t hn =>
    rw [(Reader.bytesN_ok h).1]
    exact chain (Reader.u16be_step hn) (Reader.bytesN_step h)

private def record : Decoder Record := fun r =>
  match r.u16be with
  | .error e => .error e
  | .ok (family,s) =>
  match field s with
  | .error e => .error e
  | .ok (address,s) =>
  match field s with
  | .error e => .error e
  | .ok (number,s) =>
  match field s with
  | .error e => .error e
  | .ok (name,s) =>
  match field s with
  | .error e => .error e
  | .ok (data,s) => .ok (⟨family,address,number,name,data⟩,s)

/-- Parse exactly one record, leaving the cursor at the next family tag or EOF. -/
def read (lim : Limits) : Decoder Record := bounded lim record

/-- Each record advances over five two-byte words and exactly its payload. -/
theorem read_step {lim : Limits} {r s : Reader} {x : Record} (h : read lim r = .ok (x,s)) :
    r.Step (10 + x.payload) s ∧ r.remaining ≤ lim.displayReply := by
  obtain ⟨budget,h⟩ := bounded_ok h
  refine ⟨?_,budget⟩
  unfold record at h
  split at h <;> try contradiction
  rename_i hf
  split at h <;> try contradiction
  rename_i ha
  split at h <;> try contradiction
  rename_i hn
  split at h <;> try contradiction
  rename_i hp
  split at h <;> try contradiction
  rename_i hd
  cases h
  have step := chain (Reader.u16be_step hf) (chain (field_step ha)
    (chain (field_step hn) (chain (field_step hp) (field_step hd))))
  simpa [Record.payload, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using step

/-- Fold a stream in file order, rejecting even a partial final record.
No array or list of decoded records is built by the decoder. -/
def foldFrom {α : Type} (lim : Limits) (f : α → Record → α) (acc : α) (r : Reader) :
    Result α :=
  if r.remaining = 0 then .ok acc else
  match _h : read lim r with
  | .error e => .error e
  | .ok (x,s) => foldFrom lim f (f acc x) s
termination_by r.remaining
decreasing_by
  obtain ⟨_,h'⟩ := (read_step _h).1.remaining
  omega

/-- A complete authority stream. An empty input contains zero records. -/
def fold {α : Type} (lim : Limits) (bytes : ByteArray) (init : α) (f : α → Record → α) :
    Result α :=
  foldFrom lim f init (Reader.ofBytes bytes "Xauthority")

end LeanGtk.X11.Wire.Xauth
