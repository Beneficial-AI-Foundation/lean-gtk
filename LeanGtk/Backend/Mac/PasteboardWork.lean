import LeanGtk.Backend.Mac.Pasteboard
import LeanGtk.Backend.Wayland.XkbKeymap

/-! # Work of the pasteboard reader (Plan.md §4.7, §4.10 B-1, review/PLAN.md §8d; docs/readers-mac.md)

The reader of `Pasteboard` with charges in it. One unit is one byte that is looked at or copied, one field of fixed
width, or one check of a number against a limit or a constant. The same units are used for the records of the
services (`ServiceWork`) and for the actions of assistive technology (`AxWork`). -/

namespace LeanGtk.Mac
open Bytes
open LeanGtk.Wayland (Count)
open LeanGtk.Wayland.Count (tick lump)

namespace Transfer

/-- `read64` with charges. -/
def read64W (r : Reader) : Count (UInt64 × Reader) := do
  let (low,r) ← lump 1 r.u32le
  let (high,r) ← lump 1 r.u32le
  return (low.toUInt64 ||| (high.toUInt64 <<< 32),r)

/-- `decode` with charges. The payload is charged when it is copied, after its length was compared with what is there and
with the limits. -/
def decodeW (lim : Limits) (b : ByteArray) : Count Reply := do
  lump 2 (check lim .displayReply b.size)
  let r := Reader.ofBytes b "AppKit transfer"
  let (magic,r) ← lump 1 r.u32le
  let (code,r) ← lump 1 r.u32le
  tick 1
  let op ← match magic,code with
    | 0x3142504c,1 => pure Op.read
    | 0x3142504c,2 => pure .write
    | 0x314e504c,1 => pure (.panel .openFile)
    | 0x314e504c,2 => pure (.panel .saveFile)
    | 0x314e504c,3 => pure (.panel .directory)
    | _,_ => throw (.protocol "AppKit transfer" "unknown operation")
  let (status,r) ← lump 1 r.u32le
  let (length,r) ← lump 1 r.u32le
  let (serial,r) ← read64W r
  let (reserved,r) ← read64W r
  tick 2
  if reserved != 0 || serial == 0 || length.toNat != r.remaining then
    throw (.protocol "AppKit transfer" "invalid header")
  if length != 0 && (status != 2 || op == .write) then throw (.protocol "AppKit transfer" "unexpected payload")
  lump 2 (check lim (if op == .read then .clipboard else .paragraphBytes) length.toNat)
  let (payload,r) ← lump 1 (r.bytesN length.toNat)
  tick length.toNat
  lump 1 (discard r.expectEnd)
  tick 1
  match status with
  | 2 => return ⟨op,serial,.success payload⟩
  | 3 => return ⟨op,serial,.cancelled⟩
  | 4 => return ⟨op,serial,.failed⟩
  | _ => throw (.protocol "AppKit transfer" "unknown status")

/-- The counted `read64` gives what `read64` gives. -/
theorem read64W_result (r : Reader) : (read64W r).result = read64 r :=
  Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => rfl

/-- The counted `decode` gives what `decode` gives. -/
theorem decodeW_result (lim : Limits) (b : ByteArray) : (decodeW lim b).result = decode lim b := by
  unfold decodeW decode
  refine Count.twin_bind rfl fun _ => Count.twin_bind rfl fun x => Count.twin_bind rfl fun y => Count.twin_tick ?_
  obtain ⟨magic,_⟩ := x
  obtain ⟨code,r⟩ := y
  dsimp only
  split
  case h_6 =>
    split
    case h_6 => rfl
    all_goals simp_all
  all_goals
    refine Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ =>
      Count.twin_bind (read64W_result _) fun _ =>
      Count.twin_bind (read64W_result _) fun _ => Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ =>
      Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ =>
      Count.twin_tick <| Count.twin_bind rfl fun _ => Count.twin_tick ?_
    split
    case h_4 =>
      split
      case h_4 => rfl
      all_goals simp_all
    all_goals
      rename_i same
      rw [same]
      rfl

section Pays
open LeanGtk.Wayland.Count (Pays)

/-- A charged step, and what its success says. -/
theorem _root_.LeanGtk.Mac.Work.next {α β : Type} {x : Result α} {f : α → Count β} {k n : Nat} {good : β → Prop}
    {left : β → Nat} (fits : k ≤ n) (rest : ∀ a, x = .ok a → Pays (f a) (n-k) good left) :
    Pays (lump k x >>= f) n good left :=
  Pays.bind (good := fun a => x = .ok a) (left := fun _ => n-k) (Pays.lump fits fun _ ok => ⟨ok,by omega⟩)
    fun a _ ok => rest a ok

/-- Two charged fields. -/
theorem read64W_pays {β : Type} {f : UInt64 × Reader → Count β} {r : Reader} {n : Nat} {good : β → Prop}
    {left : β → Nat} (fits : 2 ≤ n) (rest : ∀ a, read64 r = .ok a → Pays (f a) (n-2) good left) :
    Pays (read64W r >>= f) n good left := by
  refine Pays.bind (good := fun a => read64 r = .ok a) (left := fun _ => n-2) ⟨?_,?_⟩ fun a _ ok => rest a ok
  · unfold read64W
    exact (Work.next (good := fun _ => True) (left := fun _ => 0) (by omega) fun _ _ =>
      Work.next (by omega) fun _ _ => Pays.pure trivial (Nat.zero_le _)).1
  · intro a ok
    refine ⟨(read64W_result r).symm.trans ok,?_⟩
    have : (read64W r).cost ≤ 2 := by
      unfold read64W
      exact (Work.next (good := fun _ => True) (left := fun _ => 0) (by omega) fun _ _ =>
        Work.next (by omega) fun _ _ => Pays.pure trivial (Nat.zero_le _)).1
    dsimp only; omega

/-- The two fields leave no more than there was. -/
theorem read64_rest {r : Reader} {x : UInt64 × Reader} (ok : read64 r = .ok x) :
    x.2.remaining ≤ r.remaining := by
  simp only [read64,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  rename_i a first
  split at ok
  · contradiction
  rename_i b second
  cases ok
  have := (Reader.u32le_step first).remaining
  have := (Reader.u32le_step second).remaining
  dsimp only; omega

/-- What `decode` may do: a reply above a limit is refused after two units, and any other costs its bytes and 18. -/
theorem decodeW_cost (lim : Limits) (b : ByteArray) :
    (decodeW lim b).cost ≤ b.size + 18 ∧
    (b.size > lim.displayReply ∨ b.size > Limits.default.displayReply → (decodeW lim b).cost = 2) := by
  constructor
  · suffices Pays (decodeW lim b) (b.size + 18) (fun _ => True) (fun _ => 0) from this.1
    unfold decodeW
    refine Work.next (by omega) fun _ _ => Work.next (by omega) fun x magic => Work.next (by omega) fun y code =>
      Pays.tick (by omega) ?_
    have h₁ := (Reader.u32le_step magic).remaining
    have h₂ := (Reader.u32le_step code).remaining
    have start : (Reader.ofBytes b "AppKit transfer").remaining = b.size := rfl
    split
    case h_6 => exact Pays.throw
    all_goals
      rw [pure_bind]
      refine Work.next (by omega) fun z status => Work.next (by omega) fun w length => ?_
      dsimp only
      refine read64W_pays ?_ fun s serial => ?_
      · omega
      refine read64W_pays ?_ fun q reserved => ?_
      · omega
      refine Pays.tick (by omega) <|
        Pays.ite (fun _ => Pays.throw) fun exact_ => Pays.ite (fun _ => Pays.throw) fun _ => ?_
      have h₃ := (Reader.u32le_step status).remaining
      have h₄ := (Reader.u32le_step length).remaining
      have h₅ := read64_rest serial
      have h₆ := read64_rest reserved
      have all : w.1.toNat = q.2.remaining := by simp_all
      refine Work.next (by omega) fun _ _ => Work.next (by omega) fun _ _ => Pays.tick (by omega) <|
        Work.next (by omega) fun _ _ => Pays.tick (by omega) ?_
      split
      · exact Pays.pure trivial (Nat.zero_le _)
      · exact Pays.pure trivial (Nat.zero_le _)
      · exact Pays.pure trivial (Nat.zero_le _)
      · exact Pays.throw
  · intro large
    unfold decodeW
    rw [Count.cost_bind,Count.result_lump]
    cases ok : check lim .displayReply b.size with
    | error => rfl
    | ok =>
      have := check_ok.mp ok
      have : b.size ≤ lim.displayReply ∧ b.size ≤ Limits.default.displayReply := this
      omega

end Pays

end Transfer
namespace Pasteboard

/-- `State.receive` with charges: the reply, the comparison with the call that waits, and for a text the check of its
encoding and its characters. The application's own callback, which gets the text, is not counted. -/
def State.receiveW {μ : Type} {lim : Limits} (s : State μ lim) (b : ByteArray) :
    Count (State μ lim × Option (Completion μ)) := do
  let reply ← Transfer.decodeW lim b
  tick 6
  let text ← match s.reads reply with
    | none => pure none
    | some bytes => do
      tick (1 + 2*bytes.size)
      lump 0 ((fun p => some p.text) <$> Clipboard.decode lim bytes)
  lump 0 (s.finish reply text)

/-- The counted `State.receive` gives what `State.receive` gives. -/
theorem State.receiveW_result {μ : Type} {lim : Limits} (s : State μ lim) (b : ByteArray) :
    (s.receiveW b).result = s.receive b := by
  rw [State.receive_steps]
  unfold State.receiveW
  refine Count.twin_bind (Transfer.decodeW_result ..) fun reply => Count.twin_tick ?_
  cases s.reads reply with
  | none => rfl
  | some bytes => exact Count.twin_tick (Count.twin_bind rfl fun _ => rfl)

private theorem payload_small {lim : Limits} {b : ByteArray} {r : Transfer.Reply} (ok : Transfer.decode lim b = .ok r) :
    r.payload.size + 32 = b.size := by
  rw [((Transfer.decode_iff ..).1 ok).1,Transfer.Reply.record_size]; omega

/-- What `State.receive` may do: three units for each byte and 25, also when it refuses. -/
theorem State.receiveW_cost {μ : Type} {lim : Limits} (s : State μ lim) (b : ByteArray) :
    (s.receiveW b).cost ≤ 3*b.size + 25 := by
  have first := (Transfer.decodeW_cost lim b).1
  unfold State.receiveW
  rw [Count.cost_bind,Transfer.decodeW_result]
  cases ok : Transfer.decode lim b with
  | error => dsimp only; omega
  | ok reply =>
    have small := payload_small ok
    dsimp only
    rw [Count.cost_bind]
    suffices ∀ x : Count (State μ lim × Option (Completion μ)), x.cost ≤ 1 + 2*b.size →
        (Transfer.decodeW lim b).cost + (6 + x.cost) ≤ 3*b.size + 25 from this _ (by
      cases found : s.reads reply with
      | none => exact Nat.zero_le _
      | some bytes =>
        have same := State.reads_payload found
        dsimp only
        rw [Count.cost_bind]
        have : (lump 0 ((fun p => some p.text) <$> Clipboard.decode lim bytes) >>= fun text =>
          lump 0 (s.finish reply text)).cost = 0 := by
          rw [Count.cost_bind]
          split <;> rfl
        dsimp only [tick]
        rw [this,same]
        omega)
    intro x small; omega

end Pasteboard
end LeanGtk.Mac
