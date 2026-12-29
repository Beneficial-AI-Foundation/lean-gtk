import LeanGtk.Backend.Mac.Ax
import LeanGtk.Backend.Mac.PasteboardWork

/-! # Work of the reader of accessibility actions (Plan.md §4.7, §4.10 B-1, review/PLAN.md §8d; docs/readers-mac.md)

The reader of `Ax` with charges in it, in the units of `PasteboardWork`. -/

namespace LeanGtk.Mac.Ax
open Bytes A11y
open LeanGtk.Wayland (Count)
open LeanGtk.Wayland.Count (tick lump Pays)

/-- `readWord` with charges. -/
def readWordW (r : Reader) : Count (UInt64 × Reader) := do
  let (lo,r) ← lump 1 r.u32le
  let (hi,r) ← lump 1 r.u32le
  return (lo.toUInt64 ||| (hi.toUInt64 <<< 32),r)

/-- `text` with charges: the limit, and one look at each byte for NUL. -/
def textW (lim : Limits) (s : String) : Count Unit := do
  lump 2 (check lim .paragraphBytes s.utf8ByteSize)
  tick s.utf8ByteSize
  if s.contains '\x00' then throw (.protocol "AppKit AX" "embedded NUL")

/-- `Request.decode` with charges. A value is charged when it is copied, for its encoding and for NUL. -/
def Request.decodeW (lim : Limits) (b : ByteArray) : Count Request := do
  lump 2 (check lim .displayReply b.size)
  let r := Reader.ofBytes b "AppKit AX"
  let (magic,r) ← lump 1 r.u32le
  tick 1
  if magic != 0x3141414c then throw (.protocol "AppKit AX" "action header")
  let (kind,r) ← lump 1 r.u32le
  let (revision,r) ← readWordW r
  let (handle,r) ← readWordW r
  tick 2
  if revision == 0 || handle == 0 then throw (.protocol "AppKit AX" "zero identifier")
  let (action,r) ← match kind with
    | 1 => pure (Action.activate,r) | 2 => pure (.focus,r)
    | 4 => do
      let (n,r) ← lump 1 r.u32le
      lump 2 (check lim .paragraphBytes n.toNat)
      let (bytes,r) ← lump 1 (r.bytesN n.toNat)
      tick (2*n.toNat)
      let some v := String.fromUTF8? bytes | throw (.protocol "AppKit AX" "invalid UTF-8")
      textW lim v
      pure (.setValue v,r)
    | 8 => pure (.increment,r) | 16 => pure (.decrement,r)
    | 32 => pure (.minimum,r) | 64 => pure (.maximum,r)
    | 128 => pure (.pageUp,r) | 256 => pure (.pageDown,r)
    | 512 | 1024 => do
      let (x,r) ← lump 1 r.i32le
      let (y,r) ← lump 1 r.i32le
      let p : Point := ⟨⟨x.toInt⟩,⟨y.toInt⟩⟩
      lump 2 (position lim p)
      pure (if kind == 512 then .point p else .wheel p,r)
    | _ => throw (.protocol "AppKit AX" "unknown action")
  lump 1 (discard r.expectEnd)
  return ⟨revision,handle,action⟩

/-- The counted `readWord` gives what `readWord` gives. -/
theorem readWordW_result (r : Reader) : (readWordW r).result = readWord r :=
  Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => rfl

/-- The counted `text` gives what `text` gives. -/
theorem textW_result (lim : Limits) (s : String) : (textW lim s).result = text lim s :=
  Count.twin_bind rfl fun _ => Count.twin_tick (Count.twin_ite (fun _ => rfl) fun _ => rfl)

/-- The counted `Request.decode` gives what `Request.decode` gives. -/
theorem Request.decodeW_result (lim : Limits) (b : ByteArray) :
    (Request.decodeW lim b).result = Request.decode lim b := by
  unfold Request.decodeW Request.decode
  refine Count.twin_bind rfl fun _ => Count.twin_bind rfl fun x => Count.twin_tick <|
    Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind rfl fun y => Count.twin_bind (readWordW_result _) fun z =>
    Count.twin_bind (readWordW_result _) fun w => Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => ?_
  obtain ⟨kind,r⟩ := y
  dsimp only
  split
  case h_12 =>
    split
    case h_12 => rfl
    all_goals simp_all
  case h_3 =>
    refine Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_bind rfl fun got => Count.twin_tick ?_
    obtain ⟨bytes,r⟩ := got
    dsimp only
    cases String.fromUTF8? bytes with
    | none => rfl
    | some v => exact Count.twin_bind (textW_result ..) fun _ =>
      Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => rfl
  all_goals first
    | exact Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => rfl
    | exact Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ =>
        Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => rfl

private theorem readWordW_pays {β : Type} {f : UInt64 × Reader → Count β} {r : Reader} {n : Nat} {good : β → Prop}
    {left : β → Nat} (fits : 2 ≤ n) (rest : ∀ a, readWord r = .ok a → Pays (f a) (n-2) good left) :
    Pays (readWordW r >>= f) n good left :=
  Transfer.read64W_pays fits rest

private theorem text_size {bytes : ByteArray} {v : String} (h : String.fromUTF8? bytes = some v) :
    v.utf8ByteSize = bytes.size := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; rfl
  · contradiction

/-- What `Request.decode` may do: an action above a limit is refused after two units, and any other costs three units
for each byte and 16. -/
theorem Request.decodeW_cost (lim : Limits) (b : ByteArray) :
    (Request.decodeW lim b).cost ≤ 3*b.size + 16 ∧
    (b.size > lim.displayReply ∨ b.size > Limits.default.displayReply → (Request.decodeW lim b).cost = 2) := by
  constructor
  · suffices Pays (Request.decodeW lim b) (3*b.size + 16) (fun _ => True) (fun _ => 0) from this.1
    unfold Request.decodeW
    refine Work.next (by omega) fun _ _ => Work.next (by omega) fun x magic => Pays.tick (by omega) <|
      Pays.ite (fun _ => Pays.throw) fun _ => Work.next (by omega) fun y kind => ?_
    have h₁ := (Reader.u32le_step magic).remaining
    have h₂ := (Reader.u32le_step kind).remaining
    have start : (Reader.ofBytes b "AppKit AX").remaining = b.size := rfl
    refine readWordW_pays ?_ fun z revision => ?_
    · omega
    refine readWordW_pays ?_ fun w handle => ?_
    · omega
    have h₃ := Transfer.read64_rest revision
    have h₄ := Transfer.read64_rest handle
    refine Pays.tick (by omega) (Pays.ite (fun _ => Pays.throw) fun _ => ?_)
    split
    case h_12 => exact Pays.throw
    case h_3 =>
      refine Work.next (by omega) fun n length => Work.next (by omega) fun _ _ => Work.next (by omega) fun got copy => ?_
      have h₅ := (Reader.u32le_step length).remaining
      have h₆ := (Reader.bytesN_step copy).remaining
      have size := (Reader.bytesN_ok copy).1
      refine Pays.tick (by omega) ?_
      dsimp only
      split
      · rename_i v utf
        have same := text_size utf
        refine Pays.bind (good := fun _ => True) (left := fun _ => 1) ?_ fun _ _ _ =>
          Work.next (by omega) fun _ _ => Work.next (by omega) fun _ _ => Pays.pure trivial (Nat.zero_le _)
        unfold textW
        refine Work.next (by omega) fun _ _ => Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ =>
          Pays.pure trivial (by omega)
      · exact Pays.throw
    all_goals first
      | exact Work.next (by omega) fun _ _ => Work.next (by omega) fun _ _ => Pays.pure trivial (Nat.zero_le _)
      | exact Work.next (by omega) fun _ _ => Work.next (by omega) fun _ _ => Work.next (by omega) fun _ _ =>
          Work.next (by omega) fun _ _ => Work.next (by omega) fun _ _ => Pays.pure trivial (Nat.zero_le _)
  · intro large
    unfold Request.decodeW
    rw [Count.cost_bind,Count.result_lump]
    cases ok : check lim .displayReply b.size with
    | error => rfl
    | ok =>
      have : b.size ≤ lim.displayReply ∧ b.size ≤ Limits.default.displayReply := Transfer.check_ok.mp ok
      omega

end LeanGtk.Mac.Ax
