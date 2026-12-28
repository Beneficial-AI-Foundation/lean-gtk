import LeanGtk.Backend.X11.XkbMap
import Tests.Kit.Suite

/-! # The XKB key map: request, replies built by hand and hostile ones (Plan.md §4.10 B-1, B-2)

The rows are those of docs/requests-plan-2.md §4.2, as Xvfb with xkb-data 2.42 sends them.
-/

namespace Tests.X11.XkbMap
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.X11.XkbMap

private def lim : Limits := .default

private def record (k : Key) : ByteArray :=
  let w := (((Writer.empty 8).zeros 4).u8 k.groupInfo).u8 k.width
  (k.syms.foldl Writer.u32le (w.u16le k.syms.size.toUInt16)).bytes

/-- A reply as the server writes it: `totalTypes` is set although no types follow. -/
private def reply (first : UInt8) (keys : Array Key) : ByteArray :=
  let body := keys.foldl (fun b k => b ++ record k) .empty
  let total := keys.foldl (fun n k => n + k.syms.size) 0
  let w := ((Writer.empty 40).u8 1).u8 3 |>.u16le 3 |>.u32le (2 + body.size/4).toUInt32
  let w := (w.zeros 2).u8 8 |>.u8 255 |>.u16le 2 |>.u8 0 |>.u8 0 |>.u8 24
  let w := (w.u8 first).u16le total.toUInt16 |>.u8 keys.size.toUInt8
  (w.zeros 19).bytes ++ body

private def read (b : ByteArray) : Option SymMap := (decode lim 8 255 b).toOption

private def requests : Bool := Id.run do
  let caps : Request.Caps := ⟨4096,none⟩
  let .ok b := encode lim caps 135 | return false
  return b.data == #[135,8,7,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] &&
    !(encode lim caps 127).isOk && !(encode lim ⟨6,none⟩ 135).isOk &&
    !(encode {lim with displayReply := 27} caps 135).isOk

private def plain : Key := ⟨1,1,#[0x20]⟩
private def none' : Key := ⟨0,0,#[]⟩

/-- Key 24 (Q) between a key without layouts and one with a single level. -/
private def around (q : Key) : Option SymMap := read (reply 23 #[none',q,plain])

private def layouts : Bool := Id.run do
  let de := #[0x71,0x51,0x40,0x7d9]
  let ru := #[0x6ca,0x6ea,0,0]
  let fr := #[0x61,0x41,0xe6,0xc6]
  let us := #[0x71,0x51,0,0]
  for row in [#[de],#[de,ru],#[de,fr],#[us,de],#[us,de,ru]] do
    let q : Key := ⟨row.size.toUInt8,4,row.flatten⟩
    let some m := around q | return false
    if m != ⟨23,#[none',q,plain]⟩ then return false
    for (syms,g) in row.zipIdx do
      for level in [:4] do
        if m.symbol 24 g level != syms[level]? then return false
      if (m.symbol 24 g 4).isSome then return false
    if (m.symbol 23 0 0).isSome || (m.symbol 22 0 0).isSome || (m.symbol 26 0 0).isSome then
      return false
    -- The key for a space has one layout, which serves them all.
    if m.symbol 25 3 0 != some 0x20 || (m.symbol 25 0 1).isSome then return false
  -- Key 2 of `de,fr`: the second layout is not the first one again.
  let two : Key := ⟨2,4,#[0x32,0x22,0xb2,0xac3,0xe9,0x32,0x7e,0xac3]⟩
  let some m := read (reply 11 #[two]) | return false
  return m.symbol 11 0 2 == some 0xb2 && m.symbol 11 1 0 == some 0xe9 &&
    m.symbol 11 1 2 == some 0x7e

/-- The symbols name their layout, so that each rule shows where it went. -/
private def missing : Bool := Id.run do
  let cases : List (UInt8 × Nat × List UInt32) := [
    (0x00,1,[0,0,0,0]),(0x00,2,[0,1,0,1]),(0x00,3,[0,1,2,0]),
    (0x40,1,[0,0,0,0]),(0x40,2,[0,1,1,1]),(0x40,3,[0,1,2,2]),
    (0x80,2,[0,1,0,0]),(0x90,2,[0,1,1,1]),(0xa0,3,[0,1,2,2]),(0x90,3,[0,1,2,1]),
    -- The layout named is missing too: the first.
    (0xb0,2,[0,1,0,0]),(0xa0,2,[0,1,0,0]),
    -- Bits 4 and 5 count for the third rule only, and both bits together wrap.
    (0x30,2,[0,1,0,1]),(0x70,3,[0,1,2,2]),(0xd0,3,[0,1,2,0])]
  for (rule,n,expected) in cases do
    let syms := (Array.range n).flatMap fun g => #[0x100 + g.toUInt32,0x200 + g.toUInt32]
    let some m := around ⟨rule ||| n.toUInt8,2,syms⟩ | return false
    for level in [0,1] do
      let base : UInt32 := if level == 0 then 0x100 else 0x200
      if (List.range 4).map (m.symbol 24 · level) != expected.map (some <| base + ·) then
        return false
  -- Without layouts no rule finds one.
  return [0x00,0x40,0x80,0xf0].all fun rule =>
    ((around ⟨rule,0,#[]⟩).map fun m => (List.range 4).all fun g => (m.symbol 24 g 0).isNone)
      == some true

private def sample : ByteArray :=
  reply 23 #[none',⟨2,4,#[0x71,0x51,0x40,0x7d9,0x6ca,0x6ea,0,0]⟩,plain]

private def hostile : Bool := Id.run do
  if (read sample).isNone || sample.size != 100 then return false
  for i in [:sample.size] do
    if (read (sample.extract 0 i)).isSome then return false
  if (read (sample ++ ByteArray.mk #[0,0,0,0])).isSome then return false
  -- Each row changes one byte: tag, length, `present`, first key, symbols, keys, then in the
  -- record of key 24 (from 48) `groupInfo`, `width` and `nSyms`.
  for (i,v) in [(0,0),(0,2),(4,16),(4,18),(7,1),(12,0),(12,3),(12,6),(13,1),(17,7),(17,254),
      (18,8),(18,10),(19,1),(20,0),(20,2),(20,4),(20,255),(52,1),(52,3),(52,5),(53,3),(53,5),
      (53,255),(54,7),(54,9),(55,1)] do
    if (read (sample.set! i v)).isSome then return false
  -- Counts that agree with each other but not with the bytes that are there.
  if (read ((sample.set! 54 4).set! 53 2)).isSome then return false
  -- Five layouts of one level.
  if (around ⟨5,1,#[1,2,3,4,5]⟩).isSome || (around ⟨4,1,#[1,2,3,4]⟩).isNone then return false
  if (read (reply 8 #[])).isSome then return false
  return true

/-- The setup's range, the byte budget and bytes outside the window. -/
private def bounds : Bool := Id.run do
  let ok := fun lo hi => (decode lim lo hi sample).isOk
  if !ok 23 25 || ok 24 25 || ok 23 24 then return false
  if (decode {lim with displayReply := 99} 8 255 sample).isOk ||
      !(decode {lim with displayReply := 100} 8 255 sample).isOk then return false
  -- All keycodes to 255.
  if ((read (reply 8 (Array.replicate 248 plain))).bind (·.symbol 255 0 0)) != some 0x20 then
    return false
  let some m := read sample | return false
  let long := Reader.ofBytes (sample ++ sample) "X11"
  let .ok (_,r) := long.skip 8 | return false
  -- The body wants its window to end with the reply.
  if (replyBody lim 8 255 r).isOk then return false
  let .ok (window,_) := r.slice (sample.size - 8) | return false
  let .ok (m',s) := replyBody lim 8 255 window | return false
  return m == m' && s.pos == sample.size

/-- Rows of the plan's first table, the three rules, every truncation and lying counts. -/
def suite : Suite where
  name := "x11.xkbmap"
  run := do
    let a ← expect "XkbGetMap request bytes and limits" requests
    let b ← expect "symbols of de, de,ru, de,fr, us,de and us,de,ru" layouts
    let c ← expect "layouts that a key lacks: wrap, clamp and redirect" missing
    let d ← expect "truncated replies, lying counts and unexpected parts" hostile
    let e ← expect "setup range, byte budget and window" bounds
    return a+b+c+d+e

end Tests.X11.XkbMap
