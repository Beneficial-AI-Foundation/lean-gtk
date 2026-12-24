import LeanGtk.Spec.Correctness.X11PresentExt
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Present extension packets and hostile completion events (Plan.md §4.10 B-1, B-2, B-6) -/

namespace Tests.X11.PresentExt
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.X11.PresentExt

private def ext : Extension := ⟨148⟩
private def caps : Request.Caps := ⟨4096,none⟩
private def lim : Limits := .default
private def ticker : Ticker := ⟨ext,0x200009,0x200001⟩

@[noinline] private def wide : UInt64 := 0x0102030405060708

private def requests : Bool := Id.run do
  let cases : List (Operation × Array UInt8) := [
    (.queryVersion,#[148,0,3,0,1,0,0,0,0,0,0,0]),
    (ticker.select true,#[148,3,4,0,9,0,32,0,1,0,32,0,2,0,0,0]),
    (ticker.select false,#[148,3,4,0,9,0,32,0,1,0,32,0,0,0,0,0]),
    (ticker.request 7,#[148,2,10,0,1,0,32,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0]),
    (.notify ⟨1,2,wide,0,0⟩,#[148,2,10,0,1,0,0,0,2,0,0,0,0,0,0,0,8,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0])]
  for (op,bytes) in cases do
    let .ok b := op.encode lim caps ext | return false
    if b.data != bytes then return false
    if (Operation.decode lim caps ext b).toOption != some op then return false
    for i in [:b.size] do
      if (Operation.decode lim caps ext (b.extract 0 i)).isOk then return false
    if (Operation.decode lim caps ext (b ++ Request.zeros 4)).isOk then return false
  -- The unused word must be zero, and the mask must be one that we send.
  let .ok b := (ticker.request 7).encode lim caps ext | return false
  let .ok m := (ticker.select true).encode lim caps ext | return false
  let bad : List Operation := [.select 0 1 true,.select 1 0 true,.notify {window := 0,serial := 1},
    .notify ⟨1,1,0,0,1⟩,.notify ⟨1,1,0,3,3⟩,.notify ⟨1,1,0,wide,wide⟩]
  return bad.all (fun op => !(op.encode lim caps ext).isOk) &&
    !(Operation.decode lim caps ext (b.set! 12 1)).isOk &&
    !(Operation.decode lim caps ext (m.set! 12 3)).isOk && !((ticker.request 1).encode lim caps ⟨9⟩).isOk

private def discovery : Bool :=
  (discover (.extension true 148 0 0)).toOption == some (some ext) &&
  (discover (.extension false 0 0 0)).toOption == some none &&
  !(discover (.extension true 127 0 0)).isOk && !(discover (.atom 1)).isOk &&
  query.fields.data == "Present".toUTF8

private def replies : Bool := Id.run do
  let v : Version := ⟨1,4⟩
  let b := (((Writer.empty 32).u8 1).u8 0 |>.u16le 7 |>.u32le 0).bytes ++ v.body.bytes
  let read := fun n b => (Packet.exactBuffer (readVersion lim n) b).toOption
  if b.size != 32 || read 7 b != some v || !v.supported || (Version.mk 2 0).supported then return false
  for i in [:32] do
    if (read 7 (b.extract 0 i)).isSome then return false
  return (read 8 b).isNone && (read 7 (b.push 0)).isNone && (read 7 (b.set! 0 0)).isNone &&
    (read 7 (b.set! 4 1 ++ Request.zeros 4)).isNone &&
    (Packet.exactBuffer (readVersion {lim with displayReply := 31} 7) b).toOption.isNone

/-- A whole generic event as the server writes it. -/
private def packet (c : Complete) (words : UInt32 := 2) : ByteArray :=
  ((((Writer.empty 10).u8 35).u8 ext.opcode |>.u16le 9 |>.u32le words).u16le 1).bytes ++ c.body

private def recognise (b : ByteArray) : Option Complete :=
  (ServerEvent.decode lim b).toOption.bind (complete? ext)

private def heard (b : ByteArray) : Option Vsync.Notice :=
  (ServerEvent.decode lim b).toOption.bind ticker.notice?

private def events : Bool := Id.run do
  let c : Complete := ⟨1,0,ticker.context,ticker.window,7,wide,wide+1⟩
  let b := packet c
  if b.size != 40 || recognise b != some c || heard b != some ⟨7,wide+1,wide⟩ then return false
  for i in [:40] do
    if (recognise (b.extract 0 i)).isSome then return false
  -- Another length, with and without the bytes for it, up to beyond the limit.
  for n in [0,1,3,4,1000] do
    if (recognise (packet c n.toUInt32)).isSome then return false
    if n > 2 && (recognise (packet c n.toUInt32 ++ Request.zeros (4*(n-2)))).isSome then return false
  for n in [0x7fffffff,0xffffffff] do
    if (Packet.inspect lim (.ofBytes ((packet c n).extract 0 8) "X11")).isOk then return false
  -- Synthetic, a core event, another extension, another event type.
  if [(0,163),(0,34),(1,149),(8,0),(8,2),(9,1)].any fun (i,x) => (recognise (b.set! i x)).isSome then
    return false
  -- A pixmap completion, another context, another window: no answer for the clock.
  return [(10,0),(12,8),(16,2)].all fun (i,x) =>
    (recognise (b.set! i x)).isSome && (heard (b.set! i x)).isNone

/-- Every value survives, and so does every unknown mode. -/
private def roundTrip (xs : List UInt64) : Bool :=
  let at_ := fun i => xs.getD i 0
  let c : Complete := ⟨(at_ 0).toUInt8,(at_ 1).toUInt8,(at_ 2).toUInt32,(at_ 3).toUInt32,
    (at_ 4).toUInt32,at_ 5,at_ 6⟩
  let n : Notify := ⟨(at_ 2).toUInt32 ||| 1,(at_ 4).toUInt32,at_ 5,at_ 6 ||| 1,at_ 0 % (at_ 6 ||| 1)⟩
  recognise (packet c) == some c && match (Operation.notify n).encode lim caps ext with
    | .ok b => (Operation.decode lim caps ext b).toOption == some (.notify n)
    | .error _ => false

/-- Any 40 bytes give at most the completion whose bytes they are. -/
private def noise (xs : List Nat) : Bool :=
  let b := ByteArray.mk (([35,ext.opcode,0,0,2,0,0,0,1,0] ++ xs.map Nat.toUInt8).toArray)
  match recognise b with
  | none => false
  | some c => (packet c).extract 10 40 == b.extract 10 40

/-- Exact packets, refusals, truncated, oversized and foreign events. -/
def suite : Suite where
  name := "x11.presentExt"
  run := do
    let a ← expect "exact requests, truncation and invalid fields" requests
    let b ← expect "extension code and absence" discovery
    let c ← expect "version reply, truncation, wrong sequence and length" replies
    let d ← expect "completion events: truncated, oversized, synthetic and foreign" events
    let e ← Kit.checkWith "round trips" (.vector 7 .uint64) (fun _ => []) roundTrip 300
    let f ← Kit.check "arbitrary event bodies" (.vector 30 (.nat 255)) noise 300
    return a+b+c+d+e+f

end Tests.X11.PresentExt
