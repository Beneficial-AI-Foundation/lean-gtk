import LeanGtk.Backend.X11.Present
import Tests.Kit.Suite

/-! # Synthetic damage uploads (Plan.md §4.10 B-8) -/

namespace Tests.X11.Present
open LeanGtk LeanGtk.X11 LeanGtk.X11.Present LeanGtk.X11.Wire

private def op : PresentOp :=
  ⟨⟨7,11,10,14⟩,.bgrx,⟨((List.range 36).map Nat.toUInt8).toArray⟩⟩

private def dst (standard : UInt16) (big : Option UInt32 := none) : Target :=
  ⟨⟨standard,big⟩,13,19,24,.bgrx⟩

private def decoded (lim : Limits) (t : Target) (cs : Array Chunk) : Bool :=
  cs.all fun c => match GraphicsRequest.decode lim t.caps c.packet with
    | .ok req => req == c.request t && c.packet.size ≤ lim.displayReply
    | _ => false

private def splits : Bool := Id.run do
  let .ok spans := encode .default (dst 8) op | return false
  let .ok bands := encode .default (dst 12) op | return false
  let .ok big := encode .default (dst 8 (some 16)) op | return false
  let lim := { Limits.default with displayReply := 28 }
  let .ok singles := encode lim (dst 10) op | return false
  return decoded .default (dst 8) spans && decoded .default (dst 12) bands &&
    decoded .default (dst 8 (some 16)) big && decoded lim (dst 10) singles &&
    (spans.map (fun c => (c.x,c.y,c.width))) ==
      #[(7,11,2),(9,11,1),(7,12,2),(9,12,1),(7,13,2),(9,13,1)] &&
    (bands.map (fun c => (c.y,c.height))) == #[(11,2),(13,1)] &&
    big.map (·.packet.size) == #[64] && singles.size == 9 &&
    #[spans,bands,big,singles].all (fun cs => collect cs == op.bytes)

private def clipped : Bool := Id.run do
  let some s := Surface.ofBytes? 2 1 ⟨#[1,2,3,4,5,6,7,8]⟩ | return false
  let d : Damage := .region (.ofRect ⟨1,-2,9,4⟩)
  let .ok cs := X11.Present.damage .default (dst 7) s d | return false
  let .ok no := X11.Present.damage .default (dst 7) s .empty | return false
  let argb := { dst 9 with depth := 32, format := PixelFormat.argb }
  let .ok full := X11.Present.damage .default argb s .full | return false
  return no.isEmpty && decoded .default (dst 7) cs && decoded .default argb full &&
    cs.map (fun c => (c.x,c.y)) == #[(1,0)] && (collect cs).data == #[7,6,5,255] &&
    (collect full).data == #[4,1,2,3,8,5,6,7]

private def refused : Bool :=
  !(encode .default (dst 6) op).isOk &&
  !(encode {Limits.default with displayReply := 27} (dst 7) op).isOk &&
  !(encode .default (dst 12) {op with format := .xrgb}).isOk &&
  !(encode .default (dst 12) {op with bytes := {}}).isOk &&
  !(encode .default (dst 7) {op with rect := ⟨32767,0,32770,3⟩}).isOk &&
  !(encode .default (dst 7) {op with rect := ⟨-32769,0,-32766,3⟩}).isOk

/-- Check negotiated splits, server byte order and range failures. -/
def suite : Suite where
  name := "x11.present"
  run := do
    let a ← expect "PutImage spans, bands and BIG" splits
    let b ← expect "clipped, empty, full and both image orders" clipped
    let c ← expect "bad caps, lengths, formats and signed origin" refused
    return a+b+c

end Tests.X11.Present
