import LeanGtk.Graphics.Png.Pixels
import Tests.Kit.Suite

/-!
# PNG scanline vectors (Plan.md §9, task 2.12b2)

Hand-written inflated streams with independently specified straight pixels. Include empty
passes, pass-local predictors, all five filters, pixel strides, packing and colour keys.
-/

namespace Tests.Graphics.PngPixels
open LeanGtk LeanGtk.Png.Pixels

private def fmt (w h ct depth : Nat) : Format :=
  { width := w, height := h, colorType := ct, bitDepth := depth }

private def gray (v : UInt8) : Straight := ⟨v,v,v,255⟩

private def pixels (f : Format) (bytes : Array UInt8) (colors : Array Straight) : Bool := Id.run do
  let .ok n := expectedSize .default f | return false
  if n != bytes.size || colors.size != f.width * f.height then return false
  let .ok s := decode .default f ⟨bytes⟩ | return false
  if s.w != f.width || s.h != f.height then return false
  for i in [:colors.size] do
    let some c := colors[i]? | return false
    let px := Rgba.ofStraight c
    for k in [:4] do
      if Buf.rd s.bytes (4*i + k) != px.chan k then return false
  return true

private def rejected (f : Format) (bytes : Array UInt8) : Bool :=
  match decode .default f ⟨bytes⟩ with
  | .error (.malformed ..) => true
  | _ => false

private def run : IO Nat := do
  let mut n := 0
  n := n + (← expect "all filters, byte wrap, average floor and Paeth" <|
    pixels (fmt 3 5 0 8) #[0,10,20,30, 1,250,5,10, 2,10,6,3, 3,8,13,0, 4,1,2,3]
      (#[10,20,30, 250,255,9, 4,5,12, 10,20,16, 11,22,19].map gray))
  n := n + (← expect "Adam7 all passes, reset Up, per-pass row history" <|
    pixels { fmt 5 5 0 8 with interlaced := true }
      #[2,1, 2,5, 2,21,25, 2,3, 2,20, 2,11,13,15, 2,2,4, 2,10,10, 2,10,10,
        2,6,7,8,9,10, 2,10,10,10,10,10]
      ((Array.range 25).map fun i => gray (i+1).toUInt8))
  n := n + (← expect "Adam7 singleton, empty passes omit their filter bytes" <|
    pixels { fmt 1 1 0 1 with interlaced := true } #[4,128] #[gray 255])
  n := n + (← expect "1-bit packed Sub with padding" <|
    pixels (fmt 9 1 0 1) #[1,85,43] (#[0,255,0,255,0,255,0,255,255].map gray))
  n := n + (← expect "2-bit gray key before expansion" <|
    pixels { fmt 4 1 0 2 with transparency := ⟨#[0,2]⟩ } #[0,27]
      #[gray 0,gray 85,⟨170,170,170,0⟩,gray 255])
  n := n + (← expect "4-bit gray, rows restart on byte boundary" <|
    pixels (fmt 1 2 0 4) #[0,0x7F,0,0x80] #[gray 119,gray 136])
  n := n + (← expect "16-bit gray key compares low bits before rounding" <|
    pixels { fmt 2 1 0 16 with transparency := ⟨#[1,0]⟩ } #[0,1,0,1,255]
      #[⟨1,1,1,0⟩,gray 2])
  n := n + (← expect "8-bit RGB stride and colour key" <|
    pixels { fmt 2 1 2 8 with transparency := ⟨#[0,1,0,2,0,3]⟩ }
      #[1,1,2,3,5,10,15] #[⟨1,2,3,0⟩,⟨6,12,18,255⟩])
  n := n + (← expect "16-bit RGB" <|
    pixels (fmt 1 1 2 16) #[0,1,1,2,2,3,3] #[⟨1,2,3,255⟩])
  let indexed := { fmt 2 1 3 1 with palette := ⟨#[200,100,50, 1,2,3]⟩, transparency := ⟨#[128]⟩ }
  for (depth, data) in [(1,#[0,64]), (2,#[0,16]), (4,#[0,1]), (8,#[0,0,1])] do
    n := n + (← expect s!"indexed {depth}, short alpha table" <|
      pixels { indexed with bitDepth := depth } data #[⟨200,100,50,128⟩,⟨1,2,3,255⟩])
  n := n + (← expect "gray alpha 8" <|
    pixels (fmt 1 1 4 8) #[0,101,127] #[⟨101,101,101,127⟩])
  n := n + (← expect "gray alpha 16" <|
    pixels (fmt 1 1 4 16) #[0,255,255,128,128] #[⟨255,255,255,128⟩])
  n := n + (← expect "RGBA8 straight to premultiplied" <|
    pixels (fmt 1 1 6 8) #[0,240,50,100,64] #[⟨240,50,100,64⟩])
  n := n + (← expect "RGBA16 Sub uses eight-byte stride" <|
    pixels (fmt 2 1 6 16) #[1,1,1,2,2,3,3,255,255, 4,4,5,5,6,6,129,129]
      #[⟨1,2,3,255⟩,⟨5,7,9,128⟩])
  n := n + (← expect "invalid palette index" <| rejected { indexed with bitDepth := 2 } #[0,32])
  n := n + (← expect "illegal bit depth" <| rejected (fmt 1 1 2 4) #[0,0,0])
  n := n + (← expect "bad filter" <| rejected (fmt 1 1 6 8) #[5,0,0,0,0])
  n := n + (← expect "truncated row" <| rejected (fmt 1 1 6 8) #[0,0,0,0])
  n := n + (← expect "extra byte" <| rejected (fmt 1 1 6 8) #[0,0,0,0,0,0])
  n := n + (← expect "image limit precedes length check" <|
    match decode { Limits.default with imageSide := 2 } (fmt 3 1 6 8) .empty with
    | .error (.limitExceeded .imageSide 3 2) => true
    | _ => false)
  n := n + (← expect "surface limit before inflation" <|
    match expectedSize { Limits.default with side := 2 } (fmt 1 3 6 8) with
    | .error (.limitExceeded .side 3 2) => true
    | _ => false)
  return n

/-- PNG colour, filter, pass and limit checks. -/
def suite : Suite := ⟨"Graphics.PngPixels", run⟩

end Tests.Graphics.PngPixels
