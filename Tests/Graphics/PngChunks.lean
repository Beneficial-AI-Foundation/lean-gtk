import LeanGtk.Graphics.Png.Chunks
import Tests.Kit.Suite

/-!
# PNG chunk parsing (Plan.md §3.4, §9, task 2.12b1)

Use independently chosen metadata and opaque IDAT payloads. Bad-order and bad-field
cases have correct CRCs to exercise the state machine beyond the framing checks.
-/

namespace Tests.Graphics.PngChunks

open LeanGtk LeanGtk.Png LeanGtk.Png.Chunks

private def hdr (ct depth : UInt8) (interlace compression filter : UInt8 := 0) : ByteArray :=
  chunk tIHDR (be32 2 ++ be32 3 ++ ⟨#[depth, ct, compression, filter, interlace]⟩)

private def finish := chunk tIEND ByteArray.empty
private def idat := chunk tIDAT ⟨#[65,66]⟩
private def plte := chunk tPLTE ⟨#[0,0,0,1,2,3]⟩
private def trns := chunk tTRNS ⟨#[42]⟩
private def misc := chunk "vpAg".toUTF8 ⟨#[77]⟩

private def file (body : ByteArray) := signature ++ body ++ finish

private def accepts (b : ByteArray) (p : Chunks → Bool) : Bool :=
  match parseChunks .default b with
  | .ok s => p s
  | _ => false

private def rejects (b : ByteArray) : Bool := !(parseChunks .default b).isOk

private def run : IO Nat := do
  let mut n := 0
  let indexed := hdr 3 1 1
  let rgb := hdr 2 8
  let gray := hdr 0 2
  let rgba := hdr 6 8
  let good := file (indexed ++ misc ++ plte ++ trns ++ idat ++
    chunk tIDAT .empty ++ chunk tIDAT ⟨#[67]⟩ ++ misc)
  n := n + (← expect "indexed Adam7, IDAT concatenation and ancillary chunks" <|
    accepts good fun s =>
      s.w == 2 && s.h == 3 && s.colorType == 3 && s.depth == 1 && s.interlace == 1 &&
      s.palette.data == #[0,0,0,1,2,3] && s.transparency.data == #[42] &&
      s.idat.data == #[65,66,67])
  n := n + (← expect "lowered image limit" <|
    match parseChunks { Limits.default with imageSide := 2 } good with
    | .error (.limitExceeded .imageSide 3 2) => true
    | _ => false)
  n := n + (← expect "every strict prefix fails" <|
    (List.range good.size).all fun i => rejects (good.extract 0 i))
  n := n + (← expect "single byte changes fail even in ignored chunks" <|
    (List.range good.size).all fun i =>
      if h : i < good.size then rejects (good.set i (good[i] ^^^ 1) h) else false)
  n := n + (← expect "gray transparency at original bit depth" <|
    accepts (file (gray ++ chunk tTRNS ⟨#[255,253]⟩ ++ idat)) fun s =>
      s.transparency.data == #[0,1])
  n := n + (← expect "RGB palette with 16-bit transparency key" <|
    accepts (file (hdr 2 16 ++ plte ++ chunk tTRNS ⟨#[1,2,3,4,5,6]⟩ ++ idat)) fun s =>
      s.transparency.data == #[1,2,3,4,5,6])
  for mode in [Compression.stored, Compression.fixed] do
    let raw : ByteArray := ⟨#[0,255,0,0,255]⟩
    n := n + (← expect s!"encoder {repr mode}" <|
      accepts (encodeWith mode 1 1 raw) fun s =>
        s.idat == compress mode raw && s.w == 1 && s.h == 1 && s.depth == 8 &&
        s.colorType == 6 && s.interlace == 0)
  for (label, b) in [
      ("trailing byte", good.push 0),
      ("no IHDR", file idat),
      ("short IHDR", file (chunk tIHDR .empty ++ idat)),
      ("IHDR not first", file (misc ++ rgba ++ idat)),
      ("two IHDR", file (rgba ++ rgb ++ idat)),
      ("oversized length", signature ++ be32 0x80000000),
      ("zero width", file (chunk tIHDR (ihdrData 0 3) ++ idat)),
      ("no IDAT", file rgba),
      ("interrupted IDAT", file (rgba ++ idat ++ misc ++ idat)),
      ("nonempty IEND", signature ++ rgba ++ idat ++ chunk tIEND ⟨#[0]⟩),
      ("missing PLTE", file (indexed ++ idat)),
      ("duplicate PLTE", file (indexed ++ plte ++ plte ++ idat)),
      ("late PLTE", file (rgba ++ idat ++ plte)),
      ("gray PLTE", file (gray ++ plte ++ idat)),
      ("empty PLTE", file (rgb ++ chunk tPLTE .empty ++ idat)),
      ("incomplete PLTE", file (rgb ++ chunk tPLTE ⟨#[1,2]⟩ ++ idat)),
      ("oversized PLTE", file (indexed ++ chunk tPLTE ⟨#[1,2,3,4,5,6,7,8,9]⟩ ++ idat)),
      ("early tRNS", file (indexed ++ trns ++ plte ++ idat)),
      ("late tRNS", file (indexed ++ plte ++ idat ++ trns)),
      ("duplicate tRNS", file (indexed ++ plte ++ trns ++ trns ++ idat)),
      ("tRNS beyond PLTE", file (indexed ++ plte ++ chunk tTRNS ⟨#[0,1,2]⟩ ++ idat)),
      ("RGBA tRNS", file (rgba ++ trns ++ idat)),
      ("short gray tRNS", file (gray ++ trns ++ idat)),
      ("short RGB tRNS", file (rgb ++ trns ++ idat)),
      ("unknown critical", file (rgba ++ chunk "ABCD".toUTF8 .empty ++ idat)),
      ("reserved bit", file (rgba ++ chunk "abcd".toUTF8 .empty ++ idat)),
      ("nonletter", file (rgba ++ chunk "abC0".toUTF8 .empty ++ idat))] do
    n := n + (← expect label (rejects b))
  for h in [hdr 1 8, hdr 0 3, hdr 2 4, hdr 3 16, hdr 4 1, hdr 6 2,
            hdr 6 8 2, hdr 6 8 0 1, hdr 6 8 0 0 1] do
    n := n + (← expect "illegal IHDR fields" (rejects (file (h ++ idat))))
  return n

/-- Checks for PNG framing, order, metadata and IDAT collection. -/
def suite : Suite := ⟨"PNG chunks", run⟩

end Tests.Graphics.PngChunks
