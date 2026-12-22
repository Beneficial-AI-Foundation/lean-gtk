import LeanGtk.Graphics.Png.Decode
import Tests.Kit.Suite

/-!
# End-to-end PNG tests (Plan.md §9, task 2.12b3)

The fixture PNGs below were constructed independently with Python's struct.pack,
zlib.compress and zlib.crc32. Each tuple contains a label, dimensions, complete PNG
and expected row-major premultiplied RGBA8. The three-pixel rows cover every legal
colour type and depth. The 5×5 indexed image uses all seven Adam7 passes and splits
the zlib header across IDAT chunks. Additional malformed files use the toolkit's
chunk framing so that the decoder reaches the particular failure under test.
-/

namespace Tests.Graphics.PngDecode

open LeanGtk LeanGtk.Png

private def hex (s : String) : ByteArray :=
  let digit := fun (c : Char) => if c ≤ '9' then c.toNat - 48 else c.toNat - 87
  pairs s.toList .empty digit
where
  pairs : List Char → ByteArray → (Char → Nat) → ByteArray
    | a :: b :: cs, out, d => pairs cs (out.push (16 * d a + d b).toUInt8) d
    | _, out, _ => out

private def fixtures : List (String × Nat × Nat × String × String) := [
  ("type 0 depth 1", 3, 1,
    "89504e470d0a1a0a0000000d4948445200000003000000010100000000339b29190000000274524e5300007693cd380000000a49444154789c6350000000220021e3ef670b0000000049454e44ae426082",
    "0000000000000000ffffffff"),
  ("type 0 depth 2", 3, 1,
    "89504e470d0a1a0a0000000d4948445200000003000000010200000000743b53c90000000274524e5300010194fdae0000000a49444154789c63900100001e001de6b04b560000000049454e44ae426082",
    "000000ff00000000ffffffff"),
  ("type 0 depth 4", 3, 1,
    "89504e470d0a1a0a0000000d4948445200000003000000010400000000fb7ba6690000000274524e530007e8f7589b0000000b49444154789c6360ff0000010100f8de74c5050000000049454e44ae426082",
    "000000ff00000000ffffffff"),
  ("type 0 depth 8", 3, 1,
    "89504e470d0a1a0a0000000d49484452000000030000000108000000003e8b4b680000000274524e53007fb629a1950000000c49444154789c6360a8ff0f000201017fb5e6b7cd0000000049454e44ae426082",
    "000000ff00000000ffffffff"),
  ("type 0 depth 16", 3, 1,
    "89504e470d0a1a0a0000000d49484452000000030000000110000000006e1b972b0000000274524e537ffff336478c0000000f49444154789c636060a8ffffff3f0007fd037d647314380000000049454e44ae426082",
    "000000ff00000000ffffffff"),
  ("type 2 depth 8", 3, 1,
    "89504e470d0a1a0a0000000d4948445200000003000000010802000000948283e30000000674524e53007f007f007f8a33334f0000001249444154789c63606060a8afafffffef2f000d7104784e1da1680000000049454e44ae426082",
    "000000ff00000000fffefdff"),
  ("type 2 depth 16", 3, 1,
    "89504e470d0a1a0a0000000d4948445200000003000000011002000000c4125fa00000000674524e537fff7fff7fff56d7719a0000001449444154789c63600083faff200804fffeff05003ec00a7230decbe20000000049454e44ae426082",
    "000000ff00000000ffffffff"),
  ("type 3 depth 1", 3, 1,
    "89504e470d0a1a0a0000000d4948445200000003000000010103000000212e86f700000006504c5445fa2841007d402f3a9e060000000174524e5380ad5e5b460000000a49444154789c6358000000a200a1dc8db1cc0000000049454e44ae426082",
    "007d40ff7d142180007d40ff"),
  ("type 3 depth 2", 3, 1,
    "89504e470d0a1a0a0000000d4948445200000003000000010203000000668efc2700000006504c5445fa2841007d402f3a9e060000000174524e5380ad5e5b460000000a49444154789c6370010000460045e20f4b8f0000000049454e44ae426082",
    "007d40ff7d142180007d40ff"),
  ("type 3 depth 4", 3, 1,
    "89504e470d0a1a0a0000000d4948445200000003000000010403000000e9ce098700000006504c5445fa2841007d402f3a9e060000000174524e5380ad5e5b460000000b49444154789c631010000000330021e790be800000000049454e44ae426082",
    "007d40ff7d142180007d40ff"),
  ("type 3 depth 8", 3, 1,
    "89504e470d0a1a0a0000000d49484452000000030000000108030000002c3ee48600000006504c5445fa2841007d402f3a9e060000000174524e5380ad5e5b460000000c49444154789c636064600400000800030ed8ecf10000000049454e44ae426082",
    "007d40ff7d142180007d40ff"),
  ("type 4 depth 8", 3, 1,
    "89504e470d0a1a0a0000000d4948445200000003000000010804000000b1e9dc3f0000000f49444154789c636060a8afffff0f00067c02fcc9b4c6c60000000049454e44ae426082",
    "000000003f3f3f7ffefefefe"),
  ("type 4 depth 16", 3, 1,
    "89504e470d0a1a0a0000000d4948445200000003000000011004000000e179007c0000001249444154789c63600082fafff5ff81e01f001ce806f884cccdb40000000049454e44ae426082",
    "000000003f3f3f7fffffffff"),
  ("type 6 depth 8", 3, 1,
    "89504e470d0a1a0a0000000d49484452000000030000000108060000001be014b40000001249444154789c636000827a20f8ffefef1f0016df05f34c1d6ec30000000049454e44ae426082",
    "000000003f3f3f7ffcfbfafc"),
  ("type 6 depth 16", 3, 1,
    "89504e470d0a1a0a0000000d49484452000000030000000110060000004b70c8f70000001649444154789c63608082faff100804fffefffdff07006d830deb4765a9900000000049454e44ae426082",
    "000000003f3f3f7fffffffff"),
  ("type 3 depth 1 Adam7", 5, 5,
    "89504e470d0a1a0a0000000d4948445200000005000000050103000001c0a6843000000006504c5445fa2841007d402f3a9e060000000174524e5380ad5e5b4600000001494441547876e684e600000017494441549c6368606060706060009320ba81c18361020017be0299f1e8aca10000000049454e44ae426082",
    "007d40ff7d1421807d142180007d40ff7d1421807d142180007d40ff7d1421807d142180007d40ff7d1421807d142180007d40ff7d1421807d142180007d40ff7d1421807d142180007d40ff7d1421807d142180007d40ff7d1421807d142180007d40ff")]

private def decodesTo (png : ByteArray) (w h : Nat) (rgba : ByteArray) : Bool :=
  match decode .default png with
  | .ok s => s.w == w && s.h == h && s.bytes == rgba
  | _ => false

private def wrap (stream : ByteArray) : ByteArray :=
  signature ++ chunk tIHDR (ihdrData 1 1) ++ chunk tIDAT stream ++ chunk tIEND .empty

private def run : IO Nat := do
  let mut n := 0
  for (label, w, h, png, rgba) in fixtures do
    n := n + (← expect label (decodesTo (hex png) w h (hex rgba)))
  let pixel : ByteArray := ⟨#[1,2,3,255]⟩
  let z := Deflate.zlibStored ⟨#[0,1,2,3,255]⟩
  let good := wrap z
  n := n + (← expect "IDAT bytes after checked zlib trailer ignored" <|
    decodesTo (wrap (z.push 42)) 1 1 pixel)
  for (label, png) in [
      ("trailing bytes after IEND", good.push 0),
      ("truncated IEND", good.extract 0 (good.size-1)),
      ("invalid zlib header", wrap (Buf.wr z 1 0)),
      ("missing Adler-32 byte", wrap (z.extract 0 (z.size-1))),
      ("incorrect Adler-32", wrap (Buf.wr z (z.size-1) 0)),
      ("short inflated stream", wrap (Deflate.zlibStored ⟨#[0,1,2,3]⟩)),
      ("unknown filter", wrap (Deflate.zlibStored ⟨#[5,1,2,3,255]⟩))] do
    n := n + (← expect label (!(decode .default png).isOk))
  n := n + (← expect "overlong inflated stream hits the five-byte cap" <|
    match decode .default (wrap (Deflate.zlibStored ⟨#[0,1,2,3,255,0]⟩)) with
    | .error (.limitExceeded .imageSide 6 5) => true
    | _ => false)
  let src := Image.ofFn 19 9 fun x y =>
    Rgba.ofStraight ⟨(x*13).toUInt8, (y*29).toUInt8, 211, (x + 19*y).toUInt8⟩
  for mode in [Compression.stored, Compression.fixed] do
    let .ok png := encode src mode | return n + (← expect "encode" false)
    n := n + (← expect s!"round trip {repr mode}" (decodesTo png src.w src.h src.bytes))
    n := n + (← expect "lowered image limit" <|
      match decode { Limits.default with imageSide := 18 } png with
      | .error (.limitExceeded .imageSide 19 18) => true
      | _ => false)
    n := n + (← expect "lowered surface limit" <|
      match decode { Limits.default with side := 18 } png with
      | .error (.limitExceeded .side 19 18) => true
      | _ => false)
  return n

/-- Independent PNGs, invalid inputs, bounded inflation and encoder integration. -/
def suite : Suite := ⟨"Graphics.PngDecode", run⟩

end Tests.Graphics.PngDecode
