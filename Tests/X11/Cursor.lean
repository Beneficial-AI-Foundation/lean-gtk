import LeanGtk.Backend.X11.Cursor
import LeanGtk.Backend.X11.Icon
import Tests.Kit.Suite

/-! # X11 window metadata and cursor transcripts (Plan.md §4.10 B-2, B-4, B-5) -/

namespace Tests.X11.Cursor

open LeanGtk LeanGtk.X11 LeanGtk.X11.Wire

private def screen : Setup.Screen :=
  ⟨10,11,0xffffff,0,0,320,240,100,80,1,1,12,0,false,24,
    #[⟨24,#[⟨12,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

private def info : Setup.Info :=
  ⟨1,256,15,0,{},65535,false,false,32,32,8,255,#[⟨24,32,32⟩],#[screen]⟩

private def window : Ids.Handle := ⟨256,.window,1⟩

private def atoms : Atoms.Cache .default :=
  { entries := [("_NET_WM_NAME".toUTF8,90),("UTF8_STRING".toUTF8,91),("_NET_WM_ICON".toUTF8,92)]
    entryBound := by decide
    bytesBound := by decide +kernel }

private def cursor : Bool := Id.run do
  let .ok s := Client.start .default info | return false
  let .ok (some w) := s.issue (.window (.createWindow 24 0 10 0 0 20 20 0 1 12
    (.ofList 0 []))) | return false
  let some target := w.created | return false
  let .ok (some opened) := X11.Cursor.openFont w.state | return false
  let some font := opened.created | return false
  let .ok (some made) := X11.Cursor.create opened.state font .text | return false
  let some shape := made.created | return false
  let .ok (.createGlyphCursor id source mask 152 153 0 0 0 65535 65535 65535) :=
    GraphicsRequest.decode .default s.caps made.bytes | return false
  let .ok (some closed) := X11.Cursor.closeFont made.state font | return false
  let .error _ := X11.Cursor.create closed.state font .arrow | return false
  let .ok (some set) := X11.Cursor.install closed.state target (some shape) | return false
  let .ok (.changeWindowAttributes dest attrs) :=
    WindowRequest.decode .default s.caps set.bytes | return false
  let .ok (some painted) := X11.Cursor.recolor set.state shape {red := 128} | return false
  let .ok (some off) := X11.Cursor.install painted.state target none | return false
  let .ok (some released) := X11.Cursor.free off.state shape | return false
  let .error _ := X11.Cursor.install released.state target (some shape) | return false
  return id == shape.id && source == font.id && mask == font.id &&
    target == window && dest == target.id && attrs == Values.ofList 0x4000 [id] &&
    !released.state.ids.live shape && released.state.ids.live target

private def title : Bool := Id.run do
  let .ok [.changeProperty 0 256 39 31 8 fallback,.changeProperty 0 256 90 91 8 bytes] :=
    X11.Icon.title atoms window "Aéλ" | return false
  let .error _ := X11.Icon.title atoms window (String.singleton (Char.ofNat 0)) | return false
  let .error _ := X11.Icon.title ({} : Atoms.Cache .default) window "x" | return false
  return fallback == ⟨#[65,233,63]⟩ && bytes == "Aéλ".toUTF8

private def pictures : Bool := Id.run do
  let a := Image.ofFn 1 1 (fun _ _ => Rgba.ofStraight ⟨255,0,0,128⟩)
  let b := Image.ofFn 2 1 (fun x _ => if x == 0 then .ofRgb 4 5 6 else .transparent)
  let .ok bytes := X11.Icon.encode .default #[a,b] | return false
  let expected : ByteArray :=
    ⟨#[1,0,0,0,1,0,0,0,0,0,255,128,2,0,0,0,1,0,0,0,6,5,4,255,0,0,0,0]⟩
  let small : Request.Caps := ⟨9,none⟩
  let .ok ops := X11.Icon.properties atoms window small #[a,b] | return false
  let mut joined := ByteArray.empty
  for op in ops do
    let .ok wire := op.encode .default small | return false
    let .ok (.changeProperty mode 256 92 6 32 data) :=
      WindowRequest.decode .default small wire | return false
    if mode != (if joined.isEmpty then 0 else 2) then return false
    joined := joined ++ data
  let .ok [.deleteProperty 256 92] := X11.Icon.properties atoms window small #[] | return false
  let .error _ := X11.Icon.properties atoms window ⟨6,none⟩ #[a] | return false
  let .error _ := X11.Icon.encode {Limits.default with imageSide := 1} #[b] | return false
  let .ok [_] := X11.Icon.properties atoms window ⟨6,some 14⟩ #[a,b] | return false
  return bytes == expected && joined == bytes && ops.length == 3

/-- Exercise actual client allocation, release, title fallback and chunked ARGB properties. -/
def suite : Suite where
  name := "x11.cursor"
  run := do
    let a ← expect "glyph pair, cursor installation and generation checks" cursor
    let b ← expect "Latin-1 fallback and Unicode window title" title
    let c ← expect "straight ARGB images across property boundaries" pictures
    return a+b+c

end Tests.X11.Cursor
