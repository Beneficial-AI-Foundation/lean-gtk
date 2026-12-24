import LeanGtk.Tree.Fast.LazyFonts
import LeanGtk.Style.Fast.LazyIcon
import LeanGtk.Widgets.Icon
import Tests.Kit.Suite

/-! # Real font and icon resources queried in different orders (Plan.md §8.4 P-3) -/

namespace Tests.Text.LazyFace
open LeanGtk LeanGtk.Driver

private def reads (bytes : ByteArray) : Bool := Id.run do
  let file := LeanGtk.LazyFace.load .default bytes
  let .ok ⟨d,slots⟩ := file.opened.get | return false
  let .ok cmap := slots.cmap.get | return false
  let some gid := cmap.glyphOfUnicode 'A'.toNat | return false
  let .ok metrics := slots.metrics.get | return false
  let .ok names := slots.names.get | return false
  let .ok post := slots.post.get | return false
  let handle := file.face
  let .ok f := handle.get | return false
  let .ok repeated := handle.get | return false
  let .ok other := (file.face "DFLT").get | return false
  let .ok direct := Face.parse .default bytes | return false
  return d.numGlyphs == direct.numGlyphs && f.script == "latn" && other.script == "DFLT" &&
    repeated.glyphOfUnicode 'A'.toNat == some gid &&
    metrics.advanceOfGlyph gid == direct.advanceOfGlyph gid &&
    post.glyphName? gid == direct.tables.post.glyphName? gid &&
    names.postScriptName.isSome && names.postScriptName == direct.tables.names.postScriptName

private def corruption (bytes : ByteArray) : Bool := Id.run do
  let .ok d := Sfnt.parseAt .default bytes 0 | return false
  let some name := Sfnt.findTable bytes d.records (Sfnt.tagOf "name") | return false
  if h : name.offset < bytes.size then
    let bad := bytes.set name.offset 255 h
    let file := LeanGtk.LazyFace.load .default bad
    let .ok ⟨_,slots⟩ := file.opened.get | return false
    let .ok _ := slots.metrics.get | return false
    let .error e := slots.names.get | return false
    let .ok _ := slots.cmap.get | return false
    let .error direct := Face.parse .default bad | return false
    let handle := file.face
    let .error err := handle.get | return false
    let .error again := handle.get | return false
    let .error (.invalidArgument _) := (file.face "bad").get | return false
    return e == direct && err == direct && again == direct
  return false

private def limits (bytes : ByteArray) : Bool := Id.run do
  let lim := { Limits.default with fontBytes := 3 }
  let file := LeanGtk.LazyFace.load lim bytes
  let .error (.limitExceeded .fontBytes n 3) := file.opened.get | return false
  let .error (.limitExceeded .fontBytes m 3) := (file.face "latn").get | return false
  let .error (.invalidArgument _) := (file.face "éaa").get | return false
  let .error _ := (LeanGtk.LazyFace.load .default (bytes.extract 0 16)).tables.get | return false
  return n == bytes.size && m == n

private def bankTest (source : FontAsset → ByteArray) : Bool := Id.run do
  let bank := LazyFonts.create .default source
  let .ok caption := bank.lookup .caption | return false
  let .ok strong := bank.lookup .title | return false
  let .ok body := bank.lookup .body | return false
  let .ok fonts := bank.layout | return false
  unless body.tables.directory.bytes == caption.tables.directory.bytes &&
      strong.tables.directory.bytes == (fonts.face .headline).primary.tables.directory.bytes &&
      (fonts.face .monospaced).primary.tables.directory.bytes == source .jetBrainsMono do
    return false
  for id in FontAsset.all do
    let .ok face := (bank.slot id).get | return false
    if face.tables.directory.bytes != source id then return false
  let broken := fun id => if id == FontAsset.jetBrainsMono then ByteArray.empty else source id
  let failing := LazyFonts.create .default broken
  let .ok _ := failing.lookup .body | return false
  let .error e := failing.layout | return false
  let .error direct := bundledFonts broken | return false
  return e == direct

private def icons : Bool := Id.run do
  let empty := LazyIcon.create ⟨2,0,2,4⟩
  let .container [] := empty.draw .plus .transparent | return false
  let box : IRect := ⟨-3,5,26,18⟩
  let sheet := LazyIcon.create box
  for ink in [Rgba.ofRgb 235 68 30, Rgba.ofRgb 12 40 128] do
    for symbol in Symbol.all do
      let .stroke p s (.solid c) := sheet.draw symbol ink | return false
      let .stroke q t (.solid d) := symbol.draw box ink | return false
      unless p == q && s == t && c == d do return false
  return true

/-- Exercise single-table requests, full validation, linked assets and recolored icons. -/
def suite : Suite where
  name := "text.lazyFace"
  run := do
    let mut data := #[]
    for id in FontAsset.all do
      data := data.push (← IO.FS.readBinFile ("assets/fonts/" ++ id.fileName))
    let source := fun (id : FontAsset) => data[id.ctorIdx]?.getD ByteArray.empty
    let body := source .interRegular
    let mut n ← expect "all four slots, repeated face and second script" (reads body)
    n := n + (← expect "independent table failure and script validation priority" (corruption body))
    n := n + (← expect "byte limits and truncated directory" (limits body))
    n := n + (← expect "six assets, style aliases and mandatory startup validation" (bankTest source))
    return n + (← expect "all symbol paths at two inks and an empty frame" icons)

end Tests.Text.LazyFace
