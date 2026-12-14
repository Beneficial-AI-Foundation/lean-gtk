import Lean
import LeanGtk.Tree.Paint
import LeanGtk.Tree.Keyed
import LeanGtk.View.Stateful
import LeanGtk.Graphics.Png.Encode

/-! # Headless view previews (Plan.md §5.9)

`#preview counterView { count := 3, name := "Ada" }` renders a closed view in
the infoview. No input events are dispatched. Lean resolves the package sources to find
the same pinned faces as the native toolkit, including in a downstream project.
-/

namespace LeanGtk.Preview

private def loadFace (dir : System.FilePath) (name : String) : IO (Face .default) := do
  let bytes ← IO.FS.readBinFile (dir / name)
  match Face.parse .default bytes with
  | .ok f => return f
  | .error e => throw (IO.userError s!"{name} {e}")

-- A batch Lake build sets LEAN_PATH but may omit LEAN_SRC_PATH. In that case
-- find the package owning the compiled module under .lake/build/lib/lean.
private def fontDir : IO System.FilePath := do
  let source ← Lean.getSrcSearchPath
  if let some path ← source.findWithExt "lean" `LeanGtk.Tree.Paint then
    if let some root := path.parent.bind (·.parent.bind (·.parent)) then
      return root / "assets" / "fonts"
  let obj ← Lean.findOLean `LeanGtk.Tree.Paint
  let mut path := obj
  for _ in [:7] do
    let some parent := path.parent | break
    path := parent
  return path / "assets" / "fonts"

/-- Load the package's fonts in the interpreter, without requiring the native asset object. -/
def loadFonts : IO (LayoutFonts .default) := do
  let dir ← fontDir
  let body ← loadFace dir "Inter-Regular.ttf"
  let bold ← loadFace dir "Inter-SemiBold.ttf"
  let mono ← loadFace dir "JetBrainsMono-Regular.ttf"
  return { face := fun
    | .monospaced => ⟨mono, #[body]⟩
    | .headline | .title => ⟨bold, #[mono]⟩
    | _ => ⟨body, #[mono]⟩ }

/-- Resolve the initial view, including the suspended bodies of local state blocks. -/
class Initial (μ : Type) where
  retain : View μ → Result (Retained μ)

private def plain {μ : Type} (v : View μ) : Result (Retained μ) := do
  return (← Keyed.checked .default none v.one).tree

instance (priority := low) {μ : Type} : Initial μ := ⟨plain⟩

instance {μ : Type} : Initial (LocalMsg μ) :=
  ⟨fun v => LocalState.render .default none v Keyed.resolve⟩

-- A bare label has no handlers from which to infer a message type.
@[default_instance] instance : Initial Unit := ⟨plain⟩

/-- Lay out at natural size within a 640 × 480 viewport with an eight-pixel surround. -/
def surface {μ : Type} [Initial μ] (fonts : LayoutFonts .default) (view : View μ) : Result Surface := do
  let retained ← Initial.retain view
  let tree ← retained.toLayout fonts
  let out ← tree.place (.loose ⟨640,480⟩) ⟨8,8⟩
  let painted ← out.root.paint
  let w := (Scale.one.edge out.root.box.w).toNat + 16
  let h := (Scale.one.edge out.root.box.h).toNat + 16
  let dst ← Surface.new .default w h
  let dark := (← out.root.env.read .colorScheme) == .dark
  let bg := if dark then Rgba.ofRgb 20 23 29 else Rgba.ofRgb 255 255 255
  return painted.render (.ofRect dst.bounds) (dst.fillRect dst.bounds bg)

/-- The exact bytes used by the infoview, also available for headless checks. -/
def png {μ : Type} [Initial μ] (fonts : LayoutFonts .default) (view : View μ) : Result ByteArray := do
  Png.encode (← surface fonts view)

private def digit (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n)
  else if n < 52 then Char.ofNat (97 + n - 26)
  else if n < 62 then Char.ofNat (48 + n - 52)
  else if n == 62 then '+' else '/'

/-- Encode a PNG as an inline URL so the widget needs no server or temporary files. -/
def dataUrl (bytes : ByteArray) : String := Id.run do
  let mut url := "data:image/png;base64,"
  for i in [0:bytes.size:3] do
    let a := (bytes[i]?.getD 0).toNat
    let b := (bytes[i+1]?.getD 0).toNat
    let c := (bytes[i+2]?.getD 0).toNat
    url := url.push (digit (a / 4))
    url := url.push (digit (a % 4 * 16 + b / 16))
    url := url.push (if i + 1 < bytes.size then digit (b % 16 * 4 + c / 64) else '=')
    url := url.push (if i + 2 < bytes.size then digit (c % 64) else '=')
  return url

/-- The infoview supplies React. Only the generated image URL is passed as data. -/
@[widget_module] def widget : Lean.Widget.Module where
  javascript := "
    import * as React from 'react'
    export default function Preview({src}) {
      return React.createElement('img', {src, alt: 'LeanGtk preview',
        style: {maxWidth: '100%', height: 'auto', display: 'block'}})
    }"

/-- Send an inline widget and a text fallback for terminal and CI elaboration. -/
def present {μ : Type} [Initial μ] (view : View μ) : Lean.Elab.TermElabM Unit := do
  let fonts ← loadFonts
  match png fonts view with
  | .error e => Lean.throwError m!"preview failed, {toString e}"
  | .ok bytes =>
    let props := Lean.Json.mkObj [("src", .str (dataUrl bytes))]
    let wi ← Lean.Widget.WidgetInstance.ofHash widget.javascriptHash.val (pure props)
    Lean.logInfo (.ofWidget wi m!"LeanGtk preview ({bytes.size} PNG bytes)")

/-- Render a closed view to a PNG in Lean's infoview. -/
macro "#preview " view:term : command => `(run_elab LeanGtk.Preview.present $view)

end LeanGtk.Preview
