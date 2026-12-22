import LeanGtk.Widgets.Button
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers

/-! # Client-side window controls (Plan.md §3.4, §4.10 B-9, §5.5)

Build from the current logical client size and confirmed compositor state.
Until server decorations are negotiated the client owns its title bar. Map
close through the application's usual close policy. Enable other buttons
only when the host can submit the corresponding requests. Never infer a
successful maximize from sending a request. See stable/xdg-shell and
unstable/xdg-decoration in wayland-protocols.

Use `view` as the top-level window tree. Place any full-screen identity strip
inside the content with WindowChrome. For native interactive move, test the
initial press against `dragRegion` in the presented layout direction and
retain the seat and serial in the host. A tap on release is too late.
-/

namespace LeanGtk

/-- The current presentation and actions supported by the window host. -/
structure WindowControls where
  size : Size
  serverDecorated : Bool := false
  fullscreen : Bool := false
  maximized : Bool := false
  canMinimize : Bool := false
  canMaximize : Bool := false
  deriving DecidableEq, Repr

namespace WindowControls
variable {μ : Type}

/-- Restore requests an end to maximization. Minimization is one-way. -/
inductive Action where
  | minimize | maximize | restore | close
  deriving DecidableEq, Repr

private def width (w : WindowControls) := max 0 w.size.w

private def height (w : WindowControls) := max 0 w.size.h

private def top (w : WindowControls) : Len :=
  if w.serverDecorated || w.fullscreen || w.width == 0 then 0 else min 32 w.height

/-- The client content viewport. Pass its size to nested overlays. -/
def body (w : WindowControls) : Rect := ⟨0,w.top,w.width,w.height⟩

/-- Leading to trailing order. On narrow windows preserve close first,
then maximize/restore. Omitted actions leave no invisible focus targets. -/
def actions (w : WindowControls) : List Action := Id.run do
  if w.top == 0 then return []
  let zoom := w.canMaximize && decide (64 ≤ w.width)
  let shrink := w.canMinimize && decide ((if zoom then 96 else 64) ≤ w.width)
  return (if shrink then [.minimize] else []) ++
    (if zoom then [if w.maximized then .restore else .maximize] else []) ++ [.close]

/-- Server-decorated and full-screen windows have no client controls. -/
theorem actions_hidden (w : WindowControls)
    (h : w.serverDecorated = true ∨ w.fullscreen = true) : w.actions = [] := by
  rcases h with h | h <;> simp [actions,top,h]

private def titleWidth (w : WindowControls) : Len :=
  max 0 (w.width - Len.ofPx (32 * w.actions.length))

/-- The title area excludes the entire button row, including gaps. -/
def dragRegion (w : WindowControls) (direction : LayoutDirection) : Rect :=
  if direction == .rtl then ⟨w.width - w.titleWidth,0,w.width,w.top⟩
  else ⟨0,0,w.titleWidth,w.top⟩

/-- A document press cannot also start a title-bar move. -/
theorem separate (w : WindowControls) (direction : LayoutDirection) (p : Point) :
    ¬ ((w.dragRegion direction).contains p ∧ w.body.contains p) := by
  unfold dragRegion
  split <;> exact fun h => Int.not_lt.mpr h.2.2.2.1 h.1.2.2.2

private def button (a : Action) (send : Action → μ) : View μ :=
  let (symbol,label,key) : Symbol × String × String := match a with
    | .minimize => (.minus,"Minimize window","minimize")
    | .maximize => (.square,"Maximize window","zoom")
    | .restore => (.copy,"Restore window","zoom")
    | .close => (.x,"Close window","close")
  let icon := (IconButton symbol label (send a)).buttonStyle .plain
  (icon.frame (width := some 32) (height := some 32)).clipped |>.id key

/-- Title and named vector buttons. The same keyed zoom slot retains focus
when the compositor changes between maximized and normal configurations. -/
def bar (w : WindowControls) (title : String) (send : Action → μ) : ViewM μ PUnit := do
  if w.top != 0 then
    let caption := (Text (Field.singleLine title)).font .headline |>.insets {leading := 8}
    let row := HStack (spacing := 0) do
      if w.titleWidth > 0 then
        (caption.frame (width := some w.titleWidth) (height := some w.top)
          (alignment := {horizontal := .leading})).clipped |>.id "title"
      for action in w.actions do button action send
    (row.frame (width := some w.width) (height := some w.top)).clipped |>.background .surface

/-- Compose the clipped content and title bar under tight window constraints.
Keep the content's identity and clipping structure through mode changes. -/
def view (w : WindowControls) (title : String) (send : Action → μ)
    (content : ViewM μ PUnit) : View μ :=
  let page := content.frame (width := some w.width) (height := some w.body.height)
    (alignment := {horizontal := .leading,vertical := .top})
  (ZStack (alignment := {horizontal := .leading,vertical := .top}) do
    page.clipped |>.insets {top := w.top} |>.id "content"
    if w.top != 0 then (w.bar title send).id "controls")
    |>.clipped

end WindowControls
end LeanGtk
