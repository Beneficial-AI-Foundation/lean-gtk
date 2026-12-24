import LeanGtk.Widgets.Menu

/-! # Measured toolbar with overflow (Plan.md §4.6 H-7, R-PDF-5)

Measure a MenuCommands snapshot with the presentation's fonts and environment.
Reuse the result across width changes. Build a window with Toolbar.window or
place Toolbar and Toolbar.popup separately at a measured More button. The app
owns the open binding and closes it when handling a chosen command.
-/

namespace LeanGtk
variable {μ : Type}

namespace Toolbar

/-- Cached natural sizes from the normal button measurement path. -/
structure Measured (μ : Type) where
  /-- The commands with the size of their buttons, in logical pixels. -/
  items : List (Menu.Item μ × Size)
  /-- Size of the button that opens the rest. -/
  more : Size

private def button (item : Menu.Item μ) : Node μ :=
  let n := item.node
  {n with props := {n.props with label := Button.title item.title, font := some .body
                                 accessibilityRole := some .button}}

private def moreNode (opened : Binding Bool μ) : Node μ :=
  {kind := .button,key := some .unit
   props := {label := "More",accessibilityLabel := some "More commands",font := some .body
             expanded := some opened.get,buttonStyle := some (if opened.get then .standard else .plain)}
   handlers := {onTap := some (opened.set (!opened.get))}}

/-- Prepare each label once per snapshot. The trigger uses a key outside
the command key space, so even a command called More remains distinct. -/
def measure {lim : Limits} (fonts : LayoutFonts lim) (items : List (Menu.Item μ))
    (env : Env := {}) : Result (Measured μ) := do
  let natural := fun {α : Type} (n : Node α) => do
    let t ← (build n).toLayout fonts env
    return (t.node.intrinsic t.layoutEnv).natural
  let more ← natural (moreNode ⟨false,id⟩)
  let mut rows := #[]
  for item in items do
    rows := rows.push (item,← natural (button item))
  return ⟨rows.toList,more⟩

private def total (rows : List (Menu.Item μ × Size)) : Len :=
  rows.foldl (fun n r => n + r.2.w) 0

/-- Keep the longest fitting prefix. Reserve the overflow trigger only when
some command would otherwise be clipped. In a very narrow window the
trigger remains the sole control, constrained to the available space. -/
def Measured.count (bar : Measured μ) (width : Len) : Nat := Id.run do
  if total bar.items ≤ width then return bar.items.length
  let mut used := bar.more.w
  let mut count := 0
  for (_,size) in bar.items do
    if width < used + size.w then break
    used := used + size.w
    count := count + 1
  return count

/-- Commands rendered as directly accessible buttons. -/
def Measured.visible (bar : Measured μ) (width : Len) : List (Menu.Item μ) :=
  (bar.items.take (bar.count width)).map Prod.fst

/-- Commands rendered in the overflow menu, including their shortcuts. -/
def Measured.overflow (bar : Measured μ) (width : Len) : List (Menu.Item μ) :=
  (bar.items.drop (bar.count width)).map Prod.fst

/-- Every command stays in order, exactly once across the two surfaces. -/
theorem Measured.partition (bar : Measured μ) (width : Len) :
    bar.visible width ++ bar.overflow width = bar.items.map Prod.fst := by
  rw [visible,overflow,← List.map_append,List.take_append_drop]

/-- Supply the trigger's presented rectangle for a toolbar at a custom origin. -/
def popup (opened : Bool) (bar : Measured μ) (width : Len) (anchor : Rect)
    (size : Size := ⟨240,220⟩) : Option (Layer μ) := do
  guard opened
  let remaining := bar.overflow width
  guard (!remaining.isEmpty)
  return ContextMenu "toolbar:overflow" "More commands" anchor size remaining

end Toolbar

/-- A strip of keyed buttons with a More trigger when needed. Pair with
Toolbar.popup on a custom surface or use Toolbar.window for a top bar. -/
def Toolbar (opened : Binding Bool μ) (bar : Toolbar.Measured μ) (width : Len) : View μ :=
  let buttons := ((bar.visible width).map Toolbar.button).toArray
  let children := if (bar.overflow width).isEmpty then buttons else buttons.push (Toolbar.moreNode opened)
  .emit {kind := .hstack,children
         props := {accessibilityRole := some .toolbar,accessibilityLabel := some "Toolbar"
                   spacing := 0,clipped := true}}

/-- A top toolbar, page and scrollable overflow popup in one presented tree.
Leading placement follows the window direction without reversing source order. -/
def Toolbar.window (window : Size) (opened : Binding Bool μ) (bar : Measured μ)
    (content : ViewM μ PUnit) (direction : LayoutDirection := .ltr)
    (menuSize : Size := ⟨240,220⟩) : View μ :=
  let visible := bar.items.take (bar.count window.w)
  let h := visible.foldl (fun n r => max n r.2.h) bar.more.h
  let start := total visible
  let stop := min window.w (start + bar.more.w)
  let anchor : Rect := if direction == .rtl then ⟨window.w-stop,0,window.w-start,h⟩
    else ⟨start,0,stop,h⟩
  let layers := (popup opened.get bar window.w anchor menuSize).toArray
  let body := VStack (spacing := 0) (alignment := .leading) do
    Toolbar opened bar window.w
    content
  Layer.stack window body layers direction

end LeanGtk
