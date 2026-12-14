import LeanGtk.Widgets.Button
import LeanGtk.View.Modifiers
import LeanGtk.View.Builder

/-! # Adaptive sidebar navigation (Plan.md §4.5 L-7, §4.9 X-2, §7 phase 10)

Supply the available logical width at each resize. The leading pane follows
the inherited layout direction. Hiding the sidebar gives its space to the
detail pane. In compact mode the same binding switches between the two.
-/

namespace LeanGtk
namespace NavigationSplitView

/-- Widths of the mounted panes. A missing pane is removed from focus order. -/
structure Panes where
  sidebar : Option Len
  detail : Option Len
  deriving Repr, DecidableEq

/-- Use the requested sidebar width only when enough detail space remains. -/
def panes (width : Len) (shown : Bool) (sidebarWidth minDetail : Len) : Panes :=
  let w := max 0 width
  let s := max 1 sidebarWidth
  if !shown then ⟨none,some w⟩
  else if s + max 1 minDetail ≤ w then ⟨some s,some (w-s)⟩
  else ⟨some w,none⟩

/-- Every layout assigns exactly the available nonnegative width. -/
theorem widths (width : Len) (shown : Bool) (sidebarWidth minDetail : Len) :
    let p := panes width shown sidebarWidth minDetail
    p.sidebar.getD 0 + p.detail.getD 0 = max 0 width := by
  have hz : Coord.key (0 : Len) = 0 := rfl
  simp only [panes]
  split <;> try split
  all_goals simp only [Option.getD] <;> coord_omega Len

private def pane {μ : Type} (key : String) (w : Len) (body : ViewM μ PUnit) : View μ :=
  body.frame (width := some w) (alignment := {horizontal := .leading,vertical := .top})
    |>.clipped |>.id key

end NavigationSplitView

/-- A keyboard-accessible show/hide control and either one or two keyed
panes. Narrow windows use a full-width sidebar with a Show detail action. -/
def NavigationSplitView {μ : Type} (width : Len) (showSidebar : Binding Bool μ)
    (sidebar detail : ViewM μ PUnit) (sidebarWidth : Len := 220) (minDetail : Len := 300) : View μ :=
  let panes := NavigationSplitView.panes width showSidebar.get sidebarWidth minDetail
  let title := if !showSidebar.get then "Show sidebar"
    else if panes.detail.isSome then "Hide sidebar" else "Show detail"
  let toggle : Node μ := {
    kind := .button
    props := {label := title,expanded := some showSidebar.get,buttonStyle := some .plain}
    handlers := {onTap := some (showSidebar.set (!showSidebar.get))}}
  VStack (spacing := 4) (alignment := .leading) do
    ViewM.emit toggle
    HStack (spacing := 0) (alignment := .top) do
      if let some w := panes.sidebar then NavigationSplitView.pane "sidebar" w sidebar
      if let some w := panes.detail then NavigationSplitView.pane "detail" w detail

end LeanGtk
