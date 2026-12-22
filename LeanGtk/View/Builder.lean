import LeanGtk.View.Basic

/-!
# Declarative containers (Plan.md §5.2, §5.4)

Each block is the first positional argument so named parameters can precede `do`.
Container children are the emitted siblings, without an intervening group.
-/

namespace LeanGtk

variable {μ : Type}

/-- Vertical stack with a horizontal cross-axis guide. -/
def VStack (content : ViewM μ PUnit) (spacing : Len := 8)
    (alignment : HorizontalAlignment := .center) : View μ :=
  .emit { kind := .vstack, props := { spacing, alignment := { horizontal := alignment } },
          children := content.nodes }

/-- Horizontal stack with a vertical cross-axis guide. -/
def HStack (content : ViewM μ PUnit) (spacing : Len := 8)
    (alignment : VerticalAlignment := .center) : View μ :=
  .emit { kind := .hstack, props := { spacing, alignment := { vertical := alignment } },
          children := content.nodes }

/-- Depth stack, back to front in declaration order. -/
def ZStack (content : ViewM μ PUnit) (alignment : Alignment := .center) : View μ :=
  .emit { kind := .zstack, props := { alignment }, children := content.nodes }

/-- A checked grid description or, when omitted, the automatic single-column layout.
The grid layout policy checks that the number of children matches the declared cells. -/
def View.Grid (content : ViewM μ PUnit) (grid : Option LeanGtk.Grid := none) : View μ :=
  .emit { kind := .grid, props := { grid }, children := content.nodes }

export View (Grid)

/-- A clipped scroll content block. Offset handling belongs to the retained viewport. -/
def ScrollView (content : ViewM μ PUnit) : View μ :=
  .emit { kind := .scrollView, props := { clipped := true }, children := content.nodes }

end LeanGtk
