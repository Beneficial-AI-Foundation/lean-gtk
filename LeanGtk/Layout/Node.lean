import LeanGtk.Layout.Box

/-! # Layout inputs and user layouts (Plan.md §4.5 L-14, §5.4)

Only the driver visits children. A layout receives summaries, issues one proposal per
child, then positions completed boxes. Neither callback receives a recursive handle.
-/

namespace LeanGtk

/-- Context supplied to environment-dependent node constructors. -/
structure LayoutEnv where
  rtl : Bool := false
  textScale : Rat := 1
  deriving Inhabited

/-- One summary combines both intrinsic queries on both axes. -/
structure Intrinsics where
  minimum : Size := ⟨0,0⟩
  natural : Size := ⟨0,0⟩
  flex : Nat := 0
  priority : Int := 0
  deriving Inhabited

/-- The two phases of a local layout decision. -/
structure LayoutPlan where
  proposals : Array Constraints
  finish : Array Box → Box

/-- The three local obligations of a layout policy. -/
structure LayoutPlan.Sound (plan : LayoutPlan) (xs : Array Intrinsics) (c : Constraints) : Prop where
  size_within : ∀ bs, c.Fits (plan.finish bs).size
  children_inside : ∀ bs, ∀ p ∈ (plan.finish bs).children,
    p.Fits (plan.finish bs).bounds ∨ (plan.finish bs).overflow = true
  each_child_once : plan.proposals.size = xs.size ∧
    ∀ bs, (plan.finish bs).children.map Placed.box = bs

/-- A container or leaf policy. Intrinsics can be queried without running layout. -/
class Layout (α : Type) where
  intrinsic : α → Array Intrinsics → Intrinsics := fun _ _ => {}
  layout : α → Array Intrinsics → Constraints → LayoutPlan

/-- A direct implementation proves all local laws, including preservation of order. -/
class LawfulLayout (α : Type) [Layout α] : Prop where
  size_within : ∀ (self : α) xs c bs, Constraints.Fits c ((Layout.layout self xs c).finish bs).size
  children_inside : ∀ (self : α) xs c bs,
    ∀ p ∈ ((Layout.layout self xs c).finish bs).children,
      p.Fits ((Layout.layout self xs c).finish bs).bounds ∨
      ((Layout.layout self xs c).finish bs).overflow = true
  each_child_once : ∀ (self : α) xs c,
    (Layout.layout self xs c).proposals.size = xs.size ∧
    ∀ bs, ((Layout.layout self xs c).finish bs).children.map Placed.box = bs

/-- Bundle the obligations of a policy implemented using a sound plan constructor. -/
theorem LawfulLayout.ofSound {α : Type} [Layout α]
    (h : ∀ (self : α) xs c, (Layout.layout self xs c).Sound xs c) : LawfulLayout α :=
  ⟨fun a xs c => (h a xs c).size_within, fun a xs c => (h a xs c).children_inside,
    fun a xs c => (h a xs c).each_child_once⟩

/-- Adapt a user policy without requiring local proofs. -/
structure Layout.clamped (α : Type) where
  value : α

/-- Preserve origins by index, discard invented children, restore missing children
at the origin, and normalize sizes and overflow. Missing proposals inherit loose bounds. -/
def LayoutPlan.checked (xs : Array Intrinsics) (c : Constraints) (raw : LayoutPlan) : LayoutPlan :=
  { proposals := xs.mapIdx fun i _ => raw.proposals[i]?.getD c.loosen
    finish := fun bs =>
      let b := raw.finish bs
      let children := bs.mapIdx fun i child =>
        Placed.mk ((b.children[i]?.map Placed.origin).getD ⟨0,0⟩) child
      Box.constrain { b with children } c }

/-- Every checked plan satisfies the full local protocol, even for malformed proposals. -/
theorem LayoutPlan.checked_sound (xs : Array Intrinsics) (c : Constraints) (raw : LayoutPlan) :
    (checked xs c raw).Sound xs c := by
  constructor
  · intro bs
    exact Box.constrain_fits _ _
  · intro bs p hp
    by_cases ho : ((checked xs c raw).finish bs).overflow = true
    · exact Or.inr ho
    left
    have hh : ((checked xs c raw).finish bs).childrenFit = true := by
      simp only [checked, Box.constrain, Bool.or_eq_true, Bool.not_eq_true, not_or] at ho
      exact (show ∀ x : Bool, (!x) = false → x = true by decide) _ ho.2
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hp
    simp only [Box.childrenFit, Array.all_eq_true, decide_eq_true_eq] at hh
    exact hh i hi
  · refine ⟨by simp [checked], fun bs => ?_⟩
    apply Array.ext <;> simp [checked]

instance {α : Type} [Layout α] : Layout (Layout.clamped α) where
  intrinsic a := Layout.intrinsic a.value
  layout a xs c := LayoutPlan.checked xs c (Layout.layout a.value xs c)

instance {α : Type} [Layout α] : LawfulLayout (Layout.clamped α) :=
  .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

/-- Erase the policy type when mixing different containers in one layout tree. -/
structure LayoutRule where
  intrinsic : LayoutEnv → Array Intrinsics → Intrinsics
  plan : LayoutEnv → Array Intrinsics → Constraints → LayoutPlan
  sound : ∀ e xs c, (plan e xs c).Sound xs c

/-- An ordered tree of lawful policies, including checked user layouts. -/
inductive LayoutNode where
  | mk (rule : LayoutRule) (children : List LayoutNode)

namespace LayoutNode

/-- Resolve a policy against the layout environment. -/
def dynamic {α : Type} [Layout α] [LawfulLayout α] (self : LayoutEnv → α)
    (children : List LayoutNode := []) : LayoutNode :=
  .mk ⟨fun e => Layout.intrinsic (self e), fun e => Layout.layout (self e),
    fun e xs c => ⟨LawfulLayout.size_within (self e) xs c,
      LawfulLayout.children_inside (self e) xs c, LawfulLayout.each_child_once (self e) xs c⟩⟩
    children

/-- Use a constant policy. -/
def ofLayout {α : Type} [Layout α] [LawfulLayout α] (self : α)
    (children : List LayoutNode := []) : LayoutNode :=
  dynamic (fun _ => self) children

/-- A leaf may compute height and baseline from its actual width proposal. -/
def measured (summary : LayoutEnv → Intrinsics) (measure : LayoutEnv → Constraints → Box) :
    LayoutNode :=
  .mk ⟨fun e _ => summary e, fun e xs c => LayoutPlan.checked xs c ⟨#[], fun _ => measure e c⟩,
    fun _ _ _ => LayoutPlan.checked_sound _ _ _⟩ []

/-- A leaf requesting its natural size with optional baseline. -/
def leaf (summary : Intrinsics) (baseline : Option Len := none) : LayoutNode :=
  measured (fun _ => summary) fun _ _ => { size := summary.natural, baseline }

end LayoutNode
end LeanGtk
