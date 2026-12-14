import LeanGtk.Layout.Mirror

/-! # Layout reflection (Plan.md §4.5 L-7) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The ordinary layout driver on a recursively mirrored tree gives exact reflection
of all placements. This includes every built-in container and user policy (L-7). -/
def mirror_layout : Prop :=
  ∀ n e c, layout (mirror n) e c = mirrorFrames (layout n e c)

/-- PRIMARY SPEC
A reflected tree keeps all children in order, with the x origins reflected in the
local parent and unchanged sizes, baselines and flags. Reflection is involutive (L-7). -/
def mirror_geometry : Prop :=
  ∀ b : Box, (mirrorFrames b).children = b.children.map (Placed.mirrored b.w) ∧
    (mirrorFrames b).size = b.size ∧ (mirrorFrames b).baseline = b.baseline ∧
    (mirrorFrames b).overflow = b.overflow ∧ (mirrorFrames b).clip = b.clip ∧
    mirrorFrames (mirrorFrames b) = b

/-- SECONDARY SPEC
Reflection preserves intrinsic summaries, intrinsic query count and measured
layout call count. The incoming diagnostic log cannot change placements (L-7). -/
def mirror_driver : Prop :=
  ∀ (n : LayoutNode) e, (n.prepare e).Mirrors ((mirror n).prepare e)

/-- PRIMARY SPEC
Native RTL rows and columns coincide with exact reflection when child policies
are direction-aware and custom guides are reflection invariant (L-7). -/
def mirror_native_stack : Prop :=
  ∀ (s : LinearStack) (ns : List LayoutNode) (e : LayoutEnv) (c : Constraints),
    s.alignment.horizontal.Stable → s.alignment.vertical.Stable →
    (∀ n ∈ ns, n.DirectionAware) →
    let t := LayoutNode.dynamic (fun env => {s with rtl := env.rtl}) ns
    layout t {e with rtl := true} c = mirrorFrames (layout t {e with rtl := false} c)

end LeanGtk.Spec
