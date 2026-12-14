import LeanGtk.Style.Theme
import LeanGtk.Style.Typography
import LeanGtk.View.Environment
import LeanGtk.View.Modifiers
import LeanGtk.Tree.ToLayout

/-! # Themes as typed subtree overrides (Plan.md §4.7 V-7, §4.9 X-5, §5.5) -/

namespace LeanGtk

variable {μ : Type} {lim : Limits}

/-- Appearance scheme represented by a built-in palette. -/
def Theme.colorScheme : Theme → ColorScheme
  | .light | .highContrast => .light
  | .dark | .highContrastDark => .dark

/-- Increased contrast is orthogonal to the color scheme. -/
def Theme.contrast : Theme → Contrast
  | .light | .dark => .standard
  | .highContrast | .highContrastDark => .increased

/-- Read the palette at the current node, rejecting malformed bindings. -/
def Env.theme (env : Env) : Result Theme := do
  let scheme ← env.read .colorScheme
  let contrast ← env.read .contrast
  return Theme.select (scheme == .dark) (contrast == .increased)

/-- Install both palette choices while preserving unrelated inherited settings. -/
def Env.withTheme (env : Env) (theme : Theme) : Env :=
  (env.set .colorScheme theme.colorScheme).set .contrast theme.contrast

/-- Select the appearance of a block, without introducing a layout wrapper. -/
def ViewM.theme (v : ViewM μ PUnit) (theme : Theme) : View μ :=
  (v.environment .colorScheme theme.colorScheme).environment .contrast theme.contrast

/-- Set the inherited tint for controls in the current block. -/
def ViewM.tint (v : ViewM μ PUnit) (token : ColorToken) : View μ :=
  v.mapNodes fun n => {n with props.tint := some token}

/-- Set the default button appearance for this subtree. -/
def ViewM.buttonStyle (v : ViewM μ PUnit) (style : ButtonStyle) : View μ :=
  v.mapNodes fun n => {n with props.buttonStyle := some style}

/-- Installing an appearance round-trips through typed environment decoding. -/
@[simp] theorem Env.theme_withTheme (env : Env) (theme : Theme) :
    (env.withTheme theme).theme = .ok theme := by
  unfold Env.theme withTheme
  rw [Env.read_other _ _ _ _ (by decide), Env.read_set, Env.read_set]
  cases theme <;> rfl

/-- Every emitted root receives both overrides, including their precedence over
an earlier local theme. -/
theorem ViewM.theme_read (v : ViewM μ PUnit) (theme : Theme) (env : Env)
    (n : Node μ) (h : n ∈ (v.theme theme).nodes) :
    (env.enter n.props).theme = .ok theme := by
  simp only [ViewM.theme,environment,nodes_mapNodes] at h
  obtain ⟨x,hx,rfl⟩ := Array.mem_map.mp h
  obtain ⟨y,_,rfl⟩ := Array.mem_map.mp hx
  rw [Node.environment_enter,Node.environment_enter]
  exact Env.theme_withTheme _ _

/-- Typography predicts the actual scaled run used for line breaking and paint,
including per-subtree scaling and the one-unit lower bound. -/
theorem TextLeaf.scaled_fontSize (t : TextLeaf lim) (env : LayoutEnv) :
    (t.scaled env).fontSize = Typography.scaled t.run.fontSize env.textScale := by
  simp only [TextLeaf.scaled]
  split
  · next equal => exact equal.symm
  · rfl

end LeanGtk
