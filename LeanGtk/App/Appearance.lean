import LeanGtk.App.Sub
import LeanGtk.Tree.Env
import LeanGtk.Backend.Portal.Settings
import LeanGtk.Backend.X11.XSettings

/-! # Desktop appearance (Plan.md §3.2, §4.9 X-5/X-7, §4.10)

Resolve a new snapshot from the current sources on each change, using
stable application defaults so removing a preference restores the next
source. Host appearance is inherited at the root. Local environment bindings
remain more specific and global reduced motion also stops active timelines.
-/

namespace LeanGtk.Appearance

/-- Prefer the portal independently per key, then XSETTINGS and finally
application defaults. An explicit false takes precedence over a lower true. -/
def resolve (portal : Portal.Settings.Preferences := {}) (xsettings : X11.XSettings.Preferences := {})
    (defaults : Appearance := {}) : Appearance :=
  {dark := (portal.dark <|> xsettings.dark).getD defaults.dark
   highContrast := (portal.highContrast <|> xsettings.highContrast).getD defaults.highContrast
   reduceMotion := (portal.reduceMotion <|> xsettings.reduceMotion).getD defaults.reduceMotion
   textScale := (portal.textScale <|> xsettings.textScale).getD defaults.textScale}

/-- Replace only the four host bindings, without accumulating old values
across events. As in text layout, a nonpositive scale selects the natural em.
Text scale is independent of the backing surface's device scale. -/
def install (a : Appearance) (env : Env) : Env :=
  let keys := [EnvKey.colorScheme.name,EnvKey.contrast.name,EnvKey.reduceMotion.name,EnvKey.textScale.name]
  let base : Env := ⟨env.bindings.filter fun b => !keys.contains b.1⟩
  let scheme := base.set .colorScheme (if a.dark then .dark else .light)
  let contrast := scheme.set .contrast (if a.highContrast then .increased else .standard)
  (contrast.set .reduceMotion a.reduceMotion).set .textScale (if a.textScale > 0 then a.textScale else 1)

end LeanGtk.Appearance
