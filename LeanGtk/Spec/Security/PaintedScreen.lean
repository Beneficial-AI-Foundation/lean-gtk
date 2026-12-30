import LeanGtk.Spec.Security.PresentedInput
import LeanGtk.Spec.Security.PresentedNative
import LeanGtk.Spec.Stability.AppKeptBounds
import LeanGtk.Spec.Stability.WindowBounds

/-! # Every tree on the screen knows its picture (Plan.md §4.6 H-4, H-8) -/

namespace LeanGtk.Spec
open Presented Windows.Restricted

/-- PRIMARY SPEC
H-4, H-8. **No tree on the screen is without the composition of its picture.** `SecureAction.Pictured` lets a tree without
one pass, because no window has drawn it. This says that no such tree gets to a router. The first four parts are about each view
that a replayed history shows: of one window, of a set of windows without a profile or with a clipboard by class,
of a scoped application, and of the native drivers. The samples of the monitor (`Watch.seen`) and the screen in
`HeldShort` are such views. The other parts are about the tree that the router really holds: in every set of windows that a
host can reach (`KeptWindows`, with every start of the X11 host, and with `headless_windows_kept` also
several windows without a display), in the one window of Wayland, Win32 and AppKit, in an embedded session, in the headless
host and in the X11 host of one window. -/
def screen_composed : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ),
    let composed (r : Route.State μ lim SecureAction.State) : Prop :=
      ∀ root, r.root = some root → root.composition.isSome
    (∀ entries (v : Presented.View μ lim), Runtime.History.Last mode p entries (.shown v) → v.root.composition.isSome) ∧
    (∀ profile serialize o entries (v : Presented.View μ lim),
      Windows.History.Last profile mode p cfg serialize o entries (.shown v) → v.root.composition.isSome) ∧
    (∀ profile o entries (v : Presented.View μ lim), Scoped.Trail.Last profile mode p cfg o entries (.shown v) → v.root.composition.isSome) ∧
    (∀ entries (v : Presented.View μ lim), Runtime.Native.Last mode p entries (.shown v) → v.root.composition.isSome) ∧
    (∀ (m : Windows.Machine σ μ ε ρ lim), KeptWindows m → ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim),
      m.state.windows[o]? = some w → composed w.host.route) ∧
    (∀ running (rt : Runtime.State σ μ lim) waiting left, NativeWindow p running rt waiting left → composed rt.host.route) ∧
    (∀ model initial s log, Embed.Calls p cfg model initial s log → composed s.state.host.route) ∧
    (∀ m, Headless.Calls p cfg mode (.ok m) → composed m.state.host.route) ∧
    ∀ (config : X11.Backend.Config μ lim) (s : X11.Backend.State σ μ ε ρ lim) reports rt,
      X11.Backend.Calls p config mode s reports → s.runtime = some rt → composed rt.host.route

end LeanGtk.Spec
