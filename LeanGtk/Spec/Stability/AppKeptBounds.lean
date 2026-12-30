import LeanGtk.App.ScopedPresented
import LeanGtk.App.ScrollMotion
import LeanGtk.App.Tidy
import LeanGtk.Backend.HeadlessHistory
import LeanGtk.Backend.Mac.Presented
import LeanGtk.Backend.Wayland.Presented
import LeanGtk.Backend.Win.Presented
import LeanGtk.Spec.Stability.WindowBounds

/-! # What the application layer keeps between two turns (Plan.md §4.1 S-7, review/PLAN.md §7b)

`Stability/WindowBounds` bounds what a program asks for in one turn, and `Stability/Recursion` the drawings of a
window. Here is the rest: the command that waits for the clipboard, the pastes that text fields asked for, the
positions of scroll views, and the settings that the application gave at its start. The first statement holds for
every kind of start, also for the one in which each read of the clipboard needs its own grant. -/

namespace LeanGtk.Spec

/-- The sets of windows that a host can reach: in every recorded run, ordinary or restricted, and in every
connection to X11, whichever of its starts was used and whatever the server sent. -/
inductive KeptWindows {σ μ ε ρ : Type} {lim : Limits} : Windows.Machine σ μ ε ρ lim → Prop where
  | run {profile} {p : Program σ μ ε ρ} {cfg mode serialize} {m : Windows.Machine σ μ ε ρ lim} {entries}
      (run : Windows.History.Run profile p cfg mode serialize m entries) : KeptWindows m
  | x11 {s t : X11.Multi.State σ μ ε ρ lim} {reports m} (opened : X11.Multi.Kept.Opened s)
      (turns : X11.Multi.Turns s reports t) (window : t.runtime = some m) : KeptWindows m

/-- The rounds that a test without a display gets for several windows, if it keeps to one mode: from the start or a
whole script, and then from inputs, answers of the clipboard and the full-screen switch. -/
inductive HeadlessRounds {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) : Headless.Multi.Round σ μ ε ρ lim → Prop where
  | start {r} (ok : Headless.Multi.start p cfg mode = .ok r) : HeadlessRounds p cfg mode r
  | replay {script r} (ok : Headless.Multi.replay p cfg script mode = .ok r) : HeadlessRounds p cfg mode r
  | send {r next input} (prior : HeadlessRounds p cfg mode r)
      (ok : Headless.Multi.send p r input mode = .ok next) : HeadlessRounds p cfg mode next
  | answer {r next} (prior : HeadlessRounds p cfg mode r)
      (ok : Headless.Multi.answer p r mode = .ok next) : HeadlessRounds p cfg mode next
  | fullScreen {r next key on} (prior : HeadlessRounds p cfg mode r)
      (ok : Headless.Multi.fullScreen p r key on mode = .ok next) : HeadlessRounds p cfg mode next

/-- SECONDARY SPEC
S-4, S-7. A set of windows that runs without a display is one of `KeptWindows` after every call, as long as all
calls use the same mode. So each statement about `KeptWindows` is about it too. -/
def headless_windows_kept : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (r : Headless.Multi.Round σ μ ε ρ lim), HeadlessRounds p cfg mode r → KeptWindows r.machine

/-- PRIMARY SPEC
S-4, S-7. Everything that a set of windows keeps from one turn to the next is within the limits, in every such
state. There are at most `children` open windows and at most `children` more that wait for their end. What each
keeps for its next frame is within the limits (`Runtime.State.Stored`): tree, drawings, transitions, animations,
scroll positions and drawn layers. The command in the clipboard slot has at most `clipboard` bytes of text; a longer
one is refused before it gets there. At most `children` + 1 pastes of text fields wait, one for each window, and
between two inputs all their windows are open. -/
def windows_kept_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (m : Windows.Machine σ μ ε ρ lim), KeptWindows m →
    m.state.roster.owners.length ≤ lim.children ∧ m.state.windows.size ≤ 2*lim.children ∧
    (∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w →
      Runtime.State.Stored w) ∧
    (∀ x, m.clipboard = some x → Commands.bytes x.2.command ≤ lim.clipboard) ∧
    m.pastes.length ≤ lim.children + 1 ∧ (m.pastes.map (·.1)).Nodup ∧
    (m.busy = false → ∀ x ∈ m.pastes, m.state.roster.live x.1 = true)

/-- PRIMARY SPEC
S-4, S-7. The same for the one window of the hosts for Wayland, Win32 and AppKit, in every state that their loops
reach, also after the last output: what it keeps for its next frame is within the limits. -/
def native_window_kept_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) running (rt : Runtime.State σ μ lim) waiting left,
    NativeWindow p running rt waiting left → rt.Stored

/-- PRIMARY SPEC
S-7. The policy that the application gave at its start, with the shortcuts and commands in it, never changes: every
window of every run has exactly that value, also in a run with a grant for each read of the clipboard. So
it takes the memory that the application gave it, once, and no input makes it grow. -/
def settings_never_change : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (m : Windows.Machine σ μ ε ρ lim) entries,
    ((∃ profile serialize, Windows.History.Run profile p cfg mode serialize m entries) ∨
      ∃ profile config, Windows.Restricted.Scoped.Trail profile p cfg config mode m entries) →
    m.state.cfg.host = cfg.host ∧
    ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w → w.cfg.host = cfg.host

/-- SECONDARY SPEC
S-7. The limit for the moving scroll views takes nothing away. An input or a correction leaves one record for
each view, and in a view of at most `nodes` nodes it keeps every record that it made. Larger views are refused
before (`deep_tree_refused`). -/
def scroll_tracks_kept : Prop :=
  ∀ {μ α : Type} {lim : Limits} (s : ScrollMotion.State) (before after : Route.State μ lim α),
    (∀ r, after.root = some r → (Focus.nodes r).length ≤ lim.nodes) →
    s.Distinct →
    (∀ events commands now reduce,
      let out := s.update before after events commands now reduce
      out.state.Distinct ∧ out.state.tracks = s.updated before after events commands now reduce) ∧
    ∀ now reduce, (s.repair after now reduce).state.Distinct

end LeanGtk.Spec
