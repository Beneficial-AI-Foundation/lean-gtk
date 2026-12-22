import LeanGtk.App.Cmd
import LeanGtk.Widgets.TextField

/-! # Clipboard command adapters for plain fields (Plan.md §4.11 C-1, §5.7) -/

namespace LeanGtk.TextField

variable {μ ε : Type} {lim : Limits}

/-- Package the current selection for the runtime's execution-time gate. -/
def copyCmd (input : TextInput lim) (token : UserActivation) : Option (Cmd μ ε) :=
  copy input (Cmd.clipboardWrite token)

/-- The deletion is a proposal. Keep the original editor if the write fails. -/
def cutCmd (input : TextInput lim) (token : UserActivation) :
    Result (Option (Cmd μ ε × TextInput lim)) :=
  cut input (Cmd.clipboardWrite token)

/-- Request a single-line clipboard response without capturing an editor snapshot. -/
def pasteCmd (reply : String → μ) : Cmd μ ε :=
  paste Cmd.clipboardRead reply

/-- Issuing a copy cannot bypass the activation check. -/
theorem copy_denied (input : TextInput lim) (token : UserActivation)
    (s : Activation.State) (denied : s.accepts lim token = false)
    (cmd : Cmd μ ε) (h : copyCmd input token = some cmd) :
    Cmd.execute lim s cmd = .error Cmd.denied := by
  unfold copyCmd copy at h
  dsimp only at h
  split at h
  · contradiction
  · cases h
    simp [Cmd.execute,denied]

end LeanGtk.TextField
