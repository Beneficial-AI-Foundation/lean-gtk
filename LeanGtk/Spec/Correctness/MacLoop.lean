import LeanGtk.Backend.Mac.Loop

/-! # The AppKit loop (Plan.md §3.4, §4.10 B-9)

The statement is about the loop. The shim and what AppKit makes of its calls are trusted.
-/

namespace LeanGtk.Spec
open Mac.Loop

/-- PRIMARY SPEC
B-9. The AppKit window gets the title and the size bounds that the shown view asks for. After a
budget that published a view, exactly what this view asks for and the window does not have is
outstanding. Once the frame is shown, the next action hands it over, and then nothing is
outstanding. The loop neither waits for input nor ends while something is. That a published view is
the one of the state's model is proved for the runtime (`publish_snapshot`). What AppKit makes of
the request is trusted. Full screen is one of the settings but asked for separately
(`mac_full_screen_asked`), and the largest size waits for its end (`mac_full_screen_size`). -/
def mac_settings_followed : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim),
    (∀ (b : Mac.Backend.State σ μ ε ρ lim) (o : Backend.Output μ ε) (out : HostOutput μ ε) n,
      o.outputs = #[out] → s.install (b,o) = .ok n →
      n.asks = s.asks ∧ n.settings = s.settings ∧ (out.published = true →
        ∃ w, s.asks b.runtime.model = .ok w ∧ n.unset = if w = s.settings then none else some w)) ∧
    ∀ t, (∀ w, s.unset = some w → s.owed = none → s.unchecked = none →
        ∃ n, s.plan t = .ok (.configure w (.ok n)) ∧ n.unset = none ∧ n.settings = w) ∧
      ((∃ ms resume, s.plan t = .ok (.poll ms resume)) ∨ (∃ stats, s.plan t = .ok (.done stats)) →
        s.unset = none)

end LeanGtk.Spec
