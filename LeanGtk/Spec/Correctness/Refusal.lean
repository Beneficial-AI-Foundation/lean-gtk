import LeanGtk.Backend.Mac.Loop
import LeanGtk.Backend.Wayland.Loop
import LeanGtk.Backend.X11.Host

/-! # Refused commands do not end a native loop (Plan.md §3.4, §3.7, §4.7 V-10, §4.10 B-9, §4.11 C-1)

A refusal is the reason why one command had no effect: an unknown or old activation, a closed
window, a drag without a held button, a scroll to a node that is not there. `refusals` lists them
and `failures` is the rest of the errors. The three loops are `Mac.Loop.State.install`,
`Wayland.Loop.State.install` and `Driver.XHost.commands`, through which every output of the
runtime passes. These statements are about the runtime's errors. A loop can still end for reasons
of its own, such as a broken connection.
-/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
C-1, V-10. In every step of the single-window runtime the reported errors are exactly the refusals
of commands and of pastes into a text field together with the failures, each as often as it was reported. So no refusal is lost,
none is taken for a failure, and no failure is taken for a refusal. The reason of every denied
command is among the refusals. -/
def refusals_and_failures : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (s : Runtime.State σ μ lim) (input : HostInput μ ρ) (commands : List (Cmd μ ε)),
    let out := (Runtime.stepWith mode p s input commands).2
    (out.failures ++ out.refusals).Perm out.errors ∧
    ∀ r ∈ out.records, ∀ reason, r.request = .denied reason → reason ∈ out.refusals

/-- SECONDARY SPEC
C-1, V-10. For any output of the single-window and of the multi-window runtime, an error is a
failure exactly when it was reported more often than it was given as the reason of a refusal. An
error that no refusal explains is always a failure. -/
def failures_exact : Prop :=
  (∀ (μ ε : Type) (out : HostOutput μ ε) (e : Error),
    e ∈ out.failures ↔ out.refusals.count e < out.errors.count e) ∧
  ∀ (μ ε : Type) (out : Windows.Output μ ε) (e : Error),
    e ∈ out.failures ↔ out.refusals.count e < out.errors.toList.count e

/-- PRIMARY SPEC
C-1, B-9. The AppKit loop ends with the first failure of a runtime output. If there is none, then
taking over the output succeeds or fails just as it would without any command and without any
error: no command that was refused, and none that AppKit does not carry out, ends the loop. Both
kinds are counted in the statistics. -/
def mac_refusals_harmless : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : Mac.Loop.State σ μ ε ρ τ lim)
    (b : Mac.Backend.State σ μ ε ρ lim) (o : Backend.Output μ ε) (out : HostOutput μ ε),
    o.outputs = #[out] →
    (∀ e rest, out.failures = e :: rest → s.install (b,o) = .error e) ∧
    (out.failures = [] →
      (s.install (b,o)).map (fun _ => ()) =
        (s.install (b,{o with outputs := #[{out with records := [],errors := [],refused := []}]})).map
          (fun _ => ()) ∧
      ∀ next, s.install (b,o) = .ok next → next.stats.refused =
        s.stats.refused + out.refusals.length + (out.records.filterMap Mac.Loop.declined).length)

/-- PRIMARY SPEC
C-1, B-9. The Wayland loop ends with the first failure of the runtime outputs of a step. If there
is none, then taking over the outputs succeeds or fails just as it would without any command and
without any error: no command that was refused, and none that the Wayland driver does not carry
out, ends the loop. Both kinds are counted in the statistics. -/
def wayland_refusals_harmless : Prop :=
  ∀ (σ μ ε ρ τ δ : Type) (lim : Limits) (s : Wayland.Loop.State σ μ ε ρ τ δ lim)
    (b : Wayland.Backend.State σ μ ε ρ lim) (o : Backend.Output μ ε),
    (∀ e rest, o.outputs.toList.flatMap (·.failures) = e :: rest → s.install (b,o) = .error e) ∧
    ((∀ out ∈ o.outputs, out.failures = []) →
      (s.install (b,o)).map (fun _ => ()) =
        (s.install (b,{o with outputs := o.outputs.map fun out =>
          {out with records := [],errors := [],refused := []}})).map (fun _ => ()) ∧
      ∀ next, s.install (b,o) = .ok next → next.stats.refused = s.stats.refused +
        (o.outputs.toList.flatMap fun out =>
          out.refusals ++ out.records.filterMap Wayland.Loop.declined).length)

/-- PRIMARY SPEC
C-1, B-9. The X11 loop does the work of the runtime outputs up to the first one with a failure,
and then hands the first failure of that output to the host. Outputs without a failure are treated
exactly as if they had reported no error at all, so a refused command never reaches the host as a
failure. This holds for every host whose operations obey the monad laws. -/
def x11_refusals_harmless : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (φ μ ε ρ τ : Type)
    (ops : Driver.XHost.Ops m φ μ ε ρ τ) (clean : List (Windows.Output μ ε)),
    (∀ out ∈ clean, out.failures = []) →
    Driver.XHost.commands ops clean = Driver.XHost.commands ops
      (clean.map fun out => {out with errors := #[],refused := #[]}) ∧
    ∀ (out : Windows.Output μ ε) (later : List (Windows.Output μ ε)) (e : Error) (rest : List Error),
      out.failures = e :: rest →
      Driver.XHost.commands ops (clean ++ out :: later) = (do
        Driver.XHost.commands ops clean
        ops.checked (.error e))

end LeanGtk.Spec
