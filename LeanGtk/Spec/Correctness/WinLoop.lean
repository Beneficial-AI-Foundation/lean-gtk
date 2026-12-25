import LeanGtk.Backend.Win.Loop

/-! # The Win32 loop (Plan.md §3.4, §4.7 V-10, §4.10 B-8, B-9, §4.11 C-1; docs/windows.md)

The statements are about the loop and about the bytes that it hands to the shim. `Section` is a
model of the shim's picture. The shim itself and the copy to the screen are trusted.
-/

namespace LeanGtk.Spec
open Win.Loop

/-- PRIMARY SPEC
B-8, B-9. While a drawn frame waits, the next thing that the Win32 loop does is to show it, and
this counts one frame. Only the comparison of the frame before it comes first, and that ends the
run unless the window held exactly that picture. So no input, task or timer comes between, and no
frame replaces another one that was never shown. -/
def win_frame_first : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant) (f : Win.Loop.Frame),
    s.owed = some f →
    (∀ g, s.unchecked = some g → ∃ resume, s.plan t = .ok (.readback g resume) ∧
      ∀ bytes n, resume bytes = .ok n → bytes = g.whole ∧ n.owed = some f ∧ n.unchecked = none) ∧
    (s.unchecked = none → ∃ resume, s.plan t = .ok (.present f resume) ∧
      ∀ t', ∃ n, resume t' = .ok n ∧ n.owed = none ∧ n.stats.frames = s.stats.frames + 1)

/-- PRIMARY SPEC
B-9. The Win32 loop comes to its normal end only when every drawn frame was shown and, if frames
are compared, the last one was compared too. -/
def win_end_shown : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant) (stats : Stats),
    s.plan t = .ok (.done stats) → s.owed = none ∧ s.unchecked = none

/-- PRIMARY SPEC
C-1, B-9. The Win32 loop ends with the first failure of a runtime output. If there is none, then
taking over the output succeeds or fails just as it would without any command and without any
error: no command that was refused, and none that the Win32 driver does not carry out, ends the
loop. Both kinds are counted in the statistics. -/
def win_refusals_harmless : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim)
    (b : Win.Backend.State σ μ ε ρ lim) (o : Backend.Output μ ε) (out : HostOutput μ ε),
    o.outputs = #[out] →
    (∀ e rest, out.failures = e :: rest → s.install (b, o) = .error e) ∧
    (out.failures = [] →
      (s.install (b, o)).map (fun _ => ()) =
        (s.install (b, { o with outputs := #[{ out with records := [], errors := [], refused := [] }] })).map
          (fun _ => ()) ∧
      ∀ next, s.install (b, o) = .ok next → next.stats.refused =
        s.stats.refused + out.refusals.length + (out.records.filterMap declined).length)

/-- PRIMARY SPEC
B-9. The Win32 window gets the title, the size bounds and the full screen that the shown view asks
for. After a budget that published a view, exactly what this view asks for and the window does not
have is outstanding. Once the frame is shown, the next action hands it over, and then nothing is
outstanding. The loop neither waits for input nor ends while something is. That a published view is
the one of the state's model is proved for the runtime (`publish_snapshot`). What Windows makes of
the request is trusted. -/
def win_settings_followed : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim),
    (∀ (b : Win.Backend.State σ μ ε ρ lim) (o : Backend.Output μ ε) (out : HostOutput μ ε) n,
      o.outputs = #[out] → s.install (b, o) = .ok n →
      n.asks = s.asks ∧ n.settings = s.settings ∧ (out.published = true →
        ∃ w, s.asks b.runtime.model = .ok w ∧ n.unset = if w = s.settings then none else some w)) ∧
    ∀ t, (∀ w, s.unset = some w → s.owed = none → s.unchecked = none →
        ∃ n, s.plan t = .ok (.configure w (.ok n)) ∧ n.unset = none ∧ n.settings = w) ∧
      ((∃ ns resume, s.plan t = .ok (.poll ns resume)) ∨ (∃ stats, s.plan t = .ok (.done stats)) →
        s.unset = none)

/-- The picture that the shim holds: its size and its pixels in rows without gaps. -/
structure Section where
  /-- Width in pixels. -/
  w : Nat
  /-- Height in pixels. -/
  h : Nat
  /-- Four bytes for each pixel. -/
  bytes : ByteArray

/-- What `present` does to it. A new size gives a new section, whose contents are arbitrary. -/
def Section.present (old : Section) (fresh : ByteArray) (w h row : Nat) (rows : ByteArray) : Section :=
  let base := if old.w = w ∧ old.h = h then old.bytes else fresh
  ⟨w, h, rows.copySlice 0 base (4 * w * row) rows.size⟩

/-- PRIMARY SPEC
B-8. After the rows of a frame are written, the window holds exactly the new picture. It needs that
the window held the picture shown before and that the damage covers every pixel that differs from
it, or that the damage is the whole picture. The runtime's damage has this property
(`mac_present_runtime`, which speaks of the runtime and not of AppKit). -/
def win_rows_rebuild : Prop :=
  ∀ (f : Win.Loop.Frame) (old : Section) (fresh : ByteArray), fresh.size = 4 * f.image.w * f.image.h →
    (old.w = f.image.w ∧ old.h = f.image.h → old.bytes.size = 4 * f.image.w * f.image.h) →
    ((∃ shown : Surface, shown.w = f.image.w ∧ shown.h = f.image.h ∧
        old = ⟨shown.w, shown.h, (Win.Loop.Frame.mk shown shown.bounds).whole⟩ ∧
        Wayland.Shm.Covers (some shown) f.image f.damage) ∨ f.damage = f.image.bounds) →
    old.present fresh f.image.w f.image.h f.row f.rows = ⟨f.image.w, f.image.h, f.whole⟩

/-- SECONDARY SPEC
A-5. A wait of the Win32 loop is as long as the time to the deadline, to the nanosecond and up to
146 years. It is without end exactly if there is no deadline, and it is zero exactly if the
deadline has come. -/
def win_wait_exact : Prop :=
  (∀ now, timeout now none = forever) ∧
  ∀ now t, timeout now (some t) ≠ forever ∧ (timeout now (some t)).toNat = min longest (t - now) ∧
    ((timeout now (some t)).toNat = 0 ↔ t ≤ now)

/-- PRIMARY SPEC
B-9. The clean-up of the Win32 loop closes a window that was opened exactly once, and does not
close one that never opened. This holds whatever the application's tasks do when they are
cancelled, also when that fails, and also when closing fails. The state counts the calls. -/
def win_closes_once : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim)
    (ops : Ops (EStateM Error Nat) μ ε ρ τ) (n : Nat),
    (∀ k, match ops.closeWindow.run k with | .ok _ j | .error _ j => j = k + 1) →
    (∀ task k, match (ops.jobs.cancel task).run k with | .ok _ j | .error _ j => j = k) →
    match (cleanup ops s).run n with
    | .ok _ j | .error _ j => j = n + if s.opened then 1 else 0

end LeanGtk.Spec
