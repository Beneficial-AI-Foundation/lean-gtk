import LeanGtk.App.Arrivals
import LeanGtk.Backend.Wayland.Presented
import LeanGtk.Backend.Mac.Presented
import LeanGtk.Backend.Win.Presented
import LeanGtk.Spec.Security.PresentedGrab
import LeanGtk.Spec.Security.PresentedInput

/-! # The native drivers against the last published view (Plan.md §4.6 H-1, H-4, H-8, H-9, §4.7 V-5, V-10, review/PLAN.md §6)

The drivers of Wayland, Win32 and macOS do not only call `Runtime.stepWith`. They stage a new scale and
take it back, Wayland routes a whole pointer frame at one time and reports the loss of the pointing device,
and macOS joins waiting samples. `Runtime.Native.Run` describes all of that once: real budgets from the real
initial state, joined by what a driver may change between two of them (`Between`, `Stages`, `Stores`).

The statements `native_…` are about every such run. The statements about one driver, such as
`wayland_native`, say that every initialized run of its production loop is one, with the policy that the
application gave. So each claim holds for each driver.

`Presented.Watch` is what the monitor of protected actions must have been told. As in
`Spec/Security/PresentedInput` it is computed from the calls and from the state before each of them, and it
never reads the gate that is stored. Its times are those of the input clock of the window. Every driver reads
its clock after the bytes or the message of a pointer event have arrived and gives the reading to the runtime
before the event. How long the event had waited in the system, and which moves the system had already joined,
no driver can know. -/

namespace LeanGtk.Spec
open Presented Runtime.Native

/-- PRIMARY SPEC
H-1, V-5, V-10. After every run of a native driver the stored window routes input against the last view that
was published in its lifetime: the same tree, and the lifetimes registered with it. Without a view, and after
the end, there is no tree. The policy which views take input and which are protected is that of the start.
The view was published by exactly one budget of the run, and no later one published another or ended the
window. Its scale is the stored scale. Only while a resize still waits for its view, it is the scale that the
driver has saved. A resize whose view failed gives the old scale back. -/
def native_publication : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) saved (entries : List (Entry σ μ ε ρ lim)),
    Run mode p cfg s saved entries →
    s.cfg.host.routing.accept = cfg.host.routing.accept ∧
    s.cfg.host.routing.secure = cfg.host.routing.secure ∧
    ∃ screen, Last mode p entries screen ∧ (∀ other, Last mode p entries other → other = screen) ∧
      s.host.route.root = screen.last?.map (·.root) ∧ s.host.route.session = screen.session ∧
      ∀ v, screen.last? = some v → v.scale = saved.getD s.cfg.context.scale ∧
        ∃ pre e post before, entries = pre ++ e :: post ∧ Last mode p pre before ∧
          Did mode p e (.drawn v.toPicture) ∧
          v.session = (Lifecycle.step before.session (some v.root.source)).1 ∧
          ∀ d ∈ post, Did mode p d .kept

/-- PRIMARY SPEC
H-1. After every run of a native driver a fresh hit finds the front view of the last published tree of this
lifetime, with the geometry of that view. Without a published view, and after the end, there is no hit. -/
def native_fresh_hit : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) saved (entries : List (Entry σ μ ε ρ lim)),
    Run mode p cfg s saved entries →
    ∃ screen, Last mode p entries screen ∧ ∀ (routing : Route.Config μ lim SecureAction.State) at',
      (∀ r, freshHit routing s.dispatchHost.route at' = some r →
        ∃ v, screen = .shown v ∧ FreshHit v routing.accept at' r) ∧
      (screen.last? = none → freshHit routing s.dispatchHost.route at' = none)

/-- PRIMARY SPEC
H-1, H-8, H-9. After every run of a native driver the gate is exactly the monitor's replay of the expected
samples and resets of this lifetime, and so a plain run over the samples after the last reset. Every accepted
event of a pointer frame is a sample of its own, also when the frame is routed at one time, and so is every
event that the validator makes up when the pointing device is lost. Samples that the driver skipped are a
reset. The recorded pointer is the replayed one, and every sample shows a view that was the last published one
at that place in the run. A new view starts the monitor anew exactly if its scale is another one than that of
the view before it. -/
def native_gate : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) saved (entries : List (Entry σ μ ε ρ lim)),
    Run mode p cfg s saved entries →
    (∃ watch, Watched mode p cfg.host.routing.accept entries watch ∧
      (∀ other, Watched mode p cfg.host.routing.accept entries other → other = watch) ∧
      s.host.route.gate = SecureAction.replay watch.seen ∧
      s.host.route.gate = SecureAction.run (SecureAction.sinceReset watch.seen) ∧
      s.host.route.pointer = watch.pointer ∧ Last mode p entries watch.screen ∧
      ∀ x, SecureAction.Observation.sample x ∈ watch.seen → ∃ before v, before <+: entries ∧
        Last mode p before (.shown v) ∧ x.ctx = v.context cfg.host.routing.accept) ∧
    ∀ pre e post v x, entries = pre ++ e :: post → Last mode p pre (.shown v) →
      Did mode p e (.drawn x) → ((published mode p e).rescaling.isSome = true ↔ x.scale ≠ v.scale)

/-- PRIMARY SPEC
H-1, H-8, H-9. Whenever a protected target got a press in a run of a native driver, the pointer had rested on
this very appearance of the target for the secure delay. The press was an accepted event of one budget and not
one that the validator made up. The stretch of samples ends with the press, at its own place. It includes the
events of the same pointer frame that came before the press, and no reset is in it: neither one that the
driver caused by skipped samples nor one by a new scale. So a driver cannot shorten the rest by joining
events. With `native_grab` this covers every release and every tap of a protected target, because each of them
answers a press of the same trace. -/
def native_secure_press : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) saved (entries : List (Entry σ μ ε ρ lim)),
    Run mode p cfg s saved entries → ∀ all, Trace mode p entries all →
    ∀ left r b place right, all = left ++ ⟨r,.down b place⟩ :: right →
      (r.owner.id.secureDefault || cfg.host.routing.secure r.owner.id) = true →
      ∃ pre e post watch before after, entries = pre ++ e :: post ∧
        (∃ first rest, Trace mode p pre first ∧ left = first ++ rest) ∧
        e.feed.events e.prior = before ++ ⟨.pointer place,false⟩ :: after ∧ place.action = .down b ∧
        Watched mode p cfg.host.routing.accept pre watch ∧
        let now := e.prior.host.clock.now
        let told := (if e.restarted then [.restart] else []) ++
          before.filterMap (Notice.ofEvent now)
        (∃ rest, e.notices = told ++ .moved now (some place.position) (some (b,place.gestureTimeMs)) :: rest) ∧
        Rested cfg.host.routing.accept (watch.next cfg.host.routing.accept told) now place.position r.owner ∧
        ∀ x, SecureAction.Observation.sample x ∈ (watch.next cfg.host.routing.accept told).seen →
          ∃ before v, before <+: pre ∧ Last mode p before (.shown v) ∧
            x.ctx = v.context cfg.host.routing.accept

/-- PRIMARY SPEC
H-4, H-8. `secure_hold_reachable` for the native drivers. Whenever a protected target got the release of a
press in a run, with or without a tap, the release was an accepted event of one budget, and not one that the
validator made up. After the events of the same pointer frame that came before it the hold was still short,
and no view published since the press had another layer over any part of the target or another text in it. A new start of the
monitor during the hold changes nothing here. -/
def native_secure_hold : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) saved (entries : List (Entry σ μ ε ρ lim)),
    Run mode p cfg s saved entries → ∀ all, Trace mode p entries all →
    ∀ left d right b q tap, all = left ++ d :: right → d.signal = .up b q tap →
      let owner := d.recipient.owner
      (owner.id.secureDefault || cfg.host.routing.secure owner.id) = true →
      ∃ pre e post watch before after, entries = pre ++ e :: post ∧
        (∃ first rest, Trace mode p pre first ∧ left = first ++ rest) ∧
        e.feed.events e.prior = before ++ ⟨.pointer q,false⟩ :: after ∧ q.action = .up b ∧
        Watched mode p cfg.host.routing.accept pre watch ∧
        let now := e.prior.host.clock.now
        let told := (if e.restarted then [.restart] else []) ++ before.filterMap (Notice.ofEvent now)
        HeldShort (watch.next cfg.host.routing.accept told) now b d.recipient q.gestureTimeMs

/-- PRIMARY SPEC
H-4, H-8. **A click on a protected button is short by the stamps of the display too**, on Windows and macOS. Their drivers keep the
stamps beside the events (`Entry.stamp`), and they compare them before each release (`Measured`). `win_made` and `mac_made` say that
they do. Whenever a protected target got a release in such a run, with or without a tap, the release was an accepted event of one
budget, and its stamp is not `Limits.secureHold` or more after that of the last press of the same button (`presses`). A
second press of a button that is held is none. If the clock of the display went back, or one of the two has no stamp, or
`Limits.secureHold` is zero, the stamps say nothing (`Grab.tooLong`), and `native_secure_hold` alone limits the time. By
`native_grab` the press of a release that comes too late ends with exactly one cancellation. -/
def native_stamps_short : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) saved (entries : List (Entry σ μ ε ρ lim)),
    Run mode p cfg s saved entries → Measured entries → ∀ all, Trace mode p entries all →
    ∀ left d right b q tap, all = left ++ d :: right → d.signal = .up b q tap →
      let owner := d.recipient.owner
      (owner.id.secureDefault || cfg.host.routing.secure owner.id) = true →
      ∃ pre e post before after, entries = pre ++ e :: post ∧
        (∃ first rest, Trace mode p pre first ∧ left = first ++ rest) ∧
        e.feed.events e.prior = before ++ ⟨.pointer q,false⟩ :: after ∧ q.action = .up b ∧
        Grab.tooLong lim ((presses pre).stamp b) e.stamp = false

/-- PRIMARY SPEC
H-4. In every run of a native driver, everything that was given to the targets of the pointer is one trace of
presses, observations, releases and cancellations. It is a function of the entries. It begins with nothing
held and ends with what the router of the stored window holds. So a press ends with exactly one release or one
cancellation, both to the view that it chose, and nobody else is given anything before that. Pointer frames,
failed resizes, a new scale and the loss of the pointing device are entries of such a run. -/
def native_grab : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) saved (entries : List (Entry σ μ ε ρ lim)),
    Run mode p cfg s saved entries →
      let held := Grab.token s.host.route.grab
      ∃ all, Trace mode p entries all ∧ (∀ other, Trace mode p entries other → other = all) ∧
        Grab.Paired none all held ∧ OnlyOwner all held

/-- PRIMARY SPEC
H-4. The loss of the pointing device ends a grab at once, in every run of a native driver. The budget that
reports it gives the holder exactly one cancellation. It gives nobody a press, a release or a tap, and after
its events nothing is held. Only Wayland reports such a loss. -/
def native_device_loss : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) saved (entries : List (Entry σ μ ε ρ lim)),
    Run mode p cfg s saved entries → ∀ pre (e : Entry σ μ ε ρ lim) post,
    entries = pre ++ e :: post → e.feed = .lost →
      (e.feed.incoming p e.prior).state.route.grab = none ∧
      (∀ g, e.prior.host.route.grab = some g → ∃ before r after,
        e.feed.sent e.prior = before ++ ⟨r,.cancel g.button⟩ :: after ∧ r.owner = g.recipient.owner ∧
          ∀ d ∈ before ++ after, Grab.observation d.signal = true) ∧
      ∀ d ∈ e.feed.sent e.prior, (∃ b, d.signal = .cancel b) ∨ Grab.observation d.signal = true

/-- SECONDARY SPEC
V-5. Such runs exist, and they do show views. The first budget of every program is one. If it reports a
published view, then a view is on the replayed screen, and the router has its tree. `first_view_exists` and
`area_view_exists` say when it does report one. -/
def native_first_view : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    let r := Runtime.startWith mode p cfg
    ∃ entries, Run mode p cfg r.1 none entries ∧
      (r.2.published = true → ∃ v, Last mode p entries (.shown v) ∧ r.1.host.route.root = some v.root)

/-- PRIMARY SPEC
H-1, H-4, H-8, H-9, V-5, V-10. Every initialized run of the Wayland loop, for every answer of the system,
gives a run of `Runtime.Native` with the policy of the application. Its state is the stored one, and its
entries are the budgets of the recorded calls of the backend.

The clock: before every portion of bytes of the display the backend got a new reading, and between the two it
got neither another reading nor other bytes. A reading is one budget with this time, counted from the start of
the window. -/
def wayland_native : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Wayland.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Wayland.Loop.State σ μ ε ρ τ δ lim) (d : Wayland.Loop.Desk),
    Wayland.Loop.History p cfg mode s d → ∀ rt, s.program.runtime = some rt →
    ∃ calls epoch last entries, ∃ rc : Runtime.Config μ lim, Timely Wayland.Loop.tick calls ∧
      Wayland.Backend.History.Recorded p {cfg.backend with clipboard := true} mode 0 calls s.current epoch rt
        last entries ∧ rc.host = cfg.backend.host ∧
      Run mode p rc rt (Wayland.Backend.History.held s.program)
        (entries.map (Wayland.Backend.History.Entry.native mode p)) ∧
      ∀ now r, Wayland.Backend.step s.program (.clock now) = .ok r → ∃ next host x,
        Wayland.Backend.History.Recorded p {cfg.backend with clipboard := true} mode 0
          (calls ++ [.step (.clock now)]) r epoch next host (entries ++ [x]) ∧
          x.budget = .input .direct (.clock (now - epoch))

/-- PRIMARY SPEC
H-8. Where the readings of the Wayland loop come from. Bytes that arrive are kept, and the time of the loop is
then at least the time that was read after they had arrived. The time never goes back. The backend gets bytes
only if they were chosen from the kept ones in a turn that gave it the time of the loop, so the reading is not
older than the arrival. This holds for each turn, from every state in which no reading waits, and all states
of a run are such states. How long the bytes had waited in the socket is not known here. -/
def wayland_clock : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Wayland.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s t : Wayland.Loop.State σ μ ε ρ τ δ lim) (d e : Wayland.Loop.Desk)
    sample action, Wayland.Loop.History p cfg mode s d → s.plan sample = .ok action →
      (d.Gives action (.ok t) e → s.time ≤ t.time ∧
        ∃ tag, Wayland.Loop.Advance s tag t ∧ Wayland.Loop.Timing s t tag) ∧
      ∀ endpoint cap resume bytes depth now, action = .recv endpoint cap resume →
        bytes.isEmpty = false → resume (some (bytes,depth)) now = .ok t →
        t.arrived = s.arrived ++ bytes ∧ now ≤ t.time

/-- PRIMARY SPEC
H-1, H-4, H-8, H-9, V-5, V-10. Every initialized run of the Win32 loop, for every host, gives a run of
`Runtime.Native` with the policy of the application. Its state is the stored one, and its entries are the budgets
of the recorded operations of the backend, one for each. This driver never skips samples. It starts the monitor of
protected actions anew only before a press with a stamp, and `win_made` says why.

The clock: before every record of the window the backend got a new reading, and between the two it got neither
another reading nor another record. A reading is one budget with this time, counted from the start of the
window. -/
def win_native : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Win.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (driver : Win.Loop.Ops (EStateM Error ω) μ ε ρ τ) initial past
    (s : Win.Loop.State σ μ ε ρ τ lim) w,
    Win.Loop.Transfer.Steps p cfg mode driver initial past s w → ∀ session, s.session? = some session →
    ∃ look epoch bytes ops entries last, ∃ rc : Runtime.Config μ lim, ∃ late, Timely Win.Loop.tick ops ∧
      Win.Backend.History.Recorded p (Win.Loop.Transfer.config cfg look) mode epoch bytes ops session entries
        last ∧ rc.host = cfg.backend.host ∧
      Run mode p rc session.1.runtime (Win.Backend.History.held session.1)
        (Win.Backend.History.natives late ops entries) ∧
      late.length = entries.length ∧ entries.length = ops.length + 1 ∧
      Win.Backend.History.OnlyLate (Win.Backend.History.natives late ops entries) ∧
      ∀ now r, Win.Backend.step session.1 (.clock now) = .ok r → ∃ entry,
        Win.Backend.History.Recorded p (Win.Loop.Transfer.config cfg look) mode epoch bytes
          (ops ++ [.step (.clock now)]) r (entries ++ [entry]) entry.output ∧
          entry.input = .clock (now - epoch)

/-- PRIMARY SPEC
H-8. Where the readings of the Win32 loop come from. If a wait brings a record that the program is to get, the
record waits, and the same turn gives the backend the time of the loop. That time is not less than the one that
was read after the record had come. The time never goes back, and the backend gets a record only if it is the
one that waited. This holds for each turn of a run. How long the event had waited in the system, and which moves
of the pointer the system had already joined, is not known here. -/
def win_clock : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Win.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (driver : Win.Loop.Ops (EStateM Error ω) μ ε ρ τ) initial past
    (s n : Win.Loop.State σ μ ε ρ τ lim) w,
    Win.Loop.Transfer.Steps p cfg mode driver initial past s w →
      (∀ act, Win.Loop.Turn s n act → s.time ≤ n.time ∧ Win.Loop.Timing s n) ∧
      ∀ t ns resume record now, s.plan t = .ok (.poll ns resume) → resume (some record) now = .ok n →
        s.reading = none → n.reading = some record →
        now ≤ n.time ∧ ∃ b o session, s.session? = some (b,o) ∧
          Win.Backend.step b (.clock n.time) = .ok session ∧ n.session? = some session

/-- PRIMARY SPEC
H-1, H-4, H-8, H-9, V-5, V-10. Every initialized run of the AppKit loop, for every host, gives a run of
`Runtime.Native` with the policy of the application. Its state is the stored one, and its entries are the budgets
of the recorded calls of the backend. Each entry says whether the driver started the monitor of protected actions
anew before it, and these are the marks of the calls, in order.

The clock: before every record of the shim the backend got a new reading, and between the two it got neither
another reading nor another record. A reading is one budget with this time, counted from the start of the
window. -/
def mac_native : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Mac.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (services : Mac.Service.Config σ μ)
    (driver : Mac.Loop.Observation.Driver ω μ ε ρ τ) initial past
    (s : Mac.Loop.State σ μ ε ρ τ lim) w,
    Mac.Loop.Dispatch.Steps p cfg mode services driver initial past s w → ∀ session, s.session? = some session →
    ∃ epoch calls records entries, ∃ rc : Runtime.Config μ lim, Timely Mac.Loop.tick calls ∧
      Mac.Backend.Recorded p cfg.backend mode epoch services calls session records entries ∧
      rc.host = cfg.backend.host ∧ Run mode p rc session.1.runtime (Mac.Backend.held session.1) entries ∧
      entries.map (·.restarted) = false :: calls.map Prod.fst ∧
      ∀ now r, Mac.Backend.step session.1 (.clock now) = .ok r → ∃ record x,
        Mac.Backend.Recorded p cfg.backend mode epoch services (calls ++ [(false,.step (.clock now))]) r
          (records ++ [record]) (entries ++ [Mac.Backend.native false none x]) ∧ x.input = .clock (now - epoch)

/-- PRIMARY SPEC
H-8. Where the readings of the AppKit loop come from. If a wait brings a record that the program is to get, the
record waits, and the same turn gives the backend the time of the loop. That time is not less than the one that
was read after the record had come. The time never goes back, and the backend gets a record only if it is the
one that waited. This holds for each turn of a run. A record that was read ahead gets the later reading of its
own wait. How long an event had waited in the system, and which moves of the pointer AppKit had already joined,
is not known here. `mac_made` uses the stamps of the events for the first. -/
def mac_clock : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Mac.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (services : Mac.Service.Config σ μ)
    (driver : Mac.Loop.Observation.Driver ω μ ε ρ τ) initial past
    (s n : Mac.Loop.State σ μ ε ρ τ lim) w,
    Mac.Loop.Dispatch.Steps p cfg mode services driver initial past s w →
      (∀ act, Mac.Loop.OneTurn s n act → s.instant ≤ n.instant ∧ Mac.Loop.Timing s n) ∧
      ∀ t ms resume record now, s.plan t = .ok (.poll ms resume) → resume (some record) now = .ok n →
        s.staging = none → n.staging = some record →
        now ≤ n.instant ∧ ∃ b o session, s.session? = some (b,o) ∧
          Mac.Backend.step b (.clock n.instant) = .ok session ∧ n.session? = some session

/-- PRIMARY SPEC
H-8, H-9. On macOS a merge that skips samples is a new start of the monitor. This holds in each turn of every run,
for every host.

If a wait goes on with a record that stands for several, the loop notes it, and the record is no report about
full screen. It then waits for the window, unless the time of `Config.stopAfter` is over. A record that waits keeps
its place and this note in every turn, until the window closes or gets the record. If the window gets it, then
through a call with the mark. The budget of such a call begins with a new start: the first thing that the monitor
hears is `restart`, and the state that the budget gets has an empty monitor. So no rest from before the skipped
places counts for a protected press (`native_secure_press`). -/
def mac_merge_restarts : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Mac.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (services : Mac.Service.Config σ μ)
    (driver : Mac.Loop.Observation.Driver ω μ ε ρ τ) initial past
    (s : Mac.Loop.State σ μ ε ρ τ lim) w,
    Mac.Loop.Dispatch.Steps p cfg mode services driver initial past s w →
      (∀ t u ms resume n v, driver.ops.now w = .ok t u → s.plan t = .ok (.poll ms resume) →
        driver.perform s w = .ok (.ok (.inr n)) v → ∃ got x sample,
          s.read driver.ops ms u = .ok got x ∧ driver.ops.now x = .ok sample v ∧ (1 < got.count →
            n.merged = true ∧ ∃ record, got.record = some record ∧ Mac.Service.fullScreen? record = none ∧
              (n.staging = some record ∨ s.expired (max (s.time t) sample) = true))) ∧
      ∀ record, s.staging = some record → s.merged = true → Mac.Service.fullScreen? record = none →
        ∀ n act, Mac.Loop.OneTurn s n act → (n.staging = some record ∧ n.merged = true) ∨
          n.staging = none ∧ ∃ b o r, s.session? = some (b,o) ∧ n.session? = some r ∧
            (Mac.Backend.step b (.native (.window .closed)) = .ok r ∨
              Mac.Backend.step (b.marked true) (.display record) = .ok r ∧
              ∀ epoch calls records entries,
                Mac.Backend.Recorded p cfg.backend mode epoch services calls (b,o) records entries →
                ∃ item x, Mac.Backend.Recorded p cfg.backend mode epoch services
                    (calls ++ [(true,.step (.display record))]) r (records ++ [item])
                    (entries ++ [Mac.Backend.native true (Mac.Event.stamp? record) x]) ∧
                  x.prior.host.route.gate = {} ∧ ∃ rest,
                    (Mac.Backend.native true (Mac.Event.stamp? record) x).notices = .restart :: rest)

/-! ### A press that waited (docs/publications.md §4) -/

/-- PRIMARY SPEC
H-8. `press_made` for the native drivers. In every run in which the driver asked before each press (`Punctual`),
a press on a protected target counts only if it was made after the rest: in the time at which the events were read,
as in `native_secure_press`, and also in the time of the display, if it has a stamp (`RestedThrough`). The press is
an event of the display in the feed of this budget. What the display had said before includes the earlier events of
the same pointer frame. A stamp is in the event, or the entry has it beside the event. `wayland_made`,
`win_made` and `mac_made` say that the drivers do ask. -/
def native_press_made : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) saved (entries : List (Entry σ μ ε ρ lim)),
    0 < lim.secureDelay → Run mode p cfg s saved entries → SecureAction.Punctual lim (arrivals entries) →
    ∀ all, Trace mode p entries all → ∀ left r b place right, all = left ++ ⟨r,.down b place⟩ :: right →
      (r.owner.id.secureDefault || cfg.host.routing.secure r.owner.id) = true →
      ∃ pre e post watch before after, entries = pre ++ e :: post ∧
        (∃ first rest, Trace mode p pre first ∧ left = first ++ rest) ∧
        e.feed.events e.prior = before ++ ⟨.pointer place,false⟩ :: after ∧
        Watched mode p cfg.host.routing.accept pre watch ∧
        ∃ earlier press later, e.feed.raw = earlier ++ .pointer press :: later ∧ press.action = .down b ∧
          RawEvent.clamp lim (.pointer press) = .pointer place ∧
          let now := e.prior.host.clock.now
          let told := (if e.restarted then [.restart] else []) ++
            before.filterMap (Notice.ofEvent now)
          RestedThrough cfg.host.routing.accept (watch.next cfg.host.routing.accept told) now place.position
            r.owner (SecureAction.heard (arrivals pre) ++
              SecureAction.readings now (SecureAction.dated e.stamp earlier)) (e.stamp.or press.gestureTimeMs)

/-- PRIMARY SPEC
H-8. The Wayland driver asks before each press. Every initialized run of its loop, for every answer of the system,
gives a run of `Runtime.Native` as in `wayland_native`, and in it no press was read that the stamps show to be made
before its rest was over. So `native_press_made` holds for all presses of it. -/
def wayland_made : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Wayland.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (s : Wayland.Loop.State σ μ ε ρ τ δ lim) (d : Wayland.Loop.Desk),
    Wayland.Loop.History p cfg mode s d → ∀ rt, s.program.runtime = some rt →
    ∃ calls epoch last entries, ∃ rc : Runtime.Config μ lim,
      Wayland.Backend.History.Recorded p {cfg.backend with clipboard := true} mode 0 calls s.current epoch rt
        last entries ∧ rc.host = cfg.backend.host ∧
      let native := entries.map (Wayland.Backend.History.Entry.native mode p)
      Run mode p rc rt (Wayland.Backend.History.held s.program) native ∧
        SecureAction.Punctual lim (arrivals native)

/-- PRIMARY SPEC
H-8. The Win32 driver asks before each press. Every initialized run of its loop, for every host, gives a run of
`Runtime.Native` as in `win_native`, and in it no press was read that the stamps show to be made before its rest was
over. So `native_press_made` holds for all presses of it. The driver also compares the stamps of each release with those of its press,
so `native_stamps_short` holds for all clicks of it. The stamps are those of the records: each record that the
window got has its own entry, with the time in its bytes (`Win.Event.stamp?`), or with none if it has none. The
program does not get a stamp, so none of its taps and gestures depends on one. -/
def win_made : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Win.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (driver : Win.Loop.Ops (EStateM Error ω) μ ε ρ τ) initial past
    (s : Win.Loop.State σ μ ε ρ τ lim) w,
    Win.Loop.Transfer.Steps p cfg mode driver initial past s w → ∀ session, s.session? = some session →
    ∃ look epoch bytes ops entries last late, ∃ rc : Runtime.Config μ lim,
      Win.Backend.History.Recorded p (Win.Loop.Transfer.config cfg look) mode epoch bytes ops session entries
        last ∧ rc.host = cfg.backend.host ∧
      let native := Win.Backend.History.natives late ops entries
      Run mode p rc session.1.runtime (Win.Backend.History.held session.1) native ∧
        SecureAction.Punctual lim (arrivals native) ∧ Measured native ∧
        native.map (·.stamp) = none :: ops.map (fun
          | .step (.display b) => Win.Event.stamp? b
          | _ => none) ∧
        ∀ e ∈ native, ∀ q, e.feed = .input (.native (.pointer q)) → q.gestureTimeMs = none

/-- PRIMARY SPEC
H-8. The AppKit driver asks before each press. Every initialized run of its loop, for every host, gives a run of
`Runtime.Native` as in `mac_native`, and in it no press was read that the stamps show to be made before its rest was
over. So `native_press_made` holds for all presses of it. The driver also compares the stamps of each release with those of its press,
so `native_stamps_short` holds for all clicks of it. The stamps are those of the records: each record that the
window got has its own entry, with the time in its bytes (`Mac.Event.stamp?`), or with none if it has none. A record
that stands for several has the time of the last one. The program does not get a stamp, so none of its taps and
gestures depends on one. -/
def mac_made : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Mac.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (services : Mac.Service.Config σ μ)
    (driver : Mac.Loop.Observation.Driver ω μ ε ρ τ) initial past
    (s : Mac.Loop.State σ μ ε ρ τ lim) w,
    Mac.Loop.Dispatch.Steps p cfg mode services driver initial past s w →
    ∀ session, s.session? = some session →
    ∃ epoch calls records entries, ∃ rc : Runtime.Config μ lim,
      Mac.Backend.Recorded p cfg.backend mode epoch services calls session records entries ∧
      rc.host = cfg.backend.host ∧
      Run mode p rc session.1.runtime (Mac.Backend.held session.1) entries ∧
      SecureAction.Punctual lim (arrivals entries) ∧ Measured entries ∧
      entries.map (·.stamp) = none :: calls.map (fun
        | (_,.step (.display b)) => Mac.Event.stamp? b
        | _ => none) ∧
      ∀ e ∈ entries, ∀ q, e.feed = .input (.native (.pointer q)) → q.gestureTimeMs = none

/-- SECONDARY SPEC
H-8. On macOS a time starts the rest anew only for a press. Take any turn with a record that waits. If the window
gets it, then with a new start exactly if the record stands for several and is no report about full screen, or if
the window finds it late. It finds a record late only if it has a time and is read as a press of a button. -/
def mac_late_marks : Prop :=
  ∀ {σ μ ε ρ τ ω : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Mac.Loop.Config μ lim)
    (mode : Runtime.Mode μ) (services : Mac.Service.Config σ μ)
    (driver : Mac.Loop.Observation.Driver ω μ ε ρ τ) initial past
    (s : Mac.Loop.State σ μ ε ρ τ lim) w,
    Mac.Loop.Dispatch.Steps p cfg mode services driver initial past s w →
    ∀ record, s.staging = some record → ∀ n act, Mac.Loop.OneTurn s n act →
      n.staging = some record ∨ n.staging = none ∧ ∃ b o r, s.session? = some (b,o) ∧ n.session? = some r ∧
        (Mac.Backend.step b (.native (.window .closed)) = .ok r ∨
          Mac.Backend.step (b.marked
            ((s.merged && (Mac.Service.fullScreen? record).isNone) || b.late (.display record)))
              (.display record) = .ok r ∧
          (b.late (.display record) = true → ∃ t e q button, Mac.Event.stamp? record = some t ∧
            Mac.Event.decode lim record = .ok e ∧ e.raw = .pointer q ∧ q.action = .down button))

end LeanGtk.Spec
