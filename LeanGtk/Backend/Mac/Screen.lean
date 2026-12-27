import LeanGtk.App.Activation

/-! # Full screen of the AppKit window (Plan.md §3.4, §4.10 B-9; docs/requests-plan.md §5.10)

macOS animates the way into full screen and out of it, and the user can start both too. The shim reports
every change that is over, also one that failed, with the state that the window has then. `Screen` is what
the loop knows about it, and decides when to ask.

* **What counts as a wish.** A shown view asks for full screen or for none. It counts when it is another one
  than that of the view before. So nothing is asked after a change by the user alone.
* **One change at a time.** After a request the loop waits for the report. A wish of that time is kept, and
  the request for it follows right after the report. The shim may also say that it did not ask AppKit,
  because the user changes the window at this moment. A report comes then too, and the wish is kept.
* **A program that follows.** `Sub.fullScreen` tells the program each report. If its next view just agrees
  with that, it is no new wish. Else a program that copies the report into its model would take back what
  it asked during the change, and then ask for it again, for ever.
* **No report.** AppKit can refuse without a word, for example while a file panel is open. After `patience`
  the loop stops waiting and counts a refusal. A request that AppKit took is not repeated. One that the shim
  did not pass on is.
* **The largest size.** AppKit gives a window with a largest size no full screen. So the window has none
  while full screen is asked for, while the window has it, and during a change. It gets its bounds again
  after every report. -/

namespace LeanGtk.Mac

/-- What the loop knows about full screen. -/
structure Screen where
  /-- What the window had by the last report. -/
  has : Bool := false
  /-- What the last shown view asks for. -/
  wish : Bool := false
  /-- The view changed its wish, and AppKit was not asked for it yet. -/
  fresh : Bool := false
  /-- A change is under way, and the loop waits for its report until then. -/
  until? : Option Instant := none
  /-- A change ended since the window got its bounds. -/
  stale : Bool := false
  deriving DecidableEq, Repr

namespace Screen

/-- How long the loop waits for a report: ten seconds. The animation takes about one. -/
@[noinline] def patience : Duration := 10000000000

/-- A wish that the window fulfils is done, unless a change is under way. -/
def settle (s : Screen) : Screen :=
  {s with fresh := s.fresh && (s.until?.isSome || s.wish != s.has)}

/-- A view that asks for `wish` is shown. `told` is the report that the program was told in the same turn. -/
def view (s : Screen) (told : Option Bool) (wish : Bool) : Screen :=
  if wish = s.wish then s else {s with wish,fresh := told != some wish}.settle

/-- The state to ask AppKit for now. -/
def due (s : Screen) : Option Bool :=
  if s.fresh && s.until?.isNone && s.wish != s.has then some s.wish else none

/-- The shim was asked. If it did not pass the request on, a change was under way already. -/
def asked (s : Screen) (now : Instant) (taken : Bool) : Screen :=
  {s with fresh := !taken,until? := some (now+patience)}

/-- The host has no full screen. -/
def refused (s : Screen) : Screen := {s with fresh := false}

/-- A change is over, and the window has this state. -/
def report (s : Screen) (has : Bool) : Screen := {s with has,until? := none,stale := true}.settle

/-- The report did not come in time. -/
def lapse (s : Screen) : Screen := {s with until? := none,stale := true}.settle

/-- Whether the loop has waited long enough. -/
def late (s : Screen) (now : Instant) : Bool := s.until?.any (· ≤ now)

/-- The window got its bounds. -/
def bounded (s : Screen) : Screen := {s with stale := false}

/-- Whether the largest size does not apply. -/
def free (s : Screen) : Bool := s.wish || s.has || s.until?.isSome

/-- The same wish again changes nothing. -/
theorem view_same (s : Screen) (told : Option Bool) : s.view told s.wish = s := ite_eq_left rfl

/-- A request is only due for a wish that is not asked yet and not fulfilled, with no change under way. -/
theorem due_some (s : Screen) (on : Bool) :
    s.due = some on ↔ s.wish = on ∧ s.has = !on ∧ s.fresh = true ∧ s.until? = none := by
  rcases s with ⟨has,wish,fresh,u,stale⟩
  cases u <;> cases has <;> cases wish <;> cases fresh <;> cases on <;> simp [due]

/-- What a view must do to be a new wish. -/
theorem view_fresh (s : Screen) (told : Option Bool) (wish : Bool)
    (h : (s.view told wish).fresh = true) :
    s.fresh = true ∨ (wish ≠ s.wish ∧ told ≠ some wish ∧ (s.view told wish).wish = wish) := by
  unfold view at h ⊢
  split at h
  · exact .inl h
  · next ne =>
    simp only [settle,Bool.and_eq_true,bne_iff_ne] at h
    exact .inr ⟨ne,h.1,by rw [ite_eq_right ne]; rfl⟩

/-- A report asks for nothing by itself. After it, a wish that is still to be asked for is due if the window
does not have it. -/
theorem report_due (s : Screen) (has : Bool) :
    (s.report has).due = if s.fresh && s.wish != has then some s.wish else none := by
  rcases s with ⟨h,wish,fresh,u,stale⟩
  cases has <;> cases wish <;> cases fresh <;> rfl

end Screen
end LeanGtk.Mac
