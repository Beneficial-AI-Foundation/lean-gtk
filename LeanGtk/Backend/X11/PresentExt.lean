import LeanGtk.App.Fast.Vsync
import LeanGtk.Backend.X11.Wire.Error
import LeanGtk.Backend.X11.Wire.PresentEvent

/-! # One window's refresh notifications (Plan.md §3.3, §4.10 B-2, B-6, §8.4 "present")

The joint between the Present extension and the frame clock of `App/Fast/Vsync`. A `Ticker`
names the window that asks and the event context that receives the answers. It turns a serial
of the clock into a request, and an event of the server into an answer for the clock.

Every request asks for the *next* refresh (target 0, divisor 1), so no counter of the server
is stored or sent back. Nothing here is wired into the loops. See `docs/perf/pacing.md`.
-/

namespace LeanGtk.X11.PresentExt
open Wire

/-- One selected window on one connection. -/
structure Ticker where
  extension : Extension
  context : UInt32
  window : UInt32
  deriving DecidableEq, Repr

namespace Ticker

/-- Begin or end the delivery of completion events. -/
def select (t : Ticker) (enable : Bool) : Operation := .select t.context t.window enable

/-- Ask for the next refresh under a serial of the clock. -/
def request (t : Ticker) (serial : UInt32) : Operation := .notify {window := t.window,serial}

/-- An answer for the clock: a real completion of a NotifyMSC for this window and context.
Whether the serial is the awaited one is for the clock to decide. -/
def notice? (t : Ticker) (event : ServerEvent) : Option Vsync.Notice := do
  let c ← complete? t.extension event
  guard (c.kind == 1 && c.context == t.context && c.window == t.window)
  return ⟨c.serial,c.msc,c.ust⟩

/-- An error for one of the ticker's own requests means that the timer has to do. -/
def refused (t : Ticker) (err : ServerError) : Bool := err.major == t.extension.opcode

/-- Every request of a selected window passes the encoder's checks. -/
theorem request_valid (t : Ticker) (serial : UInt32) (h : t.window ≠ 0) :
    (t.request serial).valid := by
  simp [request,Operation.valid,Notify.valid,h]

/-- An answer comes only from a completion that names this window and context. -/
theorem notice_complete {t : Ticker} {event : ServerEvent} {n : Vsync.Notice}
    (h : t.notice? event = some n) :
    ∃ mode, complete? t.extension event =
      some ⟨1,mode,t.context,t.window,n.serial,n.ust,n.msc⟩ := by
  simp only [notice?,guard,bind,Option.bind] at h
  split at h
  · contradiction
  rename_i c found
  dsimp only at h
  split at h
  · contradiction
  rename_i checked
  split at checked
  · rename_i ours
    simp only [Bool.and_eq_true,beq_iff_eq] at ours
    cases h
    refine ⟨c.mode,?_⟩
    rw [found,← ours.1.1,← ours.1.2,← ours.2]
  · contradiction

end Ticker
end LeanGtk.X11.PresentExt
