import LeanGtk.Driver.Worker
import LeanGtk.Driver.Fonts
import LeanGtk.Backend.Win.Loop
import LeanGtk.Backend.X11.Loop
/-! # Win32 driver (Plan.md §3.4, §4.10 B-9; docs/windows.md)

The foreign functions exist on every system. Where there is no window code they refuse, see
`c/win/lgtk_win_lean.c`.

With `late`, an answer from another thread is queued and then calls `wake`. The shim remembers the
call until a wait ends without a record, and `Win.Loop` asks for answers after every wait before it
blocks again. So no answer is overlooked, and without `late` nothing calls `wake`. -/
namespace LeanGtk.Driver.Win
@[extern "lgtk_win_lean_now"] private opaque now : IO Nat
@[extern "lgtk_win_lean_open"] private opaque openWindow (w h : UInt32) (title : @& String) : IO Unit
@[extern "lgtk_win_lean_configure"] private opaque configure (title : @& String)
    (minW minH maxW maxH : UInt32) (full : Bool) : IO Unit
@[extern "lgtk_win_lean_close"] private opaque closeWindow : IO Unit
@[extern "lgtk_win_lean_next"] private opaque next (ns : UInt64) : IO (Option ByteArray)
@[extern "lgtk_win_lean_wake"] private opaque wakeWindow : IO Unit
@[extern "lgtk_win_lean_present"] private opaque present (w h row : UInt32) (rows : @& ByteArray) : IO Unit
@[extern "lgtk_win_lean_readback"] private opaque readback (w h : UInt32) : IO ByteArray

@[extern "lgtk_win_lean_copy"] private opaque copy (units : @& ByteArray) (deadline : UInt64) : IO Bool
@[extern "lgtk_win_lean_paste"] private opaque paste (most : UInt32) : IO (Option ByteArray)
@[extern "lgtk_win_lean_files"] private opaque files (serial : UInt32) : IO (Option ByteArray)
@[extern "lgtk_win_lean_dialog"] private opaque dialog (serial mode : UInt32)
    (title pattern extension : @& String) (deadline : UInt64) : IO Unit
@[extern "lgtk_win_lean_chosen"] private opaque chosen : IO (Option ByteArray)
@[extern "lgtk_win_lean_appearance"] private opaque appearance : IO ByteArray
@[extern "lgtk_win_lean_ime"] private opaque ime (serial x0 y0 x1 y1 : UInt32) : IO Unit
@[extern "lgtk_win_lean_pointer"] private opaque setPointer (shape : UInt32) : IO Unit
@[extern "lgtk_win_lean_publish"] private opaque publish (revision : UInt64) (rows : @& Mac.Ax.Rows) : IO Unit
@[extern "lgtk_win_lean_request"] private opaque request : IO (Option ByteArray)

@[extern "lgtk_win_lean_room"] private opaque screenRoom : IO UInt64
/-- The largest content that a window can have on the main screen beside the taskbar, in logical pixels. Ask for
it before `run`, to choose the size of a window that must fit. -/
def room : IO Size := do
  let n ← screenRoom
  return ⟨.ofPx (n >>> 32).toNat,.ofPx (n &&& 0xffffffff).toNat⟩

/-- End the present or the next wait of the window's loop, from any thread. It does not block. Without an
open window it does nothing. `run` calls it for late answers; a host with a loop of its own over
`operations` calls it after it has put an answer where `Jobs.Ops.arrived` finds it. -/
def wake : IO Unit := wakeWindow

/-- The native operations of `run`, for a host that runs `Win.Loop` itself. `shown` gets the time of
every frame. With `late`, the loop must run in `Late.within wake late`. -/
def operations {μ ε ρ : Type} (effect : ε → IO (Option ρ)) (shown : Instant → IO Unit := fun _ => pure ())
    (late : Option (LateEffects ε ρ) := none) : LeanGtk.Win.Loop.Ops IO μ ε ρ (_root_.Task μ) := {
  now, openWindow, closeWindow, next, readback, copy, files, chosen, appearance, publish, request
  jobs := jobOps effect late
  dialog := fun serial d deadline => dialog serial (LeanGtk.Win.Dialog.mode d.mode) d.title
    (LeanGtk.Win.Dialog.pattern d) (LeanGtk.Win.Dialog.extension d) deadline
  paste := fun most => paste most.toUInt32
  -- The program goes on with the shape before. The loop counts it.
  pointer := some fun shape => do
    try setPointer (LeanGtk.Win.Pointer.number shape); return true
    catch _ => return false
  -- The shim reads the coordinates as numbers with a sign.
  ime := fun a =>
    let n := fun (x : Int) => (Int32.ofInt x).toUInt32
    ime a.serial (n a.caret.x0) (n a.caret.y0) (n a.caret.x1) (n a.caret.y1)
  configure := fun s => configure s.title s.least.1 s.least.2 s.most.1 s.most.2 s.full
  present := fun w h row rows => do present w h row rows; shown (← now) }

/-- Run one window. The calling thread is the client; the window has a thread of its own. `shown`
gets the time of every frame. With `late` the handler in it takes the effects in place of `effect`,
and may leave one to be answered later from another thread (`Driver.Late`). -/
def run {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : LeanGtk.Win.Loop.Config μ lim)
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) (shown : Instant → IO Unit := fun _ => pure ())
    (late : Option (LateEffects ε ρ) := none) : IO LeanGtk.Win.Loop.Stats :=
  Late.within wake late do
    let ops := operations effect shown late
    drive (← checked (LeanGtk.Win.Loop.start p cfg mode)) (fun s => LeanGtk.Win.Loop.perform ops s >>= checked)
      (LeanGtk.Win.Loop.cleanup ops)

/-- Run with the settings of `Driver.run`. The ones about X11 have no effect. A fixed scale is an
error, because the monitor decides it here. `late` is as in `run`. -/
def runWith {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (cfg : Config) (effect : ε → IO (Option ρ))
    (mode : Runtime.Mode μ) (late : Option (LateEffects ε ρ) := none) : IO Stats := do
  if cfg.scale.isSome then checked (.error (.unsupported "Win32 with a fixed scale"))
  let times ← IO.mkRef (none : Option (Instant × Instant))
  let stats ← run (lim := .default) p {
      backend := {
        fonts := ← startupFonts cfg.fontDirectory, background := cfg.background
        host.interval := cfg.interval, applicationName := cfg.applicationName }
      size := cfg.size, stopAfter := cfg.stopAfter } effect mode
    (fun t => times.modify fun old => some ((old.map (·.1)).getD t, t)) late
  let (first, last) := (← times.get).getD (0, 0)
  return { code := stats.code, frames := stats.frames, first, last
           refused := stats.refused, refusal := stats.refusal }
end LeanGtk.Driver.Win
