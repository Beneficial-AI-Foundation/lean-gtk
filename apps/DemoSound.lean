import LeanGtk.App.SoundBoard
import LeanGtk.Driver.Audio
import LeanGtk.Driver.Run

/-! # The sound board on X11 and Windows (Plan.md §5.10, §4.11 C-0)

Run demo-sound, or demo-sound --mute for no sound: then it opens no sound session, connects
to no sound server and reads no cookie file. --measure SECONDS ends the program after that
time and prints the counters of every sound stream it opened.

Keys 1 to 8, the mouse, or Tab and Space play the pads. Escape stops all sounds. Sound goes to
the user's sound server, or on Windows to the default device. Without one the demo runs silently and says why, in the window and
once on standard error.
-/
open LeanGtk LeanGtk.SoundBoard

private structure Options where
  mute : Bool := false
  measure : Option Nat := none

private def options : List String → Options → Option Options
  | [],o => some o
  | "--mute" :: rest,o => options rest {o with mute := true}
  | "--measure" :: n :: rest,o => do
    let n ← n.toNat?
    guard (0 < n && n ≤ 3600)
    options rest {o with measure := some n}
  | _,_ => none

/-- Open a sound session unless muted, and run the board until its window closes. -/
def main (args : List String) : IO UInt32 := do
  let some o := options args {}
    | IO.eprintln "usage: demo-sound [--mute] [--measure SECONDS] (1 to 3600)"
      return 2
  let p ← match program o.mute with
    | .ok p => pure p
    | .error e => throw (.userError (toString e))
  let cfg : Driver.Config := {
    size,interval,background := Theme.light.color .canvas,applicationName := "Sound board"
    stopAfter := o.measure.map (· * 1000000000)}
  -- A muted board has no effects.
  if o.mute then return (← Driver.run p cfg fun _ => pure none).code
  let told ← IO.mkRef false
  let log := fun reason => do
    unless ← told.swap true do IO.eprintln s!"The sound board is silent: {reason}"
  Driver.Audio.withSession {applicationName := "Sound board",streamName := "pads",log} fun sound => do
    let opened ← IO.mkRef 0
    let stats ← Driver.run p cfg fun | .audio r => do
      if let .start id .. := r then opened.set (id+1)
      return (← sound.handle r).map (r.id,·)
    if o.measure.isSome then
      IO.println s!"Sound board uploads={stats.frames} elapsed_ns={stats.elapsed} streams={← opened.get}"
      for id in [:← opened.get] do
        if let some s ← sound.handle (.query id) then
          IO.println s!"stream {id} accepted={s.accepted} delivered={s.delivered} queued={s.queued} dropped={s.dropped} underruns={s.underruns}"
    return stats.code
