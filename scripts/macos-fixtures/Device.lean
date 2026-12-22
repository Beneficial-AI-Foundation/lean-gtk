import LeanGtk.Driver.MacAudio

/-! # A sound session on this Mac, whatever it has (Plan.md §4.15 M-10; docs/sound-plan.md §4.6)

Run by scripts/macos-sound.sh on the CI runner, which may have no sound device. Two outcomes are
right: the device takes the sound, or the session goes on in silence and gives a reason. The line
`OUTCOME` says which. In both the app sees the sound consumed and the exit is prompt. A device
that takes the stream but never asks for its sound is a third one, and a failure. -/
open LeanGtk LeanGtk.Audio

/-- 300 ms of a quiet square wave of 480 Hz. -/
private def tone : ByteArray := Id.run do
  let mut b := .empty
  for i in [0:14400] do
    b := if i % 100 < 50 then (b.push 200).push 0 else (b.push 56).push 255
  return b

private def show' (s : Status) : String :=
  s!"{repr s.state} accepted={s.accepted} delivered={s.delivered} queued={s.queued} dropped={s.dropped} underruns={s.underruns}"

def main : IO UInt32 := do
  let out ← IO.getStdout
  let begun ← IO.monoMsNow
  let say (s : String) : IO Unit := do
    out.putStrLn s!"  [{(← IO.monoMsNow) - begun} ms] {s}"
    out.flush
  let log ← IO.mkRef #[]
  let hear (s : String) : IO Unit := do
    log.modify (·.push s)
    say s!"log: {s}"
  let id : StreamId := 0
  let (last, left) ← Driver.MacAudio.withSession { applicationName := "macos-sound", log := hear } fun sound => do
    let ask (what : String) (r : Request) : IO Status := do
      let some s ← sound.handle r | throw (.userError s!"{what}: no answer")
      say s!"{what}: {show' s}"
      return s
    discard (ask "start" (.start id { rate := 48000, channels := .mono } { maxQueue := 1000000000 }))
    discard (sound.handle (.write id tone))
    let mut s ← ask "written" (.query id)
    for _ in [0:60] do
      if s.queued == 0 then break
      IO.sleep 50
      let some next ← sound.handle (.query id) | throw (.userError "query: no answer")
      s := next
    say s!"after waiting: {show' s}"
    discard (ask "stop" (.stop id))
    return (s, ← IO.monoMsNow)
  let exit := (← IO.monoMsNow) - left
  say s!"the session took {exit} ms to end"
  let mut bad := false
  unless last.accepted == 14400 && last.queued == 0 && last.dropped == 0 do
    say "FAILED: the sound was not consumed"
    bad := true
  unless exit ≤ 5000 do
    say "FAILED: the exit was not prompt"
    bad := true
  match last.state with
  | .playing =>
    if last.queued == 0 then say "OUTCOME: AudioToolbox took all of the sound; nobody listened"
    else say "OUTCOME: AudioToolbox opened the stream but stopped asking for sound"
  | .failed reason =>
    say s!"OUTCOME: silent fall-back, no sound was played: {reason}"
    unless (← log.get).contains reason do
      say "FAILED: the reason is not in the log"
      bad := true
  | s =>
    say s!"FAILED: the state is {repr s}"
    bad := true
  return if bad then 1 else 0
