import LeanGtk.Driver.Assets
import Tests.Fuzz.Font
import Tests.Fuzz.Events
import Tests.Fuzz.X11
import Tests.Fuzz.Pulse
import Tests.Fuzz.Wav
import Tests.Fuzz.Png
import Tests.Fuzz.DBus
import Tests.Fuzz.Wayland
import Tests.Fuzz.X11Ext
import Tests.Fuzz.Desktop
import Tests.Fuzz.Win
import Tests.Fuzz.MacMagnify
import Tests.Fuzz.MacWire
import Tests.Mac.Files
import Tests.Mac.Ime
import Tests.Diff.Frames
import Tests.Fuzz.Corpus

/-! # Local property campaigns (Plan.md §4.4 T-5, §9)

Run `lake exe fuzz font [cases [seed [start]]]`. Reproduce trial i with
`lake exe fuzz font 1 seed i`. The default campaign processes 100,000 mutations
of the six embedded sources under a budget of 300 s. `LGTK_FUZZ_WALL` sets
another number of seconds, and 0 removes the limit.

Run `lake exe fuzz events [cases [seed [start]]]` for H-3, H-4 and H-5.
Reproduce a single stream with `lake exe fuzz events 1 seed index`.

Run `lake exe fuzz x11 [cases [seed [start]]]` for the recorded server
stream. Replay a single mutation with `lake exe fuzz x11 1 seed index`.

Run `lake exe fuzz pulse [cases [seed [start]]]` for the sound client against
damaged server streams and hostile servers (M-5 to M-8, M-10). Replay a single
case with `lake exe fuzz pulse 1 seed index`; a failure is reduced and printed.

Run `lake exe fuzz wav [cases [seed [start]]]` for damaged sound files (M-4).
Replay a single file with `lake exe fuzz wav 1 seed index`; a failure is
reduced and printed as a hex dump.

Run `lake exe fuzz png [cases [seed [start]]]` for damaged PNG files, compared
with a second decoder. Replay a single file with `lake exe fuzz png 1 seed index`;
a failure is reduced and printed as a hex dump.

Run `lake exe fuzz dbus [cases [seed [start]]]` for damaged D-Bus streams (B-1 to
B-3), compared with a second reader and a model of the session. Replay a single
stream with `lake exe fuzz dbus 1 seed index`; a failure is reduced and printed.

Run `lake exe fuzz wayland [cases [seed [start]]]` for Wayland messages, keymaps and
whole sessions (B-1 to B-9), `lake exe fuzz x11ext [cases [seed [start]]]` for the
replies and events of the X11 extensions, XSETTINGS and dropped files, and
`lake exe fuzz desktop [cases [seed [start]]]` for the signals of IBus and the
answers of the settings portal. Each is compared with a second reader. Replay a
single case with `1 seed index`; a failure is reduced and printed.

Run `lake exe fuzz win [cases [seed [start]]]` for the event records of the Windows shim
(B-1, B-6), compared with a second reader. Replay with `lake exe fuzz win 1 seed index`.

Run `lake exe fuzz macfiles [cases [seed [start]]]` for the files that macOS hands over (B-1, C-4)
and `lake exe fuzz macime [cases [seed [start]]]` for the text of its input methods (B-1, H-10).
Run `lake exe fuzz macpinch [cases [seed [start]]]` for its pinch gesture (B-1, B-6, H-3), compared with a second
reader and a second repair of the stream. Run `lake exe fuzz macwire [cases [seed [start]]]` for the answers of its
pasteboard, menu choices, the appearance and accessibility actions (B-1, C-1, X-3), compared with a second reader.

Run `lake exe fuzz diff [cases [seed [start]]]` to compare cold and retained
frames. Defaults to 64 scenes. Replay with `lake exe fuzz diff 1 seed index`.

Run `lake exe fuzz corpus` to replay the kept inputs of `Tests/fuzz-corpus/`, and
`lake exe fuzz keep name target seed index origin…` to add a case to them.
Long campaigns run through `scripts/fuzz.sh --campaign`; see `docs/fuzzing.md`.
-/

open LeanGtk.Driver Tests.Fuzz.Font

private def fonts (count seed start : Nat) : IO UInt32 := do
  let t₀ ← IO.monoMsNow
  let budget ← match ← IO.getEnv "LGTK_FUZZ_WALL" with
    | none => pure 300
    | some s => match s.toNat? with
      | some n => pure n
      | none => IO.eprintln s!"LGTK_FUZZ_WALL={s} is no number of seconds"; return 2
  let mut corpus := #[]
  for asset in FontAsset.all do
    match source asset.fileName asset.bytes with
    | .ok s => corpus := corpus.push s
    | .error e =>
      IO.eprintln s!"{asset.fileName} failed to load: {e}"
      return 1
  if corpus.size != 6 then
    IO.eprintln "expected six bundled faces"
    return 1
  IO.println s!"font seed={seed} start={start} cases={count} sources={corpus.size} budget={budget}s"
  let mut rejected := 0
  let mut outlineErrors := 0
  let mut validOutlines := 0
  for i in [start:start+count] do
    let some s := corpus[i % corpus.size]? | return 1
    match trial s seed i (i / corpus.size) with
    | .rejected => rejected := rejected + 1
    | .outlineError => outlineErrors := outlineErrors + 1
    | .accepted => validOutlines := validOutlines + 1
    | .failed reason =>
      IO.eprintln s!"FAIL {s.name} {reason}, replay: lake exe fuzz font 1 {seed} {i}"
      return 1
    if budget > 0 && (← IO.monoMsNow) - t₀ ≥ 1000 * budget then
      IO.eprintln s!"font time budget exceeded after trial {i} (seed={seed})"
      return 1
  let elapsed := (← IO.monoMsNow) - t₀
  IO.println s!"font parseErrors={rejected} outlineErrors={outlineErrors} valid={validOutlines} elapsedMs={elapsed}"
  if rejected + outlineErrors + validOutlines != count ||
      (count ≥ 100000 && (rejected == 0 || validOutlines == 0)) then
    IO.eprintln "incomplete campaign or missing coverage"
    return 1
  return 0

private def events (count seed start : Nat) : IO UInt32 := do
  let t₀ ← IO.monoMsNow
  let .ok face := LeanGtk.Face.parse Tests.Fuzz.Events.limits FontAsset.jetBrainsMono.bytes
    | IO.eprintln "failed to load the embedded test face"; return 1
  let initial ← match Tests.Fuzz.Events.initial face with
    | .ok state => pure state
    | .error reason => IO.eprintln reason; return 1
  IO.println s!"events seed={seed} start={start} streams={count}"
  let mut stats : Tests.Fuzz.Events.Stats := {}
  for i in [start:start+count] do
    match Tests.Fuzz.Events.trial initial seed i stats with
    | .ok next => stats := next
    | .error reason =>
      IO.eprintln s!"FAIL {reason}, replay: lake exe fuzz events 1 {seed} {i}"
      return 1
  let elapsed := (← IO.monoMsNow) - t₀
  IO.println s!"events {repr stats} elapsedMs={elapsed}"
  if count ≥ 100000 && !stats.complete then
    IO.eprintln "insufficient event coverage"
    return 1
  return 0

private def x11 (count seed start : Nat) : IO UInt32 := do
  let t₀ ← IO.monoMsNow
  let path := "Tests/X11/Fixtures/window.bin"
  let bytes ← IO.FS.withFile path .read fun f =>
    f.read (Tests.Fuzz.X11.fixtureLimit+1).toUSize
  let samples ← match Tests.Fuzz.X11.corpus bytes with
    | .error reason => IO.eprintln reason; return 1
    | .ok samples => pure samples
  let lim := Tests.Fuzz.X11.limits
  IO.println s!"x11 seed={seed} start={start} streams={count} checkpoints={samples.size}"
  IO.println s!"recordedBytes={bytes.size} displayReply={lim.displayReply} eventQueue={lim.eventQueue}"
  let mut stats : Tests.Fuzz.X11.Stats := {}
  for i in [start:start+count] do
    match Tests.Fuzz.X11.trial samples seed i stats with
    | .ok next => stats := next
    | .error reason =>
      IO.eprintln s!"FAIL {reason}, replay: lake exe fuzz x11 1 {seed} {i}"
      return 1
  let elapsed := (← IO.monoMsNow) - t₀
  IO.println s!"x11 {repr stats} elapsedMs={elapsed}"
  if !stats.covered count then
    IO.eprintln "insufficient X11 decoder coverage"
    return 1
  return 0

private def pulse (count seed start : Nat) : IO UInt32 := do
  let t₀ ← IO.monoMsNow
  let lim := Tests.Fuzz.Pulse.limits
  IO.println s!"pulse seed={seed} start={start} cases={count}"
  IO.println s!"audioReply={lim.audioReply} audioStreams={lim.audioStreams} audioQueue={lim.audioQueue}"
  let mut stats : Tests.Fuzz.Pulse.Stats := {}
  for i in [start:start+count] do
    match Tests.Fuzz.Pulse.trial seed i stats with
    | .ok next => stats := next
    | .error reason =>
      IO.eprintln s!"FAIL {reason}, replay: lake exe fuzz pulse 1 {seed} {i}"
      return 1
  let elapsed := (← IO.monoMsNow) - t₀
  IO.println s!"pulse {repr stats} elapsedMs={elapsed}"
  if !stats.covered count then
    IO.eprintln "insufficient sound client coverage"
    return 1
  return 0

private def wav (count seed start : Nat) : IO UInt32 := do
  let t₀ ← IO.monoMsNow
  let lim := Tests.Fuzz.Wav.limits
  IO.println s!"wav seed={seed} start={start} files={count}"
  IO.println s!"audioClip={lim.audioClip} audioRate={lim.audioRate}"
  let mut stats : Tests.Fuzz.Wav.Stats := {}
  for i in [start:start+count] do
    match Tests.Fuzz.Wav.trial seed i stats with
    | .ok next => stats := next
    | .error reason =>
      IO.eprintln s!"FAIL {reason}, replay: lake exe fuzz wav 1 {seed} {i}"
      return 1
  let elapsed := (← IO.monoMsNow) - t₀
  IO.println s!"wav {repr stats} elapsedMs={elapsed}"
  if !stats.covered count then
    IO.eprintln "insufficient sound file coverage"
    return 1
  return 0

/-- The loop of the targets that need no preparation. -/
private def plain {σ : Type} [Repr σ] (name : String) (trial : Nat → Nat → σ → Except String σ)
    (covered : σ → Nat → Bool) (empty : σ) (count seed start : Nat) : IO UInt32 := do
  let t₀ ← IO.monoMsNow
  IO.println s!"{name} seed={seed} start={start} cases={count}"
  let mut stats := empty
  for i in [start:start+count] do
    match trial seed i stats with
    | .ok next => stats := next
    | .error reason =>
      IO.eprintln s!"FAIL {reason}, replay: lake exe fuzz {name} 1 {seed} {i}"
      return 1
  let elapsed := (← IO.monoMsNow) - t₀
  IO.println s!"{name} {repr stats} elapsedMs={elapsed}"
  if !covered stats count then
    IO.eprintln s!"insufficient {name} coverage"
    return 1
  return 0

private def wayland (count seed start : Nat) : IO UInt32 := do
  let .ok face := LeanGtk.Face.parse _ FontAsset.jetBrainsMono.bytes
    | IO.eprintln "failed to load the embedded test face"; return 1
  match Tests.Fuzz.Wayland.Session.prepare face with
  | .error reason => IO.eprintln s!"FAIL {reason}"; return 1
  | .ok prepared =>
    plain "wayland" (Tests.Fuzz.Wayland.trial prepared) Tests.Fuzz.Wayland.Stats.covered {}
      count seed start

private def diff (count seed start : Nat) : IO UInt32 := do
  unless Tests.Diff.Frames.negativeControl do
    IO.eprintln "FAIL frame comparison negative control"
    return 1
  let .ok face := LeanGtk.Face.parse .default FontAsset.jetBrainsMono.bytes
    | IO.eprintln "failed to load the embedded test face"; return 1
  let mut frames := 0
  for i in [start:start+count] do
    match Tests.Diff.Frames.trial face seed i with
    | .ok checked => frames := frames + checked
    | .error reason =>
      IO.eprintln s!"FAIL {reason}, replay: lake exe fuzz diff 1 {seed} {i}"
      return 1
  IO.println s!"diff seed={seed} start={start} scenes={count} frames={frames} negativeControl=passed"
  return 0

private def parseArgs (args : List String) (defaultCount : Nat) : Option (Nat × Nat × Nat) := do
  let nums ← args.mapM String.toNat?
  guard (nums.length ≤ 3)
  let count := nums[0]?.getD defaultCount
  guard (count > 0)
  return (count, nums[1]?.getD 20261213, nums[2]?.getD 0)

/-- Run a bounded, reproducible campaign. -/
def main (args : List String) : IO UInt32 := do
  if args == ["corpus"] then return ← Tests.Fuzz.Corpus.report
  if let "keep" :: name :: target :: seed :: index :: origin@(_ :: _) := args then
    if let (some seed, some index) := (seed.toNat?, index.toNat?) then
      return ← Tests.Fuzz.Corpus.add name target seed index (" ".intercalate origin)
  if let cmd :: tail := args then
    if let some (count,seed,start) := parseArgs tail (if cmd == "diff" then 64 else 100000) then
      if cmd == "diff" then return ← diff count seed start
      if cmd == "font" then return ← fonts count seed start
      if cmd == "x11" then return ← x11 count seed start
      if cmd == "pulse" then return ← pulse count seed start
      if cmd == "wav" then return ← wav count seed start
      if cmd == "png" then
        return ← plain cmd Tests.Fuzz.Png.trial Tests.Fuzz.Png.Stats.covered {} count seed start
      if cmd == "dbus" then
        return ← plain cmd Tests.Fuzz.DBus.trial Tests.Fuzz.DBus.Stats.covered {} count seed start
      if cmd == "wayland" then
        return ← wayland count seed start
      if cmd == "x11ext" then
        return ← plain cmd Tests.Fuzz.X11Ext.trial Tests.Fuzz.X11Ext.Stats.covered {} count seed start
      if cmd == "desktop" then
        return ← plain cmd Tests.Fuzz.Desktop.trial Tests.Fuzz.Desktop.Stats.covered {} count seed start
      if cmd == "macfiles" then
        return ← plain cmd Tests.Mac.Files.Fuzz.trial Tests.Mac.Files.Fuzz.Stats.covered {} count seed start
      if cmd == "macime" then
        return ← plain cmd Tests.Mac.Ime.trial Tests.Mac.Ime.Stats.covered {} count seed start
      if cmd == "macpinch" then
        return ← plain cmd Tests.Fuzz.MacMagnify.trial Tests.Fuzz.MacMagnify.Stats.covered {} count seed start
      if cmd == "macwire" then
        return ← plain cmd Tests.Fuzz.MacWire.trial Tests.Fuzz.MacWire.Stats.covered {} count seed start
      if cmd == "win" then
        return ← plain cmd Tests.Fuzz.Win.trial Tests.Fuzz.Win.Stats.covered {} count seed start
      if cmd == "events" then return ← events count seed start
  IO.eprintln "usage: lake exe fuzz (font|events|x11|x11ext|wayland|pulse|wav|png|dbus|desktop|win|macfiles|macime|macpinch|macwire|diff) [cases [seed [start]]]"
  IO.eprintln "       lake exe fuzz corpus | keep name target seed index origin…"
  return 2
