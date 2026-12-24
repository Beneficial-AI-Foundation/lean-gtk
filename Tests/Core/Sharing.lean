import LeanGtk.App.Fast.Input
import LeanGtk.Audio.Fast.Gain
import LeanGtk.Core.Bytes.Writer
import LeanGtk.Graphics.Fast.BlendRows
import LeanGtk.Graphics.Fast.RowBlocks
import LeanGtk.Graphics.Fast.Transfer
import LeanGtk.Text.Fast.Boundaries
import LeanGtk.Tree.Fast.Arena
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-!
# Native sharing checks (Plan.md §1.4 R-NES-4, §8.4, §11)

Probe dynamic ownership at public boundaries. A positive control keeps an alias
live across a call and verifies snapshot isolation after the writes.
The generated C audit in docs/perf/sharing.md covers worker interiors.
-/

namespace Tests.Core.Sharing
open LeanGtk

@[noinline] private def pushWord (b : ByteArray) (x : UInt32) : ByteArray :=
  let bytes := dbgTraceIfShared "SHARING_BAD_WRITER" b
  let w := Bytes.Writer.u32le ⟨bytes⟩ x
  Audio.Fast.pushScaled .s16le (dbgTraceIfShared "SHARING_BAD_PCM" w.bytes) (-2) 65536

@[noinline] private def packets (n : Nat) : Bool :=
  let bytes := Fold.range 0 n (ByteArray.emptyWithCapacity (6*n)) fun b i => pushWord b i.toUInt32
  bytes.size == 6*n && Buf.rd bytes (6*n-6) == (n-1).toUInt8 &&
    Buf.rd bytes (6*n-2) == 254 && Buf.rd bytes (6*n-1) == 255

@[noinline] private def paint (s : Surface) (color : Rgba) : Surface :=
  let ⟨w,h,b,sz⟩ := s
  let input : Surface := ⟨w,h,dbgTraceIfShared "SHARING_BAD_BLEND" b,sz⟩
  Blend.rows input (.ofRect ⟨0,0,w,h⟩) fun _ => color

@[noinline] private def shared (b : ByteArray) : ByteArray :=
  dbgTraceIfShared "SHARING_CONTROL_FRONT" b

@[noinline] private def raster (n : Nat) : Bool := Id.run do
  let .ok s := Surface.new .default n 3 | return false
  let color := Rgba.ofRgb 32 64 128
  let s := paint (paint s (.ofRgb 0 0 0)) color
  let saved := shared s.bytes
  let changed := s.set 0 0 (.ofRgb 255 0 0)
  let wire := dbgTraceIfShared "SHARING_BAD_TRANSFER"
    (Transfer.rectBytes .bgrx changed ⟨0,0,n,3⟩)
  return saved.size == 12*n && Buf.rd saved 0 == 32 && Buf.rd saved 2 == 128 &&
    wire.size == saved.size && Buf.rd wire 0 == 0 && Buf.rd wire 2 == 255 &&
    Buf.rd wire 4 == 128 && Buf.rd wire 6 == 32

@[noinline] private def blocks (n : Nat) : Bool := Id.run do
  let src := Image.ofFn n 3 fun _ _ => .ofRgb 1 2 3
  match cert : Image.scaleNearest .default 3 src with
  | .error _ => return false
  | .ok front =>
    let next := src.set 0 1 (.ofRgb 6 7 8)
    let .ok result := Image.Fast.scaleNearestBlocks src front cert next | return false
    let out := dbgTraceIfShared "SHARING_BAD_PATCH" result.bytes
    return out.size == front.bytes.size && front.get 0 3 == .ofRgb 1 2 3 &&
      Buf.rd out (36*n) == 6 && Buf.rd out (36*n-4) == 1

@[noinline] private def tables (n : Nat) : Bool :=
  let arena := TreeArena.replace TreeArena.empty (some (build
    (Node.group (Array.replicate n ({kind := .text} : Node Unit)))))
  let rows := dbgTraceIfShared "SHARING_BAD_ARENA" arena.rows
  let text := String.ofList (List.replicate n 'a') ++ "\na"
  let breaks := dbgTraceIfShared "SHARING_BAD_BREAKS" (Unicode.LineBreak.boundariesFast text)
  rows.size == n+1 && breaks.size == n+3 && breaks[n+1]? == some true &&
    breaks[n+2]? == some true

private structure Model where
  pixels : ByteArray
  count : Nat

@[noinline] private def advance (delta : Nat) (m : Model) : Model × List (Cmd Nat Unit) :=
  let ⟨b,k⟩ := dbgTraceIfShared "SHARING_BAD_MODEL" m
  let bytes := dbgTraceIfShared "SHARING_BAD_PIXELS" b
  if ok : 0 < bytes.size then (⟨bytes.set 0 (k+delta).toUInt8 ok,k+delta⟩,[])
  else (⟨bytes,k⟩,[])

private def program : Program Model Nat Unit Unit where
  init := (⟨{},0⟩,[])
  update := advance
  scene _ := Window "Sharing" (Text "abc")
  subscriptions _ := [.rawKeys fun _ => 1]

@[noinline] private def dispatch (bridge : Bool) (cfg : Runtime.Config Nat .default) (n : Nat) : Bool :=
  let m : Model := ⟨Buf.build n fun _ => 0,0⟩
  let (s,_) := Runtime.startOwned program cfg m
  let key := RawEvent.key {physical := 1,logical := .tab,down := true}
  let (s,a) := Runtime.step program s (.native key)
  let point := fun action x => RawEvent.pointer {action,position := ⟨x,3⟩}
  let batch := [point .enter 1,point .move 2,point .move 3,key]
  let (s,b) := if bridge then
    (Runtime.Input.stepAccessible .hover .ordinary program s (Runtime.Accessibility.initial s) batch).1
  else Runtime.Input.step .hover .ordinary program s batch
  let exactBatch := [point .move 4,point .move 5,key]
  let (s,c) := if bridge then
    (Runtime.Input.stepAccessible .everySample .ordinary program s
      (Runtime.Accessibility.initial s) exactBatch).1
  else Runtime.Input.step .everySample .ordinary program s exactBatch
  a.processed == [1] && b.processed == [1] && b.events.length == 3 &&
    c.processed == [1] && c.events.length == 3 && s.model.count == 3 &&
    Buf.rd s.model.pixels 0 == 3

private def exercise (bridgeOnly : Bool) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok face := Face.parse .default bytes | return 1
  let cfg : Runtime.Config Nat .default :=
    {context := {fonts := .single face,constraints := .tight ⟨48,20⟩}, target := {w := 48,h := 20}}
  let n := 32 + bytes.size % 64
  let ok := packets n && raster n && blocks n && tables n &&
    (bridgeOnly || dispatch false cfg n) && dispatch true cfg n
  return if ok then 0 else 1

/-- Check ordinary and accessible handoffs for both reduced and exact batches. -/
def probe : IO UInt32 := exercise false

/-- Isolate the accessible batch path when diagnosing a sharing failure. -/
def bridgeProbe : IO UInt32 := exercise true

/-- Fail if a handoff shares its buffer unexpectedly or the control trace is missing. -/
def suite : Suite where
  name := "core.sharing"
  run := do
    let exe ← IO.appPath
    let result ← IO.Process.output {cmd := exe.toString,args := #["--sharing-probe"]}
    let ok := result.exitCode == 0 && result.stderr.contains "SHARING_CONTROL_FRONT" &&
      !result.stderr.contains "SHARING_BAD"
    if !ok then IO.eprintln s!"sharing child exited {result.exitCode} {result.stderr}"
    expect "native ownership and snapshot isolation" ok

end Tests.Core.Sharing
