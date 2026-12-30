import LeanGtk.Anim.Timeline
import LeanGtk.App.Clipboard
import LeanGtk.App.Commands
import LeanGtk.Audio.Session
import LeanGtk.Audio.Voices
import LeanGtk.Backend.Pulse.Wire.Frame
import LeanGtk.Backend.X11.Client
import LeanGtk.Event.KeyState
import LeanGtk.Event.SecretInput
import LeanGtk.Graphics.Png.Decode
import LeanGtk.Text.Font.Face
import LeanGtk.Text.History
import LeanGtk.Tree.Node
import Tests.Kit.Suite

/-! # Every limit from both sides (Plan.md §3.7, §4.14 S-7, review/PLAN.md §7 Acceptance, 7c.test)

Each limit of `Limits` has an answer here, and a new one does not compile without. A limit that refuses gets a small
input of a known size. The limit is one less than that size, the size, and one more. Only the first is refused, with
an error that names the limit, the size and the bound. The two limits of a secret refuse without a name or a number. The other limits do not refuse anything: they cut, shorten or
clamp, and the answer says where that is tested. The wrong checks `<` in place of `≤` and `≤ limit + 1` both fail. -/

namespace Tests.Core.LimitTriples
open LeanGtk

/-- What a limit does with too much. -/
inductive Answer where
  /-- An input of this size is refused below it. The function takes the limit. -/
  | refuses (size : Nat) (run : Nat → Option Error)
  /-- As `refuses`, but the error says neither the limit nor the size, because both would tell of a secret. -/
  | hides (size : Nat) (run : Nat → Option Error)
  /-- Something of this size is kept under any limit that is not smaller, and never more than the limit. -/
  | keeps (size : Nat) (kept : Nat → Option Nat)
  /-- It bounds a time, a quality or a turn. The text names the suites. -/
  | never (tested : String)

private def why {α : Type} (r : Result α) : Option Error :=
  match r with
  | .ok _ => none
  | .error e => some e

/-- Whether the three answers around the size are right. -/
def Answer.right (kind : LimitKind) : Answer → Bool
  | .refuses size run => size > 0 && run (size - 1) == some (.limitExceeded kind size (size - 1)) &&
      (run size).isNone && (run (size + 1)).isNone
  | .hides size run => size > 0 && run (size - 1) == some .secretRefused &&
      (run size).isNone && (run (size + 1)).isNone
  | .keeps size kept => size > 0 && kept (size - 1) == some (size - 1) && kept size == some size &&
      kept (size + 1) == some size
  | .never tested => !tested.isEmpty

/-- Views in each other. -/
private def tower : Nat → Node Nat
  | 0 => {kind := .spacer}
  | n + 1 => {kind := .vstack,children := #[tower n]}

private def picture : ByteArray :=
  let head := Png.be32 5 ++ Png.be32 1 ++ ⟨#[8,0,0,0,0]⟩
  Png.signature ++ Png.chunk Png.tIHDR head ++
    Png.chunk Png.tIDAT (Deflate.zlibStored ⟨Array.replicate 6 0⟩) ++ Png.chunk Png.tIEND .empty

private def outline (font : ByteArray) (c : Char) (lim : Limits) : Result Sfnt.Glyf.Work := do
  let face ← Face.parse lim font
  let some gid := face.tables.glyphOfUnicode c.toNat | throw (.notFound "glyph")
  return (← face.outline gid).work

private def presses (lim : Limits) : Result Unit := do
  let mut s := KeyState.empty lim
  for code in [38,39,40] do
    let (t,_) ← s.update ⟨code,.character 'a',true,{},false,.plain⟩
    s := t
  -- A repeat does not count.
  let _ ← s.update ⟨39,.character 'a',true,{},false,.plain⟩

private def edits (lim : Limits) : Result Nat := do
  let mut h := EditHistory.start (← TextBuffer.ofString lim "")
  for _ in [0:4] do h ← h.apply (.insert "x")
  return h.length

private def pcm (frames : Nat) : Result Audio.Pcm :=
  Audio.Pcm.ofBytes .default .audioWrite {channels := .mono} ⟨Array.replicate (2 * frames) 0⟩

private def voices (lim : Limits) : Result Unit := do
  let clip ← Audio.Clip.ofPcm lim (← pcm 50)
  let mut pool ← Audio.Voices.create lim {channels := .mono}
  for _ in [0:3] do pool := (← pool.play clip).2

private def streams (lim : Limits) : Option Error := Id.run do
  let mut s := Audio.Session.empty lim
  for id in [1,2,3] do
    let step := s.openStream id {} {}
    if let some e := step.log then return some e
    s := step.session
  return none

private def demand (d : Commands.Demand) (lim : Limits) : Option Error := why (d.check lim)

private def base : Commands.Demand := ⟨⟨1,1⟩,1,1,1⟩

private def secret (text : String) (lim : Limits) : Option Error := why do
  let input := {TextInput.start (← TextBuffer.ofString lim "") with secret := true}
  input.guarded .insert (input.step (.commit text))

/-- The answer for each limit, with the bytes of a font. -/
def answer (font : ByteArray) : LimitKind → Answer
  | .side => .refuses 5 fun n => why (Png.decode {Limits.default with side := n} picture)
  | .imageSide => .refuses 5 fun n => why (Png.decode {Limits.default with imageSide := n} picture)
  | .nodes => .refuses 7 fun n => why ((tower 6).validate {Limits.default with nodes := n})
  | .treeDepth => .refuses 7 fun n => why ((tower 6).validate {Limits.default with treeDepth := n})
  | .children => .refuses 4 fun n =>
      why (({kind := .vstack,children := .replicate 4 {kind := .spacer}} : Node Nat).validate {Limits.default with children := n})
  | .paragraphBytes => .refuses 6 fun n => why (TextBuffer.ofString {Limits.default with paragraphBytes := n} "héllo")
  | .undo => .keeps 4 fun n => (edits {Limits.default with undo := n}).toOption
  | .fontBytes => .refuses font.size fun n => why (Face.parse {Limits.default with fontBytes := n} font)
  | .glyphPoints =>
    let size := ((outline font 'A' .default).toOption.map (·.points)).getD 0
    .refuses size fun n => why (outline font 'A' {Limits.default with glyphPoints := n})
  | .glyphDepth => .refuses 1 fun n => why (outline font 'é' {Limits.default with glyphDepth := n})
  | .eventQueue => .refuses 3 fun n => why (presses {Limits.default with eventQueue := n})
  | .msgsPerFrame => .never "app.frames: the rest waits for the next frame"
  | .clipboard => .refuses 6 fun n => why (Clipboard.decode {Limits.default with clipboard := n} "héllo".toUTF8)
  | .displayReply => .refuses 9 fun n =>
      why (X11.Client.append {Limits.default with displayReply := n}
        (.ofBytesAt ⟨.replicate 7 0⟩ 2 "X11") ⟨.replicate 4 0⟩)
  | .activationWindow => .never "app.menuActivationKeys and app.fieldClipboard: a time, to the nanosecond"
  | .secureDelay => .never "event.secureAction and x11.restingPointer: a time"
  | .secureHold => .never "app.frames: a time, to the nanosecond"
  | .promptQuiet => .never "backend.auth-keys: a time, to the nanosecond"
  | .animDuration => .refuses 2000 fun n =>
      (Animation.curve .easeInOut 2000).diagnostic {Limits.default with animDuration := n}
  | .springSettle => .never "anim.spring: the end of a spring is cut there"
  | .rasterTol => .never "graphics.flatten: a quality"
  | .vSamples => .never "graphics.coverage: a quality"
  | .curveSegCap => .never "graphics.flatten: fewer chords"
  | .coordLimit => .never "core.fastInt and graphics.stroke: coordinates are clamped"
  | .arcSegCap => .never "graphics.stroke: fewer chords"
  | .maxDashSteps => .never "graphics.stroke: a solid line"
  | .audioRate => .refuses 44100 fun n => why (Audio.Spec.check {Limits.default with audioRate := n} {rate := 44100})
  | .audioQueue => .refuses 480 fun n => why (Audio.Queue.create {Limits.default with audioQueue := n} {} 480 .flush)
  | .audioWrite => .refuses 100 fun n =>
      why (Audio.Pcm.ofBytes {Limits.default with audioWrite := n} .audioWrite {} ⟨.replicate 100 0⟩)
  | .audioReply => .refuses 20 fun n =>
      why (Pulse.Wire.Descriptor.head ⟨20,0xFFFFFFFF,0,0,0⟩ {Limits.default with audioReply := n} 0)
  | .audioClip => .refuses 100 fun n =>
      why (pcm 50 >>= Audio.Clip.ofPcm {Limits.default with audioClip := n})
  | .audioStreams => .refuses 3 fun n => streams {Limits.default with audioStreams := n}
  | .audioVoices => .refuses 3 fun n => why (voices {Limits.default with audioVoices := n})
  | .commands => .refuses 4 fun n => demand {base with load := ⟨4,1⟩} {Limits.default with commands := n}
  | .commandBytes => .refuses 9 fun n => demand {base with load := ⟨1,9⟩} {Limits.default with commandBytes := n}
  | .activations => .refuses 4 fun n => demand {base with activations := 4} {Limits.default with activations := n}
  | .secretLength => .hides 5 fun n => secret "héllo" {Limits.default with secretLength := n}
  -- One character: a letter with an accent of its own.
  | .secretCharacterBytes => .hides 3 fun n => secret "a\u0301" {Limits.default with secretCharacterBytes := n}

/-- One check for each limit. -/
def suite : Suite where
  name := "core.limit-triples"
  run := do
    let font ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let mut bad := 0
    for kind in LimitKind.all do
      bad := bad + (← expect s!"{repr kind}: one less, the limit and one more" ((answer font kind).right kind))
    return bad

end Tests.Core.LimitTriples
