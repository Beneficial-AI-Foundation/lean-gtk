import LeanGtk.App.Embed
import LeanGtk.View.Primitives
import LeanGtk.Widgets.TextField
import Tests.App.HostedBacklog
import Tests.Docs.Blocks
import Tests.Docs.Embedding
import Tests.Kit.Suite

/-! # Host-owned GUI operations and continuations (Plan.md §3.3, C-0, H-10, R-PDF-10; issue #49) -/

namespace Tests.App.Embed
open LeanGtk

private def lim := {Limits.default with eventQueue := 2, msgsPerFrame := 1}
private abbrev Config := LeanGtk.Runtime.Config Nat lim

private def app : Program Nat Nat Nat Nat where
  init := (99,[.quit])
  update n model := (model + n,[])
  scene _ := Window "Embedded" (Text "Page")
  subscriptions _ := [1,2,3,4].map fun n => .rawKeys (fun _ => n)
  onEffect _ answer := some answer

private def delivery (cfg : Config) : Bool := Id.run do
  let (_,some foreignToken) := Activation.State.initial.observe
    ⟨.key {physical := 1,logical := .space,down := true},false⟩ | return false
  let (s,out) := LeanGtk.Embed.start app cfg 10 [
    .app 7,.clipboardWrite foreignToken "refused",.task ⟨fun _ => 8⟩,.app 9,.app 11]
  let [.app 0 7,.task 0 job,.app 1 9] := out.ops | return false
  if s.more || !out.published || out.present.isEmpty || out.errors != [Cmd.denied] ||
      s.state.model != 10 || s.deferred.length != 1 then return false
  let .ok (s,out) := s.step (.effectDone 1 20) | return false
  let [.app 2 11] := out.ops | return false
  if s.state.model != 30 || !s.deferred.isEmpty then return false
  let .ok (s,_) := s.step (.effectDone 1 20) | return false
  let .ok (s,_) := s.step (.acknowledge 0) | return false
  let .ok (s,_) := s.step (.taskDone 0 (job.run ())) | return false
  let .ok (s,_) := s.step (.acknowledge 2) | return false
  return s.state.model == 38 && s.state.host.commands.effects.isEmpty

private def drain (cfg : Config) : Bool := Id.run do
  let (s,_) := LeanGtk.Embed.start app cfg 0
  let .error _ := s.step .resume | return false
  let .ok (s,a) := s.step (.native (.key {physical := 1,logical := .space,down := true}))
    | return false
  if a.published || !s.more || s.state.model != 1 then return false
  let .error _ := s.step (.clock 100) | return false
  let .ok (s,b) := s.step .resume | return false
  let .ok (s,c) := s.step .resume | return false
  let .ok (s,d) := s.step .resume | return false
  if b.published || c.published || !d.published || s.more || s.state.model != 10 then return false
  let .ok (s,_) := s.step (.clock 100) | return false
  let .ok (_,out) := s.step (.native (.window .closeRequested)) | return false
  return out.exit == some 0

/-- Little room, for texts that do not fit, and one message for each step. -/
private def small : Limits := {lim with paragraphBytes := 64,clipboard := 80}

private structure Form where
  value : String := "one two"
  changes : Nat := 0
  /-- Every key also sends two messages that change nothing. -/
  watching : Bool := false

private def form : Program Form (Option String) Nat Nat where
  init := ({},[])
  update msg m := match msg with
    | some value => ({m with value,changes := m.changes+1},[])
    | none => (m,[])
  scene m := Window "Form" (TextField "Field" ⟨m.value,some⟩)
  subscriptions m := if m.watching then [1,2].map fun _ => .rawKeys fun _ => none else []

private abbrev Turn := LeanGtk.Embed.Session Form (Option String) Nat Nat small × List (LeanGtk.Embed.Op (Option String) Nat) × List Error

/-- One input and all unfinished work after it, with the operations and errors of all steps. -/
private def turn (s : LeanGtk.Embed.Session Form (Option String) Nat Nat small)
    (input : LeanGtk.Embed.Input (Option String) Nat) : Result Turn := do
  let (s,out) ← s.step input
  let mut (s,ops,errors) := (s,out.ops,out.errors)
  for _ in [0:16] do
    if s.more then
      let (next,out) ← s.step .resume
      (s,ops,errors) := (next,ops ++ out.ops,errors ++ out.errors)
  if s.more then throw (.invalidArgument "unfinished work")
  return (s,ops,errors)

/-- Send keys that ask the host for nothing. -/
private def quietly (s : LeanGtk.Embed.Session Form (Option String) Nat Nat small) (events : List RawEvent) :
    Result (LeanGtk.Embed.Session Form (Option String) Nat Nat small) :=
  events.foldlM (init := s) fun s e => do
    let (s,ops,errors) ← turn s (.native e)
    unless ops.isEmpty && errors.isEmpty do throw (.invalidArgument "unexpected operation")
    return s

private def key (logical : LogicalKey) (modifiers : Modifiers := {}) : RawEvent :=
  .key {physical := 25,logical,modifiers,down := true}

private def ctrl (c : Char) : RawEvent := key (.character c) {control := true}

/-- The field has the keyboard and its last word is selected. -/
private def ready (font : Face small) (watching := false) : Result (LeanGtk.Embed.Session Form (Option String) Nat Nat small) := do
  let cfg : LeanGtk.Runtime.Config (Option String) small :=
    {context := {fonts := .single font,constraints := .tight ⟨240,80⟩},target := {w := 240,h := 80}}
  let (s,_) := LeanGtk.Embed.start form cfg {watching}
  let (s,_) ← if s.more then turn s .resume else pure (s,[],[])
  quietly s [key .tab,key .end,key .left {control := true,shift := true}]

private def verdict : Result Bool → Bool
  | .ok b => b
  | .error _ => false

private def value (s : LeanGtk.Embed.Session Form (Option String) Nat Nat small) : String × Nat :=
  (s.state.model.value,s.state.model.changes)

/-- Text, selection and history of the field. -/
private def inside (s : LeanGtk.Embed.Session Form (Option String) Nat Nat small) :=
  s.state.host.route.liveField.map fun f =>
    [f.text.buffer,f.text.undone].map fun b => (b.text,b.anchor,b.caret)

private def pastes (font : Face small) : Bool := verdict do
  let s ← ready font
  let (s,[.fieldPaste ticket],[]) ← turn s (.native (ctrl 'v')) | return false
  -- The window goes on without an answer.
  let (s,[],[]) ← turn s (.clock 100) | return false
  unless value s == ("one two",0) do return false
  let some answer := clipboardAnswer (Fx := Nat) small "six".toUTF8 (.fieldPaste ticket) | return false
  let (s,[],[]) ← turn s answer | return false
  unless value s == ("one six",1) do return false
  -- One undo step, which brings the selection back.
  let s ← quietly s [ctrl 'z']
  unless value s == ("one two",2) do return false
  return value (← quietly s [.text (.commit "x")]) == ("one x",3)

private def stale (font : Face small) : Bool := verdict do
  let s ← ready font
  let (s,[.fieldPaste a],[]) ← turn s (.native (ctrl 'v')) | return false
  let (s,[.fieldPaste b],[]) ← turn s (.native (ctrl 'v')) | return false
  let before := inside s
  let (s,[],[]) ← turn s (.pasteReply a "old") | return false
  unless a != b && before.isSome && inside s == before && value s == ("one two",0) do return false
  let (s,[],[]) ← turn s (.pasteReply b "new") | return false
  let after := inside s
  let (s,[],[]) ← turn s (.pasteReply b "new") | return false
  return inside s == after && value s == ("one new",1)

/-- A text over the limit of the field, then one over that of the clipboard. -/
private def tooLong (font : Face small) : Bool := verdict do
  let mut s ← ready font
  let before := inside s
  for size in [61,81] do
    let (asked,[.fieldPaste ticket],[]) ← turn s (.native (ctrl 'v')) | return false
    let (next,[],[_]) ← turn asked (.pasteReply ticket (String.ofList (List.replicate size 'a')))
      | return false
    unless before.isSome && inside next == before && value next == ("one two",0) do return false
    s := next
  let long := (String.ofList (List.replicate 81 'a')).toUTF8
  return (clipboardAnswer (Msg := Option String) (Fx := Nat) (Reply := Nat) small long (.fieldPaste 0)).isNone

/-- An answer in the middle of a turn is rejected, and the old session takes it later. -/
private def busy (font : Face small) : Bool := verdict do
  let s ← ready font (watching := true)
  let (s,[.fieldPaste ticket],[]) ← turn s (.native (ctrl 'v')) | return false
  let (s,_) ← s.step (.native (key (.function 5)))
  unless s.more do return false
  let .error _ := s.step (.pasteReply ticket "six") | return false
  let (s,[],[]) ← turn s .resume | return false
  let (s,[],[]) ← turn s (.pasteReply ticket "six") | return false
  return value s == ("one six",1)

private def copies (font : Face small) : Bool := verdict do
  let s ← ready font
  let (s,[.privileged _ (.clipboardWrite "two")],[]) ← turn s (.native (ctrl 'c')) | return false
  unless value s == ("one two",0) do return false
  let (s,[.privileged _ (.clipboardWrite "two")],[]) ← turn s (.native (ctrl 'x')) | return false
  return value s == ("one ",1)

/-- Test the adapter against the native runtime without a driver or display. -/
def suite : Suite where
  name := "app.embed"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "embedding font" false
    let cfg : Config := {context := {fonts := .single face, constraints := .tight ⟨80,40⟩}
                         target := {w := 80,h := 40}}
    let a ← expect "ordered operations, rejection, backpressure and replies" (delivery cfg)
    let b ← expect "continuations precede fresh input and final exit" (drain cfg)
    let .ok narrow := Face.parse small bytes | return ← expect "embedding font, small limits" false
    let c ← expect "a paste is asked for, answered and undone in one step" (pastes narrow)
    let d ← expect "an old or second answer to a paste changes nothing" (stale narrow)
    let e ← expect "a paste that is too long changes nothing and is reported" (tooLong narrow)
    let f ← expect "an answer to a paste waits for unfinished work" (busy narrow)
    let g ← expect "copy and cut in a field are clipboard writes" (copies narrow)
    let h ← Tests.Docs.check "docs/embedding.md"
    let i ← Tests.App.HostedBacklog.embed bytes
    return a + b + c + d + e + f + g + h + i

end Tests.App.Embed
