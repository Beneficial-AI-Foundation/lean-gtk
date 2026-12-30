import LeanGtk.App.Embed
import LeanGtk.Test.Harness
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.TextEditor
import Tests.Kit.Suite

/-! # Copy, cut and paste in a live text field (Plan.md §4.4 T-3, §4.6 H-7/H-10, §4.9 X-6, §4.11 C-1; issue #49)

The checks run what `Spec/Security/FieldClipboard.lean` and `FieldPaste.lean` state, with the keys that a user presses. The
program has its own shortcuts on Control+C, Control+X and Control+V, and shows its state as text. -/

namespace Tests.App.FieldClipboard
open LeanGtk

private def lim : Limits := .default

/-- Little room, for texts that do not fit. -/
private def small : Limits := {lim with paragraphBytes := 64,clipboard := 80}

private inductive Msg where
  | changed (text : String)
  | shortcut
  | press

private structure Model where
  value : String
  changes : Nat := 0
  shortcuts : Nat := 0
  presses : Nat := 0

private inductive Kind where
  | area | line | secret

private def field {lim : Limits} (font : Face lim) (kind : Kind) (m : Model) : View Msg :=
  match kind with
  | .line => TextField "Field" ⟨m.value,.changed⟩
  | .secret => SecureField "Field" ⟨m.value,.changed⟩
  | .area => Id.run do
    let .ok b := TextBuffer.ofString lim m.value | return Spacer
    let .ok e := EditorLayout.make {primary := font} b ⟨200,60⟩ 16 20 | return Spacer
    return TextEditor.editable "Field" e .changed

private def program {lim : Limits} (font : Face lim) (kind : Kind) (value : String) : Program Model Msg Empty Unit where
  init := ({value},[])
  update msg m := match msg with
    | .changed s => ({m with value := s,changes := m.changes+1},[.announce s])
    | .shortcut => ({m with shortcuts := m.shortcuts+1},[])
    | .press => ({m with presses := m.presses+1},[])
  scene m := Window "Clipboard" (VStack (spacing := 0) do
    field font kind m
    Button "Next" Msg.press
    Text s!"changes {m.changes} shortcuts {m.shortcuts}"
    Text s!"value {m.value}")

private def ctrl : Modifiers := {control := true}
private def select : Modifiers := {control := true,shift := true}

private def host {lim : Limits} : Host.Config Msg lim :=
  {routing.shortcuts := Shortcut.build
    (['c','x','v'].map fun c => ⟨{key := .character c,control := true},.shortcut,.window,true,false⟩)}

private def passes (font : Face lim) (kind : Kind) (value : String) (script : UITest.App → UITest Unit) :
    Bool :=
  match UITest.run {fonts := .single font,width := 240,height := 160}
      (do script (← UITest.launchWith (program font kind value) .ordinary host)) with
  | .ok (_,report) => (report.replay ()).isOk
  | .error _ => false

private def holds (what : String) (ok : Bool) : UITest Unit :=
  ⟨fun ctx => if ok then .ok ((),ctx) else .error (.invalidArgument what)⟩

private def clip (text : Option String) : UITest Unit := do
  holds "clipboard" ((← UITest.clipboard) == text)

private def says (app : UITest.App) (changes shortcuts : Nat) : UITest Unit :=
  app.expect (.text s!"changes {changes} shortcuts {shortcuts}")

private def shows (app : UITest.App) (value : String) : UITest Unit :=
  app.expect (.text s!"value {value}")

private def chord (app : UITest.App) (c : Char) : UITest Unit := app.key (.character c) ctrl

/-- Put the caret at the end and select the last word. -/
private def lastWord (app : UITest.App) : UITest Unit := do
  app.key .tab
  app.key .end
  app.key .left select

private def copies (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    clip none
    lastWord app
    chord app 'c'
    clip (some "two")
    says app 0 0
    -- The selection is still there, so typing replaces it.
    app.event (.text (.commit "six"))
    says app 1 0
    app.key .left select
    app.key (.character 'C') {«meta» := true}
    clip (some "six")
    -- The key with Shift is not a key of the field.
    UITest.setClipboard "other"
    app.key (.character 'C') select
    clip (some "other")

private def cuts (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    lastWord app
    chord app 'x'
    clip (some "two")
    says app 1 0
    -- Nothing is selected now, so a second cut keeps everything.
    chord app 'x'
    clip (some "two")
    says app 1 0
    -- One undo brings back the text with its selection.
    chord app 'z'
    says app 2 0
    UITest.setClipboard "other"
    chord app 'c'
    clip (some "two")
    app.key (.character 'a') ctrl
    chord app 'c'
    clip (some "one two")

private def secret (font : Face lim) : Bool :=
  passes font .secret "one two" fun app => do
    app.key .tab
    app.key (.character 'a') ctrl
    UITest.setClipboard "other"
    chord app 'c'
    chord app 'x'
    clip (some "other")
    says app 0 0
    -- The text is still there and still selected.
    app.event (.text (.commit "x"))
    says app 1 0
    clip (some "other")

private def empty (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    app.key .tab
    app.key .end
    -- There is nothing to paste yet. The field keeps its key.
    chord app 'v'
    UITest.setClipboard "other"
    chord app 'c'
    chord app 'x'
    clip (some "other")
    says app 0 0

private def shortcuts (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    chord app 'c'
    says app 0 1
    clip none
    lastWord app
    chord app 'c'
    says app 0 1
    clip (some "two")
    -- The button takes the focus from the field. In several lines a plain Tab types a tab.
    app.key .tab (if kind matches .area then ctrl else {})
    UITest.setClipboard "other"
    chord app 'c'
    chord app 'x'
    chord app 'v'
    says app 0 4
    clip (some "other")

private def composing (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    lastWord app
    app.event (.text (.preedit "ab" 2))
    chord app 'c'
    chord app 'x'
    clip none
    says app 0 0
    -- The text of the input method is still open and replaces the selection.
    app.event (.text (.commit "ab"))
    says app 1 0
    app.key (.character 'a') ctrl
    chord app 'c'
    clip (some "one ab")
    -- A Compose sequence ends, without a write.
    app.event (.key {physical := 9,logical := .other 0xfe51,down := true,composition := .start})
    UITest.setClipboard "other"
    chord app 'c'
    clip (some "other")
    chord app 'c'
    clip (some "one ab")

private def config {lim : Limits} (font : Face lim) : Runtime.Config Msg lim :=
  {context := {fonts := .single font,constraints := .tight ⟨240,160⟩}
   target := {w := 240,h := 160},host}

/-- The check of issue #49: copy a word, move the caret, paste it. One undo takes it away again. -/
private def pastes (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    lastWord app
    chord app 'c'
    app.key .home
    chord app 'v'
    shows app "twoone two"
    says app 1 0
    clip (some "two")
    chord app 'z'
    shows app "one two"
    says app 2 0
    app.event (.text (.commit "x"))
    shows app "xone two"

private def replaces (font : Face lim) (kind : Kind) : Bool :=
  passes font kind "one two" fun app => do
    lastWord app
    UITest.setClipboard "six"
    chord app 'v'
    shows app "one six"
    says app 1 0
    -- The undo brings the selection back, so typing replaces it.
    chord app 'z'
    app.event (.text (.commit "x"))
    shows app "one x"
    says app 3 0
    -- The same text again is no change, but nothing is selected afterwards.
    app.key .left select
    chord app 'c'
    chord app 'v'
    says app 3 0
    app.event (.text (.commit "y"))
    shows app "one xy"
    -- ⌘V too.
    app.key (.character 'V') {«meta» := true}
    shows app "one xyx"

private def lines (font : Face lim) (kind : Kind) (expected : String) : Bool :=
  passes font kind "one" fun app => do
    app.key .tab
    app.key .end
    UITest.setClipboard "a\r\nb\nc"
    chord app 'v'
    shows app expected
    says app 1 0

private def press (logical : LogicalKey) (modifiers : Modifiers := {}) (again := false) : RawEvent :=
  .key {physical := 25,logical,modifiers,down := true,«repeat» := again}

/-- Send these events without an answer to a paste. -/
private def drive {lim : Limits} (p : Program Model Msg Empty Unit) (m : Headless.Machine Model Msg Empty lim)
    (events : List RawEvent) : Result (Headless.Machine Model Msg Empty lim) :=
  events.foldlM (fun m e => Headless.send p m (.native e)) m

private def requests {lim : Limits} (m : Headless.Machine Model Msg Empty lim) :
    List (Commands.Request Msg Empty) :=
  m.steps.toList.flatMap fun s => s.output.records.map (·.request)

private def verdict : Result Bool → Bool
  | .ok b => b
  | .error _ => false

/-- The answer comes too late: the focus moved, or a composition began. -/
private def late (font : Face lim) (kind : Kind) : Bool := verdict do
  let p := program font kind "one"
  let ready ← drive p (← Headless.start p (config font)) [press .tab,press .end]
  let asked ← drive p {ready with clipboard := some "two"} [press (.character 'v') ctrl]
  let [.fieldPaste ticket] := requests asked | return false
  let some answer := asked.paste? | return false
  let still (m : Headless.Machine Model Msg Empty lim) := m.state.model.value == "one" &&
    m.state.model.changes == 0 && m.state.host.route.pasting.isNone && m.steps.all (·.output.errors.isEmpty)
  let moved ← drive p asked [press .tab (if kind matches .area then ctrl else {})]
  let gone ← Headless.send p moved answer
  -- Back in the field the old answer is worth nothing, and a new paste works.
  let back ← drive p gone [press .tab {shift := true}]
  let again ← Headless.send p back answer
  let next ← Headless.answer p (← drive p again [press .end,press (.character 'v') ctrl])
  let busy ← drive p asked [.text (.preedit "ab" 2)]
  let kept ← Headless.send p busy answer
  let done ← drive p kept [.text (.commit "ab")]
  return asked.state.model.value == "one" && asked.state.host.route.pasting.any (·.ticket == ticket) &&
    moved.state.host.route.focus != asked.state.host.route.focus && still gone && still again &&
    next.state.model.value == "onetwo" && still kept && done.state.model.value == "oneab"

/-- Two pastes are open one after the other, and the answers come in the wrong order. -/
private def crossed (font : Face lim) (kind : Kind) : Bool := verdict do
  let p := program font kind "one"
  let ready ← drive p (← Headless.start p (config font)) [press .tab,press .end]
  let first ← drive p ready [press (.character 'v') ctrl]
  let second ← drive p first [press (.character 'v') ctrl]
  let [.fieldPaste a] := requests first | return false
  let [.fieldPaste b] := requests second | return false
  let old ← Headless.send p second (.pasted a "old")
  let new ← Headless.send p old (.pasted b "new")
  let twice ← Headless.send p new (.pasted b "new")
  let other ← Headless.send p second (.pasted b "new")
  let after ← Headless.send p other (.pasted a "old")
  return a != b && old.state.model.value == "one" && old.state.host.route.pasting.isSome &&
    new.state.model.value == "onenew" && twice.state.model.value == "onenew" &&
    after.state.model.value == "onenew" && after.state.model.changes == 1

/-- A held key pastes again after each answer. While a paste is open it asks for nothing, so a slow answer still
comes in. A held key for copy or cut does nothing. -/
private def held (font : Face lim) (kind : Kind) : Bool := verdict do
  let p := program font kind "one"
  let again (c : Char) := press (.character c) ctrl true
  let ready ← drive p (← Headless.start p (config font)) [press .tab,press .end]
  let mut m ← drive p {ready with clipboard := some "ab"} [press (.character 'v') ctrl]
  let [.fieldPaste first] := requests m | return false
  let waits ← drive p m [again 'v',again 'v']
  unless (requests waits).isEmpty && waits.state.host.route.pasting.any (·.ticket == first) do return false
  m ← Headless.send p waits (.pasted first "ab")
  for n in [2,3] do
    m ← Headless.answer p (← drive p m [again 'v'])
    unless m.state.model.changes == n do return false
  unless m.state.model.value == "oneababab" do return false
  let chosen ← drive p m [press .left select]
  let idle ← drive p chosen [again 'c',again 'x']
  return (requests idle).isEmpty && idle.state.model.value == "oneababab" && idle.clipboard == some "ab"

/-- A text that is too long for the field or for the clipboard. It is refused and no failure. -/
private def limits (font : Face small) (kind : Kind) : Bool := verdict do
  let p := program font kind "one two"
  let ready ← drive p (← Headless.start p (config font)) [press .tab,press .end,press .left select]
  -- The text and the selection, now and after one undo.
  let inside (m : Headless.Machine Model Msg Empty small) := m.state.host.route.liveField.map fun f =>
    [f.text.buffer,f.text.undone].map fun b => (b.text,b.anchor,b.caret)
  let mut m := ready
  for size in [61,81] do
    let text := String.ofList (List.replicate size 'a')
    m ← Headless.answer p (← drive p {m with clipboard := some text} [press (.character 'v') ctrl])
    let errors := m.steps.toList.flatMap (·.output.errors)
    unless errors.length == 1 && m.steps.all (·.output.failures.isEmpty) do return false
    unless m.state.model.value == "one two" && m.state.model.changes == 0 do return false
    unless m.state.host.route.pasting.isNone do return false
    unless (inside m).isSome && inside m == inside ready do return false
  m ← Headless.answer p (← drive p {m with clipboard := some "six"} [press (.character 'v') ctrl])
  return m.state.model.value == "one six" && m.state.model.changes == 1

/-- The request is no effect and no task. An embedding host gets it as an operation. -/
private def embedded (font : Face lim) : Bool := verdict do
  let p := program font .line "one"
  let m ← drive p (← Headless.start p (config font)) [press .tab,press (.character 'v') ctrl]
  let [step] := m.steps.toList | return false
  let batch := Embed.batch step.output
  let [.fieldPaste ticket] := requests m | return false
  let [.fieldPaste asked] := batch.ops | return false
  return asked == ticket && step.output.errors.isEmpty && step.output.effects.isEmpty &&
    step.output.tasks.isEmpty && batch.errors.isEmpty

/-- The write comes before the commands that `update` returns for the same key. -/
private def order (font : Face lim) : Bool := Id.run do
  let p := program font .line "one two"
  let .ok start := Headless.start p (config font) | return false
  let mut m := start
  for e in [press .tab,press .end,press .left select,press (.character 'x') ctrl] do
    let .ok next := Headless.send p m (.native e) | return false
    m := next
  let commands : List (Cmd Msg Empty) := m.steps.toList.flatMap fun s => s.output.records.map (·.command)
  let requests : List (Commands.Request Msg Empty) := m.steps.toList.flatMap fun s => s.output.records.map (·.request)
  let [.clipboardWrite token "two",.announce "one "] := commands | return false
  let (.privileged other (.clipboardWrite "two")) :: _ := requests | return false
  return token == other && m.clipboard == some "two" && m.state.model.value == "one "

/-- Several windows: a write of the second one, and the shared clipboard. -/
private def windows (font : Face lim) : Bool := Id.run do
  let about := WindowKey.named "about"
  let one := program font .line "one two"
  let p : Program Model Msg Empty Unit := {one with
    scene := fun m => (one.scene m).addWindow about "About" (field font .area m)}
  let .ok start := Headless.Multi.start p (config font) | return false
  let some owner := start.machine.state.roster.owner? about | return false
  let mut r := start
  for e in [press .tab,press .end,press .left select,press (.character 'x') ctrl] do
    let .ok next := Headless.Multi.send p r (.native owner e) | return false
    r := next
  let records : List (WindowRoster.Owner × Commands.Receipt Msg Empty) := r.steps.toList.flatMap (·.output.records.toList)
  let [(a,⟨.clipboardWrite _ "two",.privileged _ (.clipboardWrite "two")⟩),(b,⟨.announce "one ",_⟩)] := records
    | return false
  let .ok later := Headless.Multi.send p r (.native ⟨.main,1⟩ (press .tab)) | return false
  return a == owner && b == owner && r.clipboard == some "two" && later.clipboard == some "two" &&
    r.machine.state.model.value == "one "

private def about : WindowKey := .named "about"

private def pair (font : Face lim) : Program Model Msg Empty Unit :=
  let one := program font .line "one two"
  {one with scene := fun m => (one.scene m).addWindow about "About" (field font .area m)}

/-- A paste in the second window. Only that window gets the text. -/
private def pasteWindow (font : Face lim) : Bool := verdict do
  let p := pair font
  let mut r ← Headless.Multi.start p (config font)
  let some owner := r.machine.state.roster.owner? about | return false
  for e in [press .tab,press .end,press .left select,press (.character 'c') ctrl,press .home] do
    r ← Headless.Multi.send p r (.native owner e)
  -- The main window has a paste open too, with a ticket of its own.
  r ← Headless.Multi.send p r (.native ⟨.main,1⟩ (press .tab))
  r ← Headless.Multi.send p r (.native ⟨.main,1⟩ (press (.character 'v') ctrl))
  r ← Headless.Multi.send p r (.native owner (press (.character 'v') ctrl))
  let [.pasted o _ "two"] := r.pastes | return false
  r ← Headless.Multi.answer p r
  return o == owner && r.machine.state.model.value == "twoone two" && r.machine.state.model.changes == 1 &&
    (r.machine.state.lookup .main).any (·.host.route.pasting.isSome) &&
    (r.machine.state.lookup about).any (·.host.route.pasting.isNone)

/-- With one transfer slot a paste waits for its turn. A refusal frees the slot for the next one. -/
private def slot (font : Face lim) : Bool := verdict do
  let p := pair font
  let settle (m : Windows.Machine Model Msg Empty Unit lim) : Windows.Machine Model Msg Empty Unit lim :=
    (List.range 8).foldl (fun m _ => if m.busy then (Windows.resume p m).1 else m) m
  let send (m : Windows.Machine Model Msg Empty Unit lim) (o : WindowRoster.Owner) (e : RawEvent) :
      Result (Windows.Machine Model Msg Empty Unit lim) := do
    return settle (← Windows.step p m (.native o e)).1
  let first ← Windows.start p (config font) .ordinary true
  let mut m := settle first.1
  let some owner := m.state.roster.owner? about | return false
  let main : WindowRoster.Owner := ⟨.main,1⟩
  for e in [press .tab,press .end,press .left select,press (.character 'c') ctrl] do m ← send m main e
  let some (_,⟨.clipboardWrite ..,_⟩) := m.clipboard | return false
  m ← send m owner (press .tab)
  for _ in [0,1] do m ← send m owner (press (.character 'v') ctrl)
  -- The second press took the place of the first.
  let [(o,ticket)] := m.pastes | return false
  m := settle (Windows.resume p (← m.completeClipboard main none)).1
  let some (o',⟨_,.fieldPaste ticket'⟩) := m.clipboard | return false
  unless o == owner && o' == owner && ticket == ticket' && m.pastes.isEmpty do return false
  if (m.completePaste main none).isOk then return false
  m := settle (Windows.resume p (← m.completePaste owner none)).1
  unless m.clipboard.isNone && m.state.model.value == "one two" do return false
  m ← send m owner (press .home)
  m ← send m owner (press (.character 'v') ctrl)
  m := settle (Windows.resume p (← m.completePaste owner (some "x"))).1
  return m.clipboard.isNone && m.state.model.value == "xone two" && m.state.model.changes == 1

/-- A copy holds the transfer slot, and `copies` more wait in the queue. Then both windows press the paste key,
and `closing` closes the second one. These are the owners of the pastes that wait, before and after that, and the
number of commands in the queue. -/
private def behind (font : Face lim) (copies : Nat) (closing : Bool) :
    Result (List WindowKey × List WindowKey × Nat) := do
  let p := pair font
  let settle (m : Windows.Machine Model Msg Empty Unit lim) : Windows.Machine Model Msg Empty Unit lim :=
    (List.range 8).foldl (fun m _ => if m.busy then (Windows.resume p m).1 else m) m
  let send (m : Windows.Machine Model Msg Empty Unit lim) (o : WindowRoster.Owner) (e : RawEvent) :
      Result (Windows.Machine Model Msg Empty Unit lim) := do
    return settle (← Windows.step p m (.native o e)).1
  let mut m := settle (← Windows.start p (config font) .ordinary true).1
  let some owner := m.state.roster.owner? about | throw (.invalidArgument "second window")
  let main : WindowRoster.Owner := ⟨.main,1⟩
  for e in [press .tab,press .end,press .left select] ++ List.replicate (copies+1) (press (.character 'c') ctrl) do
    m ← send m main e
  m ← send m main (press (.character 'v') ctrl)
  m ← send m owner (press .tab)
  m ← send m owner (press (.character 'v') ctrl)
  let before := m.pastes.map (·.1.key)
  if closing then m ← send m owner (.window .closed)
  return (before,m.pastes.map (·.1.key),m.waiting.length)

/-- The paste of a closed window goes at once, also when a command waits for the slot. That of an open window
stays. Mutation: `ask` changes nothing as long as a command waits. -/
private def abandoned (font : Face lim) : Bool := verdict do
  let queued ← behind font 1 true
  let still ← behind font 1 false
  let free ← behind font 0 true
  return queued == ([.main,about],[.main],1) && still == ([.main,about],[.main,about],1) &&
    free == ([.main,about],[.main],0)

/-! ## The same keys in a scoped launch (review/PLAN.md §2)

The host asks for each transfer by itself: it selects the pending grant, hands it over and brings the answer
back under its ID. Each refused run stands beside a good one that differs in one thing. -/

namespace Scoped
open Windows.Restricted Clipboard.Permissions

private abbrev Session (profile : Profile) (lim : Limits) := Windows.Restricted.Scoped.Session profile Model Msg Empty Unit lim

private def grants (classes : List Capability) : Result Profile :=
  profile ⟨[.display,.scheduling,.shutdown,.announcement] ++ classes⟩

private def settle {cfg : Profile} {lim : Limits} (p : Program Model Msg Empty Unit) (s : Session cfg lim) : Session cfg lim :=
  (List.range 8).foldl (fun s _ => if s.machine.busy then (Windows.Restricted.Scoped.resume p s).1 else s) s

private def send {cfg : Profile} {lim : Limits} (p : Program Model Msg Empty Unit) (s : Session cfg lim)
    (events : List RawEvent) : Result (Session cfg lim) :=
  events.foldlM (init := s) fun s e => return settle p (← Windows.Restricted.Scoped.step p s (.native ⟨.main,1⟩ e)).1

/-- Give the pending transfer to a host that is ready. -/
private def ask {cfg : Profile} {lim : Limits} (s : Session cfg lim) (now : Instant := 0) :
    Result (Session cfg lim × Candidate) := do
  let (s,.selected c) := s.prepare now | throw (.notFound "transfer")
  let (s,.submit sent) := s.handoff now c (.start true) | throw (.notFound "submission")
  return (s,sent)

private def answer {cfg : Profile} {lim : Limits} (p : Program Model Msg Empty Unit) (s : Session cfg lim)
    (c : Candidate) (text : String) (now : Instant := 0) : Session cfg lim × Windows.Restricted.Scoped.Reply :=
  let (s,reply) := s.complete now (Windows.Restricted.Scoped.identity c) (.received text.toUTF8)
  (settle p s,reply)

private def ready {lim : Limits} (font : Face lim) (kind : Kind) (cfg : Profile) (value : String)
    (reads : Reads := .fields) : Result (Session cfg lim) := do
  let p := program font kind value
  send p (settle p (← Windows.Restricted.Scoped.start cfg p (config font) {reads}).1) [press .tab,press .end]

private def value {cfg : Profile} {lim : Limits} (s : Session cfg lim) : String := s.machine.state.model.value
private def free {cfg : Profile} {lim : Limits} (s : Session cfg lim) : Bool :=
  s.machine.clipboard.isNone && s.reserved.isNone && s.machine.waiting.isEmpty &&
    (s.machine.state.lookup .main).all (·.host.route.pasting.isNone)

private def paste : RawEvent := press (.character 'v') ctrl
private def again : RawEvent := press (.character 'v') ctrl true

/-- A paste replaces the selection, one undo takes it back, and the same answer again does nothing. -/
private def pastes (font : Face lim) (kind : Kind) : Bool := verdict do
  let p := program font kind "one two"
  let s ← send p (← ready font kind (← grants [.fieldPaste]) "one two") [press .left select,paste]
  let (s,c) ← ask s
  let waiting := value s == "one two" && !free s
  let (done,.delivered) := answer p s c "six" | return false
  let (twice,.stale) := answer p done c "six" | return false
  let undone ← send p twice [press (.character 'z') ctrl]
  return waiting && free done && value done == "one six" && done.machine.state.model.changes == 1 &&
    done.machine.state.model.shortcuts == 0 && value twice == "one six" &&
    twice.machine.state.model.changes == 1 && value undone == "one two"

/-- What happens between the request and the answer, and when the answer comes. -/
private def meanwhile (font : Face lim) (kind : Kind) (events : List RawEvent) (now : Instant := 0) :
    Result (Windows.Restricted.Scoped.Reply × String × Bool) := do
  let p := program font kind "one"
  let (s,c) ← ask (← send p (← ready font kind (← grants [.fieldPaste]) "one") [paste])
  let (s,reply) := answer p (← send p s events) c "two" now
  return (reply,value s,free s)

private def interrupted (font : Face lim) (kind : Kind) : Bool := verdict do
  let next := press .tab (if kind matches .area then ctrl else {})
  let compose : RawEvent := .text (.preedit "ab" 2)
  let good := (Windows.Restricted.Scoped.Reply.delivered,"onetwo",true)
  let bad := (Windows.Restricted.Scoped.Reply.refused,"one",true)
  return (← meanwhile font kind []) == good && (← meanwhile font kind [compose]) == bad &&
    -- An open composition that ended before the answer is no reason to refuse.
    (← meanwhile font kind [compose,.text (.commit "")]) == good &&
    (← meanwhile font kind [next]) == bad && (← meanwhile font kind [.window (.focus false)]) == bad &&
    -- The conditions count when the answer comes, so a field that has the keyboard again gets it.
    (← meanwhile font kind [next,press .tab {shift := true},press .end]) == good &&
    (← meanwhile font kind [] lim.activationWindow) == good &&
    (← meanwhile font kind [] (lim.activationWindow+1)) == bad

/-- A refused answer leaves the composition alone, and its text goes in. -/
private def composes (font : Face lim) (kind : Kind) : Bool := verdict do
  let p := program font kind "one"
  let (s,c) ← ask (← send p (← ready font kind (← grants [.fieldPaste]) "one") [paste])
  let (s,.refused) := answer p (← send p s [.text (.preedit "ab" 2)]) c "two" | return false
  -- During the composition the key asks for nothing.
  let busy ← send p s [paste]
  let done ← send p busy [.text (.commit "ab")]
  let (last,d) ← ask (← send p done [paste])
  let (last,.delivered) := answer p last d "!" | return false
  return free busy && value done == "oneab" && d.serial == c.serial+1 && value last == "oneab!"

/-- A held key asks again after each answer, with a new grant, and for nothing while one is open. -/
private def held (font : Face lim) (kind : Kind) : Bool := verdict do
  let p := program font kind "one"
  let mut s ← send p (← ready font kind (← grants [.fieldPaste]) "one") [paste]
  let mut last := none
  for n in [1,2,3] do
    let (asked,c) ← ask s
    let waits ← send p asked [again,again]
    unless waits.current == some c && last.all (· < c.serial) do return false
    let (done,.delivered) := answer p waits c "x" | return false
    unless free done && done.machine.state.model.changes == n do return false
    let (old,.stale) := answer p done c "y" | return false
    last := some c.serial
    s ← send p old [again]
  return value s == "onexxx"

/-- Too long for the clipboard, too long for the field, no UTF-8, and a text that fits. -/
private def limits (font : Face small) (kind : Kind) : Bool := verdict do
  let p := program font kind "one"
  let run (bytes : ByteArray) := do
    let (s,c) ← ask (← send p (← ready font kind (← grants [.fieldPaste]) "one") [paste])
    let (s,reply) := s.complete 0 (Windows.Restricted.Scoped.identity c) (.received bytes)
    let s := settle p s
    let (next,d) ← ask (← send p s [paste])
    let (next,.delivered) := answer p next d "ok" | throw (.notFound "the next paste")
    return (reply,value s,free s,value next)
  let long (n : Nat) := (String.ofList (List.replicate n 'a')).toUTF8
  let full := "one" ++ String.ofList (List.replicate 50 'a')
  return (← run (long 50)) == (.delivered,full,true,full ++ "ok") &&
    (← run (long 80)) == (.delivered,"one",true,"oneok") && (← run (long 81)) == (.refused,"one",true,"oneok") &&
    (← run ⟨#[0x61,0xff]⟩) == (.refused,"one",true,"oneok")

/-- Without the class, without the mode of the host, and with the keyboard on a button there is no request.
The key does no harm: the field still takes text. -/
private def missing (font : Face lim) (kind : Kind) : Bool := verdict do
  let p := program font kind "one"
  let next := press .tab (if kind matches .area then ctrl else {})
  let run (classes : List Capability) (reads : Reads) (events : List RawEvent) := do
    let s ← ready font kind (← grants classes) "one" reads
    let s ← send p s (events ++ [paste])
    let typed ← send p s [.text (.commit "x")]
    return (free s,s.machine.state.model.shortcuts,value typed)
  return (← run [.fieldPaste] .fields []) == (false,0,"onex") &&
    (← run [.clipboardRead,.clipboardWrite] .fields []) == (true,0,"onex") &&
    (← run [.fieldPaste] .deny []) == (true,0,"onex") && (← run [.fieldPaste] .fields [next]) == (true,1,"one")

/-- Copy takes the slot with the selected text, and a field with a secret gives nothing. It takes a paste. -/
private def copies (font : Face lim) : Bool := verdict do
  let run (kind : Kind) := do
    let p := program font kind "one two"
    let s ← ready font kind (← grants [.fieldPaste,.clipboardWrite]) "one two"
    let s ← send p s [press (.character 'a') ctrl,press (.character 'c') ctrl]
    return (s.machine.clipboard.map (·.2.request matches .privileged _ (.clipboardWrite "one two")),free s)
  let p := program font .secret "one"
  let (s,c) ← ask (← send p (← ready font .secret (← grants [.fieldPaste]) "one") [paste])
  let (s,.delivered) := answer p s c "two" | return false
  return (← run .line) == (some true,false) && (← run .secret) == (none,true) && value s == "onetwo"

end Scoped

/-- Issue #49: the clipboard keys in the field that has the keyboard. -/
def suite : Suite where
  name := "app.fieldClipboard"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse lim bytes | return ← expect "field clipboard font" false
    let .ok narrow := Face.parse small bytes | return ← expect "field clipboard font, small limits" false
    let mut failures := 0
    for (name,kind) in [("TextEditor",Kind.area),("TextField",.line)] do
      failures := failures + (← expect s!"{name}: copy writes the selected word" (copies font kind))
      failures := failures + (← expect s!"{name}: cut deletes it, and one undo restores it" (cuts font kind))
      failures := failures + (← expect s!"{name}: an empty selection changes nothing" (empty font kind))
      failures := failures + (← expect s!"{name}: shortcuts of the program" (shortcuts font kind))
      failures := failures + (← expect s!"{name}: a composition keeps its text" (composing font kind))
      failures := failures + (← expect s!"{name}: a copied word is pasted, and one undo removes it" (pastes font kind))
      failures := failures + (← expect s!"{name}: a paste replaces the selection" (replaces font kind))
      failures := failures + (← expect s!"{name}: a late paste changes nothing" (late font kind))
      failures := failures + (← expect s!"{name}: answers in the wrong order" (crossed font kind))
      failures := failures + (← expect s!"{name}: a held key pastes again, and never copies or cuts" (held font kind))
      failures := failures + (← expect s!"{name}: a text that does not fit is refused" (limits narrow kind))
      failures := failures + (← expect s!"{name}, scoped: a paste, its undo and the same answer again" (Scoped.pastes font kind))
      failures := failures + (← expect s!"{name}, scoped: composition, focus and deadline before the answer"
        (Scoped.interrupted font kind))
      failures := failures + (← expect s!"{name}, scoped: a composition goes on after a refusal" (Scoped.composes font kind))
      failures := failures + (← expect s!"{name}, scoped: a held key gets a new grant each time" (Scoped.held font kind))
      failures := failures + (← expect s!"{name}, scoped: oversized and malformed text" (Scoped.limits narrow kind))
      failures := failures + (← expect s!"{name}, scoped: no class, mode or field, no request" (Scoped.missing font kind))
    let a ← expect "a secret field leaves the clipboard alone and keeps its text" (secret font)
    let b ← expect "the write comes before the commands of update" (order font)
    let c ← expect "a second window writes to the shared clipboard" (windows font)
    let d ← expect "TextField: a paste is one line" (lines font .line "onea b c")
    let e ← expect "TextEditor: a paste keeps its lines" (lines font .area "onea\r\nb\nc")
    let f ← expect "a secret field takes a paste" (lines font .secret "onea b c")
    let g ← expect "a second window pastes for itself" (pasteWindow font)
    let h ← expect "a paste waits for the transfer slot and gives it back" (slot font)
    let k ← expect "the paste of a closed window goes while a command waits" (abandoned font)
    let i ← expect "a paste is no effect, and an embedding host gets it" (embedded font)
    let j ← expect "scoped: a copy takes the slot, and never from a secret field" (Scoped.copies font)
    return failures+a+b+c+d+e+f+g+h+i+j+k

end Tests.App.FieldClipboard
