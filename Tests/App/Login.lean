import LeanGtk.App.Login
import LeanGtk.App.Windows
import Tests.Kit.Suite

/-! # The sign-in program, and what its password field still tells (Plan.md §4.9 X-6, review/PLAN.md §4a)

The first suite drives the program through its restricted runtime with the inputs of a user. `Seen` is a
small observer: everything that leaves a turn, and the accessibility trees. The second suite holds the
channels of docs/login-observer.md. Where a check has the word OPEN in its name, it shows that a leak
exists. Whoever repairs the leak turns that check around. -/

namespace Tests.App.Login
open LeanGtk LeanGtk.Windows

/-- A short text limit, for texts that do not fit. -/
private def lim : Limits := {Limits.default with paragraphBytes := 64}
private abbrev Owner := WindowRoster.Owner
private def a : Owner := ⟨.main,1⟩
private def b : Owner := ⟨Login.statusKey,1⟩
private def ctrl : Modifiers := {control := true}
private def shift : Modifiers := {shift := true}

/-- What somebody sees who sees everything that comes out of one input. Of a message and of a
refused command it is the number and the reason, not the content. -/
private structure Seen where
  processed : Nat := 0
  frames : List (Owner × String × List (IRect × ByteArray) × Option NodeId) := []
  records : List String := []
  windows : List Owner × List Owner := ([],[])
  errors : List String := []
  pointers : List (Owner × PointerShape) := []
  plan : Bool × Option Instant := (false,none)
  exit : Option UInt32 := none
  trees : List (Option A11y.Tree) := []
  deriving BEq

section
variable {σ μ ε ρ : Type} {profile : Restricted.Profile}

private abbrev Desk (profile : Restricted.Profile) (σ μ ε ρ : Type) := Restricted.Session profile σ μ ε ρ lim

private def look (s : Desk profile σ μ ε ρ) (o : Windows.Output μ ε) (old : Seen := {}) : Seen where
  processed := old.processed + o.processed.length
  frames := old.frames ++ o.frames.toList.map fun f =>
    (f.owner,f.title,f.present.toList.map fun p => (p.rect,p.bytes),f.focus)
  records := old.records ++ o.records.toList.map fun (_,r) => match r.request with
    | .fieldPaste _ => "paste"
    | .denied e => toString e
    | _ => "command"
  windows := (old.windows.1 ++ o.added,old.windows.2 ++ o.removed)
  errors := old.errors ++ o.errors.toList.map toString
  pointers := old.pointers ++ o.pointers
  plan := (o.plan.frame,o.plan.wakeAt)
  exit := o.exit
  trees := s.machine.state.roster.owners.map fun o => s.machine.state.windows[o]?.bind (·.accessibility)

private def settle (p : Program σ μ ε ρ) (s : Desk profile σ μ ε ρ) (o : Windows.Output μ ε) :
    Desk profile σ μ ε ρ × Seen := Id.run do
  let mut s := s
  let mut seen := look s o
  for _ in [:50] do
    if !s.machine.busy then break
    let (next,out) := Restricted.resume p s
    s := next
    seen := look s out seen
  return (s,seen)

private def launch (profile : Restricted.Profile) (p : Program σ μ ε ρ) (face : Face lim) :
    Result (Desk profile σ μ ε ρ × Seen) := do
  let (s,o) ← Restricted.start profile p
    {context := {fonts := .single face,constraints := .tight ⟨280,220⟩},target := {w := 280,h := 220}}
  return settle p s o

/-- One input with all of its turns. -/
private def give (p : Program σ μ ε ρ) (s : Desk profile σ μ ε ρ) (i : Windows.Input μ ρ) :
    Result (Desk profile σ μ ε ρ × Seen) := do
  let (s,o) ← Restricted.step p s i
  return settle p s o

private def play (p : Program σ μ ε ρ) (s : Desk profile σ μ ε ρ) (inputs : List (Windows.Input μ ρ)) :
    Result (Desk profile σ μ ε ρ × List Seen) := do
  let mut s := s
  let mut all := []
  for i in inputs do
    let (next,seen) ← give p s i
    s := next
    all := all ++ [seen]
  return (s,all)

private def targets (s : Desk profile σ μ ε ρ) (o : Owner) : List (HitTarget μ lim) :=
  ((s.machine.state.windows[o]?.bind (·.host.route.root)).map HitTarget.frontToBack).getD []

private def key (l : LogicalKey) (modifiers : Modifiers := {}) : List (Windows.Input μ ρ) :=
  [true,false].map fun down => .native a (.key {physical := 9,logical := l,down,modifiers})
private def commit (text : String) : List (Windows.Input μ ρ) := [.native a (.text (.commit text))]

/-- Every text that somebody could still take out of the windows: what the views would give to an
editor, the editor, and its undo history in both directions. -/
private def held (s : Desk profile σ μ ε ρ) : List String :=
  let texts := s.machine.state.roster.owners.flatMap fun o =>
    ((targets s o).filterMap fun t => t.handlers.secretInput.map (· ())) ++
    match s.machine.state.windows[o]?.bind (·.host.route.editor) with
    | none => []
    | some ed => (ed.input.history.current :: ed.input.history.past ++ ed.input.history.future).map (·.text)
  texts.filter (· ≠ "")

private def caret (s : Desk profile σ μ ε ρ) : Option (Nat × Nat) := do
  let ed ← (← s.machine.state.windows[a]?).host.route.editor
  return (ed.input.buffer.anchor,ed.input.buffer.caret)

/-- The texts that a window shows. -/
private def texts (s : Desk profile σ μ ε ρ) (o : Owner) : List String :=
  (targets s o).filterMap fun t => if t.id.kind == .text then some t.node.source.props.text else none
end

private def verdict (x : Result Bool) : Bool := x.toOption.getD false

/-! ## The program -/

private def check (text : String) : Login.Outcome := if text == "two words" then .accepted else .refused
private def app : Program Login.Model Login.Msg Empty Unit := Login.program "ada" check
private abbrev Session (profile : Restricted.Profile := Login.profile) := Desk profile Login.Model Login.Msg Empty Unit
private abbrev Input := Windows.Input Login.Msg Unit

private inductive Act where
  /-- These inputs. -/
  | inputs (xs : List Input)
  /-- A click on the button with this label. -/
  | button (o : Owner) (label : String)
  /-- A click into the password field. -/
  | field

private def click (o : Owner) (p : Point) : List Input :=
  [.enter,.down 1,.up 1,.leave].map fun action => .native o (.pointer {action,position := p})

/-- Do what a user does. A button that is not there is an error. -/
private def acts {profile} (p : Program Login.Model Login.Msg Empty Unit) (s : Session profile) (xs : List Act) :
    Result (Session profile × List Seen) := do
  let mut s := s
  let mut all := []
  for x in xs do
    let find (o : Owner) (ok : HitTarget Login.Msg lim → Bool) : Result (List Input) := do
      let some t := (targets s o).find? ok | throw (.notFound "control")
      let r := t.node.frame
      return click o ⟨⟨(r.x0.units+r.x1.units)/2⟩,⟨(r.y0.units+r.y1.units)/2⟩⟩
    let inputs ← match x with
      | .inputs xs => pure xs
      | .button o label => find o fun t => t.id.kind == .button && t.node.source.props.label == label
      | .field => find a (·.id.kind == .textField)
    let (next,seen) ← play p s inputs
    s := next
    all := all ++ seen
  return (s,all)

private def type (text : String) : Act := .inputs (commit text)
private def press (l : LogicalKey) (m : Modifiers := {}) : Act := .inputs (key l m)
private def enter : Act := .button a "Sign in"

private def run (face : Face lim) (xs : List Act) (p := app) : Result (Session × List Seen) := do
  let (s,_) ← launch Login.profile p face
  acts p s xs

private def shown (s : Session) : Login.Public := s.machine.state.model.shown

private def signIn (face : Face lim) : Bool := verdict do
  let (s,_) ← run face [.field,type "two",type " words"]
  let before := held s
  let (t,seen) ← acts app s [enter]
  return !before.isEmpty && shown t == {phase := .signedIn,field := 1} && held t == [] &&
    t.machine.state.model.secret.length == 0 && texts t a == ["Welcome, ada."] && texts t b == ["Session open."] &&
    -- Nothing but frames goes out: no command, no error.
    seen.all (fun x => x.records.isEmpty && x.errors.isEmpty) &&
    seen.any fun x => x.frames.any fun f => f.2.1 == "Signed in"

private def wrong (face : Face lim) : Bool := verdict do
  let (s,_) ← run face [.field,type "two word",enter]
  let (kept,_) ← acts app s [.field,type "t"]
  let (t,_) ← acts app s [.field,type "two words",enter]
  return shown s == {failed := true,field := 1} && held s == [] && (texts s a).contains "Wrong password." &&
    -- Typing does not take the notice away.
    (shown kept).failed && (texts kept a).contains "Wrong password." && (shown t).phase == .signedIn

private def paste (face : Face lim) : Bool := verdict do
  let go (profile : Restricted.Profile) : Result (Session profile × List String) := do
    let (s,_) ← launch profile app face
    let (s,seen) ← acts app s [.field,press (.character 'v') ctrl]
    return (s,seen.flatMap (·.records))
  let (s,asked) ← go Login.profile
  let (s,_) ← acts app s [.inputs [.pasted a 0 "two words"],enter]
  -- Without the grant the request is refused, and so is an answer that nobody asked for.
  let (t,denied) ← go Hello
  return asked == ["paste"] && (shown s).phase == .signedIn && denied.length == 1 && denied != ["paste"] &&
    (give app t (.pasted a 0 "two words")).toOption.isNone && held t == []
where
  Hello : Restricted.Profile := ⟨⟨[.display,.scheduling,.shutdown]⟩,by decide,by decide,by decide⟩

private def undo (face : Face lim) : Bool := verdict do
  let back := press (.character 'z') ctrl
  let (s,_) ← run face [.field,type "two words",type "!",back,enter]
  let (redone,_) ← run face [.field,type "two words",type "!",back,press (.character 'z') {ctrl with shift := true},enter]
  return (shown s).phase == .signedIn && (shown redone).failed

private def cancel (face : Face lim) : Bool := verdict do
  let back := press (.character 'z') ctrl
  -- Deleting everything keeps the history of the field, so its number has to change.
  let clear := [.field,type "two words",press (.character 'a') ctrl,press .backspace]
  let (kept,_) ← run face (clear ++ [back])
  let (s,_) ← run face (clear ++ [.button a "Cancel"])
  let (t,_) ← acts app s [.field,back,press (.character 'z') {ctrl with shift := true}]
  return (held kept).contains "two words" && shown s == {field := 1} && held s == [] && held t == []

private def signOut (face : Face lim) : Bool := verdict do
  let (s,_) ← run face [.field,type "two words",enter]
  let mut ok := true
  for x in [Act.button a "Sign out",.button b "End session"] do
    let (t,_) ← acts app s [x]
    let (u,_) ← acts app t [.field,press (.character 'z') ctrl]
    -- An edit of the old field that comes late.
    let (late,_) ← acts app t [.inputs [.service a (.typed 0 (.typed "late"))]]
    let (current,_) ← acts app t [.inputs [.service a (.typed 2 (.typed "new"))]]
    ok := ok && shown t == {field := 2} && held t == [] && held u == [] && held late == [] && held current == ["new"]
  return ok

private def second (face : Face lim) : Bool := verdict do
  let (s,_) ← run face [.field,type "two"]
  let (t,_) ← acts app s [.button b "End session"]
  let (u,_) ← acts app s [.inputs [.native b (.window .closeRequested)]]
  let (v,_) ← acts app u [type " words",enter]
  return texts s b == ["Nobody is signed in."] && !(held s).isEmpty && held t == [] && shown t == {field := 1} &&
    u.machine.state.roster.owners == [a] && (shown v).phase == .signedIn

/-- A whole visit with a secret typed in two parts, seen from outside. The check accepts everything. -/
private def visit (face : Face lim) (first second : String) : Result (List Seen) := do
  let p := Login.program "ada" fun _ => .accepted
  let (_,seen) ← run face [.field,type first,press .left shift,press (.character 'c') ctrl,press .right ctrl,
    type second,press .left ctrl,press .end,press (.character 'z') ctrl,.field,enter,.button a "Sign out",
    .field,type second,.button a "Cancel"] p
  return seen

private def related (face : Face lim) : Bool := verdict do
  let seen ← visit face "abc" "de"
  return seen == (← visit face "e\u0301 🔒" "🇩🇪-") && seen == (← visit face "a.c" "::") &&
    seen != (← visit face "abc" "d") && seen.any (·.processed > 0)

/-- Drive the sign-in program with real inputs. -/
def suite : Suite where
  name := "app.login"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "sign-in font" false
    let x1 ← expect "sign in, and the secret is gone" (signIn face)
    let x2 ← expect "a wrong password, then the right one" (wrong face)
    let x3 ← expect "a paste, and a profile that refuses it" (paste face)
    let x4 ← expect "undo and redo" (undo face)
    let x5 ← expect "cancel ends the undo history too" (cancel face)
    let x6 ← expect "sign out in both windows, and a late edit" (signOut face)
    let x7 ← expect "the second window" (second face)
    let x8 ← expect "two secrets of the same shape look the same" (related face)
    return x1+x2+x3+x4+x5+x6+x7+x8

/-! ## The channels of a password field -/

namespace Channels

/-- A password field with a saved password, and a second window that shows nothing of it. -/
private def saved (text : String) (long : Bool := false) : Program String String Empty Unit where
  init := (text,[])
  update s _ := (s,[])
  scene s := (Window "Field" (if long then ScrollView do
      SecureField "Password" ⟨s,id⟩
      for i in [:12] do Text s!"line {i}"
    else SecureField "Password" ⟨s,id⟩)).addWindow (.named "other") "Other" (Text "other")

private def seen (face : Face lim) (text : String) (inputs : List (Windows.Input String Unit)) (long := false) :
    Result (Desk Login.profile String String Empty Unit × List Seen) := do
  let (s,_) ← launch Login.profile (saved text long) face
  -- A scroll view takes the first Tab.
  play (saved text long) s (key .tab ++ (if long then key .tab else []) ++ inputs)

/-- Two secrets look the same under these inputs. -/
private def same (face : Face lim) (x y : String) (inputs : List (Windows.Input String Unit)) : Bool := verdict do
  return (← seen face x inputs).2 == (← seen face y inputs).2

/-- The caret must not stop at the words of the secret. -/
private def words (face : Face lim) : Bool :=
  let all (inputs : List (Windows.Input String Unit)) := same face "ab-cd e" "abxcdye" inputs
  all (key .left ctrl) && all (key .home ++ key .right ctrl) &&
  all (key .left {ctrl with shift := true}) && all (key .home ++ key .right {ctrl with shift := true}) &&
  verdict do
    let (s,_) ← seen face "ab-cd e" (key .left {ctrl with shift := true})
    let (t,_) ← seen face "ab-cd e" (key .home ++ key .right ctrl)
    return caret s == some (7,0) && caret t == some (7,7)

/-- Space is a character of the secret and moves no page. -/
private def space (face : Face lim) : Bool := verdict do
  let at' (inputs : List (Windows.Input String Unit)) := do
    let (s,_) ← seen face "" (inputs ++ [.clock 100000000,.clock 900000000]) true
    return ((s.machine.state.windows[a]?.bind (·.host.route.root)).map (·.box.scrollState.offset.units),s.machine.state.model)
  return (← at' (key .space ++ commit " ")) == (some 0," ") &&
    (← at' (key (.character 'x') ++ commit "x")) == (some 0,"x") &&
    -- The control: a key that does scroll.
    (← at' (key .pageDown)).1 != some 0

/-- One selected character is replaced by "a". If it was an "a", no message is sent and only one window
is drawn. So whoever may type can guess a saved password one character at a time. -/
private def equalText (face : Face lim) : Bool := verdict do
  let inputs := key .home ++ key .right shift ++ commit "a"
  let hit := (← seen face "abc" inputs).2.getLast?
  let miss := (← seen face "xbc" inputs).2.getLast?
  return hit.map (·.processed) == some 0 && miss.map (·.processed) == some 1 &&
    hit.map (·.frames.length) == some 1 && miss.map (·.frames.length) == some 2

/-- Three characters each. One of them leaves less room, and the error counts its bytes. The bullets take
three bytes each and have the same limit, but their number is public. -/
private def bytes (face : Face lim) : Bool := verdict do
  let inputs := commit (String.ofList (List.replicate 15 '🔒'))
  let errors (text : String) := do return (← seen face text inputs).2.flatMap (·.errors)
  let long := commit (String.ofList (List.replicate 16 '🔒'))
  let more (text : String) := do return (← seen face text long).2.flatMap (·.errors)
  return (← errors "abc") == [] && (← errors "aéé") == ["limit exceeded: paragraph bytes is 65, limit 64"] &&
    (← more "abc") != (← more "aéé") &&
    (← seen face "" (commit (String.ofList (List.replicate 22 'x')))).2.flatMap (·.errors) ==
      ["limit exceeded: paragraph bytes is 66, limit 64"]

/-- The number of characters after an edit depends on how the new text joins its neighbours. -/
private def joins (face : Face lim) : Bool := verdict do
  let count (text : String) (inputs : List (Windows.Input String Unit)) := do
    let (s,_) ← seen face text inputs
    return (Grapheme.clusters s.machine.state.model).size
  let middle := key .left ++ key .backspace
  return (← count "abc" (commit "d")) == 4 && (← count "abc" (commit "\u0301")) == 3 &&
    (← count "abc" middle) == 2 && (← count "🇦x🇧" middle) == 1

/-- What was already the same, so that a later change does not lose it. -/
private def quiet (face : Face lim) : Bool :=
  let pairs := [("abc","e\u0301🔒 "),("abc","אבג"),("abc","iWi")]
  let script : List (Windows.Input String Unit) := key .left ++ key .left shift ++ key (.character 'c') ctrl ++
    key (.character 'x') ctrl ++ key .end ++ commit "z" ++ key (.character 'z') ctrl ++ key .up ++ key .down shift ++
    [.native a (.text (.preedit "q" 1)),.native a (.text .cancel),.native a (.text (.replace "c" "d")),
      .native a (.pointer {action := .enter,position := ⟨20,110⟩}),.native a (.pointer {action := .down 1,position := ⟨20,110⟩}),
      .native a (.pointer {action := .move,position := ⟨30,110⟩}),.native a (.pointer {action := .up 1,position := ⟨30,110⟩}),
      .native a (.window .expose),.native a (.window (.focus false))]
  pairs.all (fun (x,y) => same face x y script) && !same face "abc" "ab" script

/-- What a password field tells besides the number of its characters. -/
def suite : Suite where
  name := "app.login.channels"
  run := do
    let file ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim file | return ← expect "channel font" false
    let x1 ← expect "word keys cross the whole secret" (words face)
    let x2 ← expect "a space does not scroll the page" (space face)
    let x3 ← expect "OPEN: an edit that changes nothing is visible" (equalText face)
    let x4 ← expect "OPEN: the byte limit and its error" (bytes face)
    let x5 ← expect "declared public: the count after each edit" (joins face)
    let x6 ← expect "selection, copy, undo, composition, pointer and redraws" (quiet face)
    return x1+x2+x3+x4+x5+x6

end Channels
end Tests.App.Login
