import LeanGtk.App.Login
import LeanGtk.App.Windows
import Tests.Kit.Suite

/-! # The sign-in program, and what its password field still tells (Plan.md §4.9 X-6, review/PLAN.md §4a)

The first suite drives the program through its restricted runtime with the inputs of a user. `Seen` is a
small observer: everything that leaves a turn, and the accessibility trees. The second suite holds the
channels of docs/login-observer.md. -/

namespace Tests.App.Login
open LeanGtk LeanGtk.Windows

/-- Short limits, for texts that do not fit. They fit together: 16 characters of 8 bytes make 128 bytes, and
the 16 bullets make 48. -/
private def lim : Limits := {Limits.default with paragraphBytes := 128, secretLength := 16, secretCharacterBytes := 8}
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
    -- One line has nothing above or below it, so up and down are the ends as well.
    let lines ← [(key .up,(0,0)),(key .up shift,(6,0)),(key .down,(7,7)),(key .down shift,(6,7))].allM fun (k,ends) => do
      return caret (← seen face "ab-cd e" (key .left ++ k)).1 == some ends
    return caret s == some (7,0) && caret t == some (7,7) && lines

/-- Space is a character of the secret and moves no page. -/
private def space (face : Face lim) : Bool := verdict do
  let at' (inputs : List (Windows.Input String Unit)) := do
    let (s,_) ← seen face "" (inputs ++ [.clock 100000000,.clock 900000000]) true
    return ((s.machine.state.windows[a]?.bind (·.host.route.root)).map (·.box.scrollState.offset.units),s.machine.state.model)
  return (← at' (key .space ++ commit " ")) == (some 0," ") &&
    (← at' (key (.character 'x') ++ commit "x")) == (some 0,"x") &&
    -- The control: a key that does scroll.
    (← at' (key .pageDown)).1 != some 0

/-- One selected character is replaced by "a". If the program heard nothing when it was an "a" already,
whoever may type could read a saved password one character after the other. The old router fails here. A
paste is the same for the program. -/
private def guess (face : Face lim) : Bool := verdict do
  let select := key .home ++ key .right shift
  let typed := select ++ commit "a"
  let hit := (← seen face "abc" typed).2.getLast?
  let pasted (text : String) := do
    let (s,_) ← seen face text (select ++ key (.character 'v') ctrl)
    -- The first ticket is 0.
    let (s,out) ← Restricted.step (saved text) s (.pasted a 0 "a")
    return (settle (saved text) s out).2
  return hit == (← seen face "xbc" typed).2.getLast? && (← pasted "abc") == (← pasted "xbc") &&
    hit.map (·.processed) == some 1 && hit.map (·.frames.length) == some 2 && (← pasted "abc").processed == 1

/-- An edit that finds nothing to do is told as well, and a key that only moves the caret never is. So
the number of messages follows from the keys alone. An ordinary field hears of changes only. -/
private def told (face : Face lim) : Bool := verdict do
  let last (text : String) (inputs : List (Windows.Input String Unit)) := do
    return (← seen face text inputs).2.foldl (fun n s => n + s.processed) 0
  let edits := [key .delete,key .home ++ key .backspace,key (.character 'z') ctrl,key (.character 'y') ctrl,
    key (.character 'z') {ctrl with shift := true},commit "",commit "q",key .backspace]
  let moves := [key .left,key .right shift,key .home,key .end,key .up,key .down,key .left ctrl,
    key (.character 'a') ctrl,key (.character 'c') ctrl,key (.character 'x') ctrl,
    [.native a (.text (.preedit "q" 1)),.native a (.text .cancel)],[.native a (.text (.replace "c" "d"))]]
  let plain : Program String String Empty Unit := {saved "" with
    init := ("abc",[]), scene := fun s => Window "Field" (TextField "Name" ⟨s,id⟩)}
  let (s,_) ← launch Login.profile plain face
  let heard (inputs : List (Windows.Input String Unit)) := do
    return (← play plain s (key .tab ++ inputs)).2.foldl (fun n s => n + s.processed) 0
  return (← edits.allM fun e => return (← last "abc" e) == 1) && (← moves.allM fun e => return (← last "abc" e) == 0) &&
    (← heard (key .end ++ key .delete)) == 0 && (← heard (key .end ++ key .backspace)) == 1

/-- Whether a text is refused follows from its number of characters, and the error is the same for all. Sixteen
fit. The second text has twice the bytes of the first, the old limit on bytes parted them. -/
private def refused (face : Face lim) : Bool := verdict do
  let many (n : Nat) (c : String) := String.join (List.replicate n c)
  let errors (text more : String) := do
    let (s,all) ← seen face text (commit more)
    return (all.flatMap (·.errors),(Grapheme.clusters s.machine.state.model).size)
  let no := ([toString Error.secretRefused],3)
  let fits ← ["abc","aéé","🔒🔒🔒"].allM fun text => do
    return (← errors text (many 13 "x")) == ([],16) && (← errors text (many 13 "🔒")) == ([],16) &&
      (← errors text (many 13 "e\u0301")) == ([],16) &&
      (← errors text (many 14 "x")) == no && (← errors text (many 14 "🔒")) == no &&
      -- Far above the limit on bytes, with the same words.
      (← errors text (many 200 "x")) == no && (← errors text (many 200 "🔒")) == no
  -- What remains: one character that is too large by itself.
  return fits && (← errors "abc" ("e" ++ many 3 "\u0301")) == ([],4) && (← errors "abc" ("e" ++ many 4 "\u0301")) == no

/-- The error of a refused text is no failure, whether it is typed, pasted or unfinished. The first failure
would end a native driver. In an ordinary field the same text is one. -/
private def survives (face : Face lim) : Bool := verdict do
  let long := String.ofList (List.replicate 200 'x')
  let p := saved "abc"
  let (s,_) ← seen face "abc" []
  let harmless (o : Windows.Output String Empty) := o.failures.isEmpty && o.errors.contains .secretRefused
  let (_,typed) ← Restricted.step p s (.native a (.text (.commit long)))
  let (_,unfinished) ← Restricted.step p s (.native a (.text (.preedit long 0)))
  let (s,_) ← play p s (key (.character 'v') ctrl)
  let (_,pasted) ← Restricted.step p s (.pasted a 0 long)
  let plain : Program String String Empty Unit := {p with scene := fun s => Window "Field" (TextField "Name" ⟨s,id⟩)}
  let (t,_) ← launch Login.profile plain face
  let (t,_) ← play plain t (key .tab)
  let (_,ordinary) ← Restricted.step plain t (.native a (.text (.commit long)))
  return harmless typed && harmless unfinished && harmless pasted &&
    ordinary.failures == [.limitExceeded .paragraphBytes 203 128]

/-- What assistive technology can ask of the field that is there now. -/
private def ask {p : Restricted.Profile} (s : Desk p String String Empty Unit) (request : A11y.Action) :
    Result (Windows.Input String Unit) := do
  let some w := s.machine.state.windows[a]? | throw (.notFound "window")
  let some e := w.accessibility.bind (·.entries.find? fun e => e.id.kind == .textField) | throw (.notFound "field")
  let some o := Lifecycle.owner? w.host.route.session e.id | throw (.notFound "owner")
  return .assist a ⟨o.birth,e,request⟩

/-- A request to set the value is refused for a secret, so a right guess of the whole secret looks like a
wrong one. When it was allowed, the right guess left the caret at the beginning and the undo history, and a
wrong one did not. An ordinary field takes the value. The other requests see no difference either, and the
one for the focus works. -/
private def assisted (face : Face lim) : Bool := verdict do
  let after (text : String) (request : A11y.Action) := do
    -- The secret is typed, so there is something to undo.
    let (s,_) ← seen face "" (commit text ++ key .home)
    let (s,out) ← play (saved "") s [← ask s request]
    let past := (s.machine.state.windows[a]?.bind (·.host.route.editor)).map (·.input.history.past.length)
    return (out,caret s,past,s.machine.state.model == text)
  let guess ← after "abc" (.setValue "abc")
  let long := String.ofList (List.replicate 200 'x')
  let others : List A11y.Action := [.activate,.focus,.increment,.decrement,.minimum,.maximum,.pageUp,.pageDown,
    .point ⟨20,110⟩,.wheel ⟨0,10⟩,.setValue "",.setValue long]
  let same ← others.allM fun r => return (← after "abc" r) == (← after "x-c" r)
  let plain : Program String String Empty Unit := {saved "" with
    init := ("abc",[]), scene := fun s => Window "Field" (TextField "Name" ⟨s,id⟩)}
  let (t,_) ← launch Login.profile plain face
  let (t,out) ← play plain t [← ask t (.setValue "new")]
  let p := saved "abc"
  let (u,_) ← launch Login.profile p face
  let (v,_) ← play p u [← ask u .focus]
  let focused {q : Restricted.Profile} (s : Desk q String String Empty Unit) :=
    (s.machine.state.windows[a]?.bind (·.host.route.focus)).isSome
  return guess == (← after "xbc" (.setValue "abc")) && guess == (← after "ybc" (.setValue "abc")) &&
    guess.1.all (fun s => s.processed == 0 && s.errors.isEmpty) && guess.2 == (some (0,0),some 2,true) && same &&
    t.machine.state.model == "new" && out.any (·.processed == 1) && !focused u && focused v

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
    let x3 ← expect "a right guess looks like a wrong one" (guess face)
    let x4 ← expect "a refusal tells the number of characters only" (refused face)
    let x5 ← expect "declared public: the count after each edit" (joins face)
    let x6 ← expect "selection, copy, undo, composition, pointer and redraws" (quiet face)
    let x7 ← expect "every edit is told, and no movement" (told face)
    let x8 ← expect "a refusal of a secret is no failure" (survives face)
    let x9 ← expect "no request from outside sets a secret" (assisted face)
    return x1+x2+x3+x4+x5+x6+x7+x8+x9

end Channels
end Tests.App.Login
