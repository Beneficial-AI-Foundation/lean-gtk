import LeanGtk.App.History
import LeanGtk.App.Embed
import LeanGtk.Text.EditorLayout
import LeanGtk.View.Builder
import LeanGtk.View.Stateful
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.TextEditor
import Tests.Kit.Suite

/-! # Only a new view of the program replaces the text of an editor (Plan.md §4.6 H-5, H-10, §4.9 X-6, review/PLAN.md §4b.stale)

The runtime draws a window again for many reasons: a caret that moves, a pointer, a new focus. If the program has said nothing
since the last picture, or could not make its windows, the view is an old one and its text may be out of date.
Here real runs look at the editor after each call.

What each test catches: "a view that failed" fails if `Host.present` gets `fresh := true` always (the code before the
repair); "a refused edit" and "local state" fail if a view counts as new only when it differs from the last one, or only
after messages for the program; "the next view" fails if a window never leaves `Renewal.failed`. -/

namespace Tests.App.OldView
open LeanGtk LeanGtk.Windows

private abbrev lim : Limits := .default
private def main : WindowRoster.Owner := ⟨.main,1⟩

private structure Model where
  text : String := "ab"
  title : String := "Fine"

private inductive Kind where
  | line | secret | area
  deriving BEq

private def field (face : Face lim) (kind : Kind) (text : String) : View String :=
  match kind with
  | .line => TextField "Field" ⟨text,id⟩
  | .secret => SecureField "Field" ⟨text,id⟩
  | .area => Id.run do
    let .ok b := TextBuffer.ofString lim text | return Spacer
    let .ok e := EditorLayout.make {primary := face} b ⟨200,60⟩ 16 20 | return Spacer
    return TextEditor.editable "Field" e id

/-- A program that refuses each text with "-", and gives the text "new" for one with "=". After a text with "!" its title
has a character that no title may have, so it has no windows until a text without "!" arrives. -/
private def program (face : Face lim) (kind : Kind) : Program Model String Empty Unit where
  init := ({},[])
  update text m := if text.contains '-' then (m,[]) else if text.contains '=' then ({text := "new"},[]) else
    ({text,title := if text.contains '!' then "a" ++ String.singleton (Char.ofNat 0) else "Fine"},[])
  scene m := Window m.title (field face kind m.text)

/-- A field that keeps its text itself. It refuses each text with "-". The program never changes. -/
private def local_ : Program Unit (LocalMsg String) Empty Unit where
  init := ((),[])
  update _ _ := ((),[])
  scene _ := Window "Field" (stateful "text" "ab" fun text set =>
    TextField "Field" ⟨text,fun s => set (if s.contains '-' then text else s)⟩)

/-- A field without a handler, made by hand. -/
private def deaf : Program Unit String Empty Unit where
  init := ((),[])
  update _ _ := ((),[])
  scene _ := Window "Field" (.emit {kind := .textField,props := {text := "ab",label := "Field"}})

private def press (l : LogicalKey) (modifiers : Modifiers := {}) : List RawEvent :=
  [true,false].map fun down => .key {physical := 9,logical := l,down,modifiers}
private def write (text : String) : List RawEvent := [.text (.commit text)]

/-- The host asks for the picture again. -/
private def expose : List RawEvent := [.window (.expose)]

/-- Text, anchor, caret and number of steps back. A field of one line counts each movement as a step. -/
private abbrev Look := String × Nat × Nat × Nat

private def look {μ : Type} (w : WindowState μ lim) : Option Look :=
  match w.host.route.editor with
  | some e => some (e.input.buffer.text,e.input.buffer.anchor,e.input.buffer.caret,e.input.history.past.length)
  | none => (Route.activeEditor w.host.route).map fun e =>
    (e.buffer.text,e.buffer.anchor,e.buffer.caret,e.edits.history.past.length)

/-- The editor after the last event, and the number of calls with an error. The field gets the keyboard first. -/
private def after {σ μ : Type} (face : Face lim) (mode : Runtime.Mode μ) (p : Program σ μ Empty Unit)
    (events : List RawEvent) : Option (Look × Nat) := do
  let cfg : Runtime.Config μ lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,80⟩},target := {w := 280,h := 80}}
  let (m,_) ← (History.launch none p cfg mode true).toOption
  let mut m := m
  let mut errors := 0
  for e in press .tab ++ events do
    let (next,out) ← (History.advance none p m (.native main e) mode).toOption
    m := next
    errors := errors + (if out.errors.isEmpty then 0 else 1)
    for _ in [:20] do
      if !m.busy then break
      let (next,out) := History.proceed none p m mode
      m := next
      errors := errors + (if out.errors.isEmpty then 0 else 1)
  let w ← m.state.windows[main]?
  return (← look w,errors)

/-! ## An editor that is made while an old view is on the screen (review/PLAN.md §4b.stale.focus)

A password field loses the keyboard and gets it back while the program cannot make its windows. Its new editor begins with the
password from before the last edit. The next new view must not compare it with the password of now: that would show whether the
last character was typed again (docs/login-observer.md, L7).

What the tests catch: "the caret goes to the end in both runs" fails if a refused declaration does not set
`Route.State.behind`, if `syncEditor` ignores `Editor.stale`, or if an edit takes the mark away; "the next view ends it" fails if
a new view does not clear `behind`; "a text field" fails if fields without a secret get the mark too. -/

private inductive Said where
  | typed (text : String)
  | broken (yes : Bool)

/-- A field and a button. While `broken` the title is one that no window may have. Each text with "-" is refused. -/
private def torn (secret : Bool) : Program (String × Bool) Said Empty Unit where
  init := (("",false),[])
  update said m := match said with
    | .typed s => (if s.contains '-' then m else (s,m.2),[])
    | .broken b => ((m.1,b),[])
  scene m := Window (if m.2 then String.singleton (Char.ofNat 0) else "Fine") (VStack do
    if secret then SecureField "Field" ⟨m.1,.typed⟩ else TextField "Field" ⟨m.1,.typed⟩
    Button "Other" (.broken true))

private abbrev Do := RawEvent ⊕ Bool

/-- The outline of the editor after one event, its mark, its text and the text of the program. -/
private structure Seen where
  shape : Option (Nat × Nat × Nat × Nat)
  stale : Bool
  text : String
  known : String

private def watch (face : Face lim) (secret : Bool) (acts : List Do) : Option (List Seen) := do
  let p := torn secret
  let cfg : Runtime.Config Said lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,120⟩},target := {w := 280,h := 120}}
  let (m,_) ← (History.launch none p cfg .ordinary true).toOption
  let mut m := m
  let mut all := []
  for a in acts do
    let i : Input Said Unit := match a with | .inl e => .native main e | .inr b => .service main (.broken b)
    m := (← (History.advance none p m i .ordinary).toOption).1
    for _ in [:20] do
      if !m.busy then break
      m := (History.proceed none p m .ordinary).1
    let ed := (← m.state.windows[main]?).host.route.editor
    all := all ++ [⟨ed.map fun e => (e.input.buffer.length,e.input.buffer.anchor,e.input.buffer.caret,e.input.history.past.length),
      ed.any (·.stale),(ed.map (·.input.buffer.text)).getD "",m.state.model.1⟩]
  return all

/-- The user has typed `first` and selects its last character. The windows break, he types "c" over it, leaves the field and
comes back. Then comes `between`, he goes to the start of the field, and the windows can be made again. -/
private def reentry (first : String) (between : List Do) (breaks : Bool := true) : List Do :=
  let keys (es : List RawEvent) : List Do := es.map .inl
  keys (press .tab ++ write first ++ press .left {shift := true}) ++ [.inr breaks] ++
    keys (write "c" ++ press .tab ++ press .tab {shift := true}) ++ between ++ keys (press .home) ++ [.inr false]

/-- The last character was "c" already in the first run and is a new one in the second. The answers: do both look the same
after every event, was the editor marked before the last event, is it so afterwards, where is the caret at the end in both
runs, and has the editor the text of the program? -/
private def twice (face : Face lim) (secret : Bool) (between : List Do) (breaks : Bool := true) :
    Option (Bool × Bool × Bool × List (Option Nat) × Bool) := do
  let a ← watch face secret (reentry "abc" between breaks)
  let b ← watch face secret (reentry "xyz" between breaks)
  let (x,y) := (← a.getLast?,← b.getLast?)
  return (a.map (·.shape) == b.map (·.shape),(← a.dropLast.getLast?).stale && (← b.dropLast.getLast?).stale,x.stale || y.stale,
    [x,y].map fun s => s.shape.map (·.2.2.1),x.text == x.known && y.text == y.known)

/-- The suite. -/
def suite : Suite where
  name := "app.old-view"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "old view font" false
    let mut bad := 0
    for kind in [Kind.line,.secret,.area] do
      let name := match kind with | .line => "text field" | .secret => "password field" | .area => "text editor"
      let go (events : List RawEvent) := after face .ordinary (program face kind) (press .end ++ events)
      bad := bad + (← expect s!"{name}: after a view that failed the text, the caret and the history stay"
        (go (write "!" ++ expose) == some (("ab!",3,3,if kind == .area then 1 else 2),1)))
      bad := bad + (← expect s!"{name}: a new text after a view that failed, and the next old view"
        (go (write "!" ++ write "c" ++ expose) == some (("ab!c",4,4,if kind == .area then 2 else 3),2)))
      bad := bad + (← expect s!"{name}: the next view brings the text of the program back"
        ((go (write "!" ++ expose ++ write "=")).map (·.1.1) == some "new"))
      bad := bad + (← expect s!"{name}: a refused edit goes back to the text of the program"
        ((go (write "-")).map (·.1.1) == some "ab"))
      bad := bad + (← expect s!"{name}: control: an accepted edit stays"
        (go (write "c" ++ expose) == some (("abc",3,3,if kind == .area then 1 else 2),0)))
      if kind != .area then
        bad := bad + (← expect s!"{name}: the caret moves and selects while the old view is shown"
          (go (write "!" ++ press .left ++ press .left {shift := true}) == some (("ab!",2,1,4),1)))
    bad := bad + (← expect "local state: a refused edit goes back"
      ((after face .localState local_ (press .end ++ write "-")).map (·.1.1) == some "ab"))
    bad := bad + (← expect "local state: an accepted edit stays"
      (after face .localState local_ (press .end ++ write "c" ++ press .left) == some (("abc",2,2,3),0)))
    bad := bad + (← expect "a field without a handler sends nothing, so its text stays"
      (after face .ordinary deaf (press .end ++ write "c" ++ press .left) == some (("abc",2,2,3),0)))
    let undo : List Do := (press (.character 'z') {control := true}).map .inl
    let again : List Do := (press .tab ++ press .tab {shift := true}).map .inl
    for (name,between,size) in [("nothing else",([] : List Do),3),("a refused edit",(write "-").map .inl,3),
        ("an edit",(write "d").map .inl,4),("a second view that failed",[.inr true],3),
        ("the field is left and entered twice",again,3),("undo",(write "d").map .inl ++ undo,3),
        ("undo of nothing",undo,3)] do
      bad := bad + (← expect s!"an editor from an old view, {name}: the caret goes to the end in both runs"
        (twice face true between == some (true,true,false,[some size,some size],true)))
    bad := bad + (← expect "control: with a view that is made the caret stays where it was, in both runs"
      (twice face true [] false == some (true,false,false,[some 0,some 0],true)))
    bad := bad + (← expect "the next view ends it: the editor made after it stays"
      (((watch face true (reentry "xyz" [] ++ again ++ (press .home).map .inl ++ [.inr false])).bind (·.getLast?)).map
        (fun s => (s.shape,s.stale)) == some (some (3,0,0,1),false)))
    bad := bad + (← expect "the mark changes nothing for a text field: its editor is compared as before"
      (twice face false [] == some (false,true,true,[some 0,some 3],true)))
    return bad

end Tests.App.OldView
