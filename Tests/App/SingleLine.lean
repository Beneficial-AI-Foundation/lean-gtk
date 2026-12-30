import LeanGtk.App.LoginObserver
import LeanGtk.Text.Unicode.LineEnds
import LeanGtk.Tree.Field
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField
import Tests.Kit.Suite

/-! # A field of one line holds one line (Plan.md §4.6 H-10, §4.3 T-3, review/PLAN.md §4b.line)

`single_line_editor` is a theorem about every run. Here real runs bring each of the seven line ends into an ordinary field
and into a password field, in every way there is: as text of the keyboard, as a replacement, by a paste, and as the text of the
program. After every call the text and all steps of the undo history are looked at. If `Field.singleLine` is missing in
`Route.routeEvent`, `Route.pasted` or `Route.syncEditor`, the check named "typed", "pasted" or "given" fails. -/

namespace Tests.App.SingleLine
open LeanGtk LeanGtk.Windows

private abbrev lim : Limits := .default
private abbrev Machine := Windows.Machine String String Empty Unit lim
private def main : WindowRoster.Owner := ⟨.main,1⟩

/-- A program with one field. An edit is its only message, and it keeps the text as it comes. -/
private def program (secret : Bool) (text : String) : Program String String Empty Unit where
  init := (text,[])
  update new _ := (new,[])
  scene text := Window "Field" (if secret then SecureField "Field" ⟨text,id⟩ else TextField "Field" ⟨text,id⟩)

private inductive Act where
  | raw (e : RawEvent)
  | paste (text : String)

private def press (l : LogicalKey) (modifiers : Modifiers := {}) : List Act :=
  [true,false].map fun down => .raw (.key {physical := 9,logical := l,down,modifiers})
private def ctrl : Modifiers := {control := true}
private def write (text : String) : List Act := [.raw (.text (.commit text))]
private def insert (text : String) : List Act := press (.character 'v') ctrl ++ [.paste text]
private def undo : List Act := press (.character 'z') ctrl
private def redo : List Act := press (.character 'y') ctrl

/-- The editor after every call. The field gets the keyboard first. -/
private def editors (face : Face lim) (secret : Bool) (text : String) (acts : List Act) :
    Result (List (TextInput lim)) := do
  let p := program secret text
  let cfg : Runtime.Config String lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,60⟩},target := {w := 280,h := 60}}
  let (m,_) ← History.launch none p cfg .ordinary true
  let mut m : Machine := m
  let mut all := []
  for act in press .tab ++ acts do
    match act with
    | .raw e => m := (← History.advance none p m (.native main e) .ordinary).1
    | .paste text => m ← m.completePaste main (some text)
    for _ in [:20] do
      if !m.busy then break
      m := (History.proceed none p m .ordinary).1
    if let some ed := m.state.windows[main]?.bind (·.host.route.editor) then all := all ++ [ed.input]
  return all

private def ends : List Char := [10,11,12,13,0x85,0x2028,0x2029].map Char.ofNat

/-- No line end, and one more filter changes nothing. -/
private def one (text : String) : Bool := text.toList.all (!ends.contains ·) && Field.singleLine text == text

private def whole (s : TextInput lim) : Bool :=
  (s.history.current :: s.history.past ++ s.history.future).all fun b => one b.text

/-- Every editor of the run is of one line, the last text is this one, and the history had this many steps. -/
private def check (face : Face lim) (secret : Bool) (text : String) (acts : List Act) (last : String) (steps : Nat) :
    Bool :=
  match editors face secret text acts with
  | .ok all => all.all whole && all.getLast?.any (·.buffer.text == last) && all.any (·.history.past.length ≥ steps)
  | .error _ => false

/-- The line ends among these code points, by the table. -/
private def found (last : Nat) : List Nat :=
  (List.range (last+1)).filter fun n => ["BK","CR","LF","NL"].contains (Unicode.lineBreak n)

/-- The suite. -/
def suite : Suite where
  name := "app.single-line"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "single line font" false
    let mut bad := 0
    for secret in [false,true] do
      let kind := if secret then "password field" else "ordinary field"
      for c in ends do
        let name := s!"{kind}, U+{c.toNat}"
        let text := s!"a{c}b"
        bad := bad + (← expect s!"{name}: typed" (check face secret "" (write text ++ write text) "a ba b" 2))
        bad := bad + (← expect s!"{name}: pasted" (check face secret "" (insert text ++ insert text) "a ba b" 2))
        bad := bad + (← expect s!"{name}: given" (check face secret text (write "c") "a bc" 1))
      bad := bad + (← expect s!"{kind}: CR LF is one end" (check face secret "" (write "a\r\nb") "a b" 1))
      bad := bad + (← expect s!"{kind}: undo, redo and corrections" (check face secret "x\ny"
        (write "\n" ++ insert "\u2028" ++ press .left ++ press .backspace ++ undo ++ undo ++ redo ++ press .delete) "x y " 2))
    bad := bad + (← expect "a replacement" (check face false "" (write "ab" ++ [.raw (.text (.replace "b" "c\nd"))]) "ac d" 2))
    bad := bad + (← expect "control: another text is noticed" (!check face false "" (write "a\nb") "a  b" 1))
    bad := bad + (← expect "control: a text with a line end is no text of one line" (ends.all fun c => !one s!"a{c}b"))
    bad := bad + (← expect "the table has these seven line ends and no other" (found 0x10ffff == ends.map Char.toNat))
    return bad

end Tests.App.SingleLine
