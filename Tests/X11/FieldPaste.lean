import LeanGtk.Backend.X11.Multi
import LeanGtk.View.Builder
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # The ends of a paste into a text field on X11 (Plan.md §4.6 H-10, §4.10 B-7)

The checks run what `Spec/Correctness/X11FieldPaste.lean` states. `scripts/x11-fields.sh` does the same with
a real server. -/

namespace Tests.X11.FieldPaste
open LeanGtk LeanGtk.X11

private def lim : Limits := .default
private abbrev M := Windows.Machine String String Empty Unit lim
private def main : WindowRoster.Owner := ⟨.main,1⟩
private def about : WindowKey := .named "about"

-- The model is the text of the field in the second window. No message has another meaning.
private def program : Program String String Empty Unit where
  init := ("one",[])
  update text _ := (text,[])
  scene text := (Window "Main" (TextField "Main" ⟨"",fun s => "main: " ++ s⟩)).addWindow about "About"
    (TextField "Field" ⟨text,id⟩)

private def settle (m : M) : M :=
  (List.range 8).foldl (fun m _ => if m.busy then (Windows.resume program m).1 else m) m

private def press (k : LogicalKey) (mods : Modifiers := {}) : RawEvent :=
  .key {physical := 25,logical := k,modifiers := mods,down := true}

private def send (m : M) (o : WindowRoster.Owner) (e : RawEvent) : Result M := do
  return settle (← Windows.step program m (.native o e)).1

/-- The second window waits for the clipboard. The first one has a field with the focus too. -/
private def asking (font : Face lim) : Result (M × WindowRoster.Owner × Commands.Receipt String Empty) := do
  let cfg : Runtime.Config String lim := {
    context := {fonts := .single font,constraints := .tight ⟨200,60⟩}
    target := {w := 200,h := 60}}
  let mut m := settle (← Windows.start program cfg .ordinary true).1
  let some owner := m.state.roster.owner? about | throw (.notFound "second window")
  for e in [press .tab,press .end,press (.character 'v') {control := true}] do m ← send m owner e
  m ← send m main (press .tab)
  let some (o,r) := m.clipboard | throw (.notFound "request")
  if o != owner then throw (.notFound "request of the second window")
  return (m,o,r)

private def verdict (r : Result Bool) : Bool := r.toOption == some true

private def text (font : Face lim) : Bool := verdict do
  let (m,o,r) ← asking font
  let p ← Clipboard.decode lim " two\nthree".toUTF8
  let (next,failed) ← Multi.finishSelection m o r (.ok (.text p))
  let [(to,.pasted ticket "\u0020two\nthree")] := next.todo | return false
  let done := settle next
  return to == o && r.request.ticket? == some ticket && failed.isNone && next.clipboard.isNone &&
    done.clipboard.isNone && done.state.model == "one two three"

/-- The window that asked lost the keyboard meanwhile, and with it its field lost the focus. The text goes
to that window, where `field_paste_stale` drops it. The other window does not get it. -/
private def blurred (font : Face lim) : Bool := verdict do
  let (m,o,r) ← asking font
  let m ← send (← send m o (.window (.focus false))) main (.window (.focus true))
  let (next,failed) ← Multi.finishSelection m o r (.ok (.text (← Clipboard.decode lim "x".toUTF8)))
  let [(to,.pasted _ "x")] := next.todo | return false
  let done := settle next
  return to == o && failed.isNone && done.clipboard.isNone && done.state.model == "one"

/-- Every end without a text: the slot is free, the reason is there, and nothing else happens. -/
private def refusals (font : Face lim) : Bool := verdict do
  let (m,o,r) ← asking font
  for result in ([.error (.notFound "selection refused"),.error (.malformed "clipboard" 0 "invalid UTF-8"),
      .ok .owned,.ok (.targets true)] : List (Result (SelectionWire.Value lim))) do
    let (next,failed) ← Multi.finishSelection m o r result
    unless next.clipboard.isNone && next.todo.isEmpty && failed.isSome && next.state.model == "one" do
      return false
  return true

/-- The window closed while the text was on its way. -/
private def retired (font : Face lim) : Bool := verdict do
  let (m,o,r) ← asking font
  let m ← send m o (.window .closeRequested)
  if m.state.roster.live o || m.clipboard.isNone then return false
  let (next,failed) ← Multi.finishSelection m o r (.ok (.text (← Clipboard.decode lim "x".toUTF8)))
  return next.clipboard.isNone && next.todo.isEmpty && failed.isSome && next.state.model == "one"

/-- The request keeps its ticket on the way to the wire. -/
private def ticket : Bool :=
  match Clipboard.request lim .initial (.fieldPaste 7 : Commands.Request String Empty) with
  | .ok (some (.fieldPaste 7)) => true
  | _ => false

/-- Issue #49 on X11. -/
def suite : Suite where
  name := "x11.fieldPaste"
  run := do
    let .ok font := Face.parse lim (← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf")
      | return ← expect "field paste font" false
    let a ← expect "the request keeps its ticket" ticket
    let b ← expect "a text reaches the window that asked, once" (text font)
    let c ← expect "every other end frees the slot" (refusals font)
    let d ← expect "a window that closed gets nothing" (retired font)
    let e ← expect "a window without the keyboard drops its text, and no other gets it" (blurred font)
    return a+b+c+d+e

end Tests.X11.FieldPaste
