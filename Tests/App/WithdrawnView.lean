import LeanGtk.App.History
import LeanGtk.View.Builder
import LeanGtk.View.Stateful
import LeanGtk.Widgets.SecureField
import Tests.Kit.Suite

/-! # A view that is withdrawn (Plan.md §4.6 H-1, §4.7 V-5, §4.9 X-6, review/PLAN.md §4c)

The program has given up a password field, and the new view cannot be drawn, because the window is too large for a picture.
Then the window keeps its picture and nothing else of the old view. Real runs show what the window still does.

What the tests catch. Each fault was planted in the compiled code, in a copy, and this suite and `app.login.trace` were run.

* `failedFrame` in every case, the code before the repair: ten tests fail here, among them "no field is left", "the departing view
  speaks once" and those of the held button, and "no password is left after a logout whose view cannot be drawn" of
  `app.login.trace` in all three launches.
* Every view that fails is withdrawn: "the field is still there", "a component that fails" and three controls fail.
* A tree that cannot be made counts as one without fields: only "a component that fails" fails.
* The withdrawal keeps the held button: only "the hold of a protected button ends" fails.
* The withdrawal does not end the lifetimes of the old view: **nothing fails here**. The three tests of `app.login.trace`
  fail, because the old session still holds the password. -/

namespace Tests.App.WithdrawnView
open LeanGtk LeanGtk.Windows

private abbrev lim : Limits := .default
private def main : WindowRoster.Owner := ⟨.main,1⟩

private inductive Said where
  | typed (text : String)
  | go (page : Nat)
  | pay | gone
  deriving BEq

private structure Model where
  /-- 0 has the password field, 1 has not, 2 has it and one more line, 3 has a component that fails instead of it. -/
  page : Nat := 0
  secret : String := ""

/-- The page for a program with messages of the type `μ`. The button says `gone` when it departs. -/
private def tree {μ : Type} (say : Said → μ) (page : Nat) (secret : String) : View μ := VStack do
  if page == 0 || page == 2 then SecureField "Password" ⟨secret,fun s => say (.typed s)⟩
  if page == 0 then .emit {kind := .button,props := {label := "Pay"},handlers := {onTap := some (say .pay),onDisappear := some (say .gone)}}
  if page == 1 then Text "Bye"
  if page == 2 then Text "More"
  if page == 3 then .emit {kind := .stateful,stateTag := some "broken"}

private def answer (said : Said) (m : Model) : Model :=
  match said with
  | .typed s => {m with secret := s}
  | .go page => {page}
  | _ => m

private def plain : Program Model Said Empty Unit where
  init := ({},[])
  update said m := (answer said m,[])
  scene m := Window "Fine" (tree id m.page m.secret)

private def local_ : Program Model (LocalMsg Said) Empty Unit where
  init := ({},[])
  update said m := match said with
    | .app said => (answer said m,[])
    | _ => (m,[])
  scene m := Window "Fine" (tree .app m.page m.secret)

private structure Trace (μ : Type) where
  machine : Machine Model μ Empty Unit lim
  took : List μ := []
  /-- The number of errors of the last act. -/
  errors : Nat := 0

private def give {μ : Type} (mode : Runtime.Mode μ) (p : Program Model μ Empty Unit) (t : Trace μ) (i : Input μ Unit) :
    Option (Trace μ) := do
  let (m,out) ← (History.advance none p t.machine i mode).toOption
  let mut t : Trace μ := ⟨m,t.took ++ out.processed.map (·.2),out.errors.size⟩
  for _ in [:20] do
    if !t.machine.busy then break
    let (m,out) := History.proceed none p t.machine mode
    t := ⟨m,t.took ++ out.processed.map (·.2),t.errors + out.errors.size⟩
  return t

private def run {μ : Type} (face : Face lim) (mode : Runtime.Mode μ) (p : Program Model μ Empty Unit)
    (acts : List (Input μ Unit)) : Option (Trace μ) := do
  let cfg : Runtime.Config μ lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,160⟩},target := {w := 280,h := 160}
     host.routing.secure := fun id => id.kind == .button}
  let (m,_) ← (History.launch none p cfg mode true).toOption
  acts.foldlM (give mode p) ⟨m,[],0⟩

section
variable {μ : Type}

private def native (es : List RawEvent) : List (Input μ Unit) := es.map (.native main)
private def sized (w h : Nat) : List (Input μ Unit) := native [.window (.resized ⟨⟨w*64⟩,⟨h*64⟩⟩)]
/-- So wide that there can be no picture, at any scale of the display. -/
private def wide : List (Input μ Unit) := [.scale main ⟨2,by decide⟩] ++ sized lim.side 120
private def small : List (Input μ Unit) := sized 280 120

/-- The user types into the field. -/
private def fill : List (Input μ Unit) := native [.key {physical := 9,logical := .tab,down := true},
  .key {physical := 9,logical := .tab,down := false},.text (.commit "Qz")]

/-- The middle of the button of the first page after these inputs. -/
private def place (face : Face lim) (acts : List (Input Said Unit)) : Point := Id.run do
  let some t := run face .ordinary plain acts | return ⟨0,0⟩
  let some root := (t.machine.state.windows[main]?).bind (·.host.route.root) | return ⟨0,0⟩
  let some x := (HitTarget.frontToBack root).find? (·.id.kind == .button) | return ⟨0,0⟩
  let r := x.node.frame
  return ⟨⟨(r.x0.units+r.x1.units)/2⟩,⟨(r.y0.units+r.y1.units)/2⟩⟩

/-- The pointer rests on the button long enough, and presses it. -/
private def hold (at_ : Point) (start : Nat) : List (Input μ Unit) :=
  [.clock start] ++ native [.pointer {position := at_,action := .enter},.pointer {position := at_,action := .move}] ++
    [.clock (start + lim.secureDelay)] ++ native [.pointer {position := at_,action := .down 1}]
private def release (at_ : Point) : List (Input μ Unit) := native [.pointer {position := at_,action := .up 1}]

/-- Is there a tree, is there an editor, is a button held, and is there a picture? -/
private def look (t : Trace μ) : Option (Bool × Bool × Bool × Bool) := do
  let w ← t.machine.state.windows[main]?
  return (w.host.route.root.isSome,w.host.route.editor.isSome,w.host.route.grab.isSome,w.front.isSome)
end

private def kept : Bool × Bool × Bool × Bool := (true,true,false,true)
private def left : Bool × Bool × Bool × Bool := (false,false,false,true)

private def go (page : Nat) : Input Said Unit := .service main (.go page)

/-- The suite. -/
def suite : Suite where
  name := "app.withdrawn-view"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "withdrawn view font" false
    -- The place of the button in the last picture before the window is too wide, and in the first one after it.
    let at_ := place face [.scale main ⟨2,by decide⟩]
    let then_ := place face (wide ++ small)
    let ran (acts : List (Input Said Unit)) := run face .ordinary plain acts
    let seen (acts : List (Input Said Unit)) := (ran acts).bind look
    let took (acts : List (Input Said Unit)) (m : Said) := (ran acts).map (·.took.count m)
    let wrong (acts : List (Input Said Unit)) := (ran acts).map fun t => decide (t.errors > 0)
    let away := fill ++ wide ++ [go 1]
    let mut bad := 0
    let ways : List (String × Bool) := [
      ("control: before it the view and the editor are there",seen (fill ++ wide) == some kept),
      ("no field is left, and the picture stays",seen away == some left && wrong away == some true),
      ("the field is still there: the old view stays",seen (fill ++ wide ++ [go 2]) == some kept),
      ("the departing view speaks once",took away .gone == some 1),
      ("a view that fails again says nothing",took (away ++ sized (lim.side-1) 120 ++ sized lim.side 121) .gone == some 1),
      ("another size is a new attempt",wrong (away ++ sized (lim.side-1) 120) == some true),
      ("another scale is a new attempt",wrong (away ++ [.scale main ⟨3,by decide⟩]) == some true),
      ("a key asks for no new attempt",wrong (away ++ native [.key {physical := 9,logical := .tab,down := true}]) == some false),
      ("a size that fits brings the new view",seen (away ++ small) == some (true,false,false,true)),
      ("the window can be closed",(ran (away ++ native [.window .closeRequested])).map (·.machine.state.windows.isEmpty) == some true),
      ("typing goes nowhere",(ran (away ++ native [.text (.commit "x")])).map (·.machine.state.model.secret) == some ""),
      ("control: a protected button that is held and released acts",took (wide ++ hold at_ 0 ++ release at_) .pay == some 1),
      ("control: it is held",(seen (wide ++ hold at_ 0)).map (·.2.2.1) == some true),
      ("the hold of a protected button ends",seen (wide ++ hold at_ 0 ++ [go 1]) == some left),
      ("the release after it does nothing",took (wide ++ hold at_ 0 ++ [go 1] ++ release at_) .pay == some 0),
      ("nor on the next view that has the button again",
        took (wide ++ hold at_ 0 ++ [go 1,go 0] ++ small ++ release then_) .pay == some 0),
      ("and there a new press acts",
        took (wide ++ hold at_ 0 ++ [go 1,go 0] ++ small ++ release then_ ++
          hold then_ 1000000000 ++ release then_) .pay == some 1)]
    for (name,ok) in ways do bad := bad + (← expect name ok)
    let own (page : Nat) := (run face .localState local_ (fill ++ wide ++ [.service main (.app (.go page))])).bind fun t =>
      (look t).map (·,decide (t.errors > 0))
    bad := bad + (← expect "local state: no field is left" (own 1 == some (left,true)))
    bad := bad + (← expect "local state, a component that fails: nothing is cleared" (own 3 == some (kept,true)))
    return bad

end Tests.App.WithdrawnView
