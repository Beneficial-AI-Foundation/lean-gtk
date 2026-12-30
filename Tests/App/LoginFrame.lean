import LeanGtk.App.LoginFrame
import Tests.Kit.Suite

/-! # Related windows show the same (Plan.md §4.9 X-6, review/PLAN.md §4b.frame)

The theorems are in `Proofs/Privacy/LoginFrame.lean`. Here the program runs with real passwords, and the publisher
draws its two windows from the two machines. The controls show that the comparison sees something, and that each
part of `Login.Discreet` is needed: a host function that looks at the private text gives it away. -/

namespace Tests.App.LoginFrame
open LeanGtk LeanGtk.Windows

private abbrev lim : Limits := .default
private abbrev Machine := Login.Machine lim
private def main : WindowRoster.Owner := ⟨.main,1⟩
private def session : WindowRoster.Owner := ⟨Login.statusKey,1⟩
private def program := Login.program "ada" fun _ => .refused

/-- The machine after the user has typed `text`, with the pointer over the password field. With `back` he then goes
on to the next control by Tab, and comes back to the field by a click. -/
private def typed (face : Face lim) (host : Host.Config Login.Msg lim) (text : String) (back : Bool := false) :
    Option Machine := do
  let cfg : Runtime.Config Login.Msg lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,220⟩},target := {w := 280,h := 220},host}
  let (first,_) ← (History.launch (some Login.profile) program cfg .ordinary true).toOption
  let w ← first.state.windows[main]?
  let root ← w.host.route.root
  let field ← (HitTarget.frontToBack root).find? (·.handlers.secretInput.isSome)
  let box := field.node.visibleFrame
  let middle : Point := ⟨⟨(box.x0.units+box.x1.units)/2⟩,⟨(box.y0.units+box.y1.units)/2⟩⟩
  let key (down : Bool) : RawEvent := .key {physical := 9,logical := .tab,down}
  let mouse (action : PointerAction) : RawEvent := .pointer {action,position := middle}
  let click := if back then [key true,key false,mouse (.down 1),mouse (.up 1)] else []
  let mut m := first
  for e in [mouse .enter,mouse .move,key true,key false,.text (.commit text)] ++ click do
    m := (← (History.advance (some Login.profile) program m (.native main e) .ordinary).toOption).1
    for _ in [:20] do
      if !m.busy then break
      m := (History.proceed (some Login.profile) program m .ordinary).1
  return m

/-- What the publisher makes of a window: whether it is a picture, the title, and the rectangles with their pixels. -/
private def drawn (m : Machine) (o : WindowRoster.Owner) (force full : Bool) (model : Login.Model) :
    Option (Bool × String × List (IRect × ByteArray)) := do
  let w ← m.state.windows[o]?
  let spec ← (program.scene model).windows.find? (·.key == o.key)
  let w := {w with dirty := true,cfg.target.force := force}
  let out := Runtime.publishWindow .ordinary w {spec with options.fullScreen := full} []
  return (out.published,out.state.title,out.ops.toList.map fun p => (p.rect,p.bytes))

private def look (m : Machine) (o : WindowRoster.Owner) : Option (Option A11y.Tree × PointerShape × Option NodeId) :=
  m.state.windows[o]?.map fun w => (w.accessibility,w.pointer,w.host.route.focus)

/-- Everything that both windows show now and next: a part, the whole, and full screen, each with the view of the
machine and with that of a model without a secret, where the field shrinks to nothing. -/
private def shows (m : Machine) :=
  [main,session].map fun o => (look m o,[(false,false),(true,false),(true,true)].flatMap fun (force,full) =>
    [m.state.model,{m.state.model with secret := .empty}].map fun model => drawn m o force full model)

/-- A host function that looks at the password. -/
private def nosy (ordinary : Retained Login.Msg → Bool) (r : Retained Login.Msg) : Bool :=
  ordinary r && (r.handlers.secretInput.map (· ())).all fun s => s.isEmpty || s.startsWith "a"

/-- The suite. -/
def suite : Suite where
  name := "app.login.frame"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "frame font" false
    let get (host : Host.Config Login.Msg lim) (text : String) (back := false) : IO Machine := do
      let some m := typed face host text back | throw (.userError s!"no run for {text}")
      return m
    let (a,b,c) := (← get {} "abc",← get {} "xyz",← get {} "xyzw")
    let x1 ← expect "two passwords of one length show the same now and next" (shows a == shows b)
    let x2 ← expect "there are pictures, and the pointer and the focus are in the field"
      ((shows a).all (fun x => x.2.all fun d => d.any (·.1)) &&
        (look a main).any (fun x => x.1.isSome && x.2.1 == .text && x.2.2.isSome) &&
        (drawn a main false false {a.state.model with secret := .empty}).any fun d =>
          !d.2.2.isEmpty && d.2.2.all fun p => p.1 != ⟨0,0,280,220⟩)
    let x3 ← expect "control: one more character is seen now and in each next picture"
      (look a main != look c main && [(false,false),(true,false),(true,true)].all fun (force,full) =>
        drawn a main force full a.state.model != drawn c main force full c.state.model ||
          (!force && drawn a main false false {a.state.model with secret := .empty} !=
            drawn c main false false {c.state.model with secret := .empty}))
    let x4 ← expect "control: the second window does not show the length" (look a session == look c session)
    let focus : Host.Config Login.Msg lim := {routing.focusable := nosy Focus.defaultFocusable}
    let x5 ← expect "control: a focus function that looks at the password gives it away"
      ((look (← get focus "abc") main).map (·.1) != (look (← get focus "xyz") main).map (·.1))
    let pointer : Host.Config Login.Msg lim := {routing.accept := nosy HitTarget.defaultAccept}
    -- The field names a shape for the pointer, so the pointer function changes nothing before the click.
    let focused (m : Machine) := (look m main).bind (·.2.2)
    let pointer : Host.Config Login.Msg lim := {routing.accept := nosy HitTarget.defaultAccept}
    let x6 ← expect "control: so does a pointer function, with the next click"
      (focused (← get pointer "abc" true) != focused (← get pointer "xyz" true) &&
        focused (← get {} "abc" true) == focused (← get {} "xyz" true) &&
        focused (← get {} "abc" true) == focused a)
    return x1+x2+x3+x4+x5+x6

end Tests.App.LoginFrame
