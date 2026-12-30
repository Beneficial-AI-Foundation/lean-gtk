import LeanGtk.App.Runtime
import LeanGtk.Layout.DebugPaint
import LeanGtk.View.Animation
import LeanGtk.View.Gesture
import LeanGtk.View.Offset
import LeanGtk.View.Transition
import LeanGtk.Widgets.Canvas
import LeanGtk.Widgets.Menu
import LeanGtk.Widgets.Slider
import Tests.Kit.HeldButton
import Tests.Kit.Prop

/-! # What is painted on a protected button (Plan.md §4.6 H-4, H-8)

Pixels are compared, not only answers. A scene is drawn with everything that comes after the button, and again without it.
Whenever `SecureAction.clear` says that nothing lies over the button, both pictures of its visible frame are the same.
Written by somebody who did not write the rule. -/

namespace Tests.App.Pictures
open LeanGtk Tests.Kit

private abbrev lim := Limits.default
private abbrev V := View Nat

@[noinline] private def ms : Nat := 1000000

/-- What can be painted. The names say what might leave its frame. -/
private inductive Paint where
  | box | accents | overhang | canvas | shadow | turned | button | field | scroll | clipped | overflow | image | slider | group
  | menu | tooltip | debug | invisible
  deriving DecidableEq, Repr

private def Paint.all : List Paint :=
  [.box,.accents,.overhang,.canvas,.shadow,.turned,.button,.field,.scroll,.clipped,.overflow,.image,.slider,.group,.menu,.tooltip,
   .debug,.invisible]

private def grey : Rgba := .ofRgb 90 90 90

private def plate (w h : Nat) : V := View.Spacer |>.frame (some (.ofPx w)) (some (.ofPx h)) |>.background grey

/-- A thing of about this size. -/
private def Paint.view (k : Paint) (w h : Nat) : V :=
  let framed (v : V) : V := v |>.frame (some (.ofPx w)) (some (.ofPx h))
  let size : Size := ⟨.ofPx w,.ofPx h⟩
  let huge : DisplayList := .roundedRect ⟨-200,-200,200,200⟩ 0 (.solid grey)
  match k with
  | .box => plate w h
  | .accents => Text "\u0301\u0302\u0301\u0302\u0301"
  | .overhang => Text "jẾj" |>.font .title
  | .canvas => Canvas huge size
  | .shadow => Canvas (.shadow (Mask.ofRect ⟨0,0,w,h⟩) ⟨3,3,8,grey⟩) size
  | .turned => Canvas (.transform ⟨2,2,-2,2,-9,-9⟩ huge) size
  | .button => framed (Button "" 9)
  | .field => framed (TextField "Name" {get := "jjjjjjjjjjjj",set := fun _ => 9})
  | .scroll => framed (ScrollView (plate w 400))
  | .clipped => framed (plate 60 60) |>.clipped
  | .overflow => framed (plate 60 60)
  | .image => View.Image (Image.ofFn w h fun _ _ => grey) |>.frame (some (.ofPx w)) (some (.ofPx h))
  | .slider => Slider "S" {get := 1/2,set := fun _ => 9} (width := .ofPx (max w 1))
  | .group => (ZStack do plate w h; plate 4 4 |>.offset ⟨.ofPx 12,0⟩) |>.opacity (1/2)
  | .menu => framed (Menu "M" [{key := "a",title := "Open",message := 9}])
  | .tooltip => framed (Text "Ế" |>.font .caption |>.foreground .onAccent) |>.clipped |>.background .accent |>.disabled true
  | .debug =>
    match debugPaint lim ({size := size}) with
    | .ok d => Canvas d size
    | .error _ => plate w h
  | .invisible => plate w h |>.opacity 0

private structure Item where
  paint : Paint
  x : Int
  y : Int
  w : Nat
  h : Nat
  deriving Repr

private def Item.view (i : Item) (key : String) : V :=
  i.paint.view i.w i.h |>.offset ⟨.ofPx i.x,.ofPx i.y⟩ |>.id key

/-- A stack around the button with things under and over it. -/
private structure Around where
  under : List Item
  after : List Item
  opacity : Nat
  /-- A smaller frame that cuts, if there is one. -/
  cut : Option (Nat × Nat)
  x : Int
  deriving Repr

private structure Scene where
  around : List Around
  /-- They leave or come with a transition: over everything. -/
  going : List (Item × Nat)
  coming : List (Item × Nat)
  /-- How far the transition of one second is, in milliseconds. -/
  time : Nat
  scale : Nat
  deriving Repr

private instance : ToString Scene := ⟨fun s => toString (repr s)⟩

private def effect (n : Nat) : Transition :=
  [Transition.opacity,.move .leading,.move .top,.scale 3,.slide,(Transition.move .bottom).combined .opacity][n%6]?.getD .opacity

private def items (key : String) (xs : List Item) : ViewM Nat PUnit := do
  for (x,i) in xs.zipIdx do x.view s!"{key}{i}"

/-- The view, with or without what is painted after the button. -/
private def Scene.view (s : Scene) (whole : Bool) (n : Nat) : V :=
  let button : V := Button "Pay" 1 |>.id "pay"
  let core := s.around.foldl (init := button) fun inner a =>
    let stack : V := (ZStack do
      items "under" a.under
      inner |>.frame (some 80) (some 60) -- so that nothing beside it moves it
      if whole then items "after" a.after) |>.frame (some 80) (some 60)
    let cut : V := match a.cut with
      | some (w,h) => stack |>.frame (some (.ofPx w)) (some (.ofPx h)) |>.clipped
      | none => stack
    cut |>.opacity ((a.opacity : Rat)/255) |>.offset ⟨.ofPx a.x,0⟩
  (ZStack do
    core |>.frame (some 80) (some 60)
    if whole then
      for ((x,e),i) in s.going.zipIdx do
        if n == 0 then x.view s!"going{i}" |>.transition (effect e)
      for ((x,e),i) in s.coming.zipIdx do
        if n == 1 then x.view s!"coming{i}" |>.transition (effect e)) |>.frame (some 80) (some 60)

private abbrev Model := Nat × List Nat

private def program (view : Nat → V) : Program Model Nat Empty Unit where
  init := ((0,[]),[])
  scene m := Window "Pictures" (view m.1)
  update n m := (if 100 ≤ n then (n-100,m.2) else (m.1,m.2 ++ [n]),[])

private def factor (n : Nat) : Scale := [⟨1,by decide⟩,⟨5/4,by decide +kernel⟩,⟨3/2,by decide +kernel⟩,⟨2,by decide⟩][n%4]?.getD .one

private def config (fonts : LayoutFonts lim) (scale : Nat := 0) : Runtime.Config Nat lim :=
  let f := (factor scale).factor
  { context := {fonts,constraints := .tight ⟨80,60⟩,scale := factor scale}
    target := {w := (80*f).ceil.toNat,h := (60*f).ceil.toNat}
    host.routing.secure := fun id => id.kind == .button }

/-- What the window shows of the first button that says "Pay": the pixels of its visible frame, whether nothing lies over it, and
whether the frames alone would say so. -/
private structure Seen where
  /-- The visible frame, not rounded to pixels: a shift by 1/64 changes the letters. -/
  area : List Int
  pixels : List Rgba
  clear : Bool
  frames : Bool

private def seen {σ : Type} (scale : Nat) (s : Runtime.State σ Nat lim) : Option Seen := do
  let root ← s.host.route.root
  let picture ← s.front
  let t ← (HitTarget.paintOrder root).find? (·.node.source.props.label == "Pay")
  let r := (factor scale).snapRectAt ⟨0,0⟩ t.node.visibleFrame
  let pixels := (List.range (r.y1-r.y0).toNat).flatMap fun (y : Nat) => (List.range (r.x1-r.x0).toNat).map fun (x : Nat) =>
    picture.surface.get (r.x0+(x : Int)) (r.y0+(y : Int))
  let v := t.node.visibleFrame
  return ⟨[v.x0,v.y0,v.x1,v.y1].map (·.units),pixels,SecureAction.clear root t.id,SecureAction.clear {root with composition := none} t.id⟩

private def Scene.seen (fonts : LayoutFonts lim) (s : Scene) (whole : Bool) : Option Seen := do
  let p := program (s.view whole)
  let (first,_) := Runtime.start p (config fonts s.scale)
  if s.going.isEmpty && s.coming.isEmpty then Pictures.seen s.scale first else
    let (next,_) := Runtime.step p first (.retry [{message := 101,animation := some (.linear (1000*ms))}])
    Pictures.seen s.scale (Runtime.step p next (.clock (s.time*ms))).1

/-- What the two pictures say: the answer, whether the pixels are the same, and the answer of the frames alone. -/
private def Scene.verdict (fonts : LayoutFonts lim) (s : Scene) : Option (Bool × Bool × Bool) := do
  let a ← s.seen fonts true
  let b ← s.seen fonts false
  return (a.clear,a.area == b.area && a.pixels == b.pixels && !a.pixels.isEmpty,a.frames)

/-! ## Random scenes -/

private def item : Gen Item := do
  let k ← Gen.nat (Paint.all.length-1)
  let x ← Gen.int 38
  let y ← Gen.int 28
  let w ← Gen.natRange 1 30
  let h ← Gen.natRange 1 24
  return ⟨Paint.all[k]?.getD .box,x,y,w,h⟩

private def around : Gen Around := do
  let under ← Gen.listOf 2 item
  let after ← Gen.listOf 2 item
  let o ← Gen.nat 15
  let c ← Gen.nat 3
  let w ← Gen.natRange 20 80
  let h ← Gen.natRange 16 60
  let x ← Gen.int 6
  return ⟨under,after,if o == 0 then 254 else if o == 1 then 90 else 255,if c == 0 then some (w,h) else none,x⟩

private def scene : Gen Scene := do
  let n ← Gen.natRange 1 3
  let around ← Gen.vector n around
  let going ← Gen.listOf 2 (Gen.pair item (Gen.nat 5))
  let coming ← Gen.listOf 1 (Gen.pair item (Gen.nat 5))
  let moving ← Gen.nat 2
  let time ← Gen.natRange 1 999
  let scale ← Gen.nat 3
  return if moving == 0 then ⟨around,going,coming,time,scale⟩ else ⟨around,[],[],time,scale⟩

private def Scene.smaller (s : Scene) : List Scene :=
  (shrinkList (fun a : Around => (shrinkList (fun _ => []) a.after).map ({a with after := ·}) ++
    (shrinkList (fun _ => []) a.under).map ({a with under := ·})) s.around).map ({s with around := ·}) ++
  (shrinkList (fun _ => []) s.going).map ({s with going := ·}) ++ (shrinkList (fun _ => []) s.coming).map ({s with coming := ·})

/-- If nothing lies over the button, what comes after it changes no pixel. One pass: each scene is drawn once for all checks. -/
private def random (fonts : LayoutFonts lim) (trials : Nat) : IO Nat := do
  let seed ← envSeed
  let mut r := Rng.ofSeed seed
  let mut wrong : Option Scene := none
  let mut clear := 0
  let mut needless := 0
  for _ in [:trials] do
    let (s,next) := scene r
    r := next
    match s.verdict fonts with
    | none => wrong := wrong <|> some s
    | some (free,same,_) =>
      if free && !same then wrong := wrong <|> some s
      if free then clear := clear+1
      if !free && same then needless := needless+1
  if let some s := wrong then
    let holds := fun s => (s.verdict fonts).all fun v => !v.1 || v.2.1
    let (small,_) := shrinkLoop Scene.smaller holds 100 s 0
    let area := fun whole => (small.seen fonts whole).map (·.area)
    return ← expect s!"no pixel of an uncovered button changes: seed {seed}, {small}, {area true} and {area false}" false
  expect s!"{clear} of {trials} scenes leave the button free, {needless} block it without a changed pixel"
    (trials/20 ≤ clear && clear < trials)

/-! ## One painter after the other -/

private def alone (i : Item) (scale : Nat) : Scene := ⟨[⟨[],[i],255,none,0⟩],[],[],0,scale⟩

/-- Each painter lies over the button once, and has room to it once. -/
private def painters (fonts : LayoutFonts lim) : IO Nat := do
  let mut bad := 0
  for k in Paint.all do
    for scale in [0,2] do
      let over := (alone ⟨k,0,0,20,12⟩ scale).verdict fonts
      let away := (alone ⟨k,0,if k == .menu then -44 else if k == .overhang || k == .slider then -36 else -26,20,4⟩ scale).verdict fonts
      -- What cannot be seen changes no pixel. A frame with opacity 0 is no cover.
      let wanted := if k == .invisible then some (true,true) else some (false,false)
      bad := bad + (← expect s!"{repr k} over the button, scale {scale}: {over}" (over.map (fun x => (x.1,x.2.1)) == wanted))
      bad := bad + (← expect s!"{repr k} away from the button, scale {scale}: {away}" (away.map (fun x => (x.1,x.2.1)) == some (true,true)))
  -- The rule of the frames alone is wrong, and the comparison of pixels sees it.
  bad := bad + (← expect "control: the frames alone miss ink"
    (((alone ⟨.accents,0,0,1,1⟩ 0).verdict fonts).any fun (clear,same,frames) => frames && !same && !clear))
  return bad

/-! ## In time -/

private inductive Act where
  /-- Until this time, in milliseconds, with a picture each 50 ms if `ticks`. -/
  | time (at_ : Nat) (ticks : Bool := true)
  /-- The program shows these views one after the other, and only then the window is drawn. -/
  | turn (views : List Nat) (slow : Nat := 0)
  | point (action : PointerAction) (stamp : Option UInt32 := none) (x : Len := 40)

private def play (fonts : LayoutFonts lim) (view : Nat → V) (acts : List Act) (scale : Nat := 0) (motion := false) : List Nat := Id.run do
  let p := program view
  let mut s := (Runtime.start p {config fonts scale with controlMotion := motion}).1
  let mut now := 0
  for act in acts do
    match act with
    | .time t ticks =>
      if ticks then
        for i in [now/50+1:(t-1)/50+1] do s := (Runtime.step p s (.clock (i*50*ms))).1
      s := (Runtime.step p s (.clock (t*ms))).1
      now := t
    | .turn views slow => s := (Runtime.step p s (.retry (views.map fun n =>
        {message := 100+n,animation := if slow == 0 then none else some (.linear (slow*ms))}))).1
    | .point action stamp x =>
      s := (Runtime.step p s (.native (.pointer {action,position := ⟨x,30⟩,gestureTimeMs := stamp}))).1
  return s.model.2

private def pay : V := Button "Pay" 1 |>.id "pay"

private def click (at_ : Nat) (ticks := true) : List Act :=
  [.time at_ ticks,.point (.down 1),.time (at_+50) ticks,.point (.up 1)]

/-- The pointer rests from the start, the press comes at 1 s, `acts` happen, and the release comes at 3 s. -/
private def held (acts : List Act) : List Act :=
  [.point .enter,.time 1000,.point (.down 1),.time 2000] ++ acts ++ [.time 3000,.point (.up 1)]

private def timelines (fonts : LayoutFonts lim) : List (String × List Nat × List Nat) :=
  let play (view : Nat → V) (acts : List Act) (scale : Nat := 0) := Pictures.play fonts view acts scale
  let parent := fun (o : Rat) (n : Nat) => (ZStack pay |>.opacity (if n == 1 then o else 1) : V)
  -- The view 0 has two plates over the button. They leave with 1 and 2.
  let plates := fun (n : Nat) => (ZStack do
    pay
    if n < 1 then plate 80 60 |>.id "one" |>.transition .opacity
    if n < 2 then plate 80 60 |>.id "two" |>.transition .opacity : V)
  let own := fun (n : Nat) => (ZStack do if n != 1 then pay |>.transition .opacity : V)
  let bare := fun (n : Nat) => (ZStack do if n != 1 then pay : V)
  let drag := fun (n : Nat) => (ZStack do
    pay |>.gesture {changed := fun _ => 20,ended := some fun _ => 21}
    if n == 1 then Paint.accents.view 0 0 |>.id "ink" : V)
  let move : List Act := [.point .move (x := 50)]
  let stamped := fun (last : UInt32) => play drag [.point .enter,.time 1000,.point (.down 1) (some 1000),
    .point .move (some 1500) 50,.point (.up 1) (some last) 50]
  let busy := fun (over : Bool) (n : Nat) => (ZStack do
    pay
    plate 6 20 |>.offset ⟨if over then 10 else 36,if n == 1 then -20 else 20⟩ |>.id "slide" : V)
  let scroll := fun (n : Nat) => (ZStack do
    ScrollView (VStack (spacing := 0) do plate 40 8; pay; plate 40 60) |>.frame (some 60) (some 30)
    plate 6 6 |>.offset ⟨if n == 1 then -36 else 36,26⟩ |>.id "slide" : V)
  [ ("a parent fades by 1/255",play (parent (254/255)) (held [.turn [1]]),[]),
    ("and back before the release",play (parent (254/255)) (held [.turn [1],.time 2100,.turn [0]]),[]),
    ("a parent stays opaque",play (parent 1) (held [.turn [1]]),[1]),
    ("a layer leaves just before the press",play (plates ∘ (·+1)) ([.point .enter,.time 999,.turn [1] 100] ++ click 1000),[]),
    ("a layer that left is gone, too late for a rest",
      play (plates ∘ (·+1)) ([.point .enter,.time 1000,.turn [1] 200] ++ click 1699),[]),
    ("and in time",play (plates ∘ (·+1)) ([.point .enter,.time 1000,.turn [1] 200] ++ click 1700),[1]),
    -- The first is gone at 1.2 s and the second at 2.1 s.
    ("two leave at once, and one is gone",
      play plates ([.point .enter,.time 1000,.turn [1] 200,.time 1100,.turn [2] 1000] ++ click 1900),[]),
    ("two leave at once, too late for a rest",
      play plates ([.point .enter,.time 1000,.turn [1] 200,.time 1100,.turn [2] 1000] ++ click 2599),[]),
    ("two leave at once, and both are gone",
      play plates ([.point .enter,.time 1000,.turn [1] 200,.time 1100,.turn [2] 1000] ++ click 2600),[1]),
    -- No picture comes between the two times: the rest must not count from before.
    ("a layer leaves while nothing is drawn",
      play (plates ∘ (·+1)) ([.point .enter,.time 1000,.turn [1] 200] ++ click 1700 false),[]),
    ("the button goes and comes again during the hold",play bare (held [.turn [1],.time 2100,.turn [2]]),[]),
    ("the same with its own transition",play own (held [.turn [1] 100,.time 2050,.turn [2] 100]),[]),
    ("it comes again under what still leaves of it",
      play own ([.point .enter,.time 1000,.turn [1] 2000,.time 1100,.turn [2]] ++ click 1800),[]),
    ("and is free when that is gone",
      play own ([.point .enter,.time 1000,.turn [1] 2000,.time 1100,.turn [2]] ++ click 3500),[1]),
    ("a drag, and ink comes over the button",play drag (held (move ++ [.turn [1]])),[20]),
    ("a drag, and nothing comes",play drag (held move),[20,21]),
    ("a drag that is too long by its stamps",stamped 11000,[20]),
    ("a drag that is not",stamped 10999,[20,21]),
    ("beside something that moves in each picture, scale 1.5",
      play (busy false) ([.point .enter,.turn [1] 5000] ++ click 1000) 2,[1]),
    ("under something that is drawn in each picture",play (busy true) ([.point .enter,.turn [1] 5000] ++ click 1000) 2,[]),
    -- It was accepted until the maintainer decided on 2026-12-30 that the whole button has to be in sight.
    ("a half visible button in a scroll view, scale 1.5",play scroll ([.point .enter,.turn [1] 5000] ++ click 1000) 2,[]) ]

/-! ## The clicks that must succeed

`Tests.Kit.HeldButton.good` lists presses that end well. Each must end otherwise as soon as something covers the button. -/

/-- The story on the runtime alone. From the time `cover` on, in milliseconds, a layer that is hardly visible lies over all. -/
private def told (fonts : LayoutFonts lim) (s : HeldButton.Story) (cover : Option Nat) : List Nat :=
  -- The number of a view is the time at which it comes.
  let view := fun (n : Nat) => (ZStack do
    HeldButton.view id (((s.faces.filter (·.1 ≤ n*ms)).getLast?.map (·.2)).getD .plain)
    if cover.any (· ≤ n) then plate 80 60 |>.opacity (1/255) |>.id "cover" : V)
  let changes := (s.faces.map (·.1/ms) ++ cover.toList).filter (0 < ·) |>.map fun t => (t,Act.turn [t])
  let (_,events) := s.acts.foldl (init := (((20 : Nat),[]) : Nat × List (Nat × Act))) fun (x,done) (t,a) =>
    let (x,action) := match a with
      | .down b => (x,PointerAction.down b.toUInt8)
      | .up b => (x,.up b.toUInt8)
      | .move x => (x,.move)
      | _ => (x,.enter)
    (x,done ++ [(t/ms,Act.point action none (.ofPx x))])
  let all := (changes ++ events).mergeSort fun a b => a.1 ≤ b.1
  play fonts view (all.flatMap fun (t,a) => [.time t,a]) (motion := s.motion)

private def goodClicks (fonts : LayoutFonts lim) : IO Nat := do
  let mut bad := 0
  for s in HeldButton.good do
    let last := (s.acts.getLast?.map (·.1/ms)).getD 0
    for (when_,cover,wanted) in [("nothing",none,s.taps),("a layer from the start",some 1,[]),
        ("a layer just before the end",some (last-1),s.taps.dropLast)] do
      let got := told fonts s cover
      bad := bad + (← expect s!"good click, {s.name}: {when_} over the button ({got})" (got == wanted))
  return bad

/-! ## Full screen -/

/-- A button at this height in full screen. The bar of the window is over it or not. -/
private def full (fonts : LayoutFonts lim) (y : Int) (leaves : Bool) : Option Seen := do
  let view := fun (n : Nat) => (ZStack do
    pay |>.offset ⟨0,.ofPx y⟩
    if n == 0 then plate 80 120 |>.id "leaves" |>.transition .opacity : V)
  let cfg := {config fonts with context.constraints := .tight ⟨80,120⟩,target := {w := 80,h := 120}}
  let window := fun (n : Nat) => {Window "Full" (view n) with options := {fullScreen := true}}
  let p : Program Unit Nat Empty Unit := {init := ((),[]),update := fun _ _ => ((),[]),scene := fun _ => window 0}
  let s := (Runtime.start p cfg).1
  let one := (Runtime.publishWindow .ordinary {s with dirty := true} (window (if leaves then 0 else 1)).toWindowSpec []).state
  if !leaves then seen 0 one else
    let two := {one with dirty := true,animation.pending := some (.linear (1000*ms))}
    seen 0 (Runtime.publishWindow .ordinary two (window 1).toWindowSpec []).state

private def fullScreen (fonts : LayoutFonts lim) : IO Nat := do
  let mut bad := 0
  let some usual := full fonts 0 false | expect "a button in full screen" false
  bad := bad + (← expect "a button in full screen is free" usual.clear)
  -- What is seen of the button beside the bar is not changed by the bar: it is the lower part of the usual picture.
  for y in [-20,-30,-36,-40,-44,-50] do
    if let some s := full fonts y false then
      let rest := usual.pixels.drop (usual.pixels.length - s.pixels.length)
      bad := bad + (← expect s!"the bar at height {y}: free {s.clear}, {s.pixels.length} pixels" (!s.clear || s.pixels == rest))
  bad := bad + (← expect "a layer that leaves counts in full screen" ((full fonts 0 true).map (·.clear) == some false))
  return bad

/-- All checks. The suite `app.frames` runs them. -/
def checks (fonts : LayoutFonts lim) : IO Nat := do
  let mut bad := (← painters fonts) + (← random fonts 60) + (← goodClicks fonts) + (← fullScreen fonts)
  for (name,got,wanted) in timelines fonts do
    bad := bad + (← expect s!"a protected button in time: {name} ({got})" (got == wanted))
  return bad

end Tests.App.Pictures
