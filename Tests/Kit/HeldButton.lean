import LeanGtk.App.Program
import LeanGtk.View.Animation
import LeanGtk.View.Builder
import LeanGtk.View.Gesture
import LeanGtk.View.Modifiers
import LeanGtk.View.Offset
import LeanGtk.View.Primitives
import LeanGtk.View.Transition
import LeanGtk.Widgets.Alert
import LeanGtk.Widgets.SecureField
import LeanGtk.App.Route
import Tests.Kit.Suite

/-! # A protected button that is held, for the loops of all systems (Plan.md §4.6 H-8, review/PLAN.md §6)

The same stories for the loops of X11, Wayland, Win32 and AppKit. Each loop plays them against its own stand-in for the
system: bytes or records of the pointer come in, and the clock belongs to the stand-in. The program changes its view by its
own timers, so the loop has to wake up for that by itself.

The rules: a press on a protected button counts only after a rest of `Limits.secureDelay`. It ends when it has lasted
`Limits.secureHold`, and when a view that covers a part of the button is published, also if that view takes no input. Each
story in which a press must not count stands beside one that differs in one time or one view and in which it counts.

This was written by somebody who did not write the rules. -/

namespace Tests.Kit.HeldButton
open LeanGtk

/-- What the window shows. The window has 80 × 60 pixels. The protected button is in its left half and says 1. -/
inductive Face where
  | plain
  /-- A layer without a handler over everything. -/
  | veil
  /-- The same, one part in 255 of full strength. -/
  | faint
  /-- The same, and not drawn at all. -/
  | glass
  /-- A layer over the right edge of the button, not under the pointer. -/
  | corner
  /-- A layer over the right half, beside the button. -/
  | beside
  /-- Accents without a letter, painted on the button. Their frames are empty. -/
  | ink
  /-- A layer over everything that fades out for five seconds when `opened` follows. -/
  | curtain | opened
  /-- The same, but the layer is under the button. -/
  | under
  /-- A layer over everything that moves to the right half for five seconds when `aside` follows. -/
  | over | aside
  /-- Another button in the same place. It says 6. -/
  | renewed
  /-- A layer over the free right half that fades out for five seconds when `opened` follows, or moves out over the button. -/
  | fading | crossing
  /-- An ordinary text beside the button, with room between them. -/
  | words
  /-- The button, or everything, is half transparent. -/
  | pale | dimmed
  /-- No button, and then one that fades in for five seconds. -/
  | absent | arriving
  /-- The same, but the button itself has the transition, with no view around it that fades. -/
  | fresh
  /-- The button follows a drag as well: it says 20 for each movement and 21 at the end. -/
  | dragged
  /-- This text on the button, and this message. -/
  | label (text : String) (tap : Nat)
  /-- The button "Pay 5" with this name for screen readers. -/
  | named (name : String)
  /-- A protected stack that says 5, with a password field in it. A button itself has no views in it. -/
  | secret (password : String)
  /-- This text on a button that follows a drag as `dragged` does. -/
  | follows (text : String) (tap : Nat)
  /-- The button "Pay 5", and beside it a layer that moves away for five seconds when `moves` follows. -/
  | still | moves
  /-- Another stock button touches the button. It says 9. -/
  | pair
  /-- The button moves 10 pixels to the right for two seconds when `slid` follows. -/
  | home | slid
  /-- The button in a box of this height that clips, moved down by this much. The box is in the middle of the window. -/
  | cut (height down : Nat)
  /-- An `Alert` that fades in for five seconds. Its default button is under the pointer and says 1. -/
  | alerted
  deriving DecidableEq

/-- What the user or the system does. The pointer is always at half the height of the window. -/
inductive Act where
  | enter
  | leave
  | move (x : Nat)
  /-- A button of the mouse: 1 is the left one and 3 the right one. -/
  | down (button : Nat := 1)
  | up (button : Nat := 1)
  /-- The window gets or loses the keyboard. -/
  | focus (has : Bool)
  /-- The window is shown or hidden. -/
  | visible (on : Bool)
  /-- The window gets this many pixels for each logical pixel. -/
  | scale (n : Nat)
  /-- The window gets this logical width. -/
  | width (n : Nat)
  deriving DecidableEq

/-- What a stand-in may be unable to do. -/
inductive Need where
  | hide | scale | width
  /-- The pointer can leave the window while a button is held, and the button stays held. -/
  | capture
  deriving DecidableEq

/-- What happens, by time in nanoseconds, and what must come of it. -/
structure Story where
  name : String
  /-- What the window shows from which time on. It begins with `plain`. -/
  faces : List (Nat × Face) := []
  acts : List (Nat × Act)
  /-- The messages of the program that the rules want, in order. -/
  taps : List Nat
  /-- A known gap: what comes today instead. Remove this with the repair, and the story asks for `taps`. -/
  today : Option (List Nat) := none
  /-- When the loop must let go of the button, if this is asked. -/
  ended : Option Nat := none
  /-- What the clock shows at each time. -/
  clock : Nat → Nat := id
  /-- When the loop reads what happened at a time. The stamp of the device is the time at which it happened. -/
  read : Nat → Nat := id
  /-- The host has a recognizer for a double tap on the buttons. It says 30. -/
  double : Bool := false
  needs : List Need := []
  /-- The looks of the buttons change with an animation. -/
  motion : Bool := false
  /-- What the clock of the device shows at the time 0, in milliseconds. -/
  base : UInt32 := 0

/-- What a loop made of a story: the messages, and when it let go of a button, each with its time. -/
structure Played where
  taps : List (Nat × Nat)
  ends : List Nat

/-- A millisecond. If it were inlined, the times would become big literals in the C code (`scripts/check-codegen.sh`). -/
@[noinline] def ms : Nat := 1000000

/-- The stamp of an event that happened at this time, in milliseconds. -/
def Story.stamp (s : Story) (time : Nat) : UInt32 := s.base + (time/ms).toUInt32

private def last (faces : List (Nat × Face)) (n : Nat) : Face := (faces[n]?.map (·.2)).getD .plain

/-- Accents without a letter. The text of each has no width, so its frame is empty, but its ink is not. -/
def marks {μ : Type} : View μ := ZStack do
  for i in [:6] do
    for j in [:9] do
      Text "\u0301" |>.offset ⟨⟨(4*i-30)*64⟩,⟨(3*j-8)*64⟩⟩ |>.id s!"mark{i}.{j}"

/-- The view. `say` makes a message of a number. -/
def view {μ : Type} (say : Nat → μ) (f : Face) : View μ :=
  let half (key : String) (v : View μ) : View μ := v |>.frame (some 40) (some 60) |>.id key
  let layer (w h : Len) : View μ := View.Spacer |>.frame (some w) (some h) |>.background (Rgba.ofRgb 90 90 90)
  let button : View μ := match f with
    | .renewed => half "another" (Button "" (say 6))
    | .dragged => half "a" ((Button "" (say 1)).gesture {changed := fun _ => say 20,ended := some fun _ => say 21})
    | .label text tap => half "a" (Button text (say tap))
    | .named name => half "a" (Button "Pay 5" (say 5) |>.accessibilityLabel name)
    | .secret password =>
      let field : View μ := SecureField "" {get := password,set := fun _ => say 40}
      -- The pointer is in the gap. A child without a handler under the pointer refuses each press on the stack.
      half "a" (VStack (spacing := 30) (do
        View.Spacer |>.frame (some 40) (some 5)
        field |>.frame (some 40) (some 20)) |>.onTap (say 5))
    | .follows text tap =>
      half "a" ((Button text (say tap)).gesture {changed := fun _ => say 20,ended := some fun _ => say 21})
    | .still | .moves => half "a" (Button "Pay 5" (say 5))
    | .pale => half "a" (Button "" (say 1) |>.opacity (1/2))
    | _ => half "a" (Button "" (say 1))
  let slow := Animation.linear (5000*ms)
  match f with
  -- The animation belongs to the whole view. A container of its own would still be over the button while it shrinks.
  | .curtain | .under | .fading | .crossing | .opened => (ZStack do
      if f == .under then layer 80 60 |>.id "under" |>.transition .opacity
      (HStack (spacing := 0) do button; half "nobody" View.Spacer) |>.id "row"
      if f == .curtain then layer 80 60 |>.id "curtain" |>.transition .opacity
      if f == .fading then layer 40 60 |>.offset ⟨20,0⟩ |>.id "fading" |>.transition .opacity
      if f == .crossing then layer 40 60 |>.offset ⟨20,0⟩ |>.id "crossing" |>.transition (.move .leading))
        |>.animation slow (value := decide (f = .opened))
  | .absent | .arriving | .fresh | .alerted => (ZStack do
      if f == .fresh then
        Button "" (say 1) |>.transition .opacity |>.frame (some 40) (some 60) |>.offset ⟨-20,0⟩ |>.id "a"
      if f == .arriving then half "a" (Button "" (say 1)) |>.offset ⟨-20,0⟩ |>.id "late" |>.transition .opacity
      if f == .alerted then
        Alert "?" "" {title := "Pay",message := say 1} |>.offset ⟨-15,-72⟩ |>.id "alert" |>.transition .opacity)
        |>.animation slow (value := decide (f ≠ .absent))
  | .dimmed => ZStack do (HStack (spacing := 0) do button; half "nobody" View.Spacer) |>.opacity (1/2)
  | .still | .moves => ZStack do
      HStack (spacing := 0) do button; half "nobody" View.Spacer
      layer 10 60 |>.offset ⟨if f == .moves then 34 else 20,0⟩ |>.id "slide" |>.animation slow (value := decide (f = .moves))
  | .pair => HStack (spacing := 0) do button; half "other" (Button "" (say 9))
  | .home | .slid => ZStack do
      button |>.offset ⟨if f == .slid then -10 else -20,0⟩ |>.id "place"
        |>.animation (.linear (2000*ms)) (value := decide (f = .slid))
  | .cut height down => HStack (spacing := 0) do
      (ZStack do button |>.offset ⟨0,.ofPx down⟩) |>.frame (some 40) (some (.ofPx height)) |>.clipped |>.id "box"
      half "nobody" View.Spacer
  | .over | .aside => ZStack do
      HStack (spacing := 0) do button; half "nobody" View.Spacer
      layer 80 60 |>.offset ⟨if f == .aside then 40 else 0,0⟩ |>.id "slide" |>.animation slow (value := decide (f = .aside))
  | _ => ZStack do
      HStack (spacing := 0) do
        button
        half "nobody" View.Spacer
      if f == .veil then layer 80 60 |>.id "veil"
      if f == .faint then layer 80 60 |>.opacity (1/255) |>.id "faint"
      if f == .glass then layer 80 60 |>.opacity 0 |>.id "glass"
      -- The button is drawn from 8 to 32, and this from 25 on.
      if f == .corner then layer 30 10 |>.id "corner"
      if f == .beside then layer 30 60 |>.offset ⟨25,0⟩ |>.id "beside"
      if f == .ink then marks |>.id "ink"
      if f == .words then Text "Hi" |>.offset ⟨25,0⟩ |>.id "words"

/-- The timers that change the view. The message 100+n shows the face n. -/
def timers {μ ε : Type} (say : Nat → μ) (s : Story) : List (Cmd μ ε) :=
  s.faces.zipIdx.map fun ((t,_),i) => .after t (say (100+i))

/-- What is shown after this message, if it is one of `timers`. -/
def shows (s : Story) (n : Nat) : Option Face := if n < 100 then none else some (last s.faces (n-100))

/-- The program for the loops of one window. A press is an effect, and it ends by itself. -/
def program {μ : Type} (say : Nat → μ) (number : μ → Option Nat) (fin : μ) (s : Story) : Program Face μ Nat Nat where
  init := (.plain,timers say s ++ [.after (s.acts.foldl (fun n a => max n (s.read a.1)) 0 + 1000*ms) fin])
  scene f := Window "Held" (view say f)
  update m f := match number m with
    | none => (f,[.quit])
    | some n => match shows s n with
      | some next => (next,[])
      | none => (f,[.app n])

/-- When a picture came after the press. A button that is let go looks different. -/
def pictures (s : Story) (times : List Nat) : List Nat :=
  match s.acts.find? (·.2 == .down) with
  | some (t,_) => times.filter (· > t)
  | none => []

/-- The settings of the router. Every button is protected, and the stack of `Face.secret`. That of an alert is not. -/
def secure (id : NodeId) : Bool :=
  id.kind == .button || id.kind == .vstack && !id.path.reversed.contains (.key (.string "alert"))

/-- The recognizers of the host in this story. -/
def recognizers {μ : Type} {lim : Limits} (s : Story) (t : HitTarget μ lim) : List Gesture.Arena.Recognizer :=
  if s.double && secure t.id then [.press {kind := .doubleTap}] else []

/-- What a recognizer says. -/
def recognized {μ : Type} (say : Nat → μ) (s : Story) : Option μ := if s.double then some (say 30) else none

/-! ## The stories

The pointer arrives at 100 ms. The press comes at 1 s, so it is allowed, and must end at 11 s. -/

private def rest : Nat := Limits.default.secureDelay
private def hold : Nat := Limits.default.secureHold
private def pressed : Nat := 1000*ms
private def limit : Nat := pressed+hold

private def held (name : String) (release : Nat) (taps : List Nat) (faces : List (Nat × Face) := [])
    (between : List (Nat × Act) := []) (ended : Option Nat := none) (needs : List Need := [])
    (clock : Nat → Nat := id) : Story :=
  {name,faces,acts := (100*ms,.enter) :: (pressed,.down) :: between ++ [(release,.up)],taps,ended,needs,clock}

/-- How long a press may last. -/
def time : List Story :=
  let again := fun (first release : Nat) => [(first,Act.up),(first+100*ms,.down),(first+100*ms+release,.up)]
  [ held "just under the limit" (limit-1) [1] (ended := some (limit-1)),
    held "at the limit" limit [] (ended := some limit),
    held "just over the limit" (limit+1) [] (ended := some limit),
    -- Nothing but the clock can wake the loop.
    held "the loop wakes up by itself" (limit+30000*ms) [] (ended := some limit),
    {held "the button works again afterwards" 0 [1] with
      acts := [(100*ms,.enter),(pressed,.down)] ++ again (limit+1000*ms) (50*ms)},
    {held "and the next press has the whole time" 0 [1] with
      acts := [(100*ms,.enter),(pressed,.down)] ++ again (limit+1000*ms) (hold-1)},
    {held "and no more" 0 [] with
      acts := [(100*ms,.enter),(pressed,.down)] ++ again (limit+1000*ms) hold},
    {held "a short press does not lengthen the next one" 0 [1] with
      acts := [(100*ms,.enter),(pressed,.down)] ++ again (pressed+50*ms) hold},
    held "movement does not begin the time anew" limit [] (between := [(limit-1,.move 21)]) (ended := some limit),
    held "movement before the limit does no harm" (limit-1) [1] (between := [(limit-2,.move 21)]),
    held "nor does a way around the button" limit []
      (between := [(5000*ms,.move 60),(limit-2,.move 20)]) (ended := some limit),
    held "but the way back is allowed" (limit-1) [1] (between := [(5000*ms,.move 60),(limit-2,.move 20)]),
    -- The loop has a reason to wake up each second, which is not the limit.
    held "timers of the program do not begin it anew" limit []
      (faces := (List.range 9).map fun i => ((1500+1000*i)*ms,.plain)) (ended := some limit),
    held "nor do they end it" (limit-1) [1] (faces := (List.range 9).map fun i => ((1500+1000*i)*ms,.plain)),
    held "a drag gesture is over at the limit too" limit [20] (faces := [(0,.dragged)])
      (between := [(5000*ms,.move 26)]),
    held "and before it is not" (limit-1) [20,21] (faces := [(0,.dragged)]) (between := [(5000*ms,.move 26)]) ]

/-- Something lies over the button. -/
def cover : List Story :=
  let during := fun name (faces : List (Nat × Face)) taps => held name (8000*ms) taps faces
  let before := fun name (faces : List (Nat × Face)) taps => held name (1050*ms) taps faces
  [ during "nothing covers it" [(3000*ms,.plain)] [1],
    before "a layer without a handler comes before the press" [(900*ms,.veil)] [],
    before "and goes before it, too late for a rest" [(200*ms,.veil),(pressed-rest+1,.plain)] [],
    before "and goes in time" [(200*ms,.veil),(pressed-rest,.plain)] [1],
    during "it comes during the press" [(3000*ms,.veil)] [],
    {during "and the loop lets go at once" [(3000*ms,.veil)] [] with ended := some (3000*ms)},
    during "it goes again before the release" [(3000*ms,.veil),(3001*ms,.plain)] [],
    during "it comes just before the release" [(8000*ms-1,.veil)] [],
    during "it comes just after the release" [(8000*ms+1,.veil)] [1],
    during "a layer over the edge, not under the pointer" [(3000*ms,.corner)] [],
    during "also if it goes again" [(3000*ms,.corner),(3001*ms,.plain)] [],
    during "a layer that is hardly visible" [(3000*ms,.faint)] [],
    during "a layer that is not drawn" [(3000*ms,.glass)] [1],
    during "a layer beside the button" [(3000*ms,.beside)] [1],
    during "another button in its place" [(3000*ms,.renewed)] [],
    {during "the button works again after a new rest" [(3000*ms,.veil),(4000*ms,.plain)] [1] with
      acts := [(100*ms,.enter),(pressed,.down),(4100*ms,.up),(4000*ms+rest,.down),(4050*ms+rest,.up)]},
    {during "and not before" [(3000*ms,.veil),(4000*ms,.plain)] [] with
      acts := [(100*ms,.enter),(pressed,.down),(4100*ms,.up),(4000*ms+rest-1,.down),(4050*ms+rest,.up)]} ]

private def press (name : String) (faces : List (Nat × Face)) (at_ : Nat) (taps : List Nat) : Story :=
  {held name (at_+50*ms) taps faces with acts := [(100*ms,.enter),(at_,.down),(at_+50*ms,.up)]}

/-- A layer that takes five seconds to move away is over the button until it is gone from there. -/
def moving : List Story :=
  [ press "a layer that still moves away" [(0,.over),(200*ms,.aside)] pressed [],
    press "after it has moved away" [(0,.over),(200*ms,.aside)] (6000*ms) [1],
    press "after a layer has faded out" [(0,.curtain),(200*ms,.opened)] (6000*ms) [1],
    press "without a layer before it" [(0,.opened)] pressed [1],
    press "with a layer that was always beside it" [(0,.aside)] pressed [1],
    press "a layer that was always under the button" [(0,.under)] pressed [1] ]

/-- What is painted on the button counts, also if no frame of the tree is over it. A protected button counts as shown
only while it and everything around it is fully opaque. Each refused story stands beside a harmless twin. -/
def painted : List Story :=
  let during := fun name (faces : List (Nat × Face)) taps => held name (4000*ms) taps faces
  [ during "accents without a letter come over the button" [(3000*ms,.ink)] [],
    held "they are there before the press" (1050*ms) [] [(200*ms,.ink)],
    during "a text beside the button with room" [(3000*ms,.words)] [1],
    held "it is there before the press" (1050*ms) [1] [(200*ms,.words)],
    press "a layer over the button still fades out" [(0,.curtain),(200*ms,.opened)] pressed [],
    during "a layer under the button fades out over it" [(0,.under),(3000*ms,.opened)] [],
    during "a layer beside the button leaves across it" [(0,.crossing),(1500*ms,.opened)] [],
    during "a layer beside the button fades out" [(0,.fading),(3000*ms,.opened)] [1],
    press "it still fades out at the press" [(0,.fading),(200*ms,.opened)] pressed [1],
    during "the button becomes half transparent" [(3000*ms,.pale)] [],
    during "everything becomes half transparent" [(3000*ms,.dimmed)] [],
    press "the button is half transparent at the press" [(200*ms,.pale)] pressed [],
    press "the button still fades in" [(0,.absent),(200*ms,.arriving)] (3000*ms) [],
    -- It is opaque at 5.2 s. The rest begins there.
    press "it has faded in, too late for a rest" [(0,.absent),(200*ms,.arriving)] (5500*ms) [],
    press "it has faded in, and the rest is over" [(0,.absent),(200*ms,.arriving)] (5800*ms) [1],
    press "the button fades in by itself" [(0,.absent),(200*ms,.fresh)] (4000*ms) [],
    press "it has faded in by itself, too late for a rest" [(0,.absent),(200*ms,.fresh)] (5500*ms) [],
    press "it has faded in by itself, and the rest is over" [(0,.absent),(200*ms,.fresh)] (5800*ms) [1] ]

/-- A protected button counts only while its whole frame is in sight: no view around it cuts off a part, and it is not
partly outside the window. A button that was half scrolled out could be pressed before the maintainer decided this on
2026-12-30. -/
def whole : List Story :=
  let during := fun name (faces : List (Nat × Face)) taps => held name (4000*ms) taps ((0,.cut 60 0) :: faces)
  let cutThen := fun time => [(0,Face.cut 50 12),(time,.cut 50 0)]
  [ during "the whole button is in the box" [] [1],
    press "half scrolled out" [(0,.cut 50 12)] pressed [],
    press "scrolled in, too late for a rest" (cutThen (pressed-rest+1)) pressed [],
    press "scrolled in, and the rest is over" (cutThen (pressed-rest)) pressed [1],
    during "it is scrolled out in part while it is held" [(3000*ms,.cut 50 12)] [],
    during "also if it comes back" [(3000*ms,.cut 50 12),(3001*ms,.cut 60 0)] [],
    held "the box gets smaller and cuts it while it is held" (4000*ms) [] [(0,.cut 50 8),(3000*ms,.cut 40 8)],
    held "the box gets smaller and leaves it whole" (4000*ms) [1] [(0,.cut 56 8),(3000*ms,.cut 50 8)],
    -- A button without a fixed size gets smaller with its box. Then its whole frame is in sight, and its text may be cut.
    during "the button gets smaller with the box" [(3000*ms,.cut 20 0)] [1],
    held "the window gets smaller and cuts it while it is held" (4000*ms) [] [(0,.home)] [(3000*ms,.width 60)] none [.width],
    held "the window gets smaller and leaves it whole" (4000*ms) [1] [(0,.home)] [(3000*ms,.width 76)] none [.width] ]

/-- Presses that must count although much is painted: the button's own focus ring and looks with their animation, a button
beside it that has the focus ring, and a button that has moved. -/
def good : List Story :=
  let moved := fun name (at_ : Nat) taps => press name [(0,.home),(2000*ms,.slid)] at_ taps
  let twice : List (Nat × Act) := [(100*ms,.enter),(pressed,.down),(1050*ms,.up),(1700*ms,.down),(1750*ms,.up)]
  [ {held "the looks change with an animation" (1050*ms) [1] with motion := true},
    {held "also in a long press" (5000*ms) [1] with motion := true},
    {held "the focused button is pressed again" 0 [1,1] with acts := twice},
    {held "and with an animation of the focus ring" 0 [1,1] with acts := twice,motion := true},
    {held "a button that touches another one with the focus" 0 [9,1] [(0,.pair)] with
      acts := [(100*ms,.enter),(200*ms,.move 60),(pressed,.down),(1050*ms,.up),(1200*ms,.move 20),(2000*ms,.down),(2050*ms,.up)]
      motion := true},
    moved "before the button moves" pressed [1],
    moved "while the button moves under the pointer" (3000*ms) [1],
    held "it moves while it is held" (5000*ms) [1] [(0,.home),(2000*ms,.slid)],
    moved "after the button has moved" (5000*ms) [1] ]

/-- The hold is too long by the time of the reading or by the stamps of the device. -/
def stamps : List Story :=
  let late := fun name (release : Nat) (from_ : Nat) taps => {held name release taps with
    read := fun t => if pressed ≤ t then max t from_ else t}
  [ late "press and release at the limit, read together" limit limit [],
    late "just under the limit, read together" (limit-ms) limit [1],
    late "the press is read five seconds late, and the release at the limit" limit (6000*ms) [],
    late "the press is read five seconds late, and the release before the limit" (limit-ms) (6000*ms) [1],
    late "a short press, read much later" (1050*ms) (20000*ms) [1],
    {held "a short press by its stamps, but the release is read after the limit" (3000*ms) [] with
      read := fun t => if t == 3000*ms then limit+1000*ms else t},
    -- The right button was pressed last. Its stamp says nothing about the left one.
    {late "the right button is pressed shortly before that release" limit limit [] with
      acts := [(100*ms,.enter),(pressed,.down),(limit-500*ms,.down 3),(limit,.up),(limit+100*ms,.up 3)]},
    {late "the right button too, and the left one just under the limit" (limit-ms) limit [1] with
      acts := [(100*ms,.enter),(pressed,.down),(3000*ms,.down 3),(limit-ms,.up),(limit+500*ms,.up 3)]},
    {late "the next press after one that was too long" limit limit [1] with
      acts := [(100*ms,.enter),(pressed,.down),(limit,.up),(limit+1000*ms,.down),(limit+1100*ms,.up)]},
    {late "a press after one of the right button that was too long" limit limit [1] with
      acts := [(100*ms,.enter),(pressed,.down 3),(limit,.up 3),(limit+1000*ms,.down),(limit+1100*ms,.up)]} ]

/-- What somebody tried who wanted to break the rules for ink and stamps. -/
def tried : List Story :=
  -- The clock of the device begins again at 0 while the button is held.
  let wraps := fun name (release : Nat) taps => {held name release taps with base := 0-5000,read := fun t => if pressed ≤ t then limit else t}
  let alert := fun name (at_ : Nat) taps => press name [(0,.absent),(200*ms,.alerted)] at_ taps
  [ wraps "the stamps wrap, and it was too long" limit [],
    wraps "the stamps wrap, and it was not" (limit-ms) [1],
    {held "a second press without a release does not begin the time anew" limit [] with
      acts := [(100*ms,.enter),(pressed,.down),(limit-500*ms,.down),(limit,.up)]
      read := fun t => if pressed ≤ t then limit else t},
    alert "an alert still fades in" (3000*ms) [],
    alert "the button of an alert works after its entrance" (5800*ms) [1],
    held "the button goes, and comes again with the same name" (8000*ms) [] [(3000*ms,.absent),(3001*ms,.plain)] ]

/-- Ways around the rules. -/
def ways : List Story :=
  let mid := 5000*ms
  let half := fun name (between : List (Nat × Act)) release taps needs => held name release taps [] between none needs
  [ half "a new width keeps the press" [(mid,.width 90)] (limit-1) [1] [.width],
    half "and does not begin the time anew" [(limit-1,.width 90)] limit [] [.width],
    half "a new scale ends the press" [(mid,.scale 2)] (6000*ms) [] [.scale],
    half "the same scale again does not" [(mid,.scale 1)] (6000*ms) [1] [.scale],
    half "the right button does not begin the time anew" [(limit-1000*ms,.down 3)] (limit+500*ms) [] [],
    half "nor its release" [(mid,.down 3),(limit-1000*ms,.up 3)] (limit+500*ms) [] [],
    half "the right button does no harm" [(mid,.down 3),(6000*ms,.up 3)] (7000*ms) [1] [],
    {held "the left button while the right one is held for too long" 0 [] with
      acts := [(100*ms,.enter),(pressed,.down 3),(limit-1000*ms,.down 1),(limit+500*ms,.up 1),(limit+600*ms,.up 3)]},
    half "the focus goes" [(mid,.focus false)] (6000*ms) [] [],
    half "and comes back" [(mid,.focus false),(mid+1,.focus true),(mid+2,.move 21)] (6000*ms) [] [],
    half "the focus comes" [(mid,.focus true)] (6000*ms) [1] [],
    half "the window is hidden" [(mid,.visible false)] (6000*ms) [] [.hide],
    half "and shown again" [(mid,.visible false),(mid+1,.visible true),(mid+2,.enter)] (6000*ms) [] [.hide],
    half "the pointer leaves the window and comes back" [(mid,.leave),(mid+1,.enter)] (6000*ms) [1] [.capture],
    half "and does not begin the time anew" [(mid,.leave),(limit-1,.enter)] limit [] [.capture],
    -- The clock shows 3 s once more after it has shown 9 s.
    {half "a clock that goes back does not begin the time anew" [(9000*ms,.move 21),(9500*ms,.move 20)] limit [] [] with
      clock := fun t => if 9500*ms ≤ t && t < 10000*ms then t-6000*ms else t},
    {half "and does not end it" [(9000*ms,.move 21),(9500*ms,.move 20)] (limit-1) [1] [] with
      clock := fun t => if 9500*ms ≤ t && t < 10000*ms then t-6000*ms else t} ]

/-- The message of the press is sent, and a change of the visible text ends the press (`secure_click_message`,
`secure_click_counts`, `secure_message_kept`, `secure_change_ends`). -/
def message : List Story :=
  let shown := fun name (first : Face) (then_ : List (Nat × Face)) taps => held name (4000*ms) taps ((0,first) :: then_)
  let pay := Face.label "Pay 5" 5
  let dear := Face.label "Pay 5000" 50
  let drag := fun name then_ taps => held name (4000*ms) taps ((0,.follows "Pay 5" 5) :: then_)
    [(2000*ms,.move 28),(3500*ms,.move 20)]
  -- The view is no control, so a tap on it lasts at most 250 ms.
  let tap := fun name then_ taps => held name (1200*ms) taps ((0,.secret "abcd") :: then_)
  let twice := fun name (then_ : List (Nat × Face)) taps => {held name 0 taps ((0,pay) :: then_) with
    double := true
    acts := [(100*ms,.enter),(pressed,.down),(1050*ms,.up),(1150*ms,.down),(1200*ms,.up)]}
  [ shown "the button stays as it is" pay [] [5],
    shown "Pay 5 becomes Pay 5000" pay [(3000*ms,dear)] [],
    {shown "and the loop lets go at once" pay [(3000*ms,dear)] [] with ended := some (3000*ms)},
    shown "and is Pay 5 again before the release" pay [(3000*ms,dear),(3100*ms,pay)] [],
    shown "the same text with another message" pay [(3000*ms,.label "Pay 5" 50)] [5],
    shown "and with a third one" pay [(3000*ms,.label "Pay 5" 50),(3100*ms,.label "Pay 5" 55)] [5],
    shown "another text with the same message" pay [(3000*ms,.label "Pay 6" 5)] [],
    shown "a countdown" (.label "Pay 3" 5) [(1500*ms,.label "Pay 2" 5),(2500*ms,.label "Pay 1" 5)] [],
    shown "a countdown before the press" (.label "Pay 3" 5) [(300*ms,.label "Pay 2" 5),(990*ms,.label "Pay 1" 5)] [5],
    {shown "the next press sends the new message" pay [(3000*ms,dear)] [50] with
      acts := [(100*ms,.enter),(pressed,.down),(4000*ms,.up),(4100*ms,.down),(4200*ms,.up)]},
    shown "an animation beside the button" .still [(3000*ms,.moves)] [5],
    shown "another name for screen readers" (.named "Pay five") [(3000*ms,.named "Pay five thousand")] [],
    shown "the same name for screen readers" (.named "Pay five") [(3000*ms,.named "Pay five")] [5],
    tap "a password in the pressed view" [] [5],
    tap "another password of the same length" [(1100*ms,.secret "wxyz")] [5],
    tap "a longer password" [(1100*ms,.secret "abcde")] [],
    drag "a drag on the button" [] [20,20,21],
    drag "a drag, and the text changes" [(3000*ms,.follows "Pay 5000" 50)] [20],
    drag "a drag, and only the message changes" [(3000*ms,.follows "Pay 5" 50)] [20,20,21],
    twice "a double tap" [] [30],
    twice "a double tap, and the text changes between the taps" [(1100*ms,dear)] [],
    twice "it changes and changes back between the taps" [(1080*ms,dear),(1100*ms,pay)] [],
    twice "only the message changes between the taps" [(1100*ms,.label "Pay 5" 50)] [30] ]

/-- All stories that are played today. -/
def stories : List Story := time ++ cover ++ moving ++ painted ++ whole ++ good ++ stamps ++ tried ++ ways ++ message

/-- Plays stories, and prints what differs. -/
def checks (loop : String) (can : List Need) (play : Story → Except String Played) (stories : List Story := stories) :
    IO Nat := do
  let mut bad := 0
  for s in stories do
    if s.needs.all can.contains then
      let taps := s.today.getD s.taps
      let (told,ok) : String × Bool := match play s with
        | .error e => (e,false)
        | .ok p => (s!"{p.taps}, {p.ends}",
            p.taps.map (·.2) == taps && s.ended.all p.ends.contains)
      let gap := if s.today.isSome then s!"known gap, the rule wants {s.taps}: " else ""
      bad := bad + (← expect s!"{loop}: a held button: {gap}{s.name} ({told})" ok)
  return bad

end Tests.Kit.HeldButton
