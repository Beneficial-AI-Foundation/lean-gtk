import LeanGtk.App.LoginObserver
import LeanGtk.App.LoginHost
import LeanGtk.App.LoginPublish
import LeanGtk.App.LoginRelation
import LeanGtk.App.LoginRoute.Present
import LeanGtk.App.LoginRoute.Whole
import Tests.Kit.Suite

/-! # Two runs of the sign-in program stay related (Plan.md §4.9 X-6, review/PLAN.md §4b)

`login_public_step` proves that a turn keeps `Login.Related`. Here two passwords go through real runs, and after every
call the parts of the relation that can be computed are compared: the public model, the outline of the editor with
all steps of its undo history, whether the editor is up to date, the bullets in every kept view, and the
waiting work. Handlers and other functions cannot be compared by a test. -/

namespace Tests.App.LoginRelation
open LeanGtk LeanGtk.Windows

private def lim : Limits := {Limits.default with paragraphBytes := 128, secretLength := 16, secretCharacterBytes := 8}
private abbrev Machine := Login.Machine lim
private def main : WindowRoster.Owner := ⟨.main,1⟩
private def session : WindowRoster.Owner := ⟨Login.statusKey,1⟩

private inductive Act where
  | input (i : Login.Input)
  | paste (text : String)

/-- The machine after every call, also inside an input. -/
private def run (face : Face lim) (check : String → Login.Outcome) (acts : List Act) : Result (List Machine) := do
  let p := Login.program "ada" check
  let cfg : Runtime.Config Login.Msg lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,220⟩},target := {w := 280,h := 220}}
  let (m,_) ← History.launch (some Login.profile) p cfg .ordinary true
  let mut m := m
  let mut all := [m]
  for act in none :: acts.map some do
    match act with
    | none => pure ()
    | some (.input i) => m := (← History.advance (some Login.profile) p m i .ordinary).1
    | some (.paste text) =>
      let some (o,_) := m.clipboard | throw (.notFound "open paste")
      m ← m.completePaste o (some text)
    all := all ++ [m]
    for _ in [:50] do
      if !m.busy then break
      m := (History.proceed (some Login.profile) p m .ordinary).1
      all := all ++ [m]
  return all

private def bullets (w : WindowState Login.Msg lim) : List (NodeId × Option String) :=
  (w.host.route.root.map fun root => (HitTarget.frontToBack root.veil).map fun t =>
    (t.id,t.handlers.secretInput.map (· ()))).getD []

/-- What the relation says about these two machines and a program can compute. -/
private def agree (m n : Machine) : Bool :=
  decide (m.state.model.shown = n.state.model.shown) && m.todo.length == n.todo.length &&
  (m.clipboard.bind (·.2.request.ticket?)) == (n.clipboard.bind (·.2.request.ticket?)) &&
  m.state.windows.size == n.state.windows.size &&
  [main,session].all fun o =>
    match m.state.windows[o]?,n.state.windows[o]? with
    | none,none => true
    | some v,some w =>
      let editors := match v.host.route.editor,w.host.route.editor with
        | none,none => true
        | some a,some b => decide (a.owner = b.owner) && decide (a.input.outline = b.input.outline) &&
            (a.compose == .idle) == (b.compose == .idle)
        | _,_ => false
      editors && (Login.typing m o).isSome == (Login.typing n o).isSome &&
        Login.settled m v == Login.settled n w && bullets v == bullets w &&
        v.host.route.keyboard == w.host.route.keyboard && v.host.route.tickets == w.host.route.tickets
    | _,_ => false

private def key (l : LogicalKey) (physical : UInt32 := 9) (modifiers : Modifiers := {})
    (composition : CompositionKey := .plain) : List Act :=
  [true,false].map fun down => .input (.native main (.key {physical,logical := l,down,modifiers,composition}))
private def type (c : Char) (physical : UInt32) (shift : Bool := false) : List Act :=
  key (.character c) physical {shift} ++ [.input (.native main (.text (.commit (String.singleton c))))]
private def ctrl : Modifiers := {control := true}

/-- What one user does with his password: three keys, a dead key, a paste, corrections, undo and redo, the attempt,
and the end of the session. -/
private structure User where
  letters : List (Char × UInt32 × Bool)
  dead : LogicalKey × LogicalKey
  pasted : String

private def User.acts (u : User) : List Act :=
  key .tab ++ u.letters.flatMap (fun (c,k,s) => type c k s) ++
  key u.dead.1 30 {} .start ++ key u.dead.2 31 {} .continuation ++
  key (.character 'v') 40 ctrl ++ [.paste u.pasted] ++ key .left ++ key .backspace ++ key .up ++ key .delete ++
  key (.character 'z') 41 ctrl ++ key (.character 'z') 41 ctrl ++ key (.character 'y') 42 ctrl ++
  key .end ++ key .left 9 {control := true,shift := true} ++ key .end ++
  [.input (.native main (.text (.preedit u.pasted 1))),.input (.native main (.text .cancel))] ++
  key .tab ++ key .enter

private def ada : User := ⟨[('a',50,false),('b',51,false),('c',52,false)],(.other 0xfe51,.character 'a'),"de f"⟩
private def bob : User := ⟨[('X',60,true),(' ',61,false),('é',62,false)],(.other 0xfe50,.character 'e'),"🔒.\nz"⟩
/-- One character more in the paste. -/
private def eve : User := {bob with pasted := "🔒.\nzz"}
/-- The dead key and its letter have no common character. -/
private def dan : User := {bob with dead := (.other 0xfe50,.character 'q')}

private def pair (face : Face lim) (u v : User) : Result Bool := do
  let a ← run face (fun _ => .accepted) u.acts
  let b ← run face (fun s => if s == "nothing" then .refused else .accepted) v.acts
  return a.length == b.length && (a.zip b).all fun (m,n) => agree m n

/-- `Route.State.Seated`, which `single_line_seated` proves: an editor is there only while a view has the keyboard. -/
private def seated {α : Type} (s : Route.State Login.Msg lim α) : Bool :=
  s.editor.isNone || ((Route.focused s).bind fun t => Lifecycle.owner? s.session t.id).isSome

/-- Every window of every machine of the run is seated. Some have an editor and some have none. -/
private def allSeated (face : Face lim) (u : User) : Result Bool := do
  let a ← run face (fun _ => .accepted) u.acts
  let routes := a.flatMap fun m => [main,session].filterMap fun o => m.state.windows[o]?.map (·.host.route)
  return routes.all seated && routes.any (·.editor.isSome) && routes.any (·.editor.isNone) &&
    -- The test is no constant: an editor without a focus fails it.
    routes.any fun s => !seated {s with focus := none}

/-- The view with the keyboard has a handler for taps. -/
private def tappable {α : Type} (s : Route.State Login.Msg lim α) : Bool :=
  (Route.focused s).any (·.handlers.onTap.isSome)

/-- `Route.State.Fielded`, which `login_route_keys` asks for and `login_route_run` proves. -/
private def fielded {α : Type} (s : Route.State Login.Msg lim α) : Bool :=
  (s.editor.isNone || (Route.activeEditor s).isNone) && (s.secretField.isNone || !tappable s)

/-- The same route, and its view with the keyboard has an editor of several lines too. -/
private def doubled {α : Type} (s : Route.State Login.Msg lim α) : Route.State Login.Msg lim α :=
  match s.editor with
  | some ed => {s with multiline := s.multiline.set ed.owner (.start ed.input.buffer)}
  | none => s

/-- Every window of every machine of the run is fielded. In some the password field has the keyboard. -/
private def allFielded (face : Face lim) (u : User) : Result Bool := do
  let a ← run face (fun _ => .accepted) u.acts
  let routes := a.flatMap fun m => [main,session].filterMap fun o => m.state.windows[o]?.map (·.host.route)
  return routes.all fielded && routes.any (·.secretField.isSome) &&
    -- The test is no constant: a second editor fails it, and a button with the keyboard has a handler for taps.
    routes.any (fun s => !fielded (doubled s)) && routes.any tappable

/-- The two runs are no trivial ones: the editor has a history, and the user is signed in at the end. -/
private def full (face : Face lim) (u : User) : Result Bool := do
  let a ← run face (fun _ => .accepted) u.acts
  return a.any (fun m => (Login.typing m main).any fun ed => ed.input.history.past.length > 5 && ed.input.buffer.length > 6) &&
    a.any (fun m => m.state.model.shown.phase == .signedIn) &&
    a.any (fun m => (Login.typing m main).any fun ed => ed.compose != .idle)

/-- An answer that differs is no secret: the runs part, and the public models show it. -/
private def answered (face : Face lim) : Result Bool := do
  let a ← run face (fun _ => .accepted) ada.acts
  let b ← run face (fun _ => .refused) bob.acts
  return !((a.zip b).all fun (m,n) => agree m n)

/-! ## The editor and the next view

`login_route_present` asks for `Route.State.keepsText`: the text of the editor is that of the new view in both runs or in
neither. -/

/-- The route of the main window as the next view finds it, for each event and each paste of the run, and that view. -/
private def presented (face : Face lim) (u : User) : Result (List (Route.State Login.Msg lim SecureAction.State ×
    LaidOut Login.Msg lim)) := do
  let p := Login.program "ada" fun _ => .refused
  let cfg := Host.routing (μ := Login.Msg) (lim := lim) {} []
  let mut m := (← run face (fun _ => .refused) []).getLastD (← History.launch (some Login.profile) p
    {context := {fonts := .single face,constraints := .tight ⟨280,220⟩},target := {w := 280,h := 220}} .ordinary true).1
  let mut all := []
  for act in u.acts do
    let before := m.state.windows[main]?.map (·.host)
    let found := match act,before with
      | .input (.native _ e),some h => some (Route.native cfg h.route h.clock.now e).state
      | .paste text,some h => (m.clipboard.bind (·.2.request.ticket?)).map fun k => (Route.pasted cfg h.route k text).state
      | _,_ => none
    match act with
    | .input i => m := (← History.advance (some Login.profile) p m i .ordinary).1
    | .paste text =>
      let some (o,_) := m.clipboard | throw (.notFound "open paste")
      m ← m.completePaste o (some text)
    for _ in [:50] do
      if !m.busy then break
      m := (History.proceed (some Login.profile) p m .ordinary).1
    match found,m.state.windows[main]?.bind (·.host.route.root) with
    | some s,some root => all := all ++ [(s,root)]
    | _,_ => pure ()
  return all

/-- In both runs the editor stays at the same views. It stays at many, and at some there is none. -/
private def keeps (face : Face lim) (u v : User) : Result Bool := do
  let a := (← presented face u).map fun (s,x) => s.keepsText x
  let b := (← presented face v).map fun (s,x) => s.keepsText x
  return a == b && a.countP (· == some true) > 20 && a.contains none

/-- `keepsText` is needed. The views of the two users are alike. If one route gets the view of the other user, its editor is
made anew and the caret goes to the end, which is seen. With his own view it stays. -/
private def swapped (face : Face lim) (u v : User) : Result Bool := do
  let cfg := Host.routing (μ := Login.Msg) (lim := lim) {} []
  let caret (s : Route.State Login.Msg lim SecureAction.State) x :=
    (Route.present cfg s 0 x).state.editor.map (·.input.buffer.caret)
  return ((← presented face u).zip (← presented face v)).any fun ((s,x),(t,y)) =>
    s.keepsText x == some true && s.keepsText y == some false && caret s x == caret t y && caret s y != caret t y

/-! ## No picture while a message waits

If a turn drew a window while the text of an edit still waits for the program, the editor would be compared with
the old text. It would be kept for one password and made anew for another. So here a turn takes only one or two
messages and the program gets three others before each edit by a key. The runs are compared by all that the
observer sees. -/

/-- The sign-in program with three subscriptions to keys. Their messages are for a field that does not exist. -/
private def noisy : Program Login.Model Login.Msg Empty Unit := {Login.program "ada" (fun _ => .refused) with
  subscriptions := fun _ => List.replicate 3 (.rawKeys fun _ => .typed 99 .empty)}

private def press (l : LogicalKey) (modifiers : Modifiers := {}) : List Login.Input :=
  [true,false].map fun down => .native main (.key {physical := 9,logical := l,down,modifiers})

/-- The user types `first`, and writes `second` over its last character. -/
private def rewritten (first second : String) : List Login.Input :=
  press .tab ++ [.native main (.text (.commit first))] ++ press .left {shift := true} ++
  [.native main (.text (.commit second))] ++ press .left {shift := true} ++ press .backspace ++
  press (.character 'z') ctrl ++ press .home ++ press .delete ++ press (.character 'z') ctrl ++ press .left ++ press .tab

/-- What the observer sees, the number of turns that only go on, and the number of pictures that were made while a
message waits. -/
private def crowded (frame queue : Nat) (first second : String) : IO (Option (List LoginObserver × Nat × Nat)) := do
  let lim : Limits := {Limits.default with msgsPerFrame := frame,eventQueue := queue}
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok face := Face.parse lim bytes | return none
  let cfg : Runtime.Config Login.Msg lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,220⟩},target := {w := 280,h := 220}}
  let .ok (m,out) := History.launch (some Login.profile) noisy cfg .ordinary true | return none
  let early (m : Login.Machine lim) (out : Windows.Output Login.Msg Empty) : Nat :=
    if !out.frames.isEmpty && (m.busy || m.state.windows.toList.any fun w => !w.2.host.queue.items.isEmpty) then 1 else 0
  let mut m := m
  let mut seen := [LoginObserver.observe ⟨none,.start out,m⟩]
  let mut turns := 0
  let mut bad := early m out
  for i in rewritten first second do
    let .ok (next,out) := History.advance (some Login.profile) noisy m i .ordinary | return none
    seen := seen ++ [LoginObserver.observe ⟨some m,.step i out,next⟩]
    bad := bad + early next out
    m := next
    for _ in [:20] do
      if !m.busy then break
      let (next,out) := History.proceed (some Login.profile) noisy m .ordinary
      seen := seen ++ [LoginObserver.observe ⟨some m,.resume out,next⟩]
      bad := bad + early next out
      turns := turns+1
      m := next
  return some (seen,turns,bad)

/-- In one run the new character is the old one, in the other it is not. -/
private def patient (frame queue : Nat) : IO Bool := do
  let some (a,turns,early) ← crowded frame queue "abc" "c" | return false
  let some (b,_,early') ← crowded frame queue "xyz" "q" | return false
  let some (c,_) ← crowded frame queue "xyz" "qq" | return false
  return a == b && a != c && turns > 10 && early == 0 && early' == 0

/-! ## A view that could not be made

After the sign-in the title "Welcome, …" can be longer than the limit of a text allows. Then the program has no new windows,
and the ones on the screen stay, with the password from before the last edit in them. The user selects its last character
and types the same or another one. Then a key that only moves the caret draws the old view once more. It must not
compare the text of the editor with that old password (docs/login-observer.md, L6). -/

/-- What the observer sees after each call, and whether a turn reported an error. The limit of a text is `bytes`. -/
private def outdated (bytes : Nat) (first : String) (more : List Login.Input := []) :
    IO (Option (List LoginObserver × Bool × Login.Machine {Limits.default with paragraphBytes := bytes})) := do
  let lim : Limits := {Limits.default with paragraphBytes := bytes}
  let file ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok face := Face.parse lim file | return none
  let p := Login.program "administrator" fun _ => .accepted
  let cfg : Runtime.Config Login.Msg lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,220⟩},target := {w := 280,h := 220}}
  let .ok (m,out) := History.launch (some Login.profile) p cfg .ordinary true | return none
  let mut m := m
  let mut seen := [LoginObserver.observe ⟨none,.start out,m⟩]
  let mut failed := !out.errors.isEmpty
  for i in press .tab ++ [.native main (.text (.commit first))] ++ press .tab ++ press .enter ++
      press .tab {shift := true} ++ press .end ++ press .left {shift := true} ++
      [.native main (.text (.commit "c"))] ++ press .left ++ more do
    let .ok (next,out) := History.advance (some Login.profile) p m i .ordinary | return none
    seen := seen ++ [LoginObserver.observe ⟨some m,.step i out,next⟩]
    failed := failed || !out.errors.isEmpty
    m := next
    for _ in [:20] do
      if !m.busy then break
      let (next,out) := History.proceed (some Login.profile) p m .ordinary
      seen := seen ++ [LoginObserver.observe ⟨some m,.resume out,next⟩]
      failed := failed || !out.errors.isEmpty
      m := next
  return some (seen,failed,m)

/-- Whether the runs with "abc" and `other` look equal, and whether the view failed in them. -/
private def aged (bytes : Nat) (other : String) : IO (Option (Bool × Bool)) := do
  let some (a,failed,_) ← outdated bytes "abc" | return none
  let some (b,_) ← outdated bytes other | return none
  return some (a == b,failed)

/-! ## What `login_step_publish` asks of a window

It is `Login.Drawable`, and `login_step_drawable` proves it for every run. The tests look at the text on the screen. -/

/-- The texts of the password fields in this tree. -/
private def texts {lim : Limits} (r : LaidOut Login.Msg lim) : List String :=
  (HitTarget.frontToBack r).filterMap fun t => t.handlers.secretInput.map (· ())

/-- When the machine rests, each window that is up to date shows the private text of the program. The second answer says that a
window shows one that is not empty, and that another text would be noticed. -/
private def drawable {lim : Limits} (m : Login.Machine lim) : Bool × Bool :=
  let text := m.state.model.secret.fieldText
  let shown := m.state.windows.toList.flatMap fun (_,w) =>
    if m.busy || w.dirty || w.host.route.behind then [] else (w.host.route.root.map texts).getD []
  (shown.all (· == text),shown.any (!·.isEmpty) && shown.any (· != text ++ "a"))

/-- The host closes the window with the old view and opens it again. -/
private def again : List Login.Input := [.native main (.window .closeRequested),.reopen .main]

/-- The new window `o` got the old view too. The user goes to the field and types over its last character. -/
private def retyped (o : WindowRoster.Owner) : List Login.Input :=
  let here (e : RawEvent) : Login.Input := .native o e
  let press (l : LogicalKey) (modifiers : Modifiers := {}) :=
    [true,false].map fun down => here (.key {physical := 9,logical := l,down,modifiers})
  press .tab ++ press .left {shift := true} ++
    [here (.text (.commit "c"))] ++ press .left

/-- Whether the runs with "abc" and `other` look equal, whether the new window is there with an editor, and whether it has what
`login_step_publish` asks. The last answer is `false` if a new window does not get the mark of the others (`Windows.aged`): then it
counts as up to date with an old text. -/
private def reopened (other : String) : IO (Option (Bool × Bool × Bool)) := do
  let some (_,_,early) ← outdated 22 "abc" again | return none
  let some o := early.state.roster.owners.find? (·.key == .main) | return none
  let some (a,_,m) ← outdated 22 "abc" (again ++ retyped o) | return none
  let some (b,_,_) ← outdated 22 other (again ++ retyped o) | return none
  return some (a == b,(m.state.windows[o]?.bind (·.host.route.editor)).isSome,(drawable early).1)

/-! ## An editor that is made while an old view is on the screen

At scale 2 a window with sides of `Limits.side` is larger than a picture may be, so no view can be drawn. The user has typed
"a". He types the same
or another character over it, leaves the field and comes back. The new editor begins with the old password. Then the window
gets its size back. The next picture must not compare that editor with the password (docs/login-observer.md, L7). -/

private def resized (w h : Int) : Login.Input := .native main (.window (.resized ⟨⟨w*64⟩,⟨h*64⟩⟩))

/-- What the observer sees after each call, whether a turn reported an error, and whether an editor had the mark. -/
private def outgrown (face : Face lim) (second : String) (grows : Bool) : Result (List LoginObserver × Bool × Bool) := do
  let p := Login.program "ada" fun _ => .refused
  let cfg : Runtime.Config Login.Msg lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,220⟩},target := {w := 280,h := 220}}
  let (m,out) ← History.launch (some Login.profile) p cfg .ordinary true
  let mut m := m
  let mut seen := [LoginObserver.observe ⟨none,.start out,m⟩]
  let mut failed := false
  let mut marked := false
  for i in [.scale main ⟨2,by decide⟩] ++ press .tab ++ [.native main (.text (.commit "a"))] ++ press (.character 'a') {control := true} ++
      (if grows then [resized lim.side lim.side] else []) ++ [.native main (.text (.commit second))] ++ press .tab ++
      press .tab {shift := true} ++ press .home ++ [resized 280 220] do
    let (next,out) ← History.advance (some Login.profile) p m i .ordinary
    seen := seen ++ [LoginObserver.observe ⟨some m,.step i out,next⟩]
    failed := failed || !out.errors.isEmpty
    m := next
    for _ in [:20] do
      if !m.busy then break
      let (next,out) := History.proceed (some Login.profile) p m .ordinary
      seen := seen ++ [LoginObserver.observe ⟨some m,.resume out,next⟩]
      failed := failed || !out.errors.isEmpty
      m := next
    marked := marked || (m.state.windows[main]?.bind (·.host.route.editor)).any (·.stale)
  return (seen,failed,marked)

/-- Whether the runs with "a" and `other` look equal, whether a view failed and whether an editor had the mark, in both. -/
private def regrown (face : Face lim) (other : String) (grows : Bool := true) : Option (Bool × Bool × Bool) := do
  let (a,failed,marked) ← (outgrown face "a" grows).toOption
  let (b,failed',marked') ← (outgrown face other grows).toOption
  return (a == b,failed && failed',marked && marked')

/-- Two users type "abc" and "xyz" and go to the start of the field. Then the host brings both of them the message `msg`.
What the observer sees before and after it. -/
private def brought (face : Face lim) (text : String) (msg : Login.Msg) : Result (LoginObserver × LoginObserver) := do
  let acts := key .tab ++ [.input (.native main (.text (.commit text)))] ++ key .home
  let some m := (← run face (fun _ => .refused) acts).getLast? | throw (.notFound "machine")
  let (n,out) ← History.advance (some Login.profile) (Login.program "ada" fun _ => .refused) m (.service main msg) .ordinary
  return (LoginObserver.look .step {} m,LoginObserver.look .step out n)

/-- An edit of the password that the host brings is right for one editor alone. So `Login.Fits` is needed. -/
private def foreign (face : Face lim) (msg : Login.Msg) : Result (Bool × Bool) := do
  let (a,b) := (← brought face "abc" msg,← brought face "xyz" msg)
  return (a.1 == b.1,a.2 == b.2)

/-! ## An edit of a field that has gone

`Login.latest` leaves it out, as the program does. A simpler definition took the last edit whatever its field was. -/

/-- The simpler definition: is the editor up to date after the last edit that waits? -/
private def simple (m : Machine) (w : WindowState Login.Msg lim) : Option Bool :=
  let last := (w.host.queue.items.toList ++ m.todo.flatMap (·.2.unread)).foldl (fun s p => match p.message with
    | .typed _ t => t
    | _ => s) m.state.model.secret
  w.host.route.editor.map fun ed => last.holds ed.input.buffer.text

/-- Two users have typed "abc" and "xyz" and went to the start. The second program has `known` instead. An edit of field 99
waits in both, with these texts. The first two answers say whether each definition finds the machines alike. The other two:
what the observer sees is equal now, and after the next turn. -/
private def late (face : Face lim) (known first second : String) : Result (Bool × Bool × Bool × Bool) := do
  let user (text : String) := run face (fun _ => .refused)
    (key .tab ++ [.input (.native main (.text (.commit text)))] ++ key .home)
  let wait (m : Machine) (text : String) : Machine :=
    {m with todo := [(main,.retry [{message := .typed 99 (.typed text)}])]}
  let some m := (← user "abc").getLast? | throw (.notFound "machine")
  let some n := (← user "xyz").getLast? | throw (.notFound "machine")
  let (m,n) := (wait m first,wait {n with state := {n.state with model := {n.state.model with secret := .typed known}}} second)
  let some v := m.state.windows[main]? | throw (.notFound "window")
  let some w := n.state.windows[main]? | throw (.notFound "window")
  let go (m : Machine) := History.proceed (some Login.profile) (Login.program "ada" fun _ => .refused) m .ordinary
  let ((m',a),(n',b)) := (go m,go n)
  return (simple m v == simple n w,Login.settled m v == Login.settled n w,
    LoginObserver.look .resume {} m == LoginObserver.look .resume {} n,
    LoginObserver.look .resume a m' == LoginObserver.look .resume b n')

/-! ## The pointer in the password field

Both users have typed three characters. Then they do the same with the pointer. -/

/-- The frame of the password field on the screen. -/
private def field (m : Machine) : Option Rect := do
  let w ← m.state.windows[main]?
  let root ← w.host.route.root
  let t ← (HitTarget.frontToBack root).find? fun t => t.handlers.secretInput.isSome
  return t.node.frame

/-- A place in the field: this many pixels from its left end, at half its height. -/
private def spot (r : Rect) (x : Nat) : Point := ⟨⟨r.x0.units + x*64⟩,⟨(r.y0.units + r.y1.units)/2⟩⟩

private def mouse (p : Point) (action : PointerAction) : RawEvent := .pointer {action,position := p}

/-- One press, a second and a third at the same place, one near the end of the field, a drag over the bullets and out of the field,
the wheel, a pinch, a press during unfinished text, the loss of the input while the button is held, and a press beside
the field. -/
private def gestures (r : Rect) : List RawEvent :=
  let click (x : Nat) := [mouse (spot r x) (.down 1),mouse (spot r x) (.up 1)]
  [mouse (spot r 12) .enter,mouse (spot r 14) .move] ++ click 14 ++ click 14 ++ click 14 ++ click 42 ++ click 22 ++
  [mouse (spot r 8) (.down 1),mouse (spot r 18) .move,mouse (spot r 26) .move,mouse ⟨⟨0⟩,⟨0⟩⟩ .move,
    mouse (spot r 120) .move,mouse (spot r 120) (.up 1)] ++
  [.scroll {position := spot r 14,delta := ⟨⟨0⟩,⟨640⟩⟩},
    .magnify {phase := .began,position := spot r 14},.magnify {phase := .ended,position := spot r 14}] ++
  [.text (.preedit "x" 1)] ++ click 14 ++ [.text .cancel] ++
  [mouse (spot r 8) (.down 1),mouse (spot r 22) .move,.window (.focus false),.window (.focus true)] ++ click 14 ++ click 100

private def letters (u : User) : List Act := key .tab ++ u.letters.flatMap fun (c,k,s) => type c k s

/-- The run. The field is as wide as its bullets, so its place is that after the last letter. -/
private def pointing (face : Face lim) (u : User) (more : List Act := []) : Result (List Machine) := do
  let some r := ((← run face (fun _ => .refused) (letters u ++ more)).getLast?).bind field | throw (.notFound "field")
  run face (fun _ => .refused) (letters u ++ more ++ (gestures r).map fun e => .input (.native main e))

/-- The anchor and the caret of the password, in every machine. -/
private def carets (ms : List Machine) : List (Option (Nat × Nat)) := ms.map fun m =>
  (Login.typing m main).map fun ed => (ed.input.buffer.anchor,ed.input.buffer.caret)

/-- The runs stay related and have the same carets. These go to several places, and some bullets are selected. -/
private def pointed (face : Face lim) (u v : User) : Result Bool := do
  let a ← pointing face u
  let b ← pointing face v
  let places := (carets a).filterMap id
  return a.length == b.length && (a.zip b).all (fun (m,n) => agree m n) && carets a == carets b &&
    (places.map (·.2)).eraseDups.length > 2 && places.any (fun (x,y) => x != y)

/-- One more character, and a press near the end of the field shows it. -/
private def longer (face : Face lim) (u v : User) : Result Bool := do
  let a ← pointing face u
  let b ← pointing face v (type 'q' 70)
  let places (ms : List Machine) := (carets ms).filterMap fun o => o.map (·.2)
  return (places a).all (· ≤ 3) && ((places b).drop 24).contains 4

/-! ## A group of events -/

/-- The route of the main window after the letters, and what a group of events makes of it. -/
private def grouped (face : Face lim) (u : User) (es : Rect → List RawEvent) :
    Result (Option (TextInput.Outline × Nat × Nat × List Error)) := do
  let some m := (← run face (fun _ => .refused) (letters u)).getLast? | throw (.notFound "machine")
  let some r := field m | throw (.notFound "field")
  let some w := m.state.windows[main]? | throw (.notFound "window")
  let out := Route.call (Host.routing (μ := Login.Msg) (lim := lim) {} []) w.host.route (.batch w.host.clock.now (es r))
  return out.state.editor.map fun ed => (ed.input.outline,out.emissions.length,out.events.length,out.errors)

/-- A press, a character, a drag, and the correction of a selection, all in one group. -/
private def group (c : Char) (second : String) (r : Rect) : List RawEvent :=
  [mouse (spot r 14) .enter,mouse (spot r 14) (.down 1),mouse (spot r 14) (.up 1),
    .key {physical := 71,logical := .character c,down := true},.text (.commit second),
    mouse (spot r 8) (.down 1),mouse (spot r 22) .move,mouse (spot r 22) (.up 1),
    .key {physical := 9,logical := .backspace,down := true}]

/-- Two groups whose events may take each other's place have the same effect. If one text has a character more, they have not. -/
private def together (face : Face lim) (u v : User) : Result (Bool × Bool) := do
  let a ← grouped face u (group 'q' "q")
  let b ← grouped face v (group 'w' "é")
  let c ← grouped face v (group 'w' "wé")
  return (a.isSome && a == b,a == c)

/-- The characters between these two that are not plain. -/
private def rough (first last : Nat) : List Nat :=
  (List.range' first (last+1-first)).filter fun n => !decide (PlainChar (Char.ofNat n))

/-! ## What `login_step_level` asks of a window

`login_step_run` proves it for every run in which the host brings no edit of the password. -/

/-- `Login.Current` for the messages that wait. -/
private def current (m : Login.Model) (h : Host.State Login.Msg lim) (more : List (Host.Pending Login.Msg)) : Bool :=
  (Login.ahead m h more).release (fun t => if t = "" then .accepted else .refused) == .accepted ||
    m.shown.phase == .signedOut && (h.route.editor.isNone || Login.number h.route == some m.shown.field)

/-- `Login.Arrives` -/
private def arrives (h : Host.State Login.Msg lim) (more : List (Host.Pending Login.Msg)) : Bool :=
  (h.queue.items.toList ++ more).all fun x => Commands.live h.route.session x.owner

/-- Both hold in each window of each machine of the run, with all that waits, and no window hears a subscription. The second
answer is the controls: the program is one field ahead of the screen, and a message belongs to a view that has gone. -/
private def asked (face : Face lim) (u : User) (answer : Login.Outcome) : Result (Bool × Bool) := do
  let a ← run face (fun _ => answer) u.acts
  let found := a.flatMap fun m => [main,session].filterMap fun o => m.state.windows[o]?.map fun w =>
    (m.state.model,w,m.todo.filter (·.1 == o) |>.flatMap (·.2.unread))
  let ahead (m : Login.Model) : Login.Model := {m with shown.field := m.shown.field + 1}
  return (found.all (fun (m,w,more) => current m w.host more && arrives w.host more && w.subscriptions.isEmpty),
    found.any (fun (m,w,more) => !current (ahead m) w.host more) &&
      found.any fun (_,w,more) => match w.host.route.editor with
        | some ed => !arrives w.host (more ++ [⟨.submit,some {ed.owner with birth := ed.owner.birth + 1},none⟩])
        | none => false)

/-- A screen reader presses each button of the first view. The message belongs to the button, it reaches the program, and one of
the buttons is the attempt that brings a new field. -/
private def assisted (face : Face lim) : Result Bool := do
  let some m := (← run face (fun _ => .refused) []).getLast? | throw (.notFound "machine")
  let some w := m.state.windows[main]? | throw (.notFound "window")
  let buttons := (w.accessibility.map (·.entries.filter fun e => e.id.kind == .button)).getD []
  let each ← buttons.mapM fun e => do
    let some own := Lifecycle.owner? w.host.route.session e.id | throw (.notFound "owner")
    let (t,_) ← Windows.accept m (.assist main ⟨own.birth,e,.activate⟩)
    let waits := t.todo.flatMap (·.2.unread)
    let next := (History.proceed (some Login.profile) (Login.program "ada" fun _ => .refused) t .ordinary).1
    return (waits.length == 1 && waits.all (·.owner == some own) && arrives w.host waits,next.state.model.shown.field)
  return each.length == 2 && each.all (·.1) && each.any (·.2 == 1)

/-- The user has typed a character and the window grows until it cannot be drawn. The program refuses an attempt, so it has a new
field, which cannot be drawn. Then the host itself may bring an edit of the new field. Is the view still current? The old view was
withdrawn, so no editor is behind the program. Without that (`withdrawn := false`) the program after the edit would meet the
window from before the attempt, with the old field and its editor. -/
private def brings (face : Face lim) (edit : Bool) (withdrawn : Bool := true) : Result (Option (Bool × Nat × Option Nat)) := do
  let grown := Act.input (.native main (.window (.resized ⟨⟨lim.side*64⟩,⟨lim.side*64⟩⟩)))
  let first := [.input (.scale main ⟨2,by decide⟩)] ++ key .tab ++ [.input (.native main (.text (.commit "a"))),grown]
  let some before := (← run face (fun _ => .refused) first).getLast? | throw (.notFound "machine")
  let some m := (← run face (fun _ => .refused) (first ++ [.input (.service main .submit)] ++
    if edit then [.input (.service main (.typed 1 (.typed "x")))] else [])).getLast? | throw (.notFound "machine")
  return (if withdrawn then m else before).state.windows[main]?.map fun w => (current m.state.model w.host (m.todo.flatMap (·.2.unread)),m.state.model.shown.field,
    if w.host.route.editor.isSome then Login.number w.host.route else none)

/-- Every machine of the run has what `login_step_publish` asks, and some have a password on the screen. -/
private def shows (face : Face lim) (u : User) : Result (Bool × Bool) := do
  let a ← run face (fun _ => .accepted) u.acts
  return (a.all fun m => (drawable m).1,a.any fun m => (drawable m).2)

/-- What `login_step_level` asks when an event may move the keyboard, and of the timers. Each native event is offered to the machine
that it meets in the run. The answers: no message waits in a window and the screen shows the text of the program
(`Login.Shown`), and no timer has an edit; how many of the events may move the keyboard; whether one meets a password that is
not empty and another text would be noticed. -/
private def moving (face : Face lim) (check : String → Login.Outcome) (acts : List Act) : Result (Bool × Nat × Bool) := do
  let mut fine := true
  let mut count := 0
  let mut full := false
  for n in [:acts.length] do
    let some (.input (.native o e)) := acts[n]? | continue
    let some m := (← run face check (acts.take n)).getLast? | throw (.notFound "machine")
    let (m,_) ← Windows.accept m (.native o e)
    let some w := m.state.windows[o]? | throw (.notFound "window")
    let texts := if w.host.route.behind then [] else (w.host.route.root.map texts).getD []
    let shown (text : String) := texts.all (· == text)
    let edits := w.host.commands.timers.entries.any fun t => match t.message with | .typed .. => true | _ => false
    fine := fine && w.host.queue.items.isEmpty && shown m.state.model.secret.fieldText && !edits
    let moves : Bool := match e with
      | .key k => Route.tab w.host.route k && k.composition == .plain
      | .text _ => false
      | _ => true
    if moves then
      count := count + 1
      full := full || texts.any (!·.isEmpty) && !shown (m.state.model.secret.fieldText ++ "a")
  return (fine,count,full)

/-- Tab, the pointer, and the loss of the keyboard and its return, after the letters. -/
private def shifting (face : Face lim) (u : User) : Result (List Act) := do
  let some r := ((← run face (fun _ => .refused) (letters u)).getLast?).bind field | throw (.notFound "field")
  return letters u ++ (key .tab ++ key .tab 9 {shift := true}) ++ (gestures r).map fun e => .input (.native main e)

/-- Runs in which the keyboard leaves the password field and comes back stay related and show the same. The last answer is
whether the field had no editor for a while and then one with a text. -/
private def shifted (face : Face lim) (u v : User) : Result (Bool × Bool) := do
  let a ← run face (fun _ => .refused) (← shifting face u)
  let b ← run face (fun _ => .refused) (← shifting face v)
  let texts := a.map fun m => (Login.typing m main).map fun ed => ed.input.buffer.text
  let left := (texts.dropWhile (fun t => !(t.any (!·.isEmpty)))).dropWhile (·.isSome)
  return (a.length == b.length && (a.zip b).all (fun (m,n) => agree m n) && carets a == carets b,
    left.any fun t => t.any (!·.isEmpty))

/-- The suite. -/
def suite : Suite where
  name := "app.login.relation"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "relation font" false
    let good (x : Result Bool) := x.toOption.getD false
    let x1 ← expect "two passwords of one shape stay related at every call" (good (pair face ada bob))
    let x2 ← expect "the runs have a history, a dead key and an attempt" (good (full face ada) && good (full face bob))
    let x3 ← expect "control: one more character is noticed" (good ((pair face ada eve).map (!·)))
    let x4 ← expect "control: a dead key without a result is noticed" (good ((pair face ada dan).map (!·)))
    let x5 ← expect "control: another answer is noticed" (good (answered face))
    let x6 ← expect "all printable ASCII characters are plain" (rough 32 126 == [])
    let x7 ← expect "control: line ends, accents and flags are not" ((rough 9 14).contains 10 && (rough 9 14).contains 13 &&
      rough 0x301 0x301 == [0x301] && rough 0x1f1e6 0x1f1e6 == [0x1f1e6])
    let x8 ← expect "one message for each turn: no picture before the text has arrived" (← patient 1 1024)
    let x9 ← expect "the same with a full queue" (← patient 2 2)
    let x10 ← expect "control: the same edit from the host is seen, because it suits one editor alone"
      ((foreign face (.typed 0 (.typed "abc"))).toOption == some (true,false))
    let x11 ← expect "an edit that suits neither and another message are not"
      ((foreign face (.typed 0 (.typed "qqq"))).toOption == some (true,true) &&
        (foreign face (.act .cancel)).toOption == some (true,true))
    let x12 ← expect "a late edit of an old field that suits one editor alone is no difference, and nobody sees one"
      ((late face "xyz" "abc" "abc").toOption == some (false,true,true,true))
    let x13 ← expect "a late edit that suits both does not hide that one program has another text, which is seen"
      ((late face "qqq" "abc" "xyz").toOption == some (true,false,true,false))
    let x14 ← expect "an editor is there only while a view has the keyboard"
      (good (allSeated face ada) && good (allSeated face bob))
    let x15 ← expect "the view with the keyboard edits one text, and the password field takes no tap"
      (good (allFielded face ada) && good (allFielded face bob))
    let x16 ← expect "a new view keeps the editor of the password in both runs or in neither" (good (keeps face ada bob))
    let x17 ← expect "control: with the view of the other user the editor is made anew and the caret moves"
      (good (swapped face ada bob))
    let x18 ← expect "presses, drags, the wheel and a pinch in the password field do the same in both runs"
      (good (pointed face ada bob))
    let x19 ← expect "control: one more character is seen by a press at the end of the field" (good (longer face ada bob))
    let x20 ← expect "a group of events does the same in both runs, and a longer text in it does not"
      ((together face ada bob).toOption == some (true,false))
    let x21 ← expect "the field with the keyboard is that of the program, and each waiting message still has its view"
      ([ada,bob].all fun u => [.accepted,.refused].all fun answer => (asked face u answer).toOption == some (true,true))
    let x22 ← expect "after a view that failed the old view does not tell whether a character is the old one"
      ((← aged 22 "xyz") == some (true,true))
    let x23 ← expect "control: with one byte more the view is made, and another length is noticed"
      ((← aged 23 "xyz") == some (true,false) && (← aged 22 "wxyz") == some (false,true))
    let x24 ← expect "an editor made while nothing can be drawn does not tell whether a character is the old one"
      (regrown face "b" == some (true,true,true))
    let x25 ← expect "control: another length is noticed, and with a picture there is no mark"
      (regrown face "bb" == some (false,true,true) && regrown face "b" false == some (true,false,false))
    let x26 ← expect "a message of a screen reader belongs to its button and reaches the program" (good (assisted face))
    let x27 ← expect "after an attempt that cannot be drawn an edit of the host meets no old field"
      ([true,false].all fun edit => (brings face edit).toOption == some (some (true,1,none)))
    let x28 ← expect "control: if the old view had stayed, it would be behind the program after that edit"
      ((brings face true false).toOption == some (some (false,1,some 0)) &&
        (brings face false false).toOption == some (some (true,1,some 0)))
    let x29 ← expect "a window that is up to date shows the private text of the program"
      ([ada,bob].all fun u => (shows face u).toOption == some (true,true))
    let x30 ← expect "a window that was opened again with an old view knows that it is old, and shows no difference"
      ((← reopened "xyz") == some (true,true,true))
    let x31 ← expect "control: another length is noticed there" ((← reopened "wxyz").map (·.1) == some false)
    let x32 ← expect "an event that may move the keyboard meets the text of the program on the screen, and no timer has an edit"
      ([ada,bob].all fun u => match (do moving face (fun _ => .refused) (← shifting face u)) with
        | .ok (fine,count,full) => fine && count > 8 && full
        | .error _ => false)
    let x33 ← expect "the keyboard leaves the password field and comes back in both runs" ((shifted face ada bob).toOption == some (true,true))
    let x34 ← expect "control: one more character is noticed there" ((shifted face ada
      {bob with letters := bob.letters ++ [('q',70,false)]}).toOption.map (·.1) == some false)
    return x32+x33+x34+x29+x30+x31+x26+x27+x28+x21+x1+x2+x3+x4+x5+x6+x7+x8+x9+x10+x11+x12+x13+x14+x15+x16+x17+x18+x19+x20+x22+x23+x24+x25

end Tests.App.LoginRelation
