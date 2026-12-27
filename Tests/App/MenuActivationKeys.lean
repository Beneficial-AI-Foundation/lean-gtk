import LeanGtk.App.MenuCommands
import LeanGtk.Backend.Headless
import LeanGtk.A11y.Actions
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # `Command.activated` in the window (Plan.md §4.11 C-1, §4.6 H-7, docs/requests-plan.md §5.8)

One declaration of "Open" asks for the file dialog of the system. The checks choose it by its shortcut,
by its row in a menu bar and in a context menu, with the mouse and with keys, and look at the token and
at what the host is asked to do. -/

namespace Tests.App.MenuActivationKeys
open LeanGtk

private def lim : Limits := .default

private inductive Msg where
  | said (what : String)
  | ask (token : UserActivation)
  | menu (key : Option String)
  | seen (token : UserActivation)
  | typed (text : String)
  | late
  deriving DecidableEq

private structure Model where
  /-- What the commands sent, without the messages about the menu and the observer's. -/
  log : List Msg := []
  /-- The token of the last action, as `Sub.activated` tells it. -/
  last : Option UserActivation := none
  /-- The first token that a command got. -/
  kept : Option UserActivation := none
  menu : Option String := none
  on : Bool := true
  /-- What a text field in place of the menu bar holds. -/
  field : Option String := none

private def control (c : Char) : Option Shortcut.Chord := some {key := .character c,control := true}

private def cmds : List (MenuCommands.Command Model Msg) := [
  {group := "File",key := "open",title := "Open",message := .said "open",activated := some .ask,
   shortcut := control 'o',enabled := (·.on)},
  {group := "File",key := "save",title := "Save",message := .said "save",shortcut := control 's'},
  {group := "Edit",key := "open",title := "Again",message := .said "again",activated := some .ask,
   shortcut := control 'r',allowRepeat := true},
  {group := "Edit",key := "late",title := "Late",message := .late,shortcut := control 'l'}]

private def table (m : Model) : MenuCommands.Table Msg := MenuCommands.build m cmds

private def dialog (t : UserActivation) : Cmd Msg Empty :=
  .openDialog t {id := 5,mode := .openFile,title := "Open"}

private abbrev P := Program Model Msg Empty Unit
private abbrev M := Headless.Machine Model Msg Empty lim
private abbrev Cfg := Runtime.Config Msg lim

private def update (msg : Msg) (m : Model) : Model × List (Cmd Msg Empty) :=
  match msg with
  | .said _ => ({m with log := m.log ++ [msg]},[])
  | .ask t => ({m with log := m.log ++ [msg],kept := m.kept <|> some t},[dialog t])
  | .menu key => ({m with menu := key},[])
  | .seen t => ({m with last := some t},[])
  | .typed text => ({m with field := some text},[])
  | .late => (m,m.kept.toList.map dialog)

private def screen : Size := ⟨Len.ofPx 240,Len.ofPx 200⟩

private def layers (m : Model) : Array (Layer Msg) :=
  let anchor := fun (_ : String) => some (⟨0,0,Len.ofPx 60,Len.ofPx 28⟩ : Rect)
  let at' : Rect := ⟨Len.ofPx 20,Len.ofPx 60,Len.ofPx 21,Len.ofPx 61⟩
  let size : Size := ⟨Len.ofPx 160,Len.ofPx 110⟩
  if m.menu == some "context" then #[ContextMenu "context" "Page" at' size ((table m).items fun _ => true)]
  else if m.menu == some "foreign" then
    -- Rows of a table that is not in force, and one that belongs to none.
    #[ContextMenu "foreign" "Page" at' size ((MenuCommands.build m (cmds.drop 2)).items (fun _ => true) ++
      [⟨"hand","Hand",.said "hand",true,none⟩])]
  else (MenuBar.popup m.menu (table m).groups anchor size).toArray

private def program (first : Model := {})
    (subs : Model → List (LeanGtk.Sub Msg) := fun m => [(table m).subscription]) : P where
  init := (first,[])
  update
  scene m := Window "Board" (Layer.stack screen
    (match m.field with
      | some text => TextField "Name" ⟨text,Msg.typed⟩
      | none => MenuBar ⟨m.menu,Msg.menu⟩ (table m).groups) (layers m))
  subscriptions m := .activated (fun _ => Msg.seen) :: subs m

private def send (p : P) (m : M) (es : List RawEvent) : Option M :=
  es.foldlM (fun m e => (Headless.send p m (.native e)).toOption) m

private def key (logical : LogicalKey) (control := false) («repeat» := false) : RawEvent :=
  .key {physical := 38,logical,down := true,«repeat»,modifiers := {control}}

private def row? (m : M) (title : String) : Option (HitTarget Msg lim) := do
  let root ← m.state.host.route.root
  (HitTarget.frontToBack root).find? fun t =>
    let props := t.node.source.props
    t.node.source.kind == .button && (props.accessibilityLabel == some title || props.label == title)

private def click (p : P) (m : M) (title : String) : Option M := do
  let f := (← row? m title).node.frame
  let position : Point := ⟨⟨(f.x0.units+f.x1.units)/2⟩,⟨(f.y0.units+f.y1.units)/2⟩⟩
  send p m [.pointer {action := .move,position},.pointer {action := .down 1,position},
    .pointer {action := .up 1,position}]

-- Move the focus to a row with Tab, then press a key on it.
private def press (p : P) (m : M) (title : String) (logical : LogicalKey) : Option M := do
  let id := (← row? m title).id
  let mut m := m
  for _ in [:12] do
    if m.state.host.route.focus == some id then return ← send p m [key logical]
    m ← send p m [key .tab]
  none

-- The dialogs that the last input asked the host for, and the refusals.
private def asked (m : M) : List UserActivation × Nat :=
  let outs := m.steps.toList.map (·.output)
  (outs.flatMap fun o => o.records.filterMap fun r => match r.request with
    | .privileged t (.openDialog _) => some t
    | _ => none,
   (outs.flatMap HostOutput.refusals).length)

-- "Open" was chosen once, with the token of the last action, and the host was asked for one dialog.
private def opened (m : Option M) : Bool :=
  match m with
  | none => false
  | some m => match m.state.model.last with
    | none => false
    | some t => m.state.model.log == [.ask t] && asked m == ([t],0) &&
        t.serial + 1 == m.state.host.route.activation.issued

private def said (m : Option M) (what : List String) : Bool :=
  m.any fun m => m.state.model.log == what.map Msg.said && asked m == ([],0)

private def start (cfg : Cfg) (p : P) : Option M := (Headless.start p cfg).toOption

/-- The shortcut, with the table from the subscription and from the configuration of the host. -/
private def shortcuts (cfg : Cfg) : Bool :=
  let p := program
  let fixed := program (subs := fun _ => [])
  let installed := {cfg with host.routing := (table {}).install cfg.host.routing}
  opened (do send p (← start cfg p) [key (.character 'o') true]) &&
  opened (do send fixed (← start installed fixed) [key (.character 'o') true]) &&
  -- The chord of a command that is not in force is a plain key.
  said (do send fixed (← start cfg fixed) [key (.character 'o') true]) [] &&
  -- Another window's table.
  (let p := program (subs := fun m => [.inWindow (.named "about") (table m).subscription])
   said (do send p (← start cfg p) [key (.character 'o') true]) []) &&
  (let p := program (subs := fun m => [.inWindow .main (table m).subscription])
   opened (do send p (← start cfg p) [key (.character 'o') true]))

/-- A text field that has the focus takes letters, but not the chord of a command. -/
private def typing (cfg : Cfg) : Bool :=
  let p := program {field := some ""}
  let ready := do
    let m ← send p (← start cfg p) [key .tab]
    guard m.state.host.route.focus.isSome
    let m ← send p m [.text (.commit "a")]
    guard (m.state.model.field == some "a")
    return m
  let same (m : Option M) := m.any (·.state.model.field == some "a")
  let o := do send p (← ready) [key (.character 'o') true]
  let s := do send p (← ready) [key (.character 's') true]
  opened o && same o && said s ["save"] && same s

/-- Rows of a menu bar and of a context menu, with the mouse, Enter and Space. -/
private def rows (cfg : Cfg) : Bool :=
  [(some "File","Open"),(some "Edit","Again"),(some "context","Open"),(some "context","Again")].all
    fun (menu,title) =>
      let p := program {menu}
      opened (do click p (← start cfg p) title) &&
      opened (do press p (← start cfg p) title .enter) &&
      opened (do press p (← start cfg p) title .space)

/-- The heading opens the menu with the mouse, and the row is chosen in it. -/
private def bar (cfg : Cfg) : Bool :=
  opened do
    let m ← click program (← start cfg program) "File"
    click program m "Open"

/-- Without `activated`, and for a row that is not in the table in force, the ordinary message is sent. -/
private def ordinary (cfg : Cfg) : Bool :=
  let p := program {menu := some "File"}
  let foreign := program {menu := some "foreign"}
  said (do send p (← start cfg p) [key (.character 's') true]) ["save"] &&
  said (do click p (← start cfg p) "Save") ["save"] &&
  said (do press p (← start cfg p) "Save" .enter) ["save"] &&
  said (do click foreign (← start cfg foreign) "Again") ["again"] &&
  said (do click foreign (← start cfg foreign) "Hand") ["hand"]

/-- A disabled command does nothing at all, however it is chosen. -/
private def disabled (cfg : Cfg) : Bool :=
  let p := program {menu := some "File",on := false}
  said (do send p (← start cfg p) [key (.character 'o') true]) [] &&
  said (do click p (← start cfg p) "Open") [] &&
  (do press p (← start cfg p) "Open" .enter).isNone

/-- A repeat is no action of the user, and neither is a press by an accessibility client. -/
private def tokenless (cfg : Cfg) : Bool :=
  said (do send program (← start cfg program) [key (.character 'r') true true]) ["again"] &&
  (do
    let m ← start cfg (program {menu := some "File"})
    let root ← m.state.host.route.root
    (A11y.perform root (← row? m "Open").id .activate m.state.accessibilityPolicy).toOption) ==
      some (.message (.said "open"))

/-- The token lasts as long as any other. At the end of the window it is accepted, one nanosecond later
it is refused. The command that uses it again is a user action of its own, which does not help. -/
private def expires (cfg : Cfg) : Bool :=
  let after (wait : Nat) := do
    let m ← start cfg program
    let m ← (Headless.send program m (.clock 100)).toOption
    let m ← send program m [key (.character 'o') true]
    let first ← m.state.model.kept
    let m ← (Headless.send program m (.clock (100+wait))).toOption
    let m ← send program m [key (.character 'l') true]
    guard (m.state.model.last != some first)
    return ((asked m).1 == [first],(asked m).2)
  after lim.activationWindow == some (true,0) && after (lim.activationWindow+1) == some (false,1)

/-- `Shortcut.Table` and rows with the same key in two groups: the index, group and key all count. -/
private def references : Bool := Id.run do
  let t := table {}
  let set := t.commands
  let refs := (t.items fun _ => true).filterMap (·.origin.command)
  return refs.map (·.index) == [0,1,2,3] &&
    refs.map (fun r => (set.activated.find r).isSome) == [true,false,true,false] &&
    (refs.all fun r => (set.activated.find {r with index := r.index+1}).isNone &&
      (set.activated.find {r with group := "Other"}).isNone) &&
    set.shortcuts.bindings.length == set.activated.keys.length

/-- One declaration for the shortcut and the menus of the window (issue #26). -/
def suite : Suite where
  name := "app.menuActivationKeys"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "menu activation font" false
    let cfg : Cfg := {
      context := {fonts := .single face,constraints := .tight screen}
      target := {w := 240,h := 200}}
    let a ← expect "a shortcut opens the dialog with the token of its key" (shortcuts cfg)
    let b ← expect "a menu row opens it with the mouse, Enter and Space" (rows cfg)
    let c ← expect "heading, then row" (bar cfg)
    let d ← expect "without activated the ordinary message" (ordinary cfg)
    let e ← expect "a disabled command does nothing" (disabled cfg)
    let f ← expect "no token for a repeat and an accessibility action" (tokenless cfg)
    let g ← expect "an expired token is refused" (expires cfg)
    let h ← expect "a row refers to one command of one table" references
    let i ← expect "a shortcut in a text field" (typing cfg)
    return a+b+c+d+e+f+g+h+i

end Tests.App.MenuActivationKeys
