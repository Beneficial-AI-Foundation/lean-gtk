import LeanGtk.App.LoginRelation
import Tests.Kit.Suite

/-! # Two runs of the sign-in program stay related (Plan.md §4.9 X-6, review/PLAN.md §4b)

That a turn keeps `Login.Related` is not proved yet. Here two passwords go through real runs, and after every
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

/-- The characters between these two that are not plain. -/
private def rough (first last : Nat) : List Nat :=
  (List.range' first (last+1-first)).filter fun n => !decide (PlainChar (Char.ofNat n))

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
    return x1+x2+x3+x4+x5+x6+x7

end Tests.App.LoginRelation
