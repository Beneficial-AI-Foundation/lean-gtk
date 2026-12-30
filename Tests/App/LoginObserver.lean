import LeanGtk.App.LoginObserver
import LeanGtk.App.Login
import Tests.Kit.Suite

/-! # The observer of a sign-in program notices leaks (Plan.md §4.9 X-6, review/PLAN.md §4a)

Every run here is made with the calls of `Windows.History.Run`, and every call becomes an entry. The first
check compares two visits to the sign-in program with other passwords of the same shape. The others are
the controls: programs that leak on purpose, each through one channel. Each of them has to be noticed in
the field of the observer that belongs to its channel. -/

namespace Tests.App.LoginObserver
open LeanGtk LeanGtk.Windows

private def lim : Limits := {Limits.default with paragraphBytes := 128, secretLength := 16, secretCharacterBytes := 8}
private abbrev Owner := WindowRoster.Owner
private def main : Owner := ⟨.main,1⟩
private def session : Owner := ⟨Login.statusKey,1⟩
private def ctrl : Modifiers := {control := true}

section
variable {σ μ : Type}

private abbrev Entry (σ μ : Type) := History.Entry σ μ Empty Unit lim
private abbrev Input (μ : Type) := Windows.Input μ Unit

/-- What the host does. -/
private inductive Act (μ : Type) where
  | input (i : Input μ)
  /-- The clipboard answers the open request with this text. -/
  | paste (text : String)

/-- The entries of a run: each act, and the turns that follow it. -/
private def run (p : Program σ μ Empty Unit) (face : Face lim) (acts : List (Act μ)) : Result (List (Entry σ μ)) := do
  let cfg : Runtime.Config μ lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,220⟩},target := {w := 280,h := 220}}
  let (m,out) ← History.launch (some Login.profile) p cfg .ordinary true
  let mut m := m
  let mut entries : List (Entry σ μ) := [⟨none,.start out,m⟩]
  for act in none :: acts.map some do
    match act with
    | none => pure ()
    | some (.input i) =>
      match History.advance (some Login.profile) p m i .ordinary with
      | .ok (next,out) =>
        entries := entries ++ [⟨some m,.step i out,next⟩]
        m := next
      | .error e => entries := entries ++ [⟨some m,.rejected (.input i e),m⟩]
    | some (.paste text) =>
      let some (o,_) := m.clipboard | throw (.notFound "open paste")
      let next ← m.completePaste o (some text)
      entries := entries ++ [⟨some m,.host (.paste o (some text)),next⟩]
      m := next
    for _ in [:50] do
      if !m.busy then break
      let (next,out) := History.proceed (some Login.profile) p m .ordinary
      entries := entries ++ [⟨some m,.resume out,next⟩]
      m := next
  return entries

private def key (l : LogicalKey) (modifiers : Modifiers := {}) : List (Act μ) :=
  [true,false].map fun down => .input (.native main (.key {physical := 9,logical := l,down,modifiers}))
private def type (text : String) : List (Act μ) := [.input (.native main (.text (.commit text)))]

private def seen (p : Program σ μ Empty Unit) (face : Face lim) (acts : List (Act μ)) :
    Result (List LoginObserver) := do
  return (← run p face acts).map LoginObserver.observe
end

private def verdict (x : Result Bool) : Bool := x.toOption.getD false

/-- Type, paste, correct, try a text that is too long, sign in, sign out in the second window, answer a paste that
nobody asked for, and close. The check accepts everything. -/
private def visit (face : Face lim) (first second long : String) : Result (List LoginObserver) := do
  let enter := key .tab ++ key .enter
  seen (Login.program "ada" fun _ => .accepted) face <|
    key .tab ++ type first ++ key (.character 'v') ctrl ++ [.paste second] ++ key .left ++ key .delete ++
    key (.character 'z') ctrl ++ type long ++ key (.character 'v') ctrl ++ [.paste long] ++ enter ++ key .tab ++ key .enter ++
    [.input (.pasted main 77 second),.input (.clock 1000000000),.input (.native main (.window .closeRequested)),
      .input (.native session (.window .closeRequested)),.input (.native session (.window .closeRequested))]

private def related (face : Face lim) : Bool := verdict do
  let many (c : String) := String.join (List.replicate 20 c)
  let a ← visit face "abc" "de" (many "x")
  let b ← visit face "e\u0301 🔒" "a." (many "🔒")
  return a == b && a != (← visit face "abc" "d" (many "x")) &&
    -- The visit is no trivial one: it has a paste, two refusals, a refused call and an end.
    a.any (·.slot.any fun x => x.2 matches .fieldPaste _) && a.any (·.frames.any (·.title == "Signed in")) &&
    (a.flatMap (·.errors)).count .secretRefused == 2 && a.all (·.failures.isEmpty) &&
    a.any (·.call matches .rejected (some _)) && a.any (·.exit.isSome)

/-! ## Programs that leak -/

/-- A password field, and a scene and commands that may look at the password. -/
private def leaky (scene : String → Scene String) (command : String → List (Cmd String Empty) := fun _ => []) :
    Program String String Empty Unit where
  init := ("",[])
  update s _ := (s,command s)
  scene := scene

private def field (s : String) : Scene String := Window "Field" (SecureField "Password" ⟨s,id⟩)
private def bad (s : String) : Bool := s.contains 'a'

/-- Whether two passwords of the same shape look different in this field of the observer, and so in the
whole. -/
private def parted {α : Type} [BEq α] (p : Program String String Empty Unit) (part : LoginObserver → α) (face : Face lim)
    (more : List (Act String) := []) : Bool := verdict do
  let x ← seen p face (key .tab ++ type "abc" ++ more)
  let y ← seen p face (key .tab ++ type "xbc" ++ more)
  return x.map part != y.map part && x != y

private def honest (face : Face lim) : Bool := verdict do
  let x ← seen (leaky field) face (key .tab ++ type "abc")
  return x == (← seen (leaky field) face (key .tab ++ type "xbc")) && x.any (·.processed == 1)

private def title (face : Face lim) : Bool :=
  parted (leaky fun s => Window (if bad s then "Field A" else "Field B") (SecureField "Password" ⟨s,id⟩))
    (fun o => o.frames.map (·.title)) face

/-- One password makes a view that cannot be shown. -/
private def error (face : Face lim) : Bool :=
  let p := leaky fun s => Window "Field" (VStack do
    SecureField "Password" ⟨s,id⟩
    Text (if bad s then String.ofList (List.replicate 200 'x') else "ok"))
  parted p (·.errors) face && parted p (·.failures) face

/-- Both errors are of the same kind and number, and only what they say is different. -/
private def message (face : Face lim) : Bool :=
  let p := leaky fun s => Window "Field" (VStack do
    SecureField "Password" ⟨s,id⟩
    Text (if s == "" then "ok" else String.ofList (List.replicate (if bad s then 200 else 201) 'x')))
  parted p (·.errors) face && !parted p (·.errors.length) face

private def scheduled (face : Face lim) : Bool :=
  let p := leaky field fun s => if s == "" then [] else [.after (if bad s then 1000 else 2000) s]
  parted p (·.records) face && parted p (·.plan) face

/-- The timer fires twice as often for one password, so the program takes more messages. -/
private def count (face : Face lim) : Bool :=
  let p : Program String String Empty Unit := {leaky field with
    update := fun msg s => (if msg == "tick" then s else msg,[])
    subscriptions := fun s => if s == "" then [] else .every 10000000 "tick" :: if bad s then [.every 10000000 "tick"] else []}
  parted p (·.processed) face [.input (.clock 10000000),.input (.clock 20000000)]

private def mirror (face : Face lim) : Bool :=
  let p := leaky fun s => (field s).addWindow (.named "other") "Other" (Text s!"[{s}]")
  parted p (·.frames) face && parted p (·.trees) face && !parted p (·.frames.length) face

/-- One password opens a window. -/
private def opened (face : Face lim) : Bool :=
  parted (leaky fun s => if bad s then (field s).addWindow (.named "other") "Other" (Text "other") else field s) (·.added) face

/-- One password ends the program. The later input is then a refused call. -/
private def ended (face : Face lim) : Bool :=
  let p := leaky field fun s => if bad s then [.quit] else []
  parted p (·.exit) face && parted p (·.call) face (type "q")

/-- A request that the profile refuses is visible, and so is the class of one. -/
private def denied (face : Face lim) : Bool :=
  parted (leaky field fun s => if bad s then [.announce s] else []) (·.records) face

/-- The observer, with one control for each channel. -/
def suite : Suite where
  name := "app.login.observer"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "observer font" false
    let x1 ← expect "two visits with secrets of the same shape look the same" (related face)
    let x2 ← expect "a field that does not leak" (honest face)
    let x3 ← expect "planted: the title" (title face)
    let x4 ← expect "planted: an error" (error face)
    let x5 ← expect "planted: what an error says" (message face)
    let x6 ← expect "planted: a scheduled action" (scheduled face)
    let x7 ← expect "planted: the number of messages" (count face)
    let x8 ← expect "planted: a second window with the secret" (mirror face)
    let x9 ← expect "planted: a window opens" (opened face)
    let x10 ← expect "planted: the program ends" (ended face)
    let x11 ← expect "planted: a refused request" (denied face)
    return x1+x2+x3+x4+x5+x6+x7+x8+x9+x10+x11

end Tests.App.LoginObserver
