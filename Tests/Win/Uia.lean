import LeanGtk.Backend.Win.Loop
import LeanGtk.View.Primitives
import LeanGtk.Widgets.SecureField
import Tests.Win.Event

/-! # Accessibility in the Win32 loop (Plan.md §4.9 X-1, X-6, X-8; docs/windows.md)

Records, and whole runs with a stand-in for the shim that keeps the tree and asks for actions.
-/

namespace Tests.Win.Uia
open LeanGtk LeanGtk.Win LeanGtk.Win.Loop LeanGtk.Mac

private def lim := Limits.default
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 5000000000

private def records : Bool :=
  let is (code : UInt32) (n : Win.Uia.Notice) := (Win.Uia.notice? (Event.record 20 code)).toOption == some (some n)
  is 1 .asked && is 2 .request && (Win.Uia.notice? (Event.record 19 1)).toOption == some none &&
  [Event.record 20, Event.record 20 3, Event.record 20 1 (x := 1), Event.record 20 1 (flags := 1),
    Event.record 20 1 (rep := 1), Event.record 20 1 (lines := 1), Event.record 20 1 (text := [0x61]),
    (Event.record 20 1).push 0].all fun b => !(Win.Uia.notice? b).isOk

private structure Model where
  presses : Nat := 0
  name : String := ""
  pin : String := "1234"
  deriving BEq, Repr

private inductive Msg where
  | press
  | name (s : String)
  | pin (s : String)
  | quit

/-- A tree that the stand-in got: its number, and the handle, name and value of every view. -/
private abbrev Tree := UInt64 × List (UInt64 × String × String)

/-- What happens next in the window. -/
private inductive Input where
  | record (b : ByteArray)
  /-- A screen reader acts on the view with this name, in the tree that came so many before the last. -/
  | act (name : String) (action : A11y.Action) (ago : Nat := 0)
  /-- Two actions for one tree, before the loop looks. -/
  | both (name : String) (first second : A11y.Action)
  /-- A request that is no request. -/
  | noise

private structure Shim where
  now : Nat := epoch
  input : List Input
  trees : List Tree := []
  requests : List ByteArray := []

private def handle (row : ByteArray) : UInt64 :=
  (List.range 8).foldr (fun i n => n * 256 + (row[i]?.getD 0).toUInt64) 0

private def ops : Ops (StateM Shim) Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  configure _ := pure ()
  closeWindow := pure ()
  next ns := do
    let s ← get
    match s.input with
    | .record b :: rest => set { s with input := rest }; return some b
    | .noise :: rest =>
      set { s with input := rest, requests := s.requests ++ [ByteArray.mk #[1, 2, 3]] }
      return some (Event.record 20 2)
    | .act name action ago :: rest =>
      let request : Option ByteArray := do
        let (revision, rows) ← s.trees.reverse[ago]?
        let (h, _) ← rows.find? (·.2.1 == name)
        (Ax.Request.encode ⟨revision, h, action⟩ lim).toOption
      set { s with input := rest, requests := s.requests ++ request.toList }
      return some (Event.record 20 2)
    | .both name first second :: rest =>
      let request (action : A11y.Action) : Option ByteArray := do
        let (revision, rows) ← s.trees.getLast?
        let (h, _) ← rows.find? (·.2.1 == name)
        (Ax.Request.encode ⟨revision, h, action⟩ lim).toOption
      set { s with input := rest, requests := s.requests ++ (request first).toList ++ (request second).toList }
      return some (Event.record 20 2)
    | [] => set { s with now := s.now + min ns.toNat 1000000000 }; return none
  present _ _ _ _ := pure ()
  readback _ _ := pure .empty
  copy _ _ := pure false
  paste _ := pure none
  files _ := pure none
  dialog _ _ _ := pure ()
  chosen := pure none
  appearance := pure .empty
  ime _ := pure ()
  publish revision rows := modify fun s =>
    { s with trees := s.trees ++ [(revision, rows.toList.map fun (r, name, value) => (handle r, name, value))] }
  request := do
    let s ← get
    set { s with requests := s.requests.drop 1 }
    return s.requests.head?
  jobs := { effect := fun _ => pure none, launch := fun _ => pure 0, check := fun _ => pure none
            cancel := fun _ => pure () }

/-- The model at the end, all trees, and the statistics. -/
private def runs (fonts : LayoutFonts lim) (input : List Input) (label : String := "Go")
    (motion : Bool := false) (once : Bool := false) :
    Option (Model × List Tree × Stats) := Id.run do
  let p : Program Model Msg Nat Nat := {
    init := ({}, [.after 2000000000 .quit])
    scene := fun m => Window "Client" (VStack do
      if !once || m.presses == 0 then Button label Msg.press
      Text (toString m.presses)
      TextField "Name" ⟨m.name, Msg.name⟩
      SecureField "Pin" ⟨m.pin, Msg.pin⟩)
    update := fun
      | .press, m => ({ m with presses := m.presses + 1 }, [])
      | .name s, m => ({ m with name := s }, [])
      | .pin s, m => ({ m with pin := s }, [])
      | .quit, m => (m, [.quit]) }
  let cfg : Config Msg lim := { backend := { fonts, controlMotion := motion }, size := ⟨240, 200⟩ }
  let .ok first := (start p cfg : Result (State Model Msg Nat Nat Nat lim)) | return none
  let mut s := first
  let mut shim : Shim := { input := .record (Event.record 1 (x := 240) (y := 200) (dpi := 96)) :: input }
  for _ in [:2000] do
    let (turn, next) := (perform ops s).run shim
    shim := next
    match turn with
    | .error _ => return none
    | .ok (.inl stats) => return ((s.backend?).map (·.runtime.model)).map (·, shim.trees, stats)
    | .ok (.inr t) => s := t
  return none

private def run (fonts : LayoutFonts lim) (input : List Input) : Option (Model × List Tree × Nat) :=
  (runs fonts input).map fun (m, trees, stats) => (m, trees, stats.refused)

private def ask : Input := .record (Event.record 20 1)
private def value (t : Tree) (name : String) : Option String := (t.2.find? (·.2.1 == name)).map (·.2.2)

private def trees (fonts : LayoutFonts lim) : Bool :=
  match run fonts [.record (Event.record 2)], run fonts [ask, ask],
      run fonts [ask, .act "Go" .activate, .act "Name" (.setValue "Ada")] with
  | some (_, none', 0), some (_, once, 0), some (m, all, 0) =>
    -- Nobody asked, no tree. Two questions, one tree. At the end it is taken away.
    none' == [] && once.map (fun t => !t.2.isEmpty) == [true, false] &&
    m == { presses := 1, name := "Ada" } &&
    -- Every picture has its tree, with growing numbers and the same handles.
    (all.map (·.1)).Pairwise (· < ·) && (all.dropLast.map fun t => (t.2.find? (·.2.1 == "Go")).map (·.1)).eraseDups.length == 1 &&
    (all.dropLast.getLast?.bind (value · "Name")) == some "Ada" &&
    -- The secret is masked in all of them.
    all.dropLast.all (fun t => value t "Pin" == some "••••") && all.all (fun t => t.2.all (·.2.2 != "1234"))
  | _, _, _ => false

private def actions (fonts : LayoutFonts lim) : Bool :=
  -- A request for an older tree reaches the same view. Windows sends the focus and the press together.
  (run fonts [ask, .act "Go" .activate, .act "Go" .activate 1]).map (fun r => (r.1, r.2.2)) ==
    some ({ presses := 2 }, 0) &&
  [false, true].all (fun motion => (runs fonts [ask, .both "Go" .focus .activate, .both "Name" .focus (.setValue "Ada")]
    (motion := motion)).map (fun r => (r.1, r.2.2.refused)) == some ({ presses := 1, name := "Ada" }, 0)) &&
  -- One whose view is gone does nothing and is no error. The button leaves after the first press.
  (runs fonts [ask, .act "Go" .activate, .act "Go" .activate 1] (once := true)).map (fun r => (r.1, r.2.2.refused)) ==
    some ({ presses := 1 }, 0) &&
  -- The focus moves, and then a key goes to the new place.
  (run fonts [.record (Event.record 2), ask, .act "Name" .focus,
    .record (Event.record 14 30 (virtual := 65) (text := [0x61]))]).map (·.1) == some { name := "a" } &&
  -- What is not offered is refused, and the program goes on: a secret is not set, and noise is not read.
  (run fonts [ask, .act "Pin" (.setValue "9"), .noise, .act "Go" .activate]).map (fun r => (r.1, r.2.2)) ==
    some ({ presses := 1 }, 2) &&
  -- A name that no tree can hold: there is none, the reason is kept, and the program goes on.
  (match runs fonts [.record (Event.record 2), ask, .record (Event.record 14 15 (virtual := 9)),
      .record (Event.record 15 15 (virtual := 9))] "G\x00o" with
    | some (_, [], stats) => stats.treeless.isSome && stats.refused == 0
    | _ => false) &&
  ((runs fonts [ask]).map (·.2.2.treeless)) == some none &&
  -- A request without a tree.
  (run fonts [.noise]).map (·.2.2) == some 1 && (run fonts [.record (Event.record 20 3)]).isNone

def suite : Suite where
  name := "win.uia"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "font" false
    let a ← expect "records" records
    let b ← expect "a tree for every picture, once asked for" (trees (.single face))
    let c ← expect "actions, late ones, and refused ones" (actions (.single face))
    return a + b + c

end Tests.Win.Uia
