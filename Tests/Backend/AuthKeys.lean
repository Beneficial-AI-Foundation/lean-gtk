import LeanGtk.Backend.Authentication.Hold
import Tests.Kit.Suite

/-! # Keys around a password prompt (Plan.md §4.11 C-1, C-5, review/PLAN.md §5, row 5c.after)

A script is a list of acts, each at a time in milliseconds after a large start. `heard` gives what the program gets,
as one word for each event. Every script in which something is dropped stands beside one in which the same thing passes.
`scripts/test-authentication.sh` does the main cases with the driver, and `scripts/test-auth.sh --shell` with GNOME Shell. -/

namespace Tests.Backend.AuthKeys
open LeanGtk LeanGtk.Authentication

-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 71000000000
@[noinline] private def ms (n : Nat) : Nat := epoch + n * 1000000

private inductive Act where
  | ask (id : Nat)
  | told (id : Nat)
  /-- Nothing is left to read, and this many nanoseconds more. -/
  | idle (extra : Nat := 0)
  | press (code : UInt32) (again : Bool := false)
  | release (code : UInt32)
  | text (e : TextEvent)
  | focus (on : Bool)
  | click
  | move
  | unclick
  | wheel
  | close

private def key (code : UInt32) (down again : Bool) : RawEvent :=
  .key {physical := code,logical := .character 'a',down,«repeat» := again}
private def pointer (action : PointerAction) : RawEvent := .pointer {action,position := ⟨0,0⟩}

private def Act.input (t : Nat) : Act → Hold.Input
  | .ask id => .asked [id] (ms t)
  | .told id => .answered id (ms t)
  | .idle extra => .rest (ms t + extra)
  | .press code again => .event (ms t) (key code true again)
  | .release code => .event (ms t) (key code false false)
  | .text e => .event (ms t) (.text e)
  | .focus on => .event (ms t) (.window (.focus on))
  | .click => .event (ms t) (pointer (.down 1))
  | .move => .event (ms t) (pointer .move)
  | .unclick => .event (ms t) (pointer (.up 1))
  | .wheel => .event (ms t) (.scroll {position := ⟨0,0⟩,delta := ⟨0,48⟩})
  | .close => .event (ms t) (.window .closeRequested)

private def word : RawEvent → String
  | .key k => s!"{if k.repeat then "=" else if k.down then "+" else "-"}{k.physical}"
  | .text (.commit s) => s
  | .text (.preedit s _) => s!"({s})"
  | .text _ => "text"
  | .window (.focus on) => if on then "in" else "out"
  | .window _ => "close"
  | .pointer p => match p.action with | .down _ => "click" | .up _ => "unclick" | _ => "move"
  | _ => "wheel"

private def play (lim : Limits) (script : List (Nat × Act)) (first : Hold := .start false) : Hold × String :=
  let (s,out) := script.foldl (fun (s,out) (t,a) =>
    let i := a.input t
    let more := match i with
      | .event now e => if (s.event lim now e).2 then [word e] else []
      | _ => []
    (s.step lim i,out ++ more)) (first,([] : List String))
  (s," ".intercalate out)

private def heard (script : List (Nat × Act)) : String := (play .default script).2

private def typing (from_ count : Nat) : List (Nat × Act) :=
  (List.range count).flatMap fun i => [(from_ + 60*i,.press 30),(from_ + 60*i + 30,.release 30)]

/-- The user presses V, which asks. The prompt takes the keyboard. -/
private def prompt : List (Nat × Act) :=
  [(0,.focus true),(10,.press 47),(10,.ask 1),(40,.release 47),(100,.focus false)]
private def before := "in +47 -47 out"

/-- Name, script, and what the program gets after `prompt`. -/
private def scripts : List (String × List (Nat × Act) × String) := [
  -- Fails if the hold begins with the end of the question.
  ("a key before the prompt has the keyboard",[(110,.press 30),(120,.release 30)],""),
  ("the end, then the rest of the password",[(500,.told 1),(500,.focus true)] ++ typing 501 76,"in"),
  -- The display server can be faster than the service.
  ("the rest of the password, then the end",[(400,.focus true)] ++ typing 401 5 ++ [(900,.told 1)] ++ typing 901 5,"in"),
  ("text and an input method",[(500,.told 1),(500,.focus true),(510,.text (.commit "a")),(520,.text (.preedit "b" 1)),
    (530,.text (.replace "a" "b"))],"in"),
  ("the control: the same after a press of the pointer",[(500,.told 1),(500,.focus true),(505,.click),
    (510,.text (.commit "a")),(520,.text (.preedit "b" 1)),(530,.text (.replace "a" "b"))],"in click a (b) text"),
  -- Fails if a press of the pointer ends it while the question is open: a double click on the button that asks.
  ("a press of the pointer before the end",[(110,.click),(120,.unclick),(500,.told 1),(500,.focus true),(510,.press 30)],
    "click unclick in"),
  ("only the press of a button ends it",[(500,.told 1),(500,.focus true),(510,.move),(520,.wheel),(530,.unclick),
    (540,.close),(550,.press 30)],"in move wheel unclick close"),
  ("a press ends it",[(500,.told 1),(500,.focus true),(505,.click),(510,.press 30),(520,.release 30)],"in click +30 -30"),
  -- To the nanosecond, from the time at which the window got the keyboard.
  ("waiting, one nanosecond less",[(400,.told 1),(500,.focus true),(2499,.idle 999999),(2500,.press 30)],"in"),
  ("waiting",[(400,.told 1),(500,.focus true),(2500,.idle),(2500,.press 30)],"in +30"),
  ("waiting begins again with the end of the question",[(400,.focus true),(500,.told 1),(2499,.idle 999999),(2500,.press 30)],"in"),
  ("waiting begins again with a release",[(500,.told 1),(500,.focus true),(1500,.release 30),(3499,.idle 999999),
    (3499,.press 31)],"in"),
  -- Fails if the time of the key decides and not the notice that nothing is left to read.
  ("time that passes while keys may wait",[(500,.told 1),(500,.focus true),(9000,.press 30)],"in"),
  -- The prompt stays after its question ended.
  ("waiting without the keyboard",[(500,.told 1),(9000,.idle),(9001,.focus true),(9002,.press 30)],"in"),
  ("waiting while the question is open",[(200,.focus true),(9000,.idle),(9001,.press 30),(9002,.told 1)],"in"),
  -- A second question in the hold, and the end of the first of two.
  ("a second question makes it longer",[(500,.told 1),(500,.focus true),(1000,.ask 2),(2600,.idle),(2600,.click),
    (2601,.press 30)],"in click"),
  ("the end of one of two",[(300,.ask 2),(500,.told 1),(500,.focus true),(9000,.idle),(9000,.click),(9001,.press 30),
    (9002,.told 2),(9003,.click),(9004,.press 31)],"in click click +31"),
  ("the end of the second of two",[(300,.ask 2),(500,.told 2),(500,.focus true),(510,.click),(520,.press 30)],"in click"),
  ("the end of something else",[(300,.told 7),(500,.focus true),(9000,.idle),(9001,.press 30)],"in"),
  -- No key hangs, and no release tells what was typed.
  ("the release of a dropped press",[(500,.told 1),(500,.focus true),(510,.press 30),(520,.click),(530,.release 30),
    (540,.press 31),(550,.release 31)],"in click +31 -31"),
  ("a key that was held for the prompt repeats after the end",[(500,.told 1),(500,.focus true),(510,.press 30),
    (520,.click),(530,.press 30 true),(535,.text (.commit "a")),(540,.release 30)],"in click")]

/-- Name, script, what a run gets that begins with `held`, and what one gets without. -/
private def later : List (String × List (Nat × Act) × String × String) := [
  ("the rest of the password",[(0,.focus true),(1,.release 28),(2,.press 30),(3,.text (.commit "a"))],"in","in -28 +30 a"),
  -- Fails if the time before the window got the keyboard counts.
  ("waiting, one nanosecond less",[(9000,.idle),(9001,.focus true),(11000,.idle 999999),(11001,.press 30)],"in","in +30"),
  ("waiting",[(9001,.focus true),(11001,.idle),(11001,.press 30)],"in +30","in +30"),
  ("a press of the pointer",[(0,.focus true),(1,.click),(2,.press 30),(3,.release 30)],"in click +30 -30","in click +30 -30"),
  ("a question of its own",[(0,.focus true),(1,.click),(2,.press 47),(2,.ask 1),(3,.click),(4,.press 30)],
    "in click +47 click","in click +47 click")]

private def free (keys : Nat) : Limits := {Limits.default with eventQueue := keys}

def suite : Suite where
  name := "backend.auth-keys"
  run := do
    let mut bad := 0
    for (what,script,wanted) in scripts do
      let got := heard (prompt ++ script)
      bad := bad + (← expect s!"{what}: {got}" (got == " ".intercalate ([before,wanted].filter (!·.isEmpty))))
    -- The key that asks is still down when the question leaves, and its repeats end there.
    let got := heard [(0,.focus true),(10,.press 47),(20,.press 47 true),(30,.ask 1),(40,.press 47 true),(50,.release 47)]
    bad := bad + (← expect s!"the release of the key that asked: {got}" (got == "in +47 =47 -47"))
    -- The window lost the keyboard while the key was down. The next release of that key can belong to the prompt.
    let got := heard [(0,.focus true),(10,.press 30),(20,.focus false),(30,.focus true),(40,.ask 1),(50,.release 30)]
    bad := bad + (← expect s!"a key from before another window: {got}" (got == "in +30 out in"))
    -- Nothing changes for a program that does not ask, also with a repeat and a release from nowhere.
    let got := heard [(0,.press 30 true),(1,.release 31),(2,.text (.commit "x")),(3,.told 1),(4,.press 32)]
    bad := bad + (← expect s!"without a question: {got}" (got == "=30 -31 x +32"))
    -- A run after one that ended while keys were kept away. Each is beside the same script in a process without a question.
    for (what,script,wanted,control) in later do
      let got := (play .default script (.start true)).2
      bad := bad + (← expect s!"a later run, {what}: {got}" (got == wanted))
      let got := heard script
      bad := bad + (← expect s!"a first run, {what}: {got}" (got == control))
    -- More keys than the table takes: the press passes, and only its release is lost.
    let got := (play (free 1) [(0,.press 30),(1,.press 31),(2,.ask 1),(3,.release 31),(4,.release 30)]).2
    bad := bad + (← expect s!"a full table of keys: {got}" (got == "+30 +31 -30"))
    -- A press of the pointer while the question is open ends nothing, so the modifiers stay hidden after it. After the answer it does.
    let shift : Modifiers := {shift := true}
    let group := [PointerAction.down 1,.up 1,.move].map fun action => RawEvent.pointer {action,position := ⟨0,0⟩,modifiers := shift}
    let seen := fun (script : List (Nat × Act)) => ((play .default script).1.seen .default (ms 600) group).map fun
      | .pointer p => p.modifiers == shift
      | _ => false
    bad := bad + (← expect "the modifiers of a group" (seen [] == [true,true,true] && seen prompt == [false,false,false] &&
      seen (prompt ++ [(500,.told 1)]) == [false,true,true]))
    -- The time at which the host has to look again.
    let due := fun (script : List (Nat × Act)) => (play .default (prompt ++ script)).1.due .default
    bad := bad + (← expect "the time to look again" (due [] == none && due [(500,.told 1)] == none &&
      due [(500,.told 1),(600,.focus true)] == some (ms 2600) &&
      due [(500,.told 1),(600,.focus true),(700,.press 30)] == some (ms 2700) &&
      due [(500,.told 1),(600,.focus true),(700,.click)] == none))
    return bad

end Tests.Backend.AuthKeys
