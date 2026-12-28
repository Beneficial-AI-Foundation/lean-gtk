import LeanGtk.Backend.Wayland.KeyRepeat
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Key repeat, the timer (Plan.md §4.10 B-6, §4.7 V-9)

A script is a list of acts, each at a time in milliseconds. `run` gives the repeats with their times.
Most scripts use 50 repeats a second after 300 ms, so a repeat comes every 20 ms.
-/

namespace Tests.Wayland.KeyRepeat
open LeanGtk.Wayland Tests.Kit

private inductive Act where
  | press (code : UInt32) (repeats : Bool := true)
  | release (code : UInt32)
  | info (rate delay : Nat)
  | stop
  | look

@[noinline] private def ms (n : Nat) : Nat := n * 1000000

private def play : KeyRepeat → List (Nat × Act) → KeyRepeat × List (Nat × UInt32)
  | s,[] => (s,[])
  | s,(at_,a) :: rest =>
    let (hit,next) := match a with
      | .press code repeats => (none,s.press (ms at_) code repeats)
      | .release code => (none,s.release code)
      | .info rate delay => (none,s.info rate delay)
      | .stop => (none,s.stop)
      | .look => s.step (ms at_)
    let (last,hits) := play next rest
    (last,(hit.map ((at_,·))).toList ++ hits)

private def fast : KeyRepeat := ({} : KeyRepeat).info 50 300

private def run (script : List (Nat × Act)) : List (Nat × UInt32) := (play fast script).2

private def due (script : List (Nat × Act)) : Option Nat := (play fast script).1.due

/-- One question every millisecond in `[a,b)`. -/
private def looks (a b : Nat) : List (Nat × Act) := (List.range (b-a)).map fun i => (a+i,.look)

private def cases : List (String × Bool) := [
  ("the first repeat after the delay, then one each interval",
    run ((0,.press 30) :: looks 0 361) == [(300,30),(320,30),(340,30),(360,30)]),
  ("nothing after the release",
    run ((0,.press 30) :: looks 0 330 ++ (330,.release 30) :: looks 330 900) ==
      [(300,30),(320,30)]),
  ("the release of another key ends nothing",
    run ((0,.press 30) :: (10,.release 31) :: looks 10 301) == [(300,30)]),
  ("another key takes over with its own delay",
    run ((0,.press 30) :: (100,.press 31) :: looks 100 401) == [(400,31)]),
  ("the release of the key that was held before ends nothing",
    run [(0,.press 30),(100,.press 31),(110,.release 30),(400,.look)] == [(400,31)]),
  ("Shift leaves the held letter alone",
    run [(0,.press 30),(100,.press 42 false),(300,.look),(310,.release 42),(320,.look)] ==
      [(300,30),(320,30)]),
  ("Shift alone does not repeat",
    run ((0,.press 42 false) :: looks 0 900) == [] && due [(0,.press 42 false)] == none),
  ("a second press of the held key starts the delay again",
    run ((0,.press 30) :: (200,.press 30) :: looks 200 501) == [(500,30)]),
  ("the loss of focus, keymap or keyboard",
    run ((0,.press 30) :: (310,.stop) :: looks 310 900) == [] &&
      due [(0,.press 30),(310,.stop)] == none),
  ("a program that stalled sends one repeat",
    run [(0,.press 30),(5000,.look),(5000,.look),(5019,.look),(5020,.look)] ==
      [(5000,30),(5020,30)]),
  ("a clock that goes back",
    run [(1000,.press 30),(1300,.look),(0,.look),(1319,.look),(1320,.look)] ==
      [(1300,30),(1320,30)]),
  ("rate 0 ends the repeat, and a later rate does not bring it back",
    run ((0,.press 30) :: (310,.info 0 300) :: (320,.info 50 300) :: looks 320 900) == []),
  ("at rate 0 no press repeats",
    run ((0,.info 0 300) :: (1,.press 30) :: looks 1 900) == [] &&
      due [(0,.info 0 300),(1,.press 30)] == none),
  ("a new rate counts from the next repeat on",
    run ((0,.press 30) :: (310,.info 10 5) :: looks 310 521) == [(310,30),(410,30),(510,30)] &&
      run ((0,.press 30) :: (10,.info 10 5) :: looks 10 401) == [(300,30),(400,30)]),
  ("a new delay counts from the next press on",
    run [(0,.info 50 5),(10,.press 30),(14,.look),(15,.look)] == [(15,30)]),
  ("the largest numbers of the wire",
    run ((0,.info 2147483647 0) :: (0,.press 30) :: looks 0 11) == [(0,30),(5,30),(10,30)] &&
      due [(0,.info 1 2147483647),(0,.press 30)] == some (ms 2147483647)),
  ("the default before repeat_info",
    (play {} ((0,.press 30) :: looks 0 741)).2 == [(660,30),(700,30),(740,30)]),
  ("an idle timer has no time",({} : KeyRepeat).due == none &&
    due [(0,.press 30),(5,.release 30)] == none)]

/-- An act from three numbers, over few keys and rates, so that scripts meet the same key again. -/
private def decode : Nat × Nat → Act
  | (0,n) => .press (n % 3).toUInt32 (n % 4 != 0)
  | (1,n) => .release (n % 3).toUInt32
  | (2,n) => .info (n % 4 * 90) (n * 3)
  | (3,n) => if n % 4 == 0 then .stop else .look
  | _ => .look

/-- Follow a script with any times. When the loop asks, it gets a repeat exactly from `due` on; the
next time is then at least 5 ms away, and a second question at once gives nothing. -/
private def agrees (script : List (Nat × (Nat × Nat))) : Bool :=
  let rec go : KeyRepeat → List (Nat × (Nat × Nat)) → Bool
    | _,[] => true
    | s,(now,x) :: rest =>
      let (hit,next) := s.step (ms now)
      let right := hit.isSome == s.due.any (· ≤ ms now) &&
        (hit.isNone || next.due.any (ms now + 5000000 ≤ ·)) && (next.step (ms now)).1.isNone
      right && go (play s [(now,decode x)]).1 rest
  go {} script

/-- Scripts with known repeats, and any scripts with any times. -/
def suite : Suite where
  name := "wayland.keyrepeat"
  run := do
    let mut failed := 0
    for (what,ok) in cases do failed := failed + (← expect what ok)
    failed := failed + (← check "the time to wake up and the answer agree"
      (Gen.listOf 30 (Gen.pair (Gen.nat 400) (Gen.pair (Gen.nat 5) (Gen.nat 60)))) agrees
      (trials := 300))
    return failed

end Tests.Wayland.KeyRepeat
