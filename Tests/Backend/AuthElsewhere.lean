import LeanGtk.Backend.Authentication.Desk
import LeanGtk.Backend.PlatformCapabilities
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Where nobody can be asked (Plan.md §4.11 C-1, C-5, review/PLAN.md §5, row 5c)

X11, AppKit, Win32, Wayland without a grant, a window in another program and no window: a request gets
`unavailable`, once, and the effect handler of the host does not see it. The loops of the four drivers check this in
their own suites with `door` (`x11.late-loop`, `mac.loop`, `win.loop`, `wayland.late`). -/

namespace Tests.Backend.AuthElsewhere
open LeanGtk LeanGtk.Authentication

private def press : Event := ⟨.key {physical := 22,logical := .character 'a',down := true},false⟩

/-- Effect 7 is a request, with a press that counts, and 6 takes it back. The reply to `unavailable` is 43. -/
def door : Door Nat Nat where
  config := {patience := 1000,purposes := [⟨"org.example.pay"⟩]}
  effect
    | 7 => some (.ask ⟨⟨"org.example.pay"⟩,(Activation.State.initial.observe press).2.get rfl⟩)
    | 6 => some .withdraw
    | _ => none
  outcome
    | .unavailable => 43
    | .success => 1
    | _ => 2

/-- What such a loop hears: the reply and the end of the program, and not the request. -/
def marks : List Nat := [1043,9]

/-- Who shows it for this system. A new system has no entry, and this file does not compile. -/
private def shown : PlatformCapability.Target → String
  | .linuxX11 | .macX11 => "x11.late-loop"
  | .appKit => "mac.loop"
  | .win32 => "win.loop"
  | .linuxWayland => "wayland.late"
  | .embedded | .headless => "backend.auth-elsewhere"
  -- `Driver.target` has no window there.
  | .unsupported => "none"

/-- Asks at the start. A host without a loop answers the effects of each step itself. -/
private def program : Program Nat Nat Nat Nat where
  init := (0,[.app 7,.app 5])
  scene n := Window "Test" (Text (toString n))
  update m _ := (m,[])
  onEffect _ r := some r

/-- The handler writes down what it sees. -/
private def handler (e : Nat) : StateM (List Nat) (Option Nat) := do
  modify (· ++ [e])
  return none

/-- The door in front of the handler, for these effects. -/
private def answers (effects : List Nat) : List (Option Nat) × List Nat :=
  ((effects.mapM (door.elsewhere handler)).run []).run

/-- Every host that answers effects by itself: an embedding program, a test and a tool. -/
def suite : Suite where
  name := "backend.auth-elsewhere"
  run := do
    let effects := program.init.2.filterMap fun
      | .app e => some e
      | _ => none
    let a ← expect "an effect that is no request goes to the host, and a request gets `unavailable`"
      (answers effects == ([some 43,none],[5]))
    let b ← expect "taking a request back is no effect of the host either" (answers [6] == ([none],[]))
    -- The control: without the door the host sees all of them.
    let c ← expect "without the door" (((effects.mapM handler).run []).run == ([none,none],[7,5]))
    let d ← expect "every system has its suite" ([PlatformCapability.Target.linuxX11,.macX11,.linuxWayland,.appKit,
      .win32,.embedded,.headless].all (shown · != "none"))
    return a+b+c+d

end Tests.Backend.AuthElsewhere
