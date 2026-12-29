import LeanGtk.Backend.Mac.Loop
import LeanGtk.Core.Bytes.Writer
import Tests.Kit.Backlog

/-! # What a program can pile up in the AppKit loop (Plan.md §4.1 S-7, review/PLAN.md §7b)

The production loop runs against a host whose clock moves only when a test says so. -/

namespace Tests.Mac.Backlog
open LeanGtk LeanGtk.Mac.Loop Tests.Kit.Backlog

variable {lim : Limits}

private def record (tag : UInt32) (x y : Int32 := 0) (scale : UInt32 := 0) : ByteArray :=
  let w := (Bytes.Writer.empty 128).u32le tag |>.zeros 12 |>.i32le x |>.i32le y
  ((w.zeros 8 |>.u32le scale).zeros 92).bytes

private def ops : Ops H Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  configure _ := pure ()
  closeWindow := pure ()
  present _ _ _ := pure ()
  readback _ _ _ := pure .empty
  next _ := next
  jobs := jobs

private abbrev S (lim : Limits) := Running Stats (State Model Msg Nat Nat Nat lim)

private def go (s : S lim) : Except String (S lim) := s.go (perform ops)

private def rig (fonts : LayoutFonts lim) : Rig (S lim) where
  start script := do
    let cfg : Config Msg lim :=
      {backend := {fonts,controlMotion := false},size := ⟨32,32⟩,stopAfter := some closing}
    let loop ← (start (program script) cfg).mapError (·.toMessage)
    go {host := {input := [record 1 2048 2048 64]},loop := .inr loop}
  press s := go {s with host.input := [14,15].map record}
  finish n s := go {s with host.ended := s.host.ended ++ [n]}
  pass ns s := go {s with host.now := s.host.now + ns}
  lose s := go {s with host.now := s.host.now + closing}
  view s :=
    let b := s.loop.getRight?.bind (·.program)
    {waiting := (b.map (·.deferred.length)).getD 0
     live := (b.map (·.runtime.host.route.activation.size)).getD 0
     jobs := s.host.jobs
     done := (b.map (·.runtime.model.done)).getD []
     exit := match s.loop with | .inl stats => some stats.code | .inr _ => none}

/-- The number of failures with this font. -/
def checks (bytes : ByteArray) : IO Nat := do
  let base := {Limits.default with msgsPerFrame := 1,paragraphBytes := 1024}
  let .ok font := Face.parse (limits base) bytes | return ← expect "font" false
  let .ok narrow := Face.parse (Kit.Backlog.narrow base) bytes | return ← expect "font" false
  let .ok few := Face.parse (limits base (activations := 4)) bytes | return ← expect "font" false
  Tests.Kit.Backlog.checks (rig (.single font)) (rig (.single few)) (rig (.single narrow)) base.activationWindow

end Tests.Mac.Backlog
