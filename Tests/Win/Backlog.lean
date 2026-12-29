import LeanGtk.Backend.Win.Loop
import Tests.Kit.Backlog
import Tests.Win.Event

/-! # What a program can pile up in the Win32 loop (Plan.md §4.1 S-7, review/PLAN.md §7b)

The production loop runs against a host whose clock moves only when a test says so. -/

namespace Tests.Win.Backlog
open LeanGtk LeanGtk.Win.Loop Tests.Kit.Backlog

variable {lim : Limits}

private def ops : Ops H Msg Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  configure _ := pure ()
  closeWindow := pure ()
  copy _ _ := pure true
  paste _ := modifyGet fun h => (some ⟨#[0x61,0]⟩,{h with idle := 0})
  files _ := pure none
  dialog _ _ _ := pure ()
  chosen := pure none
  appearance := pure .empty
  ime _ := pure ()
  publish _ _ := pure ()
  request := pure none
  present _ _ _ _ := pure ()
  readback _ _ := pure .empty
  next _ := next
  jobs := jobs

private abbrev S (lim : Limits) := Running Stats (State Model Msg Nat Nat Nat lim)

private def go (s : S lim) : Except String (S lim) := s.go (perform ops)

private def rig (fonts : LayoutFonts lim) : Rig (S lim) where
  start script := do
    let cfg : Config Msg lim :=
      {backend := {fonts,controlMotion := false},size := ⟨32,32⟩,stopAfter := some closing}
    let loop ← (start (program script) cfg).mapError (·.toMessage)
    go {host := {input := [Event.record 1 (x := 32) (y := 32) (dpi := 96)]},loop := .inr loop}
  press s := go {s with host.input := [14,15].map fun tag => Event.record tag 0x1E (virtual := 0x41)}
  finish n s := go {s with host.ended := s.host.ended ++ [n]}
  pass ns s := go {s with host.now := s.host.now + ns}
  lose s := go {s with host.now := s.host.now + closing}
  view s :=
    let b := s.loop.getRight?.bind (·.backend?)
    {waiting := (b.map (·.deferred.length)).getD 0
     live := (b.map (·.runtime.host.route.activation.size)).getD 0
     jobs := s.host.jobs
     done := (b.map (·.runtime.model.done)).getD []
     exit := match s.loop with | .inl stats => some stats.code | .inr _ => none}

/-- Texts of the clipboard that the program asked for and has not got. A chain of one read after each text goes
on for ever, and a chain of two ends with an error. Mutations: no `room`, or one that forgets the read itself. -/
private def reads (rig : Rig (S lim)) : Except String Unit := do
  let one := fun (n again : Nat) => do rig.press (← rig.start {lines := [[.reads n]],again})
  let over := fun (r : Except String (S lim)) => match r with
    | .ok _ => Except.error "accepted"
    | .error e =>
      if e.endsWith (Error.limitExceeded .eventQueue 9 8).toMessage then .ok () else .error e
  for n in [7,8] do
    let s ← one n 0
    let texts := (s.loop.getRight?.bind (·.backend?)).map (·.runtime.model.texts)
    if texts != some n then throw s!"{n} reads: {texts}"
  over (one 9 0)
  -- This one never rests, so the test ends it.
  match one 1 1 with
  | .error "no end" => pure ()
  | .error e => throw e
  | .ok _ => throw "the chain has ended"
  over (one 1 2)

/-- The number of failures with this font. -/
def checks (bytes : ByteArray) : IO Nat := do
  let base := {Limits.default with msgsPerFrame := 1,paragraphBytes := 1024}
  let .ok font := Face.parse (limits base) bytes | return ← expect "font" false
  let .ok narrow := Face.parse (Kit.Backlog.narrow base) bytes | return ← expect "font" false
  let .ok few := Face.parse (limits base (activations := 4)) bytes | return ← expect "font" false
  let .ok small := Face.parse (limits base (table := 8)) bytes | return ← expect "font" false
  let bad ← Tests.Kit.Backlog.checks (rig (.single font)) (rig (.single few)) (rig (.single narrow)) base.activationWindow
  let result := reads (rig (.single small))
  if let .error why := result then IO.eprintln s!"reads: {why}"
  return bad + (← expect "what a program can pile up: reads of the clipboard" result.isOk)

end Tests.Win.Backlog
