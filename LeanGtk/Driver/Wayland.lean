import LeanGtk.Driver.Posix
import LeanGtk.Driver.Worker
import LeanGtk.Driver.Authentication
import LeanGtk.Backend.Wayland.Loop
/-! # Linux Wayland client worker (Plan.md §3.4, §4.10 B-9) -/
namespace LeanGtk.Driver.Wayland
open LeanGtk.Wayland.Loop
private opaque Endpoint : Type
@[extern "lgtk_wl_lean_open"] private opaque connect (path : @& ByteArray) (poolBudget : UInt32) : IO Endpoint
@[extern "lgtk_wl_lean_close"] private opaque close (e : @& Endpoint) : IO Unit
@[extern "lgtk_wl_lean_poll"] private opaque poll (e : @& Endpoint) (write : Bool)
    (ms ear : UInt32) : IO UInt32
@[extern "lgtk_wl_lean_recv"] private opaque recv (e : @& Endpoint) (capacity : UInt32) : IO (Option (ByteArray × UInt32))
@[extern "lgtk_wl_lean_take"] private opaque take (e : @& Endpoint) (length : UInt32) : IO ByteArray
@[extern "lgtk_wl_lean_alloc"] private opaque alloc (e : @& Endpoint) (key : UInt64) (size : UInt32) : IO Unit
@[extern "lgtk_wl_lean_write"] private opaque write (e : @& Endpoint) (key : UInt64)
    (offset : UInt32) (data : @& ByteArray) : IO Unit
@[extern "lgtk_wl_lean_dispose"] private opaque dispose (e : @& Endpoint) (key : UInt64) : IO Unit
@[extern "lgtk_wl_lean_send"] private opaque send (e : @& Endpoint) (data : @& ByteArray)
    (offset length : UInt32) (key : UInt64) : IO UInt32
@[extern "lgtk_wl_lean_pipe"] private opaque pipe (e : @& Endpoint) (key : UInt64) : IO Unit
@[extern "lgtk_wl_lean_pipe_read"] private opaque pipeRead (e : @& Endpoint) (key : UInt64)
    (capacity : UInt32) : IO (Option ByteArray)
@[extern "lgtk_wl_lean_pipe_drop"] private opaque pipeDrop (e : @& Endpoint) (key : UInt64) : IO Unit
@[extern "lgtk_wl_lean_sink"] private opaque sink (e : @& Endpoint) (key : UInt64) : IO (Except UInt32 UInt32)
@[extern "lgtk_wl_lean_sink_write"] private opaque sinkWrite (e : @& Endpoint) (key : UInt64)
    (data : @& ByteArray) (offset length : UInt32) : IO (Except UInt32 UInt32)
@[extern "lgtk_wl_lean_sink_close"] private opaque sinkClose (e : @& Endpoint) (key : UInt64) : IO Unit
@[extern "lgtk_wl_lean_peer"] private opaque peer (e : @& Endpoint) : IO UInt64

/-- What the runs of this process leave for the next one, and nothing else about them. -/
private structure Mark where
  /-- Keys have to be kept away from the next run (`Authentication.Hold.start`). -/
  left : Bool := false
  /-- How often `left` was set, so that a run does not take back what another one said. -/
  count : Nat := 0
  /-- The runs that are open now. While there is another one, `left` stays. -/
  runs : Nat := 0
private instance : Nonempty Mark := ⟨{}⟩
private initialize mark : IO.Ref Mark ← IO.mkRef {}
/-- Set before a question is sent, and when a run ends while keys are kept away or, after a question, by an error. -/
private def Mark.leave : BaseIO Nat := mark.modifyGet fun m =>
  (m.count + 1,{m with left := true,count := m.count + 1})
private def Mark.close : BaseIO Unit := mark.modify fun m => {m with runs := m.runs - 1}
/-- Run one window using the supplied absolute socket path and shared memory
budget. Close the endpoint, mappings, pipes and queued descriptors on every exit.

With `late` the handler in it takes the effects in place of `effect`, and may leave one to be
answered later from another thread (`Driver.Late`).

With `authentication` the requests in the effects of the program go to the authentication service of the desktop
(`Driver.Authentication`, docs/authentication.md), and not to `effect` or `late`. From such a request on the program
gets no keys, until the user presses a button of the pointer or types nothing for `Limits.promptQuiet` after the end of
the request (`Authentication.Hold`). If this run ends before that, the next run in this process begins without keys,
whatever its arguments are. A run that is open already in another thread does not learn of it. -/
def run {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) (late : Option (LateEffects ε ρ) := none)
    (authentication : Option (Authentication.Grant ε ρ) := none) : IO Stats := do
  -- The bit of the ear in the answer of the shim. The loop does not learn about it.
  let rung : UInt32 := 4096
  -- The last mark that this run knows, whether anybody asked, and whether the run ended in order.
  let seen ← IO.mkRef 0
  let asked ← IO.mkRef false
  let over ← IO.mkRef false
  let go := fun (ear : Option Posix.Socket) (late : Option (LateEffects ε ρ))
      (hall : Option (Authentication.Hall ε ρ lim)) => do
    let ops : Ops IO μ ε ρ (_root_.Task μ) Endpoint := {
      now := IO.monoNanosNow
      poll := fun e write ms => match ear with
        | none => poll e write ms 0xffffffff
        | some ear => do
          let mask ← ear.lend (poll e write ms)
          if mask &&& rung != 0 then discard (ear.read 65536)
          return mask &&& ~~~rung
      connect := fun path budget => do
        let e ← connect path budget
        -- An exception has no other owner of the socket.
        if let some hall := hall then
          try hall.start (← peer e) catch why => close e; throw why
        return e
      close,recv,take,alloc,write,dispose,send,pipe,pipeDrop,sink,sinkWrite,sinkClose
      pipeRead := fun e key cap => try .ok <$> pipeRead e key cap
        catch why => return .error (.protocol "Wayland" s!"clipboard pipe: {why}")
      jobs := jobOps effect late }
    -- After a question the loop keeps keys away from the program, until the user is done with the prompt.
    let asks := fun e => authentication.any (·.asks e)
    let before ← mark.modifyGet fun m => (m,{m with runs := m.runs + 1})
    seen.set before.count
    asked.set before.left
    -- `drive` keeps the state it was given until the next one is there. So it only gets what the cleanup
    -- needs, and the live state, with the bytes of an open read, has one owner.
    let first : State σ μ ε ρ (_root_.Task μ) Endpoint lim ←
      try checked (start p cfg mode asks before.left) catch why => Mark.close; throw why
    let live ← IO.mkRef (some first)
    drive first.calm (fun _ => do
      let some s ← live.swap none | throw (.userError "Wayland state in use")
      if let some hall := hall then hall.presses s.presses
      match ← perform ops s >>= checked with
      | .inl stats => over.set true; return .inl stats
      | .inr next =>
        let kept := next.calm
        live.set (some next)
        return .inr kept) fun last => do
      -- Only a run that ended in order, after the user was done, takes the mark back.
      let ended ← over.get
      if last.holding || (← asked.get) && !ended then discard Mark.leave
      else if ended then
        let count ← seen.get
        mark.modify fun m => if m.count == count && m.runs == 1 then {m with left := false} else m
      Mark.close
      cleanup ops last
  -- The queue of late answers wakes the loop through a pair of sockets.
  let serve := fun (l : Late ρ) (use : Posix.Socket → IO Stats) => Posix.withPair fun out ear =>
    l.serve (discard (out.write (ByteArray.empty.push 1))) (use ear)
  let some grant := authentication | match late with
    | none => go none none none
    | some l => serve l.late fun ear => go (some ear) late none
  let answers ← match late with
    | some l => pure l.late
    | none => Late.new
  serve answers fun ear => Authentication.within grant answers fun hall =>
    go (some ear) (some ⟨answers,fun id e => do
      if grant.asks e then
        asked.set true
        seen.set (← Mark.leave)
      if let some answer ← hall.effect id e then return answer
      match late with
      | some l => l.handler id e
      | none => return .now (← effect e)⟩) (some hall)
end LeanGtk.Driver.Wayland
