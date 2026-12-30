import LeanGtk.Driver.Posix
import LeanGtk.Driver.Worker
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

/-- Run one window using the supplied absolute socket path and shared memory
budget. Close the endpoint, mappings, pipes and queued descriptors on every exit.

With `late` the handler in it takes the effects in place of `effect`, and may leave one to be
answered later from another thread (`Driver.Late`). -/
def run {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) (late : Option (LateEffects ε ρ) := none) : IO Stats := do
  -- The bit of the ear in the answer of the shim. The loop does not learn about it.
  let rung : UInt32 := 4096
  let go := fun (ear : Option Posix.Socket) => do
    let ops : Ops IO μ ε ρ (_root_.Task μ) Endpoint := {
      now := IO.monoNanosNow
      poll := fun e write ms => match ear with
        | none => poll e write ms 0xffffffff
        | some ear => do
          let mask ← ear.lend (poll e write ms)
          if mask &&& rung != 0 then discard (ear.read 65536)
          return mask &&& ~~~rung
      connect,close,recv,take,alloc,write,dispose,send,pipe,pipeDrop,sink,sinkWrite,sinkClose
      pipeRead := fun e key cap => try .ok <$> pipeRead e key cap
        catch why => return .error (.protocol "Wayland" s!"clipboard pipe: {why}")
      jobs := jobOps effect late }
    -- `drive` keeps the state it was given until the next one is there. So it only gets what the cleanup
    -- needs, and the live state, with the bytes of an open read, has one owner.
    let first : State σ μ ε ρ (_root_.Task μ) Endpoint lim ← checked (start p cfg mode)
    let live ← IO.mkRef (some first)
    drive first.calm (fun _ => do
      let some s ← live.swap none | throw (.userError "Wayland state in use")
      match ← perform ops s >>= checked with
      | .inl stats => return .inl stats
      | .inr next =>
        let kept := next.calm
        live.set (some next)
        return .inr kept) (cleanup ops)
  let some l := late | go none
  Posix.withPair fun out ear =>
    l.late.serve (discard (out.write (ByteArray.empty.push 1))) (go (some ear))
end LeanGtk.Driver.Wayland
