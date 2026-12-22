import LeanGtk.Driver.Worker
import LeanGtk.Backend.Wayland.Loop
/-! # Linux Wayland client worker (Plan.md §3.4, §4.10 B-9) -/
namespace LeanGtk.Driver.Wayland
open LeanGtk.Wayland.Loop
private opaque Endpoint : Type
@[extern "lgtk_wl_lean_open"] private opaque connect (path : @& ByteArray) (poolBudget : UInt32) : IO Endpoint
@[extern "lgtk_wl_lean_close"] private opaque close (e : @& Endpoint) : IO Unit
@[extern "lgtk_wl_lean_poll"] private opaque poll (e : @& Endpoint) (write : Bool) (ms : UInt32) : IO UInt32
@[extern "lgtk_wl_lean_recv"] private opaque recv (e : @& Endpoint) (capacity : UInt32) : IO (Option (ByteArray × UInt32))
@[extern "lgtk_wl_lean_take"] private opaque take (e : @& Endpoint) (length : UInt32) : IO ByteArray
@[extern "lgtk_wl_lean_alloc"] private opaque alloc (e : @& Endpoint) (key : UInt64) (size : UInt32) : IO Unit
@[extern "lgtk_wl_lean_write"] private opaque write (e : @& Endpoint) (key : UInt64)
    (offset : UInt32) (data : @& ByteArray) : IO Unit
@[extern "lgtk_wl_lean_dispose"] private opaque dispose (e : @& Endpoint) (key : UInt64) : IO Unit
@[extern "lgtk_wl_lean_send"] private opaque send (e : @& Endpoint) (data : @& ByteArray)
    (offset length : UInt32) (key : UInt64) : IO UInt32

/-- Run one window using the supplied absolute socket path and shared memory
budget. Close the endpoint, mappings and queued descriptors on every exit. -/
def run {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) : IO Stats := do
  let ops : Ops IO μ ε ρ (_root_.Task μ) Endpoint :=
    ⟨IO.monoNanosNow,connect,close,poll,recv,take,alloc,write,dispose,send,jobOps effect⟩
  drive (← checked (start p cfg mode)) (fun s => perform ops s >>= checked) (cleanup ops)
end LeanGtk.Driver.Wayland
