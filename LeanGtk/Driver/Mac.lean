import LeanGtk.Driver.Worker
import LeanGtk.Backend.Mac.Loop
/-! # AppKit client worker (Plan.md §3.4, §4.10 B-9, R-NES-6) -/
namespace LeanGtk.Driver.Mac
open LeanGtk.Mac.Loop
@[extern "lgtk_mac_lean_open"] private opaque openWindow (w h : UInt32) (title : @& String) : IO Unit
@[extern "lgtk_mac_lean_close"] private opaque closeWindow : IO Unit
@[extern "lgtk_mac_lean_next"] private opaque next (ms : UInt32) : IO (Option ByteArray)
@[extern "lgtk_mac_lean_present"] private opaque present (w h : UInt32) (pixels : @& ByteArray) : IO Unit
@[extern "lgtk_mac_lean_readback"] private opaque readback (w h budget : UInt32) : IO ByteArray
@[extern "lgtk_mac_lean_service"] private opaque service (revision : UInt64) (rows : @& LeanGtk.Mac.Service.Rows) : IO Unit
/-- Run one window on the client worker launched by scripts/macos-lean.sh. -/
def run {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) (services : LeanGtk.Mac.Service.Config σ μ := {}) :
    IO Stats := do
  let ops : Ops IO μ ε ρ (_root_.Task μ) :=
    ⟨IO.monoNanosNow,openWindow,closeWindow,next,present,readback,jobOps effect⟩
  drive (← checked (start p cfg mode services)) (fun s => perform ops s (some (LeanGtk.Mac.Service.send service)) >>= checked) (cleanup ops)
end LeanGtk.Driver.Mac
