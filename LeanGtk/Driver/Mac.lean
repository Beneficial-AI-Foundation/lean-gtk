import LeanGtk.Driver.Worker
import LeanGtk.Backend.Mac.Loop
/-! # AppKit client worker (Plan.md §3.4, §4.10 B-9, R-NES-6) -/
namespace LeanGtk.Driver.Mac
@[extern "lgtk_mac_lean_now"] private opaque now : IO Nat
@[extern "lgtk_mac_lean_transfer"] private opaque transfer (op : UInt32) (serial expiry : UInt64) (data : @& ByteArray) (cap : UInt32) : IO ByteArray
@[extern "lgtk_mac_lean_open"] private opaque openWindow (w h : UInt32) (title : @& String) (about : Bool) : IO Unit
@[extern "lgtk_mac_lean_close"] private opaque closeWindow : IO Unit
@[extern "lgtk_mac_lean_configure"] private opaque configure (title : @& String) (minW minH maxW maxH : UInt32) : IO Unit
@[extern "lgtk_mac_lean_next"] private opaque next (ms : UInt32) : IO (Option ByteArray)
@[extern "lgtk_mac_lean_present"] private opaque present (w h : UInt32) (pixels : @& ByteArray) : IO Unit
@[extern "lgtk_mac_lean_readback"] private opaque readback (w h budget : UInt32) : IO ByteArray
@[extern "lgtk_mac_lean_surface_busy"] private opaque surfacesInUse : IO UInt32
@[extern "lgtk_mac_lean_surface_create"] private opaque createSurface (slot w h : UInt32) : IO UInt32
@[extern "lgtk_mac_lean_surface_write"] private opaque writeSurface (slot row : UInt32) (rows : @& ByteArray) : IO UInt32
@[extern "lgtk_mac_lean_surface_show"] private opaque showSurface (slot : UInt32) : IO UInt32
@[extern "lgtk_mac_lean_surface_clear"] private opaque clearSurfaces : IO Unit
@[extern "lgtk_mac_lean_service"] private opaque service (revision : UInt64) (rows : @& LeanGtk.Mac.Service.Rows) : IO Unit
@[extern "lgtk_mac_lean_ax"] private opaque publish (revision : UInt64) (rows : @& LeanGtk.Mac.Ax.Rows) : IO Unit
@[extern "lgtk_mac_lean_drag_answer"] private opaque answerDrag (takes : Bool) : IO Unit
@[extern "lgtk_mac_lean_fullscreen"] private opaque askFullScreen (on : Bool) : IO Bool
@[extern "lgtk_mac_lean_ime"] private opaque tellEditor (editor x0 y0 x1 y1 : UInt32) : IO Unit
@[extern "lgtk_mac_lean_room"] private opaque screenRoom : IO UInt64
/-- The largest content that a window can have on the main screen between the menu bar and the Dock, in logical pixels. Ask for
it before `run`, to choose the size of a window that must fit. -/
def room : IO Size := do
  let n ← screenRoom
  return ⟨.ofPx (n >>> 32).toNat,.ofPx (n &&& 0xffffffff).toNat⟩


/-- Run one window on the client worker launched by scripts/macos-lean.sh.
Frames go through reused surfaces unless the configuration turns them off. -/
def run {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : LeanGtk.Mac.Loop.Config μ lim)
    (effect : ε → IO (Option ρ) := fun _ => throw (.userError "missing app effect handler"))
    (mode : Runtime.Mode μ := .ordinary) (services : LeanGtk.Mac.Service.Config σ μ := {}) : IO LeanGtk.Mac.Loop.Stats := do
  let ops : LeanGtk.Mac.Loop.Ops IO μ ε ρ (_root_.Task μ) := ⟨now,
    fun w h title => openWindow w h title services.about.isSome,closeWindow,
    fun s => configure s.title s.least.1 s.least.2 s.most.1 s.most.2,next,present,readback,jobOps effect,some answerDrag,some askFullScreen,some fun a =>
      let word (n : Int) := (Int32.ofInt n).toUInt32
      tellEditor a.serial (word a.caret.x0) (word a.caret.y0) (word a.caret.x1) (word a.caret.y1)⟩
  let surfaces : LeanGtk.Mac.Surfaces.Ops IO := ⟨surfacesInUse,createSurface,writeSurface,showSurface,clearSurfaces⟩
  drive (← checked (LeanGtk.Mac.Loop.start p cfg mode services)) (fun s => LeanGtk.Mac.Loop.perform ops s
    (some (LeanGtk.Mac.Service.send service)) (some (LeanGtk.Mac.Service.transfer transfer)) (some publish)
    (if cfg.layerSurfaces then some surfaces else none) >>= checked) (LeanGtk.Mac.Loop.cleanup ops)
