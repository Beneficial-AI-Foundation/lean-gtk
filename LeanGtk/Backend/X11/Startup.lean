import LeanGtk.Backend.X11.Wire.Xauth
import LeanGtk.Backend.X11.Icon
import LeanGtk.Backend.X11.Wm
import LeanGtk.Backend.X11.Present
import LeanGtk.Core.Decimal

/-! # X11 startup packets and geometry (Plan.md §3.4, §4.10)

The driver supplies a selected screen and opaque setup authorization fields.
The session owns protocol order, resource allocation, and all retries.
-/

namespace LeanGtk.X11.Startup
open Wire

/-- Local socket number and optional screen from :N[.S] or unix:N[.S].
Reject host names, paths and non-decimal numbers before any socket operation. -/
def display (name : String) : Result (Nat × Nat) := do
  let invalid := Error.invalidArgument "expected a local DISPLAY such as :0 or :1.0"
  if name.utf8ByteSize > 26 then throw invalid
  let [host,tail] := name.splitOn ":" | throw invalid
  if host != "" && host != "unix" then throw invalid
  let (a,b) ← match tail.splitOn "." with
    | [a] => pure (a,"0")
    | [a,b] => pure (a,b)
    | _ => throw invalid
  let some number := Decimal.nat? 0xffffffff a | throw invalid
  let some screen := Decimal.nat? 255 b | throw invalid
  return (number,screen)

/-- Select only MIT cookies for this display number, or for any display (an empty
number, as GNOME writes for Xwayland; libXau reads it so). Prefer an exact local
host match to FamilyWild, validate even the suffix following a match, and
never put credential bytes into an error message. -/
def authority (lim : Limits) (number : Nat) (host : String) (bytes : ByteArray) :
    Result (ByteArray × ByteArray) := do
  let name := "MIT-MAGIC-COOKIE-1".toUTF8
  let displayNumber := (toString number).toUTF8
  let localName := host.toUTF8
  let choice ← Xauth.fold lim bytes (none : Option (Bool × ByteArray)) fun best r =>
    let exact := r.family == 256 && r.address == localName
    if (exact || r.family == 65535) && (r.number.isEmpty || r.number == displayNumber) && r.name == name &&
       r.data.size == 16 && (best.isNone || (exact && !best.any Prod.fst)) then
      some (exact,r.data)
    else best
  let some (_,token) := choice | throw (.notFound "local X11 authorization")
  return (name,token)

/-- Logical content size is converted once using explicit scale or Xft.dpi.
Window-manager size hints are already expressed in device pixels. -/
structure Config where
  title : String
  size : Size
  screen : Nat := 0
  wm : Wm.Config := {instanceName := "lean-gtk",className := "LeanGtk"}
  icons : Array Image := #[]
  scale : Option Scale := none
  /-- Enable XSETTINGS on the multi-window connection. -/
  xsettings : Bool := false
  /-- Turn the XKB extension on, on the multi-window connection. Without it no XKB request is
  ever sent, and AltGr reads as a second layout. -/
  xkb : Bool := false

/-- Generate the one connection prefix. Credentials are never retained by the session. -/
def begin (lim : Limits) (_cfg : Config) (authName authData : ByteArray := {}) :
    Result ByteArray := Setup.request lim authName authData

/-- Only the final intern reply permits property writes. -/
def atomNames : List ByteArray := Wm.atomNames ++ Icon.atomNames

/-- The same device dimensions are used for window creation and the first raster. -/
def target (lim : Limits) (size : Size) (scale : Scale) (format : PixelFormat) :
    Result Presentation.Target := do
  let w := (scale.edge size.w).toNat
  let h := (scale.edge size.h).toNat
  if w == 0 || h == 0 || w > 65535 || h > 65535 then
    throw (.invalidArgument "X11 window dimensions outside CARD16")
  lim.check .side w
  lim.check .side h
  return {w,h,format}

-- Key, button, crossing, motion, exposure, structure, focus and property changes.
private def eventMask : UInt32 :=
  0x62807f

/-- Specify both border pixel and colormap for a non-root-depth visual.
InputOutput and border width zero are intentional for top-level clients. -/
def window (choice : Setup.Choice) (t : Presentation.Target) (colormap : UInt32) :
    WindowRequest :=
  .createWindow choice.format.depth 0 choice.screen.root 0 0 t.w.toUInt16 t.h.toUInt16
    0 1 choice.visual.id (.ofList 0x280a [0,0,eventMask,colormap])

/-- No graphics exposure traffic is needed for an upload-only copy GC. -/
def copyGC (window : Ids.Handle) : GraphicsRequest :=
  .createGC 0 window.id (.ofList 0x10000 [0])

/-- All initial metadata precedes MapWindow. Title encodings are kept in sync. -/
def properties {lim : Limits} (c : Client.State lim) (w : Ids.Handle) (cfg : Config) :
    Result (List WindowRequest) := do
  let props ← Wm.properties c.atoms w cfg.wm
  let title ← Icon.title c.atoms w cfg.title
  let icons ← if cfg.icons.isEmpty then pure [] else Icon.properties c.atoms w c.caps cfg.icons
  return props ++ title ++ icons

end LeanGtk.X11.Startup
