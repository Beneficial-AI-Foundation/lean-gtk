import LeanGtk.Backend.X11.RandR
import LeanGtk.Core.Geom
import LeanGtk.Core.Scale

/-!
# Per-window monitor scale policy (Plan.md §3.5, §4.10, R-PDF-9)

Compute intersection areas in root device pixels, before any logical
coordinate conversion. A host override always wins. Physical dimensions
are optional and frequently approximate. Reject inconsistent or implausible
metadata, and round plausible values to the nearest quarter scale. Supply
Wm.scale (Xft.dpi or one) as the fallback.
-/

namespace LeanGtk.X11.MonitorScale

open RandR

/-- Signed root coordinates and unsigned extents are widened before addition. -/
def bounds (m : Monitor) : IRect :=
  ⟨m.x.toInt,m.y.toInt,m.x.toInt + m.width.toNat,m.y.toInt + m.height.toNat⟩

/-- Number of device pixels inside both half-open rectangles. -/
def overlap (window : IRect) (m : Monitor) : Nat :=
  let r := window.inter (bounds m)
  r.width.toNat * r.height.toNat

private def prefer (area : Nat) (m : Monitor) (best : Nat) (other : Monitor) : Bool :=
  area > best || (area == best &&
    ((m.primary && !other.primary) || (m.primary == other.primary && m.name < other.name)))

/-- Pick maximum overlap, then primary, then lowest name atom. Before
placement, prefer primary and then lowest atom. A known off-screen or
empty window has no monitor. A decoded snapshot has unique atoms. -/
def choose (monitors : Array Monitor) (window : Option IRect) : Option Monitor := Id.run do
  let mut result : Option Monitor := none
  let mut best := 0
  for m in monitors do
    if m.width == 0 || m.height == 0 then continue
    let area := (window.map (fun w => overlap w m)).getD 1
    if area == 0 then continue
    if let some other := result then
      if !prefer area m best other then continue
    best := area
    result := some m
  return result

/-- Each physical axis must imply 48–384 dpi. One inch is 127/5 mm.
All input factors are at most 32 bits and products use exact naturals. -/
private def plausible (px mm : Nat) : Bool :=
  mm > 0 && 240*mm ≤ 127*px && 127*px ≤ 1920*mm

/-- Reject axes differing by more than 20 percent. Scale is mean dpi / 96,
clamped below at one. Round to quarter steps with exact half ties upward.
For instance 96 and 100 dpi both map to one, and 144 dpi maps to 3/2. -/
def physical? (m : Monitor) : Option Scale := do
  let w := m.width.toNat
  let h := m.height.toNat
  let x := m.widthMM.toNat
  let y := m.heightMM.toNat
  guard (plausible w x && plausible h y)
  let a := w*y
  let b := h*x
  guard (5 * max a b ≤ 6 * min a b)
  let d := 240*x*y
  let quarters := max 4 ((127*(a+b)+d/2)/d)
  Scale.ofRat? ((quarters : Rat) / 4)

/-- Detect the scale for one root-relative window. Keep the original Xft
fallback separate from the previously selected monitor's scale. -/
def resolve (explicit : Option Scale) (fallback : Scale) (monitors : Array Monitor)
    (window : Option IRect) : Scale :=
  match explicit with
  | some s => s
  | none => ((choose monitors window).bind physical?).getD fallback

/-- Monitor updates never override an explicit host setting. -/
theorem resolve_explicit (scale fallback : Scale) (monitors : Array Monitor)
    (window : Option IRect) : resolve (some scale) fallback monitors window = scale := rfl

/-- Servers without active monitors retain the previous fallback policy. -/
theorem resolve_empty (fallback : Scale) (window : Option IRect) :
    resolve none fallback #[] window = fallback := by
  simp [resolve,choose]

end LeanGtk.X11.MonitorScale
