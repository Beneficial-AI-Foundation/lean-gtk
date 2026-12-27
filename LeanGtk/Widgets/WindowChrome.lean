import LeanGtk.Widgets.Layer
import LeanGtk.Tree.Paint

/-! # Trusted full-screen identity and status line (Plan.md §4.6 H-1, R-PDF-6, R-PDF-9)

Build the chrome from host-owned window state and the actual logical client
size. Supply a trusted application name, never the document's title. Place
`view` at the window origin under tight constraints. Put every document layer
inside its content slot. Input and painting then share the same clipped tree.

For a host that transforms or adds layers *after* layout (including retiring
paint from a previous size), use `composite` as the final pass before display
list validation and damage calculation. Supply separately painted `bars`
from this size and scale. Use `hit` for new content hits. Keep the strip while
full screen is requested or active, including during the WM round trip.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk

/-- A single line of window status with a separate semantic label. The
enclosing band provides the final size and clip. -/
def StatusLine {μ : Type} (message : String) : View μ :=
  let message := Field.singleLine message
  (Text message).font .caption |>.foreground .primary |>.accessibilityLabel ("Status: " ++ message)

/-- Trusted state, independent of the content subtree. -/
structure WindowChrome where
  /-- Size of the window content in logical pixels. -/
  size : Size
  /-- The application's name in the strip. A blank name becomes "Application". -/
  identity : String
  /-- Show the strip above the content. It is 32 logical pixels high, or as high as a smaller
  window. -/
  fullScreen : Bool := true
  /-- Text of the status line below the content, at most 24 logical pixels high. `none` shows no
  line. -/
  status : Option String := none
  deriving DecidableEq, Repr

namespace WindowChrome
variable {μ : Type} {lim : Limits}

private def top (w : WindowChrome) : Len :=
  if w.fullScreen then min 32 (max 0 w.size.h) else 0

private def bottom (w : WindowChrome) : Len :=
  let height := max 0 w.size.h
  if w.status.isSome then max w.top (height - 24) else height

/-- Top band. On a short window, identity has priority over all other ink. -/
def strip (w : WindowChrome) : Rect := ⟨0,0,max 0 w.size.w,w.top⟩

/-- The only area available to content, including popovers and tooltips. -/
def body (w : WindowChrome) : Rect := ⟨0,w.top,max 0 w.size.w,w.bottom⟩

/-- Bottom band. Empty when no message is supplied. -/
def statusFrame (w : WindowChrome) : Rect := ⟨0,w.bottom,max 0 w.size.w,max 0 w.size.h⟩

/-- A shared logical boundary belongs to the lower band only. -/
theorem separate (w : WindowChrome) (p : Point) : ¬ (w.strip.contains p ∧ w.body.contains p) :=
  fun h => Int.not_lt.mpr h.2.2.2.1 h.1.2.2.2

/-- The status line does not overlap interactive content either. -/
theorem status_separate (w : WindowChrome) (p : Point) :
    ¬ (w.statusFrame.contains p ∧ w.body.contains p) :=
  fun h => Int.not_lt.mpr h.1.2.2.1 h.2.2.2.2

private def slot (w : WindowChrome) (r : Rect) (v : View μ) : View μ :=
  let panel := v.frame (width := some r.width) (height := some r.height)
    (alignment := {horizontal := .leading,vertical := .top})
  panel.clipped |>.insets {top := r.y0, bottom := max 0 w.size.h - r.y1}

private def label (r : Rect) (v : View μ) (color : ColorValue) : View μ :=
  (v.insets {leading := 8,trailing := 8}).frame (width := some r.width) (height := some r.height)
    (alignment := {horizontal := .leading}) |>.background color |>.clipped

/-- Non-interactive chrome, painted last. Use this alone for the trusted
pass when clipping a separately composited animation or remote drawing. -/
def bars (w : WindowChrome) : View μ :=
  (ZStack (alignment := {horizontal := .leading,vertical := .top}) do
    if let some message := w.status then
      w.slot w.statusFrame (label w.statusFrame (StatusLine message) .surface) |>.id "status"
    if w.fullScreen then
      let name := Field.singleLine w.identity
      let name := if name.trimAscii.isEmpty then "Application" else name
      let title := (Text name).font .headline |>.foreground .onAccent
      w.slot w.strip (label w.strip title .accent) |>.id "identity")
    |>.clipped

/-- Host-owned frames isolate the document even when it declares offsets,
overflowing children or its own drawing. Pass a content-local size to layers. -/
def view (w : WindowChrome) (content : ViewM μ PUnit) : View μ :=
  (ZStack (alignment := {horizontal := .leading,vertical := .top}) do
    w.slot w.body content |>.id "content"
    w.bars |>.id "chrome")
    |>.clipped

/-- Dispatch new content hits only in the current logical viewport. -/
def hit (w : WindowChrome) (root : LaidOut μ lim) (p : Point)
    (accept : Retained μ → Bool := HitTarget.defaultAccept) : Option (HitTarget μ lim) :=
  if w.body.contains p then hitTest root p accept else none

/-- Even a custom hit policy cannot grant an initial hit inside the strip. -/
theorem hit_strip (w : WindowChrome) (root : LaidOut μ lim) (p : Point)
    (accept : Retained μ → Bool) (h : w.strip.contains p) : w.hit root p accept = none := by
  have outside : ¬ w.body.contains p := fun hb => w.separate p ⟨h,hb⟩
  simp [hit,outside]

/-- The ordinary hit tester also rejects every descendant of the clipped
body panel on the strip. This uses the actual ancestor chain of a hit. -/
theorem excludes_body (w : WindowChrome) (root panel : LaidOut μ lim) (p : Point)
    (accept : Retained μ → Bool) (target : HitTarget μ lim) (hp : w.strip.contains p)
    (frame : panel.frame = w.body) (clip : panel.box.clip)
    (found : hitTest root p accept = some target) : panel ∉ target.ancestors := by
  intro ancestor
  have eligible := ((HitTarget.hit_iff root p accept target).mp found).1
  have inside := (eligible.2.2.2 panel ancestor).2.2.2.2.2.1 clip
  rw [frame] at inside
  exact w.separate p ⟨hp,inside⟩

/-- A certified clipped body panel cannot emit strip ink, even in isolation. -/
theorem body_ink (w : WindowChrome) (s : Scale) (panel : PaintedTree)
    (frame : panel.root.frame = s.snapRectAt ⟨0,0⟩ w.body) (clip : panel.root.clips)
    (p : Px) (dst : Rgba) (hp : (s.snapRectAt ⟨0,0⟩ w.strip).contains ⟨p.1,p.2⟩) :
    ⟦panel.displayList⟧ p dst = dst := by
  apply Classical.byContradiction
  intro changed
  have inside := panel.inside_frame clip _ (panel.contains_ink p dst changed)
  rw [frame] at inside
  exact s.snapRectAt_disjoint ⟨0,0⟩ w.separate _ ⟨hp,inside⟩

/-- Put a final device clip around all untrusted drawing. The trusted
chrome argument is the display list from `bars` at this same scale. -/
def composite (w : WindowChrome) (s : Scale) (content chrome : DisplayList) : DisplayList :=
  .container [.clip (.rect (s.snapRectAt ⟨0,0⟩ w.body)) content,chrome]

/-- Arbitrary content, including transformed layers and custom drawing,
cannot alter any strip pixel at any exact rational device scale. -/
theorem composite_strip (w : WindowChrome) (s : Scale) (content chrome : DisplayList)
    (p : Px) (dst : Rgba) (hp : (s.snapRectAt ⟨0,0⟩ w.strip).contains ⟨p.1,p.2⟩) :
    ⟦w.composite s content chrome⟧ p dst = ⟦chrome⟧ p dst := by
  have outside : ¬ (s.snapRectAt ⟨0,0⟩ w.body).contains ⟨p.1,p.2⟩ :=
    fun h => s.snapRectAt_disjoint ⟨0,0⟩ w.separate _ ⟨hp,h⟩
  rw [composite,DisplayList.denote_cons,DisplayList.denote_clip_rect,Buf.ite_neg outside,
      DisplayList.denote_cons,DisplayList.denote_empty]

end WindowChrome
end LeanGtk
