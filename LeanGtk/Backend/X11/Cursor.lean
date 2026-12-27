import LeanGtk.Backend.X11.Client
import LeanGtk.Core.PointerShape

/-! # Core X11 cursor font (Plan.md §3.4, §4.10 B-4/B-5)

Use the standard source and mask indices in X11/cursorfont.h. Open the
server's cursor font once and reuse it for the desired shapes. Each helper
submits one request through the live resource and sequence checks. On a sync
write, await its reply and retry the same operation. A creation grants a
handle only through the accepted write's `created` field. The running loop
does this through `Backend/X11/Pointer.lean`, with the same requests.
-/

namespace LeanGtk.X11.Cursor

open Ids (Handle)

variable {lim : Limits}

/-- Pointer roles backed by the core cursor font. -/
inductive Shape where
  | arrow | pointer | text | crosshair | move | wait | help
  | horizontal | vertical | northWest | northEast | southWest | southEast
  deriving DecidableEq, Repr

/-- The cursor font has a cursor for every shape that a view can name. -/
def Shape.ofPointer : PointerShape → Shape
  | .arrow => .arrow
  | .pointer => .pointer
  | .text => .text
  | .crosshair => .crosshair
  | .move => .move
  | .wait => .wait
  | .help => .help
  | .horizontal => .horizontal
  | .vertical => .vertical
  | .northWest => .northWest
  | .northEast => .northEast
  | .southWest => .southWest
  | .southEast => .southEast

/-- Different shapes get different cursors. -/
theorem Shape.ofPointer_injective {a b : PointerShape} (h : ofPointer a = ofPointer b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Each even source glyph is immediately followed by its mask. -/
def Shape.glyph : Shape → UInt16
  | .arrow => 68
  | .pointer => 60
  | .text => 152
  | .crosshair => 34
  | .move => 52
  | .wait => 150
  | .help => 92
  | .horizontal => 108
  | .vertical => 116
  | .northWest => 134
  | .northEast => 136
  | .southWest => 12
  | .southEast => 14

/-- Both glyphs are inside the 154-entry standard cursor font. -/
theorem Shape.in_range (s : Shape) : s.glyph.toNat % 2 = 0 ∧ s.glyph.toNat + 1 < 154 := by
  cases s <;> decide

/-- One pair of full-range 16-bit colors for source and background. -/
structure Colors where
  red : UInt16 := 0
  green : UInt16 := 0
  blue : UInt16 := 0
  backRed : UInt16 := 65535
  backGreen : UInt16 := 65535
  backBlue : UInt16 := 65535
  deriving DecidableEq, Repr

/-- Every shape, once. -/
def Shape.all : List Shape :=
  [.arrow,.pointer,.text,.crosshair,.move,.wait,.help,.horizontal,.vertical,.northWest,.northEast,
   .southWest,.southEast]

/-- The request that opens the cursor font under a new ID. -/
def openFontRequest : Sequence.Operation := .graphics (.openFont 0 "cursor".toUTF8)

/-- The request that makes a cursor under a new ID. -/
def createRequest (font : Handle) (shape : Shape) (c : Colors := {}) : Sequence.Operation :=
  .graphics (.createGlyphCursor 0 font.id font.id shape.glyph (shape.glyph+1)
    c.red c.green c.blue c.backRed c.backGreen c.backBlue)

/-- The request that closes the font. -/
def closeFontRequest (font : Handle) : Sequence.Operation := .graphics (.closeFont font.id)

/-- The request that sets the cursor of a window, or None. -/
def installRequest (window : Handle) (cursor : Option Handle) : Sequence.Operation :=
  .window (.changeWindowAttributes window.id (.ofList 0x4000 [(cursor.map Handle.id).getD 0]))

/-- The request that frees a cursor. -/
def freeRequest (cursor : Handle) : Sequence.Operation := .graphics (.freeCursor cursor.id)

/-- Ask the client to allocate a new core cursor font resource. -/
def openFont (s : Client.State lim) : Result (Option (Client.Write lim)) :=
  s.issue openFontRequest

/-- Use the same font generation for the glyph and mask. -/
def create (s : Client.State lim) (font : Handle) (shape : Shape) (c : Colors := {}) :
    Result (Option (Client.Write lim)) :=
  s.issue (createRequest font shape c) [font]

/-- Installed cursors keep working after the font is closed. -/
def closeFont (s : Client.State lim) (font : Handle) : Result (Option (Client.Write lim)) :=
  s.issue (closeFontRequest font) [font]

/-- Set the CWCursor attribute, or restore inheritance from the parent with None. -/
def install (s : Client.State lim) (window : Handle) (cursor : Option Handle) :
    Result (Option (Client.Write lim)) :=
  s.issue (installRequest window cursor) (window :: cursor.toList)

/-- Change the colors of a cursor without allocating another ID. -/
def recolor (s : Client.State lim) (cursor : Handle) (c : Colors) :
    Result (Option (Client.Write lim)) :=
  s.issue (.graphics (.recolorCursor cursor.id c.red c.green c.blue
    c.backRed c.backGreen c.backBlue)) [cursor]

/-- Release a live cursor. The client delays numeric reuse until acknowledgment. -/
def free (s : Client.State lim) (cursor : Handle) : Result (Option (Client.Write lim)) :=
  s.issue (freeRequest cursor) [cursor]

end LeanGtk.X11.Cursor
