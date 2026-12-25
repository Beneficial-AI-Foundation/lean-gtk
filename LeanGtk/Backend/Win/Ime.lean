import LeanGtk.Backend.Win.Backend
import LeanGtk.App.Runtime

/-! # Text of input methods on Windows (Plan.md §3.7, §4.6 H-10; docs/windows.md)

The shim sends the text of an input method, of the emoji panel and of voice typing in records of
their own. Each has the number of the editor that had the focus when the input method was turned on
for it. A text reaches the program only while that same editor still has the focus. A field for
secrets never gets a number, so the input method is off there.
-/

namespace LeanGtk.Win.Ime

variable {σ μ ε ρ : Type} {lim : Limits}

/-- A view that no input method may see: it is secret, or cannot be used. -/
def closed (cfg : Route.Config μ lim SecureAction.State) (n : LaidOut μ lim) : Bool :=
  cfg.secure n.id || n.style.hidden || n.style.disabled ||
    n.source.handlers.secretInput.isSome || A11y.roleOf n.source == .secureField

/-- The editor of this owner takes text, and what it holds is not secret. -/
def writable (route : Route.State μ lim SecureAction.State) (owner : Lifecycle.Owner) : Bool :=
  match route.editor with
  | some ed => ed.owner == owner && !ed.input.secret
  | none => (route.multiline.lookup owner).isSome

/-- The editor with the focus, if an input method may write to it. -/
def focused (w : Runtime.State σ μ lim) : Option (HitTarget μ lim × Lifecycle.Owner) := do
  guard (!w.closed && !w.closing)
  let route := w.host.route
  let t ← Route.focused route
  let owner ← Lifecycle.owner? route.session t.id
  guard (!t.path.any (closed (Host.routing w.cfg.host w.subscriptions)))
  guard (writable route owner)
  return (t, owner)

/-- What the shim is told: the number of the editor, or 0 for no input method, and the place of its
caret in device pixels, for the list of the input method. -/
structure Ask where
  /-- The number that comes back with the text. -/
  serial : UInt32 := 0
  /-- The caret. -/
  caret : IRect := .empty
  deriving DecidableEq, Repr

-- The shim takes coordinates of 32 bits. A caret outside of every window is of no use.
private def within (x : Int) : Int := max (-32768) (min 32767 x)

/-- Where the caret of this editor is, in device pixels. -/
def caret (w : Runtime.State σ μ lim) (t : HitTarget μ lim) (owner : Lifecycle.Owner) : IRect :=
  let r : Rect := (do
    match w.host.route.editor with
    | some ed =>
      let b := ed.input.buffer
      return Field.caret (← t.node.paragraph) t.node.frame t.node.textOrigin (b.anchor, b.caret)
    | none =>
      let ed ← w.host.route.multiline.lookup owner
      let e := (← Route.editorBinding t).reflow (some (Route.visual ed)) t.node.box.size
      return .ofOriginSize (t.node.origin + e.caret.origin) e.caret.size).getD t.node.frame
  let p := w.cfg.context.scale.snapRectAt ⟨0, 0⟩ r
  ⟨within p.x0, within p.y0, within p.x1, within p.y1⟩

/-- What a record says about the text of an input method. -/
inductive Kind where
  /-- Finished text. -/
  | commit
  /-- Unfinished text, which replaces the unfinished text before it. -/
  | preedit
  deriving DecidableEq, Repr

/-- One piece of a text. A text that does not fit into a record comes in several. -/
structure Piece where
  /-- The number of the editor. -/
  serial : UInt32
  /-- What it is. -/
  kind : Kind
  /-- More pieces follow. -/
  more : Bool
  /-- How many units came before this piece. -/
  start : Nat
  /-- The caret in the unfinished text, counted in units. -/
  cursor : Nat
  /-- The text of the piece, in UTF-16. -/
  units : List UInt16
  deriving DecidableEq, Repr

/-- Read a record with tag 19. `none` for the other records. -/
def notice? (b : ByteArray) : Result (Option Piece) := do
  if b.extract 0 4 != ⟨#[19, 0, 0, 0]⟩ then return none
  let (r, rest) ← Event.parse b
  if rest.pos != 128 || b.size != 128 || r.code == 0 || r.again > 1 || r.lines > 1 ||
      r.x < 0 || r.y < 0 ||
      r != { tag := 19, code := r.code, again := r.again, lines := r.lines, x := r.x, y := r.y,
             units := r.units } then
    throw (.malformed "Win32" 0 "input method record")
  return some ⟨r.code, if r.lines = 0 then .commit else .preedit, r.again == 1, r.y.toNat,
    r.x.toNat, r.units⟩

/-- Line ends of the toolkit, and no other control characters. -/
def clean (text : String) : String :=
  .ofList ((text.toList.map fun c => if c = '\r' then '\n' else c).filter fun c =>
    c = '\n' ∨ c = '\t' ∨ (' ' ≤ c ∧ c ≠ Char.ofNat 127))

/-- The event for a complete text. Halves of characters are left out. An empty unfinished text ends
the composition, and an empty finished one does nothing. -/
def event (kind : Kind) (cursor : Nat) (bytes : ByteArray) : Option TextEvent :=
  let text := clean (Clipboard.units bytes).text
  match kind with
  | .commit => if text = "" then none else some (.commit text)
  | .preedit =>
    if text = "" then some .cancel
    else
      let before := (clean (Clipboard.units (bytes.extract 0 (2 * cursor))).text).length
      some (.preedit text (min before text.length))

/-- The pieces of a text so far, in bytes. `none` after a text that was too long, until its last
piece. -/
structure Pieces where
  /-- What came so far. -/
  bytes : Option ByteArray := some .empty
  /-- How many units came. -/
  count : Nat := 0

/-- Take one more piece. The answer is the complete text after the last one. The size is checked
before the piece is kept. -/
def Pieces.take (lim : Limits) (s : Pieces) (p : Piece) :
    Result (Pieces × Option (Result (Option TextEvent))) := do
  if p.start ≠ s.count then throw (.protocol "Win32" "a piece of a text is missing")
  let bytes := s.bytes.bind fun b =>
    if b.size + 2 * p.units.length ≤ lim.paragraphBytes then some (p.units.foldl Clipboard.push b)
    else none
  if p.more then return ({ bytes, count := s.count + p.units.length }, none)
  return ({}, some (match bytes with
    | some b => .ok (event p.kind p.cursor b)
    | none => .error (.limitExceeded .paragraphBytes (lim.paragraphBytes + 1) lim.paragraphBytes)))

/-- Write a text into the editor that it was meant for. If another one has the focus by now, or
none, nothing happens. -/
def deliver (s : Backend.State σ μ ε ρ lim) (owner : Lifecycle.Owner) (text : TextEvent) :
    Option (Result (Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε)) :=
  if (focused s.runtime).any (·.2 == owner) then some (s.write text) else none

/-- What the loop remembers about input methods. -/
structure State where
  /-- The editor that the last number was given to. -/
  editor : Option Lifecycle.Owner := none
  /-- The last number. -/
  number : UInt32 := 0
  /-- What the shim should know. -/
  wish : Ask := {}
  /-- What it knows. It starts without an input method. -/
  told : Ask := {}
  /-- The text whose pieces are still coming. -/
  pieces : Pieces := {}
  /-- A complete text that waits for the runtime, with its editor. -/
  typed : Option (Lifecycle.Owner × TextEvent) := none

/-- The next number, never 0. -/
def following (n : UInt32) : UInt32 := if n + 1 = 0 then 1 else n + 1

/-- After a step of the program. Another editor gets another number, and what was meant for the last
one is dropped. The caret can only move with a new picture. -/
def State.follow (s : State) (w : Runtime.State σ μ lim) (published : Bool) : State :=
  match focused w with
  | none => { s with editor := none, wish := {}, pieces := {}, typed := none }
  | some (t, owner) =>
    if s.editor = some owner then
      if published then { s with wish.caret := caret w t owner } else s
    else
      let number := following s.number
      { s with editor := some owner, number, wish := ⟨number, caret w t owner⟩, pieces := {}
               typed := none }

/-- What to tell the shim now. The focus is looked up once more. -/
def State.ask (s : State) (w : Runtime.State σ μ lim) : Ask :=
  match focused w with
  | some (_, owner) => if s.editor = some owner then s.wish else {}
  | none => {}

/-- Take a record. Text for another number than the present one is dropped. The error is the reason
why a text was refused. -/
def State.take (s : State) (lim : Limits) (p : Piece) : Result (State × Option Error) := do
  let some owner := s.editor | return (s, none)
  if p.serial ≠ s.number then return (s, none)
  let (pieces, done) ← s.pieces.take lim p
  let s := { s with pieces }
  match done with
  | none | some (.ok none) => return (s, none)
  | some (.error e) => return (s, some e)
  | some (.ok (some text)) => return ({ s with typed := some (owner, text) }, none)

end LeanGtk.Win.Ime
