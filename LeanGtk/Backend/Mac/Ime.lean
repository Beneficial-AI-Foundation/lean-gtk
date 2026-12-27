import LeanGtk.Backend.Mac.Event
import LeanGtk.Backend.Win.Ime
import LeanGtk.Core.Bytes.Writer

/-! # Text of input methods on macOS (Plan.md §3.4, §4.6 H-10, §4.10 B-1, B-6; docs/requests-plan.md §5.11)

After each frame the loop tells the shim the number of the editor that may take composed text, and
the rectangle of its caret, or 0 for none. The shim sends composed text in records of their own. Each
carries the number that the shim had when AppKit gave it the text. A text reaches the program only
while the editor with that number still has the focus. A field for secrets never gets a number.

## The record `LTX1`

All words are unsigned, 32 bits, little endian. There is no padding, and nothing follows the text.

| Offset | Size | Field |
|---|---|---|
| 0 | 4 | the ASCII bytes `LTX1`, as a word `0x3158544c` |
| 4 | 4 | the number of the editor, not 0 |
| 8 | 4 | kind: 1 commit, 2 pre-edit, 3 cancel, 4 replace |
| 12 | 4 | kind 2: `location` of the selection in the pre-edit; kind 4: the size of the old text; in UTF-16 units |
| 16 | 4 | `length` of that selection, in UTF-16 units |
| 20 | 4 | `n`, the number of bytes of the text |
| 24 | `n` | the text in UTF-8, without a final zero |

For kind 2 the words at 12 and 16 are the `selectedRange` of `setMarkedText:` as AppKit gave it. A value that
does not fit, such as `NSNotFound`, is sent as `0xffffffff`. For the kinds 1 and 3 both are 0. For
kind 3 `n` is 0. The shim checks nothing else: a place after the end or inside a surrogate pair is
repaired here (`caretOf`).

For kind 4 the text is the old text and then the new one, with nothing between. The word at 12 says how
many units the old one has, and the word at 16 is 0. The old text has 1 to `TextEvent.replaceable`
characters and the new one at least 1. Neither has control characters besides tabs and line ends. A
record that breaks these rules is refused.

If the shim has to drop a text, because it is too long, no Unicode, or the queue is crowded, it sends the 24
bytes alone with `n` = 1. This record is refused, so the loss is counted and the composition ends.

## The accent menu of a held key, and what AppKit learns

AppKit offers this menu only to a client that has a place for its caret, and then asks for the letter
before it to be replaced. The shim must not tell it anything of the program's text. So it keeps a text of
its own, `lgtkTyped` in `c/macos/lgtk_ime.inc`. This has only what the input context of the view itself
handed over as finished text for the present editor, at most 256 units of it. It is forgotten with every
key that is not simply its own letter, a shortcut, a click, a row of a menu, the loss of the focus and a
new number. AppKit is told the end of this text as the selection, and may read it. So all that it learns
are letters that went through it a moment ago. What it asks to replace has to lie in this text, and the
record names the old letters. The editor carries it out only if they stand directly before its caret
(`TextEvent.replace`). If the program has moved the caret or changed the text in between, the
replacement is dropped, and nothing is inserted beside the old letter. One case stays: if the program by
itself moved the caret behind the same letter at another place, that letter is exchanged.
-/

namespace LeanGtk.Mac.Ime
open Bytes

variable {σ μ : Type} {lim : Limits}

/-! ## Records -/

/-- What a record says. -/
inductive Kind where
  /-- Finished text. It takes the place of the unfinished text. -/
  | commit
  /-- Unfinished text, which takes the place of the unfinished text before it. -/
  | preedit
  /-- The unfinished text is dropped. -/
  | cancel
  /-- Finished text takes the place of other finished text, directly before the caret. -/
  | replace
  deriving DecidableEq, Repr, Inhabited

/-- The number of a kind in the record. -/
def Kind.code : Kind → UInt32
  | .commit => 1
  | .preedit => 2
  | .cancel => 3
  | .replace => 4

/-- The kind with this number. -/
def Kind.ofCode? (n : UInt32) : Option Kind :=
  if n = 1 then some .commit else if n = 2 then some .preedit else if n = 3 then some .cancel
  else if n = 4 then some .replace else none

/-- The content of a record `LTX1`. -/
structure Record where
  /-- The number of the editor that the text was composed for. -/
  editor : UInt32
  /-- What to do with the text. -/
  kind : Kind
  /-- Where the selection in the unfinished text begins, in UTF-16 units. The caret is drawn there.
  For `Kind.replace` it is the size of the old text, with which `text` begins. -/
  location : UInt32 := 0
  /-- How long this selection is, in UTF-16 units. The toolkit draws only a caret and does not use
  it. -/
  length : UInt32 := 0
  /-- The text. -/
  text : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- The four ASCII bytes `LTX1`. -/
def magic : UInt32 := 0x3158544c

/-- Bytes before the text. -/
def headerSize : Nat := 24

/-- The bytes of a record, as the shim writes them. The reference for the decoder. -/
def Record.encode (r : Record) : ByteArray :=
  (((((((Writer.empty (headerSize + r.text.utf8ByteSize)).u32le magic).u32le r.editor).u32le
    r.kind.code).u32le r.location).u32le r.length).u32le r.text.utf8ByteSize.toUInt32).append
      r.text.toUTF8 |>.bytes

/-- The largest record that is read. A loop gives this bound to the native call. -/
def most (lim : Limits) : Nat := min lim.displayReply (headerSize + min lim.paragraphBytes 0xffffffff)

/-- How many UTF-16 units a character has. -/
def width (c : Char) : Nat := if c.toNat < 0x10000 then 1 else 2

/-- How many whole characters lie in the first `units` UTF-16 units, added to `count`. A character of
which only the first half lies there does not count. -/
def whole : List Char → (units : Nat) → (count : Nat := 0) → Nat
  | [], _, count => count
  | c :: cs, units, count =>
    if width c ≤ units then whole cs (units - width c) (count + 1) else count

/-- The old and the new text of a replacement. `none` if the word at 12 is not the end of a character
in the text, or if a rule for them is broken. -/
def Record.exchange? (r : Record) : Option (String × String) :=
  let cs := r.text.toList
  let n := whole cs r.location.toNat
  if ((cs.take n).map width).sum = r.location.toNat ∧ 0 < n ∧ n ≤ TextEvent.replaceable ∧
      n < cs.length ∧ Win.Ime.clean r.text = r.text then
    some (.ofList (cs.take n), .ofList (cs.drop n))
  else none

/-- The rules for the fields, besides their layout. -/
def Record.Fits (lim : Limits) (r : Record) : Prop :=
  r.editor ≠ 0 ∧
    (r.kind ≠ .preedit → (r.kind = .replace ∨ r.location = 0) ∧ r.length = 0) ∧
    (r.kind = .cancel → r.text = "") ∧ headerSize + r.text.utf8ByteSize ≤ most lim ∧
    (r.kind = .replace → r.exchange?.isSome)

instance (lim : Limits) (r : Record) : Decidable (r.Fits lim) := by
  unfold Record.Fits; exact inferInstance

/-- This record is a text of an input method, also when it has 128 bytes like an event. -/
def isText (b : ByteArray) : Bool := b.extract 0 4 == "LTX1".toUTF8

private def bad (pos : Nat) (what : String) : Error := .malformed "AppKit text" pos what

/-- Read one whole record. The size is checked before anything is copied. -/
def decode (lim : Limits) (b : ByteArray) : Result Record :=
  if b.size > most lim then .error (.limitExceeded .displayReply b.size (most lim)) else do
    let r := Reader.ofBytes b "AppKit text"
    let (tag, r) ← r.u32le
    let (editor, r) ← r.u32le
    let (code, r) ← r.u32le
    let (location, r) ← r.u32le
    let (length, r) ← r.u32le
    let (size, r) ← r.u32le
    let (bytes, r) ← r.bytesN size.toNat
    if tag ≠ magic then throw (bad 0 "not a text record")
    if r.pos ≠ b.size then throw (bad r.pos "bytes after the text")
    let some kind := Kind.ofCode? code | throw (bad 8 "unknown kind")
    let some text := String.fromUTF8? bytes | throw (bad headerSize "invalid UTF-8")
    let out : Record := { editor, kind, location, length, text }
    if out.Fits lim then return out else throw (bad 4 "fields that do not belong to this kind")

/-! ## Text and caret -/

/-- The caret in characters of the text that the program gets, from a place in UTF-16 units of the
text that AppKit gave. After the end means at the end, and between two halves means before the
character. -/
def caretOf (text : String) (units : Nat) : Nat :=
  let cs := text.toList
  min (Win.Ime.clean (.ofList (cs.take (whole cs units)))).length (Win.Ime.clean text).length

/-- What the editor is given. The text keeps no control characters but tabs and line ends. Without
any text left, the composition ends: that is what AppKit means by an empty commit or pre-edit. -/
def Record.event (r : Record) : TextEvent :=
  let text := Win.Ime.clean r.text
  match r.kind with
  | .cancel => .cancel
  | .commit => if text = "" then .cancel else .commit text
  | .preedit => if text = "" then .cancel else .preedit text (caretOf r.text r.location.toNat)
  | .replace => match r.exchange? with
    | some (old, new) => .replace old new
    | none => .cancel

/-! ## Keys -/

/-- Whether a key record may insert text by itself. `editor` is the number that the shim had when it
got the key, and which the record carries. With a number the text of the key comes in a record
`LTX1`, so the key must not bring it a second time. -/
def typesText (editor : UInt32) : Bool := editor == 0

/-- The events of a key record that the shim made while it had this number. -/
def keyEvents (editor : UInt32) (e : Mac.Event) : List RawEvent :=
  if typesText editor then e.events else [e.raw]

/-! ## The place of the caret -/

private def point (scale : Scale) (x : Int) : Int :=
  max (-2147483647) (min 2147483647 (roundHalf ((x : Rat) * 64 / scale.factor)))

/-- Device pixels in 1/64 point, the unit of every coordinate in the macOS shim. The result fits into
32 bits. -/
def points (scale : Scale) (r : IRect) : IRect :=
  ⟨point scale r.x0, point scale r.y0, point scale r.x1, point scale r.y1⟩

/-- The caret of this editor in 1/64 point from the top left corner of the content.
`Win.Ime.caret` gives device pixels, which is what Windows wants and AppKit does not. -/
def caret (w : Runtime.State σ μ lim) (t : HitTarget μ lim) (owner : Lifecycle.Owner) : IRect :=
  points w.cfg.context.scale (Win.Ime.caret w t owner)

/-! ## From the shim to the editor -/

/-- What the loop remembers about input methods. In `wish` and `told` the caret is in 1/64 point. -/
structure State where
  /-- The editor that the present number was given to, while it can take text. -/
  editor : Option Lifecycle.Owner := none
  /-- The last number that was given out. -/
  number : UInt32 := 0
  /-- What the shim should know. -/
  wish : Win.Ime.Ask := {}
  /-- What it knows. It starts without an editor. -/
  told : Win.Ime.Ask := {}
  /-- The editor that was given unfinished text last, until that text ended. -/
  composing : Option Lifecycle.Owner := none
  /-- Texts for `editor` that wait for the runtime, the oldest first. -/
  waiting : List TextEvent := []

/-- After a step of the program. Another editor gets another number, and what was meant for the last
one is dropped. If an editor gets a new number while it still shows unfinished text of the old one,
that text is cancelled. (When the focus goes to another editor, or the window loses it, the runtime
has dropped the unfinished text already.) The caret can only move with a new picture. -/
def State.follow (s : State) (w : Runtime.State σ μ lim) (published : Bool) : State :=
  match Win.Ime.focused w with
  | none => { s with editor := none, wish := {}, waiting := [] }
  | some (t, owner) =>
    if s.editor = some owner then
      if published then { s with wish.caret := caret w t owner } else s
    else
      let number := Win.Ime.following s.number
      let same := s.composing = some owner
      { s with
        editor := some owner, number, wish := ⟨number, caret w t owner⟩
        waiting := if same then [.cancel] else []
        composing := if same then s.composing else none }

/-- What to tell the shim now. The focus is looked up once more. -/
def State.ask (s : State) (w : Runtime.State σ μ lim) : Win.Ime.Ask :=
  match Win.Ime.focused w with
  | some (_, owner) => if s.editor = some owner then s.wish else {}
  | none => {}

/-- Take the bytes of a record. Text for another number than the present one is dropped without a
word: it was composed before the focus moved. The error is the reason why a record was refused. The
composition is cancelled then, because the editor may show text that the refused record replaced. -/
def State.take (s : State) (lim : Limits) (b : ByteArray) : State × Option Error :=
  match decode lim b with
  | .error e =>
    (if s.editor.isSome ∧ s.waiting.length < lim.eventQueue then
      { s with waiting := s.waiting ++ [.cancel] } else s, some e)
  | .ok r =>
    if s.editor.isNone ∨ r.editor ≠ s.number then (s, none)
    else if s.waiting.length < lim.eventQueue then
      ({ s with waiting := s.waiting ++ [r.event] }, none)
    else (s, some (.limitExceeded .eventQueue (s.waiting.length + 1) lim.eventQueue))

-- An editor drops a replacement while it shows unfinished text, so that text stays.
private def composes (s : State) : TextEvent → Option Lifecycle.Owner
  | .preedit .. => s.editor
  | .replace .. => s.composing
  | _ => none

/-- The next text to write, which leaves the queue. The loop gives it to the runtime at once, as the
event `RawEvent.text`. If the editor has lost the focus by now, nothing is written and the queue is
dropped. -/
def State.release (s : State) (w : Runtime.State σ μ lim) : State × Option TextEvent :=
  match s.waiting with
  | [] => (s, none)
  | text :: rest =>
    if (Win.Ime.focused w).any (fun x => s.editor = some x.2) then
      ({ s with waiting := rest, composing := composes s text }, some text)
    else ({ s with waiting := [] }, none)

end LeanGtk.Mac.Ime
