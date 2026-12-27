import LeanGtk.App.MenuCommands
import LeanGtk.Core.Bytes.Writer
import Std.Data.HashSet.Basic

/-! # AppKit command menus (Plan.md §3.4, §4.6 H-7, §4.10 B-9, R-PDF-5, R-PDF-11)

Keep one snapshot chain for the host lifetime. Publish the same command
table as the installed route, only for a committed presentation. Replace
the native menu atomically. A failed replacement must stop dispatch, and
teardown must clear the menu before another window can accept actions.
The main thread retains each item's original revision and tag together.
Resolve that pair on the worker against the *current* installed snapshot
at delivery, after draining continuations. Never turn a click into a
synthetic key. A choice gives a user activation only through `Snapshot.choose`:
for a row of the current snapshot whose command asks for it, and only if the
shim reports that a mouse or key event caused the choice.

Shortcut hints are display text only. Leave key equivalents empty so that
text, scope, conflict and repeat handling stay with Shortcut.routeEvent.
As in Menu.Item.node, scope affects keyboard routing, while direct selection
uses the presented row's enabled flag.
-/

namespace LeanGtk.Mac.Menu

variable {μ : Type} {lim : Limits}

/-- Native metadata only. Tags start at one in declaration order, even
when rows in different groups were interleaved. -/
structure Item where
  key : String
  title : String
  hint : String
  tag : UInt32
  enabled : Bool
  deriving Repr, DecidableEq

/-- A localized heading and its rows in the order used by MenuBar. -/
structure Group where
  key : String
  title : String
  items : Array Item
  deriving Repr, DecidableEq

/-- A successfully checked menu. Only Lean retains application messages.
Disabled items have no target. -/
structure Snapshot (μ : Type) (lim : Limits) where
  private mk ::
  revision : UInt64
  groups : Array Group
  private targets : Array (Option (μ × Option (UserActivation → μ)))

/-- Initial state before the host installs any menu. Do not reset the
counter while callbacks from an earlier publication can still arrive. -/
def Snapshot.empty (μ : Type) (lim : Limits) : Snapshot μ lim := ⟨0,#[],#[]⟩

/-- The message of an enabled row of this revision, and `Command.activated` of its command. -/
def Snapshot.target (s : Snapshot μ lim) (revision : UInt64) (tag : UInt32) :
    Option (μ × Option (UserActivation → μ)) :=
  if revision ≠ s.revision ∨ tag = 0 then none else s.targets[tag.toNat - 1]?.join

/-- Validate a native selection using the original revision and tag.
An unknown, disabled or obsolete item cannot produce a message. -/
def Snapshot.lookup (s : Snapshot μ lim) (revision : UInt64) (tag : UInt32) : Option μ :=
  (s.target revision tag).map Prod.fst

/-- Even if a new row occupies the same slot, the old action cannot target it. -/
theorem Snapshot.lookup_stale (s : Snapshot μ lim) (revision : UInt64) (tag : UInt32)
    (stale : revision ≠ s.revision) : s.lookup revision tag = none := by
  simp [lookup,target,stale]

/-- The message for a choice, and the ledger after it. `none` if `lookup` finds no row. A token is
issued only if the command has `activated` and the user caused the choice. -/
def Snapshot.choose (s : Snapshot μ lim) (ledger : Activation.State) (revision : UInt64)
    (tag : UInt32) (cause : Activation.Cause) : Option (Activation.State × μ) :=
  match s.target revision tag with
  | none => none
  | some (message,none) => some (ledger,message)
  | some (message,some activated) =>
    match ledger.choose cause with
    | (next,some token) => some (next,activated token)
    | (_,none) => some (ledger,message)

-- The shim can always enforce the project caps even if the application
-- selects larger limits. In particular all lengths and tags fit UInt32.
private def check (limits : Limits) (kind : LimitKind) (n : Nat) : Result Unit := do
  limits.check kind n
  Limits.default.check kind n

private def text (limits : Limits) (value : String) : Result Unit := do
  check limits .paragraphBytes value.utf8ByteSize
  if value.contains '\x00' then throw (.invalidArgument "NUL in menu string")

private def key (limits : Limits) (value : String) : Result Unit := do
  text limits value
  if value.isEmpty then throw (.invalidArgument "empty menu key")

private def label (limits : Limits) (value fallback : String) : Result String := do
  text limits value
  if !value.trimAscii.isEmpty then return value
  text limits fallback
  return fallback

private def shortcut (limits : Limits) (chord : Option Shortcut.Chord) : Result String := do
  let some c := chord | return ""
  if let .function n := c.key then
    if n > 0xffffffff then throw (.invalidArgument "invalid menu function key")
  let hint := LeanGtk.Menu.hint c
  text limits hint
  return hint

private def string (w : Bytes.Writer) (s : String) : Bytes.Writer :=
  (w.u32le s.utf8ByteSize.toUInt32).append s.toUTF8

private def encode (revision : UInt64) (groups : Array Group) (size : Nat) : Result ByteArray := do
  let mut w := (Bytes.Writer.empty size).u32le 0x314d474c
  w := ((w.u32le revision.toUInt32).u32le (revision >>> 32).toUInt32).u32le groups.size.toUInt32
  for g in groups do
    w := string (string (w.u32le g.items.size.toUInt32) g.key) g.title
    for row in g.items do
      w := (w.u32le row.tag).u32le (if row.enabled then 1 else 0)
      w := string (string (string w row.key) row.title) row.hint
  if w.size != size then throw (.protocol "AppKit" "menu size mismatch")
  return w.bytes

/-- Prepare one replacement, checking all keys, counts and total wire
size before allocating the packet. Publishing an empty table clears the
menu. Each replacement advances the revision, even if labels are unchanged.

LGM1 layout, little endian without padding. The 16-byte header is ASCII
LGM1, u64 revision, u32 group count. Each group is u32 item count, key,
title, then its items. Each item is u32 tag, u32 enabled (0 or 1), key,
title, shortcut hint. Every string is a u32 byte count and exactly that
many NUL-free UTF-8 bytes. The receiver must consume the entire packet. -/
def Snapshot.publish (s : Snapshot μ lim) (table : MenuCommands.Table μ)
    (title : String → String := id) : Result (Snapshot μ lim × ByteArray) := do
  if s.revision == 0xffffffffffffffff then throw (.invalidArgument "menu revision exhausted")
  let revision := s.revision + 1
  let mut groups : Array Group := #[]
  let mut targets : Array (Option (μ × Option (UserActivation → μ))) := #[]
  let mut indices : Std.HashMap String Nat := ∅
  let mut seen : Std.HashSet (String × String) := ∅
  let mut size := 16
  check lim .displayReply size
  for row in table.rows do
    key lim row.group
    key lim row.item.key
    let address := (row.group,row.item.key)
    if seen.contains address then throw (.invalidArgument "duplicate item key within menu")
    seen := seen.insert address
    let index := indices[row.group]?.getD groups.size
    if index == groups.size then
      check lim .children (groups.size+1)
      let heading ← label lim (title row.group) "Menu"
      size := size + 12 + row.group.utf8ByteSize + heading.utf8ByteSize
      check lim .displayReply size
      indices := indices.insert row.group index
      groups := groups.push ⟨row.group,heading,#[]⟩
    let some group := groups[index]? | throw (.protocol "AppKit" "missing menu group")
    check lim .children (group.items.size+1)
    check lim .nodes (groups.size+targets.size+1)
    let name ← label lim row.item.title "Menu item"
    let hint ← shortcut lim row.item.shortcut
    size := size + 20 + row.item.key.utf8ByteSize + name.utf8ByteSize + hint.utf8ByteSize
    check lim .displayReply size
    let tag := (targets.size+1).toUInt32
    let item : Item := ⟨row.item.key,name,hint,tag,row.item.enabled⟩
    groups := groups.modify index fun g => {g with items := g.items.push item}
    targets := targets.push (if item.enabled then some (row.item.message,row.activated) else none)
  return (⟨revision,groups,targets⟩,← encode revision groups size)

end LeanGtk.Mac.Menu
