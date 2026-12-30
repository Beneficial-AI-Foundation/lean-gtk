import Tests.Fuzz.Wayland.Wire

/-!
# The clipboard of a hostile compositor (Plan.md §4.10 B-4, B-7, §4.11 C-1, §9;
docs/wayland-clipboard-plan.md §5.2 to §5.7)

`Tests/Fuzz/Wayland/Session.lean` plays the compositor. This file is its part for
`wl_data_device_manager`, `wl_data_device`, `wl_data_offer` and `wl_data_source`. It is written from
the protocol (`wayland.xml`) and the plan and calls nothing of `Backend/Wayland`. It has two sides.

**The compositor's side** knows what it has introduced and what the client has destroyed (`live`,
`sources`). The client may destroy each offer once and use only offers that live, `receive` names a
type that the compositor has named, and a source gets its five types before its one `set_selection`.

**The model of the client** says for every message which requests must follow, what becomes of the
descriptor of a `send`, which requests of the program are refused, and which text goes to whom.
After every message both sides must agree: the offers that live are the introduced one, the selection
and the drag, and no others.

Where the protocol leaves the client a choice, the plan decides:

* an event for a number of the compositor's range that is not in use is ignored. It may have been on
  its way when the offer was destroyed, and the client keeps no memory of destroyed offers;
* any `wl_keyboard.leave` ends the selection;
* a device of version 1 has no destructor. The client only forgets it when the seat goes. For the
  compositor it still lives, but the model takes it for destroyed;
* a new offer may reuse the number of the introduced offer that it replaces.
-/

namespace Tests.Fuzz.Wayland.Clipboard
open LeanGtk Tests.Fuzz.Common
open LeanGtk.Wayland.Wire (ArgType Arg)

/-- The name of the global. -/
def managerName : String := "wl_data_device_manager"

/-- The longest text, in bytes. -/
def longest : Nat := 64

/-- The first number that the compositor may give to an object. -/
def first : Nat := 0xff000000

private def offered : List String :=
  ["text/plain;charset=utf-8", "text/plain", "UTF8_STRING", "TEXT", "STRING"]

private def readable : List String := ["text/plain;charset=utf-8", "UTF8_STRING", "text/plain"]

/-- What happened. -/
structure Tally where
  /-- Clipboard globals that the client bound. -/
  managers : Nat := 0
  /-- Offers that the compositor introduced. -/
  offers : Nat := 0
  /-- Drags with an offer. -/
  drags : Nat := 0
  /-- Offers introduced by a device that the client had left. -/
  lateOffers : Nat := 0
  /-- Events for offers that are gone or never were. -/
  strangers : Nat := 0
  /-- Copies with a new source. -/
  copies : Nat := 0
  /-- Copies that changed the text of the living source. -/
  renewed : Nat := 0
  /-- Copies of a text that is too long. -/
  longCopies : Nat := 0
  /-- Sources that the compositor cancelled. -/
  cancelled : Nat := 0
  /-- `send` events that got the text. -/
  sinks : Nat := 0
  /-- `send` events for a type that was not offered. -/
  oddTypes : Nat := 0
  /-- `send` events for a destroyed source. -/
  lateSends : Nat := 0
  /-- Reads that began. -/
  reads : Nat := 0
  /-- Reads that waited for another one. -/
  waited : Nat := 0
  /-- Texts for the program. -/
  heard : Nat := 0
  /-- Texts for the field. -/
  typed : Nat := 0
  /-- Texts for a field that had asked again or was gone. -/
  stale : Nat := 0
  /-- Reads without a byte. -/
  empty : Nat := 0
  /-- Reads that were not UTF-8. -/
  notText : Nat := 0
  /-- Reads that were too long. -/
  tooLong : Nat := 0
  /-- Reads that failed. -/
  failed : Nat := 0
  /-- Reads that ended after the seat had gone. -/
  orphans : Nat := 0
  /-- Requests to read when there was no device or no text. -/
  nothing : Nat := 0
  /-- Requests to read when sixteen waited. -/
  crowded : Nat := 0
  /-- Reads that the end of the window refused. -/
  lost : Nat := 0
  deriving Repr

/-- Both together. -/
def Tally.add (a b : Tally) : Tally where
  managers := a.managers + b.managers
  offers := a.offers + b.offers
  drags := a.drags + b.drags
  lateOffers := a.lateOffers + b.lateOffers
  strangers := a.strangers + b.strangers
  copies := a.copies + b.copies
  renewed := a.renewed + b.renewed
  longCopies := a.longCopies + b.longCopies
  cancelled := a.cancelled + b.cancelled
  sinks := a.sinks + b.sinks
  oddTypes := a.oddTypes + b.oddTypes
  lateSends := a.lateSends + b.lateSends
  reads := a.reads + b.reads
  waited := a.waited + b.waited
  heard := a.heard + b.heard
  typed := a.typed + b.typed
  stale := a.stale + b.stale
  empty := a.empty + b.empty
  notText := a.notText + b.notText
  tooLong := a.tooLong + b.tooLong
  failed := a.failed + b.failed
  orphans := a.orphans + b.orphans
  nothing := a.nothing + b.nothing
  crowded := a.crowded + b.crowded
  lost := a.lost + b.lost

/-- Every outcome was reached. -/
def Tally.covered (t : Tally) : Bool :=
  [t.managers, t.offers, t.drags, t.lateOffers, t.strangers, t.copies, t.renewed, t.longCopies,
    t.cancelled, t.sinks, t.oddTypes, t.lateSends, t.reads, t.waited, t.heard, t.typed, t.stale,
    t.empty, t.notText, t.tooLong, t.failed, t.orphans, t.nothing, t.crowded, t.lost].all (0 < ·)

/-- An offer that the client remembers. -/
structure Offer where
  /-- The number. -/
  id : Nat
  /-- Those of its types that the client can read. -/
  types : List String := []

/-- A source that lives for the compositor. -/
structure Source where
  /-- The number. -/
  id : Nat
  /-- Its types, in order. -/
  types : List String := []
  /-- It was given to `set_selection`. -/
  used : Bool := false

/-- Who gets the text of a read. -/
inductive Reader where
  /-- The program, with the number of the request. -/
  | program (tag : Nat)
  /-- The text field, with the number of the request. -/
  | field (tag : Nat)
  deriving BEq

/-- Both sides. -/
structure State where
  /-- The version of the global that the client has bound. -/
  version : Option Nat := none
  /-- The client has a device. -/
  device : Bool := false
  /-- The last offer that no event has named. -/
  introduced : Option Offer := none
  /-- The offer of the clipboard. -/
  selection : Option Offer := none
  /-- The offer of a drag over the window. -/
  drag : Option Offer := none
  /-- The serial and the text of the last copy, while its source lives. -/
  text : Option (Nat × String) := none
  /-- The serial of the last key, button or keyboard-enter event. -/
  serial : Option Nat := none
  /-- The open read. -/
  reader : Option Reader := none
  /-- The reads behind it, the next one first. -/
  waiting : List Reader := []
  /-- How many reads the program has asked for. -/
  asked : Nat := 0
  /-- How many reads the field has asked for. -/
  tickets : Nat := 0
  /-- The request that the field still waits for. -/
  latest : Option Nat := none
  -- The compositor's side.
  /-- Offers that the client has not destroyed, the newest first, with all their types. -/
  live : List (Nat × List String) := []
  /-- How many numbers the compositor has used. -/
  top : Nat := 0
  /-- Sources that the client has not destroyed. -/
  sources : List Source := []
  -- What the current message must bring.
  /-- Refusals, in order. -/
  refused : List Refusal := []
  /-- Copies with a token that the runtime never gave out. -/
  denied : Nat := 0
  /-- Texts for the program, each with the number of its request. -/
  heard : List (Nat × String) := []
  /-- What to do with descriptors: write a text, or close it. -/
  orders : List (Option String) := []
  /-- What happened so far. -/
  tally : Tally := {}

/-- A new message begins. -/
def State.fresh (s : State) : State := { s with refused := [], denied := 0, heard := [], orders := [] }

/-- How many reads are open or wait. -/
def State.pending (s : State) : Nat := s.reader.toList.length + s.waiting.length

private def State.offers (s : State) : List Offer :=
  s.introduced.toList ++ s.selection.toList ++ s.drag.toList

/-- Both sides know the same offers and the same source. -/
def State.check (s : State) : Except String Unit := do
  let ids := s.live.map (·.1)
  let known := s.offers.map (·.id)
  unless ids.length ≤ 3 do throw s!"{ids.length} offers live"
  unless ids.length == known.length && ids.all known.contains do
    throw s!"the offers {ids} live, but the client should know {known}"
  unless s.sources.length == s.text.toList.length do throw s!"{s.sources.length} sources live"

/-! ## Requests -/

/-- The client gives a type to a source. -/
def State.gives (s : State) (id : Nat) (type : String) : Except String State := do
  let some x := s.sources.find? (·.id == id) | throw s!"{id} is no source"
  if x.used then throw "a type after set_selection"
  return { s with sources := s.sources.map fun x =>
    if x.id == id then { x with types := x.types ++ [type] } else x }

/-- The client makes a source the selection. -/
def State.selects (s : State) (id : Nat) : Except String State := do
  let some x := s.sources.find? (·.id == id) | throw s!"selects {id}, which is no source"
  if x.used then throw "selects a source twice"
  unless x.types == offered do throw s!"offers the types {x.types}"
  return { s with sources := s.sources.map fun x => if x.id == id then { x with used := true } else x }

/-- The client asks for a type of an offer. -/
def State.receives (s : State) (id : Nat) (type : String) : Except String Unit := do
  let some types := s.live.lookup id | throw s!"receives from {id}, which is no offer"
  unless types.contains type do throw s!"receives {type}, but the offer has {types}"

/-- The client destroys an offer. If its number is in use again already, this means the older one. -/
def State.destroys (s : State) (id : Nat) : Except String State := do
  unless s.live.any (·.1 == id) do throw s!"destroys {id}, which is no offer"
  return { s with live := (s.live.reverse.eraseP (·.1 == id)).reverse }

/-! ## The model of the client -/

/-- A step of the model. -/
abbrev Act := StateT State (Except Refusal)

private def bad {α : Type} : Act α := throw .bad

private def count (f : Tally → Tally) : Act Unit := modify fun s => { s with tally := f s.tally }

private def refuse (why : Refusal) : Act Unit :=
  modify fun s => { s with refused := s.refused ++ [why] }

private def gone (o : Option Offer) : List String := o.toList.map fun o => s!"destroy offer {o.id}"

-- The next read begins if none is open.
private def begin_ : Act (List String) := do
  let s ← get
  if s.reader.isSome then return []
  let best := s.selection.bind fun o =>
    (readable.find? o.types.contains).map fun type => s!"receive {o.id} {type}"
  match s.waiting, best with
  | [], _ => return []
  | reader :: waiting, some request =>
    set { s with reader := some reader, waiting }
    count fun t => { t with reads := t.reads + 1 }
    return [request]
  | all, none =>
    -- Nothing can change while they are refused, one by one.
    for _ in all do refuse (if s.device then .bad else .unsupported)
    modify fun s => { s with waiting := [] }
    count fun t => { t with nothing := t.nothing + all.length }
    return []

/-- Somebody asks for the text of the clipboard. -/
def ask (field : Bool) : Act (List String) := do
  let s ← get
  let reader := if field then Reader.field s.tickets else .program s.asked
  set (if field then { s with tickets := s.tickets + 1, latest := some s.tickets }
    else { s with asked := s.asked + 1 })
  if s.waiting.length ≥ 16 then
    refuse .bad
    count fun t => { t with crowded := t.crowded + 1 }
    return []
  modify fun s => { s with waiting := s.waiting ++ [reader] }
  if s.reader.isSome then count fun t => { t with waited := t.waited + 1 }
  begin_

/-- The program or the field copies a text. -/
def copy (text : String) : Act (List String) := do
  if text.utf8ByteSize > longest then
    refuse (.limit .clipboard)
    count fun t => { t with longCopies := t.longCopies + 1 }
    return []
  let s ← get
  let (true, some serial) := (s.device, s.serial) | refuse .unsupported; return []
  set { s with text := some (serial, text) }
  if s.text.any (·.1 == serial) then
    count fun t => { t with renewed := t.renewed + 1 }
    return []
  count fun t => { t with copies := t.copies + 1 }
  return ["source", s!"selection {serial}"] ++ if s.text.isSome then ["destroy source"] else []

/-- The keyboard has left the window. -/
def unselect : Act (List String) := do
  let s ← get
  set { s with selection := none }
  return gone s.selection

/-- The seat goes. -/
def release : Act (List String) := do
  let s ← get
  set { s with
    introduced := none, selection := none, drag := none, text := none, device := false, serial := none }
  return gone s.introduced ++ gone s.selection ++ gone s.drag ++
    (if s.text.isSome then ["destroy source"] else []) ++
    if s.device && s.version != some 1 then ["release device"] else []

/-- The open read has ended, with these bytes or without any. Gives the requests that follow, and the
text for the field if it still waits for it. -/
def finish (bytes : Option ByteArray) : Act (List String × Option String) := do
  let s ← get
  let some reader := s.reader | return ([], none)
  set { s with reader := none }
  unless s.device do count fun t => { t with orphans := t.orphans + 1 }
  let fails (why : Refusal) (f : Tally → Tally) : Act (List String × Option String) := do
    -- For a field the reason is always the same, so that it tells nothing about a password (`Reader.told`).
    refuse (match reader with | .program _ => why | .field _ => .unsupported)
    count f
    return (← begin_, none)
  let some b := bytes | fails .bad fun t => { t with failed := t.failed + 1 }
  if b.size > longest then
    return ← fails (.limit .clipboard) fun t => { t with tooLong := t.tooLong + 1 }
  let some text := String.fromUTF8? b | fails .bad fun t => { t with notText := t.notText + 1 }
  if b.isEmpty then count fun t => { t with empty := t.empty + 1 }
  match reader with
  | .program tag =>
    modify fun s => { s with heard := s.heard ++ [(tag, text)] }
    count fun t => { t with heard := t.heard + 1 }
    return (← begin_, none)
  | .field tag =>
    if s.latest != some tag then
      count fun t => { t with stale := t.stale + 1 }
      return (← begin_, none)
    modify fun s => { s with latest := none }
    return (← begin_, some text)

/-- What the field got, or that it was not there. -/
def answered (typed : Bool) : Act Unit := count fun t =>
  if typed then { t with typed := t.typed + 1 } else { t with stale := t.stale + 1 }

private abbrev Args := List ArgType → Except Refusal (List Arg)

-- The offer with this number. It must be the introduced one.
private def name (id : UInt32) : Act (Option Offer) := do
  if id == 0 then return none
  let s ← get
  let some o := s.introduced | bad
  if o.id != id.toNat then bad
  set { s with introduced := none }
  return some o

/-- An event of a device. The client may have left it. -/
def onDevice (alive : Bool) (opcode : Nat) (args : Args) : Act (List String) := do
  match opcode with
  | 0 =>
    let [.newId id] ← args [.newId] | bad
    let id := id.toNat
    let old ← if alive then pure (← get).introduced else pure none
    if alive then modify fun s => { s with introduced := none }
    let s ← get
    if id < first || id > first + s.top || s.offers.any (·.id == id) then bad
    set { s with
      live := (id, []) :: s.live, top := max s.top (id - first + 1)
      introduced := if alive then some { id } else s.introduced }
    count fun t => { t with
      offers := t.offers + 1, lateOffers := t.lateOffers + if alive then 0 else 1 }
    return if alive then gone old else gone (some { id })
  | 1 =>
    let [.uint _, .object _, .fixed _, .fixed _, .object id] ←
      args [.uint, .object false, .fixed, .fixed, .object true] | bad
    unless alive do return []
    let next ← name id
    let s ← get
    set { s with drag := next }
    if next.isSome then count fun t => { t with drags := t.drags + 1 }
    return gone s.drag
  | 2 | 4 =>
    let [] ← args [] | bad
    unless alive do return []
    let s ← get
    set { s with drag := none }
    return gone s.drag
  | 3 =>
    let [.uint _, .fixed _, .fixed _] ← args [.uint, .fixed, .fixed] | bad
    return []
  | 5 =>
    let [.object id] ← args [.object true] | bad
    unless alive do return []
    let next ← name id
    let s ← get
    set { s with selection := next }
    return gone s.selection
  | _ => return []

/-- An event of the offer with this number, if there is one. -/
def onOffer (id opcode : Nat) (args : Args) : Act Unit := do
  let s ← get
  unless s.offers.any (·.id == id) do
    count fun t => { t with strangers := t.strangers + 1 }
    return
  match opcode with
  | 0 =>
    let [.string (some type)] ← args [.string false] | bad
    let more (types : List String) := if types.contains type then types else types ++ [type]
    let mark (o : Offer) : Offer :=
      if o.id == id && readable.contains type then { o with types := more o.types } else o
    set { s with
      introduced := s.introduced.map mark, selection := s.selection.map mark, drag := s.drag.map mark
      live := s.live.map fun (i, types) => (i, if i == id then more types else types) }
  | 1 | 2 =>
    let [.uint _] ← args [.uint] | bad
  | _ => return

/-- An event of a source, which may be destroyed. -/
def onSource (alive : Bool) (opcode : Nat) (args : Args) : Act (List String) := do
  let s ← get
  match opcode with
  | 0 =>
    let [.string _] ← args [.string true] | bad
    return []
  | 1 =>
    let [.string (some type), .fd _] ← args [.string false, .fd] | bad
    let known := offered.contains type
    let order := if alive && known then s.text.map (·.2) else none
    set { s with orders := s.orders ++ [order] }
    count fun t =>
      if !alive then { t with lateSends := t.lateSends + 1 }
      else if known then { t with sinks := t.sinks + 1 }
      else { t with oddTypes := t.oddTypes + 1 }
    return []
  | 2 =>
    let [] ← args [] | bad
    unless alive do return []
    set { s with text := none }
    count fun t => { t with cancelled := t.cancelled + 1 }
    return ["destroy source"]
  | 3 | 4 =>
    let [] ← args [] | bad
    return []
  | 5 =>
    let [.uint _] ← args [.uint] | bad
    return []
  | _ => return []

end Tests.Fuzz.Wayland.Clipboard
