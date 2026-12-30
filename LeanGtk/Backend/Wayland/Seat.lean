import LeanGtk.Backend.Wayland.Client
import LeanGtk.Backend.Wayland.Cursor
import LeanGtk.Backend.Wayland.KeyRepeat
import LeanGtk.Backend.Wayland.XkbKeymap
import LeanGtk.Event.Validate

/-! # Wayland seat input (Plan.md §3.4, §4.10 B-6)

Core wayland.xml, wl_seat v5. Pointer axis events already carry the
distance. Ignore supplementary discrete ticks to avoid scrolling twice.
Peer time is used only for pointer gesture intervals. The host owns the keymap fd.

A held key is one event of the compositor, and the program makes the repeats
(`Backend/Wayland/KeyRepeat.lean`). `receive` sets the timer, with the time of the
host, and `again` is what a repeat does: the events of the held key once more, with
the modifiers of now and marked as a repeat. It sends nothing and brings no serial.

The seat remembers one serial for a copy, that of the last key, button or keyboard-enter event
(docs/wayland-clipboard-plan.md §5.6). It is the last one that arrived. Serials wrap, so the largest
number would be wrong.
-/

namespace LeanGtk.Wayland.Seat
open Wire
open Registry (Handle)

variable {lim : Limits}

private def bad := Error.protocol "Wayland seat"

/-- One interactive seat. Keyboard and pointer focus need not coincide. -/
structure State where
  private mk ::
  global : Registry.Global
  seat : Handle "wl_seat"
  pointer : Option (Handle "wl_pointer") := none
  keyboard : Option (Handle "wl_keyboard") := none
  hover : Option (Handle "wl_surface") := none
  focus : Option (Handle "wl_surface") := none
  stream : Validator.State := {}
  keymap : Option XkbKeymap := none
  modifiers : XkbKeymap.State := {}
  /-- The serial of the last key, button or keyboard-enter event. None before the first. -/
  serial : Option UInt32 := none
  /-- The key that repeats, and how fast. Each keyboard starts with a new one. -/
  repeats : KeyRepeat := {}
  private held : Std.TreeMap UInt32 Unit := ∅

/-- Each batch is addressed to a specific generation of a surface. -/
structure Delivery (lim : Limits) where
  surface : Handle "wl_surface"
  events : List Event
  bounded : ∀ e ∈ events, e.raw.InRange lim

/-- A successful step commits registry, capability changes, requests and
deliveries together. Install registry in the shared client before dispatch. -/
structure Output (lim : Limits) where
  state : State
  registry : Registry.State lim
  requests : Array ByteArray := #[]
  deliveries : Array (Delivery lim) := #[]
  /-- What became of the pointer over the window. The shape of the pointer needs it. -/
  crossing : Cursor.Change := .stay

/-- Bind a seat supporting explicit release of the seat and both devices. -/
def bindSeat (r : Registry.State lim) : Result (Output lim) := do
  let some g := r.find? "wl_seat" 5 | throw (.unsupported "missing wl_seat v5")
  let (r,h,b) ← r.bindGlobal g "wl_seat" 5 5
  lim.check .eventQueue 1
  return {state := {global := g,seat := h},registry := r,requests := #[b]}

private def Output.check (o : Output lim) : Result (Output lim) := do
  lim.check .eventQueue o.requests.size
  lim.check .displayReply (o.requests.foldl (fun n b => n + b.size) 0)
  lim.check .eventQueue (o.deliveries.foldl (fun n d => n + d.events.length) 0)
  return o

/-- Every delivered event, including a synthetic release, has bounded
coordinates. A device disappearing may emit only the validator's repairs. -/
theorem delivery_bounds (lim : Limits) (before : Validator.State) (raw : List RawEvent)
    (repairsOnly : Bool) :
    ∀ e ∈ (Validator.run lim before raw).events.filter (fun e => !repairsOnly || e.synthetic),
      e.raw.InRange lim := by
  intro e he
  obtain ⟨pre,post,h⟩ := List.append_of_mem (List.mem_filter.mp he).1
  have v := Validator.run_valid lim before raw
  rw [h] at v
  obtain ⟨_,_,ok,_⟩ := v.before pre e post
  exact ok

private def Output.send (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent)
    (repairsOnly := false) : Output lim := Id.run do
  let same := o.state.hover == some h
  let before := if same then o.state.stream else {}
  let batch := Validator.run lim before raw
  let state := if same then {o.state with stream := batch.state} else o.state
  let events := batch.events.filter (fun e => !repairsOnly || e.synthetic)
  if events.isEmpty then return {o with state}
  let d := Delivery.mk h events (delivery_bounds lim before raw repairsOnly)
  return {o with state,deliveries := o.deliveries.push d}

private def State.blur (s : State) : State :=
  {s with focus := none,held := ∅,modifiers := {},repeats := s.repeats.stop}

private def State.depart (s : State) : State := {s with hover := none,stream := {}}

private def Output.blur (o : Output lim) : Output lim := Id.run do
  let some h := o.state.focus | return o
  let o := o.send h [.window (.focus false)]
  return {o with state := o.state.blur}

private def Output.depart (o : Output lim) (lost : Bool) : Output lim := Id.run do
  let some h := o.state.hover | return o
  let o := if lost || !o.state.stream.held.isEmpty then
      o.send h [.window .disconnected] true
    else o.send h [.pointer ⟨.leave,o.state.stream.last,{},none⟩]
  return {o with state := o.state.depart,crossing := .leave}

private def capabilities (initial : Output lim) (mask : UInt32) : Result (Output lim) := do
  let mut o := initial
  if mask &&& 1 != 0 then
    if o.state.pointer.isNone then
      let (r,h) ← o.registry.child o.state.seat "wl_pointer" 5
      let b ← Arguments.encode lim r.endian ⟨o.state.seat.id,0,[.newId]⟩ [.newId h.id]
      o := {o with state := {o.state with pointer := some h},registry := r,requests := o.requests.push b}
  else if let some h := o.state.pointer then
    o := o.depart true
    let b ← Arguments.encode lim o.registry.endian ⟨h.id,1,[]⟩ []
    o := {o with
      state := {o.state with pointer := none},registry := ← o.registry.retire h,
      requests := o.requests.push b}
  if mask &&& 2 != 0 then
    if o.state.keyboard.isNone then
      let (r,h) ← o.registry.child o.state.seat "wl_keyboard" 5
      let b ← Arguments.encode lim r.endian ⟨o.state.seat.id,1,[.newId]⟩ [.newId h.id]
      o := {o with state := {o.state with keyboard := some h},registry := r,requests := o.requests.push b}
  else if let some h := o.state.keyboard then
    o := o.blur
    let b ← Arguments.encode lim o.registry.endian ⟨h.id,0,[]⟩ []
    o := {o with
      state := {o.state.blur with keyboard := none,keymap := none,repeats := {}},
      registry := ← o.registry.retire h,requests := o.requests.push b}
  return o

private def beginStep (s : State) (c : Client.State lim) : Result (Output lim) := do
  if (c.registry.resolve s.seat).isNone then throw (bad "stale seat")
  let mut t := s
  let gone := t.hover.any (fun h => (c.presentable h).isNone)
  if gone then t := t.depart
  if t.focus.any (fun h => (c.presentable h).isNone) then t := t.blur
  return {state := t,registry := c.registry,crossing := if gone then .leave else .stay}

/-- Release devices first on shutdown or a matching global removal.
The returned seat handle is retired and cannot dispatch more input. -/
def State.release (s : State) (c : Client.State lim) : Result (Output lim) := do
  let o ← capabilities (← beginStep s c) 0
  let b ← Arguments.encode lim o.registry.endian ⟨s.seat.id,3,[]⟩ []
  Output.check {o with registry := ← o.registry.retire s.seat,requests := o.requests.push b}

/-- Caller lookup in the window table. The result is independently
checked against the wire ID, generation and configure state. -/
abbrev Lookup := UInt32 → Option (Handle "wl_surface")

private def target (c : Client.State lim) (lookup : Lookup) (id : UInt32) :
    Option (Handle "wl_surface") := do
  let h ← lookup id
  guard (id == h.id && (c.presentable h).isSome)
  return h

/-- A coordinate of the protocol in 1/256 becomes one in 1/64, rounded down. -/
def fixed (x : Int32) : Len := ⟨x.toInt / 4⟩

/-- The modifiers that the last `wl_keyboard.modifiers` event left active, with the usual bits of evdev. -/
def mods (s : State) : Modifiers :=
  let m := s.modifiers.depressed ||| s.modifiers.latched ||| s.modifiers.locked
  {shift := m &&& 1 != 0,capsLock := m &&& 2 != 0,control := m &&& 4 != 0,
   alt := m &&& 8 != 0,numLock := m &&& 16 != 0,«meta» := m &&& 64 != 0}

/-- The number of a mouse button for its code in Linux: left, right, middle, back and forward. -/
def button : UInt32 → Option UInt8
  | 0x110 => some 1
  | 0x111 => some 3
  | 0x112 => some 2
  | 0x113 => some 8
  | 0x114 => some 9
  | _ => none

private def pointerEvent (o : Output lim) (c : Client.State lim) (lookup : Lookup)
    (f : Frame) : Result (Output lim) := do
  let args := fun ts => Arguments.unpack lim o.registry.endian ⟨f.objectId,f.opcode,ts⟩ f
  let s := o.state
  let last := s.stream.last
  let sample := fun a p time => RawEvent.pointer ⟨a,p,mods s,time⟩
  -- A keyboard focus reset can close the validator's pointer crossing
  -- while the compositor keeps pointer focus. Reopen on real input only.
  let send := fun event =>
    match s.hover with
    | none => o
    | some h => o.send h (if s.stream.inside then [event] else [sample .enter last none,event])
  match f.opcode with
  | 0 =>
    let [.uint serial,.object id,.fixed x,.fixed y] ← args [.uint,.object false,.fixed,.fixed]
      | throw (bad "pointer enter")
    let some h := target c lookup id | return o
    if s.hover.isSome then throw (bad "missing pointer leave")
    let t := {o with state := {s with hover := some h},crossing := .enter serial}
    return t.send h [sample .enter ⟨fixed x,fixed y⟩ none]
  | 1 =>
    let [.uint _,.object id] ← args [.uint,.object false] | throw (bad "pointer leave")
    return if s.hover.any (·.id == id) then o.depart false else o
  | 2 =>
    let [.uint time,.fixed x,.fixed y] ← args [.uint,.fixed,.fixed] | throw (bad "motion")
    return send (sample .move ⟨fixed x,fixed y⟩ (some time))
  | 3 =>
    let [.uint _,.uint time,.uint code,.uint value] ← args [.uint,.uint,.uint,.uint]
      | throw (bad "button")
    let some b := button code | return o
    if value > 1 then return o
    return send (sample (if value == 1 then .down b else .up b) last (some time))
  | 4 =>
    let [.uint _,.uint axis,.fixed d] ← args [.uint,.uint,.fixed] | throw (bad "axis")
    if axis > 1 then return o
    let delta : Point := if axis == 0 then ⟨0,fixed d⟩ else ⟨fixed d,0⟩
    return send (.scroll ⟨last,delta,mods s,true⟩)
  | 5 => discard (args []); return o
  | 6 => discard (args [.uint]); return o
  | 7 => discard (args [.uint,.uint]); return o
  | 8 => discard (args [.uint,.int]); return o
  | _ => return o

private def keymapHeader (lim : Limits) (e : Endian) (id : UInt32) (f : Frame) :
    Result (UInt32 × Nat) := do
  let [.uint format,.fd 0,.uint size] ← Arguments.unpack lim e ⟨id,0,[.uint,.fd,.uint]⟩ f
    | throw (bad "keymap")
  lim.check .displayReply size.toNat
  if size.toNat > 262144 then throw (.limitExceeded .displayReply size.toNat 262144)
  return (format,size.toNat)

/-- Preflight a keyboard keymap event before reading its one descriptor.
The caller must consume and close that descriptor even on rejection. -/
def State.keymapSize (s : State) (r : Registry.State lim) (f : Frame) : Result Nat := do
  let some h := s.keyboard | throw (bad "missing keyboard")
  if (r.resolve h).isNone then throw (bad "stale keyboard")
  return (← keymapHeader lim r.endian h.id f).2

/-- The words of an array of keys, from here on, as many as `n`. -/
def words (e : Endian) : Nat → Bytes.Reader → List UInt32
  | 0,_ => []
  | n+1,r => match e.read32 r with
    | .ok (x,next) => x :: words e n next
    | .error _ => []

/-- The keys that a `wl_keyboard.enter` event says are down. -/
def announced (e : Endian) (bytes : ByteArray) : List UInt32 :=
  words e (bytes.size / 4) (.ofBytes bytes "Wayland key array")

/-- The array of keys of a `wl_keyboard.enter` event is a list of whole words, within the limit, and names
no key twice. -/
def Snapshot (lim : Limits) (e : Endian) (bytes : ByteArray) : Prop :=
  bytes.size % 4 = 0 ∧ bytes.size / 4 ≤ lim.eventQueue ∧ (announced e bytes).Nodup

private def keys (lim : Limits) (e : Endian) (bytes : ByteArray) :
    Result (Std.TreeMap UInt32 Unit) := do
  if bytes.size % 4 != 0 then throw (bad "misaligned keyboard snapshot")
  lim.check .eventQueue (bytes.size / 4)
  let mut held : Std.TreeMap UInt32 Unit := ∅
  let mut r := Bytes.Reader.ofBytes bytes "Wayland key array"
  for _ in [:bytes.size / 4] do
    let (code,next) ← e.read32 r
    if held.contains code then throw (bad "duplicate snapshot key")
    held := held.insert code ()
    r := next
  return held

-- Hand over the events of a key to the window with the focus.
private def Output.strike (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent) :
    Result (Output lim) := do
  for ev in raw do
    if let .text (.commit text) := ev then lim.check .paragraphBytes text.utf8ByteSize
  return o.send h raw

private def keyboardEvent (o : Output lim) (c : Client.State lim) (lookup : Lookup)
    (f : Frame) (payload : Option ByteArray) (now : Nat) : Result (Output lim) := do
  let e := o.registry.endian
  let args := fun ts => Arguments.unpack lim e ⟨f.objectId,f.opcode,ts⟩ f
  let s := o.state
  match f.opcode with
  | 0 =>
    let (format,size) ← keymapHeader lim e f.objectId f
    let some b := payload | throw (bad "missing keymap descriptor")
    if b.size != size then throw (bad "keymap descriptor length")
    let map ← if format == 1 then some <$> XkbKeymap.decode lim b else pure none
    return {o with state := {s with keymap := map,repeats := s.repeats.stop}}
  | 1 =>
    let [.uint _,.object id,.array snapshot] ← args [.uint,.object false,.array]
      | throw (bad "keyboard enter")
    let held ← keys lim e snapshot
    let some h := target c lookup id | return o
    if s.focus.isSome then throw (bad "missing keyboard leave")
    let t := {o with state := {s with focus := some h,held}}
    return t.send h [.window (.focus true)]
  | 2 =>
    let [.uint _,.object id] ← args [.uint,.object false] | throw (bad "keyboard leave")
    return if s.focus.any (·.id == id) then o.blur else o
  | 3 =>
    let [.uint _,.uint _,.uint code,.uint value] ← args [.uint,.uint,.uint,.uint]
      | throw (bad "key")
    let some h := s.focus | return o
    let down := value == 1
    if value > 1 || s.held.contains code == down then return o
    if down then lim.check .eventQueue (s.held.size + 1)
    let held := if down then s.held.insert code () else s.held.erase code
    let repeats := if down then s.repeats.press now code (s.keymap.any (·.repeats code))
      else s.repeats.release code
    let t := {o with state := {s with held,repeats}}
    let some map := s.keymap | return t
    t.strike h (map.events s.modifiers code down)
  | 4 =>
    let [.uint _,.uint d,.uint l,.uint k,.uint g] ← args [.uint,.uint,.uint,.uint,.uint]
      | throw (bad "modifiers")
    return {o with state := {s with modifiers := ⟨d,l,k,g⟩}}
  | 5 =>
    let [.int rate,.int delay] ← args [.int,.int] | throw (bad "repeat info")
    if rate < 0 || delay < 0 then throw (bad "negative keyboard repeat info")
    return {o with state := {s with repeats := s.repeats.info rate.toInt.toNat delay.toInt.toNat}}
  | _ => return o

/-- The serial that this frame brings for a copy: that of `wl_keyboard.enter`, `wl_keyboard.key` or
`wl_pointer.button` from a device of this seat. Other events bring none. -/
def State.stamp (s : State) (r : Registry.State lim) (f : Frame) : Option UInt32 :=
  let serial := fun types =>
    match Arguments.unpack lim r.endian ⟨f.objectId,f.opcode,.uint :: types⟩ f with
    | .ok (.uint n :: _) => some n
    | _ => none
  if s.keyboard.any (·.id == f.objectId) then
    match f.opcode with
    | 1 => serial [.object false,.array]
    | 3 => serial [.uint,.uint,.uint]
    | _ => none
  else if s.pointer.any (·.id == f.objectId) && f.opcode == 3 then serial [.uint,.uint,.uint]
  else none

private def State.dispatch (s : State) (c : Client.State lim) (lookup : Lookup) (f : Frame)
    (keymap : Option ByteArray) (now : Nat) : Result (Output lim) := do
  f.header.check lim 0
  let o ← beginStep s c
  let r := c.registry
  if let some h := s.keyboard then
    if f.objectId == h.id then
      if (r.resolve h).isNone then throw (bad "stale keyboard")
      if f.opcode != 0 && keymap.isSome then throw (bad "unexpected descriptor")
      return ← (← keyboardEvent o c lookup f keymap now).check
  if keymap.isSome then throw (bad "unexpected descriptor")
  if let some h := s.pointer then
    if f.objectId == h.id then
      if (r.resolve h).isNone then throw (bad "stale pointer")
      return ← (← pointerEvent o c lookup f).check
  if f.objectId != s.seat.id then throw (bad "foreign seat event")
  match f.opcode with
  | 0 =>
    let [.uint mask] ← Arguments.unpack lim r.endian ⟨s.seat.id,0,[.uint]⟩ f
      | throw (bad "capabilities")
    return ← (← capabilities o mask).check
  | 1 =>
    discard (Arguments.unpack lim r.endian ⟨s.seat.id,1,[.string false]⟩ f)
    return o
  | _ => return o

/-- Handle a live external frame from Client.receive. Unknown opcodes,
unfocused samples and events for closed surfaces deliver nothing. Reject
malformed known messages, unexpected descriptor data and foreign senders.
Provide the complete fd bytes only for wl_keyboard.keymap. The serial of a key
or a button counts even if the event itself means nothing here. `now` is the
time of the host in nanoseconds, from which the repeats of a pressed key count. -/
def State.receive (s : State) (c : Client.State lim) (lookup : Lookup) (f : Frame)
    (keymap : Option ByteArray := none) (now : Nat := 0) : Result (Output lim) := do
  let o ← s.dispatch c lookup f keymap now
  return {o with state := {o.state with serial := s.stamp c.registry f <|> s.serial}}

/-- Repeat the held key if its time has come at `now`, and otherwise nothing. The window gets the
events of the key as at its press, with the modifiers of now and marked as a repeat, within the same
limits. If the window has gone meanwhile, the repeat ends. -/
def State.again (s : State) (c : Client.State lim) (now : Nat) : Result (Output lim) := do
  let o ← beginStep s c
  let (code,repeats) := o.state.repeats.step now
  let o := {o with state := {o.state with repeats}}
  match code,o.state.focus,o.state.keymap with
  | some code,some h,some map => (← o.strike h (map.events o.state.modifiers code true true)).check
  | _,_,_ => return o

/-- What a frame means for the keys that are down on the focused keyboard. -/
inductive Stroke where
  /-- `wl_keyboard.key` says that this key went down. -/
  | down (code : UInt32)
  /-- `wl_keyboard.key` says that it went up. -/
  | up (code : UInt32)
  /-- The focus, the keymap or the keyboard goes. -/
  | off
  deriving DecidableEq, Repr

/-- Read that from a frame: `wl_keyboard.key` while a window has the focus, `wl_keyboard.leave` of that
window, `wl_keyboard.keymap`, and `wl_seat.capabilities` without a keyboard. -/
def State.stroke (s : State) (r : Registry.State lim) (f : Frame) : Option Stroke :=
  let args := fun ts => (Arguments.unpack lim r.endian ⟨f.objectId,f.opcode,ts⟩ f).toOption
  if s.keyboard.any (·.id == f.objectId) then
    match f.opcode with
    | 0 => some .off
    | 2 => match args [.uint,.object false] with
      | some [.uint _,.object id] => if s.focus.any (·.id == id) then some .off else none
      | _ => none
    | 3 => match s.focus,args [.uint,.uint,.uint,.uint] with
      | some _,some [.uint _,.uint _,.uint code,.uint value] =>
        if value == 1 then some (.down code) else if value == 0 then some (.up code) else none
      | _,_ => none
    | _ => none
  else if s.pointer.any (·.id == f.objectId) then none
  else if f.objectId == s.seat.id && f.opcode == 0 then
    match args [.uint] with
    | some [.uint mask] => if mask &&& 2 == 0 then some .off else none
    | _ => none
  else none

/-- What a step says about the pointer over the window is true: it stayed, it is gone, or this frame is
an enter event of the live pointer with this serial, for a surface that is shown. -/
def Followed (s : State) (r : Registry.State lim) (f : Frame) (o : Output lim) : Prop :=
  match o.crossing with
  | .stay => o.state.hover = s.hover
  | .leave => o.state.hover = none
  | .enter serial => o.state.hover.isSome ∧ ∃ h id x y, s.pointer = some h ∧ f.objectId = h.id ∧
      (r.resolve h).isSome ∧
      Arguments.unpack lim r.endian ⟨h.id,0,[.uint,.object false,.fixed,.fixed]⟩ f =
        .ok [.uint serial,.object id,.fixed x,.fixed y]

/-! ## What an event may mean (Plan.md §4.10 B-1, B-6)

The table of events of `docs/readers-wayland.md`. Everything speaks of the state in which the frame
begins (`State.begun`): a window that is not shown any more has lost the pointer and the focus. -/

/-- The objects of a seat that send events. -/
inductive Sender where
  | keyboard | pointer | seat
  deriving DecidableEq, Repr

/-- The object of this seat that sent the frame, if one did. -/
def State.sender (s : State) (f : Frame) : Option Sender :=
  if s.keyboard.any (·.id == f.objectId) then some .keyboard
  else if s.pointer.any (·.id == f.objectId) then some .pointer
  else if f.objectId == s.seat.id then some .seat
  else none

/-- The table of objects has this object of the seat, in this generation and not destroyed. -/
def Sender.Live (who : Sender) (s : State) (r : Registry.State lim) : Prop :=
  match who with
  | .keyboard => ∃ h, s.keyboard = some h ∧ (r.resolve h).isSome
  | .pointer => ∃ h, s.pointer = some h ∧ (r.resolve h).isSome
  | .seat => (r.resolve s.seat).isSome

/-- The arguments of the events of version 5 of `wl_seat`. Any other number has none here. -/
def Sender.types : Sender → UInt16 → Option (List ArgType)
  | .seat,0 => some [.uint]
  | .seat,1 => some [.string false]
  | .pointer,0 => some [.uint,.object false,.fixed,.fixed]
  | .pointer,1 => some [.uint,.object false]
  | .pointer,2 => some [.uint,.fixed,.fixed]
  | .pointer,3 => some [.uint,.uint,.uint,.uint]
  | .pointer,4 => some [.uint,.uint,.fixed]
  | .pointer,5 => some []
  | .pointer,6 => some [.uint]
  | .pointer,7 => some [.uint,.uint]
  | .pointer,8 => some [.uint,.int]
  | .keyboard,0 => some [.uint,.fd,.uint]
  | .keyboard,1 => some [.uint,.object false,.array]
  | .keyboard,2 => some [.uint,.object false]
  | .keyboard,3 => some [.uint,.uint,.uint,.uint]
  | .keyboard,4 => some [.uint,.uint,.uint,.uint,.uint]
  | .keyboard,5 => some [.int,.int]
  | _,_ => none

/-- The state in which a frame begins: without the pointer over a window that is not shown, and without
its focus. -/
def State.begun (s : State) (c : Client.State lim) : State :=
  let t := if s.hover.any (fun h => (c.presentable h).isNone) then s.depart else s
  if t.focus.any (fun h => (c.presentable h).isNone) then t.blur else t

/-- The compositor said that this key is down. -/
def State.pressed (s : State) (code : UInt32) : Bool := s.held.contains code

/-- How many keys are down. -/
def State.keysDown (s : State) : Nat := s.held.size

/-- `t.Means lookup who opcode args h raw`: in the state `t` this event of this object, with these
arguments, says `raw` to the window `h`. -/
inductive State.Means (t : State) (lookup : Lookup) :
    Sender → UInt16 → List Arg → Handle "wl_surface" → RawEvent → Prop where
  /-- The pointer enters. No other window has it. -/
  | entered {serial id : UInt32} {x y : Int32} {h : Handle "wl_surface"} (free : t.hover = none)
      (found : lookup id = some h) (same : h.id = id) :
      State.Means t lookup .pointer 0 [.uint serial,.object id,.fixed x,.fixed y] h
        (.pointer ⟨.enter,⟨fixed x,fixed y⟩,mods t,none⟩)
  /-- The pointer leaves the window that has it, and no button is down. -/
  | left {serial id : UInt32} {h : Handle "wl_surface"} (over : t.hover = some h) (same : h.id = id)
      (none_ : t.stream.held = []) : State.Means t lookup .pointer 1 [.uint serial,.object id] h
        (.pointer ⟨.leave,t.stream.last,{},none⟩)
  | moved {time : UInt32} {x y : Int32} {h : Handle "wl_surface"} (over : t.hover = some h) :
      State.Means t lookup .pointer 2 [.uint time,.fixed x,.fixed y] h
        (.pointer ⟨.move,⟨fixed x,fixed y⟩,mods t,some time⟩)
  /-- A button that is known goes down or up, where the pointer is. -/
  | clicked {serial time code value : UInt32} {b : UInt8} {h : Handle "wl_surface"}
      (over : t.hover = some h) (known : button code = some b) (small : value ≤ 1) :
      State.Means t lookup .pointer 3 [.uint serial,.uint time,.uint code,.uint value] h
        (.pointer ⟨if value == 1 then .down b else .up b,t.stream.last,mods t,some time⟩)
  | scrolled {time axis : UInt32} {d : Int32} {h : Handle "wl_surface"} (over : t.hover = some h)
      (small : axis ≤ 1) : State.Means t lookup .pointer 4 [.uint time,.uint axis,.fixed d] h
        (.scroll ⟨t.stream.last,if axis == 0 then ⟨0,fixed d⟩ else ⟨fixed d,0⟩,mods t,true⟩)
  /-- The loss of the focus closed the crossing of the pointer, but the pointer is still there. So the next
  motion, button or scroll of it says first that it enters, where it was last. -/
  | returned {op : UInt16} {args : List Arg} {h : Handle "wl_surface"} {raw : RawEvent}
      (closed : t.stream.inside = false) (later : op ≠ 0 ∧ op ≠ 1)
      (real : State.Means t lookup .pointer op args h raw) :
      State.Means t lookup .pointer op args h (.pointer ⟨.enter,t.stream.last,mods t,none⟩)
  /-- The keyboard comes. No other window has it. -/
  | focused {serial id : UInt32} {keys : ByteArray} {h : Handle "wl_surface"} (free : t.focus = none)
      (found : lookup id = some h) (same : h.id = id) :
      State.Means t lookup .keyboard 1 [.uint serial,.object id,.array keys] h (.window (.focus true))
  /-- The keyboard leaves the window that has it. -/
  | blurred {serial id : UInt32} {h : Handle "wl_surface"} (has : t.focus = some h) (same : h.id = id) :
      State.Means t lookup .keyboard 2 [.uint serial,.object id] h (.window (.focus false))
  /-- A key of the window with the focus goes down or up, and it was not so before. It says what the keymap
  has for it with the present modifiers. -/
  | struck {serial time code value : UInt32} {h : Handle "wl_surface"} {map : XkbKeymap} {raw : RawEvent}
      (has : t.focus = some h) (mapped : t.keymap = some map) (small : value ≤ 1)
      (new : t.pressed code ≠ (value == 1)) (says : raw ∈ map.events t.modifiers code (value == 1)) :
      State.Means t lookup .keyboard 3 [.uint serial,.uint time,.uint code,.uint value] h raw
  /-- The seat has no keyboard any more, so the window loses it. -/
  | unplugged {mask : UInt32} {h : Handle "wl_surface"} (has : t.focus = some h) (gone : mask &&& 2 = 0) :
      State.Means t lookup .seat 0 [.uint mask] h (.window (.focus false))

/-- `e` ends something that the stream of the pointer over `h` has open: a button or the crossing. Only
the loss of the pointer, of the focus or of a device does that. -/
def State.Repair (lim : Limits) (t : State) (who : Sender) (op : UInt16) (h : Handle "wl_surface")
    (e : Event) : Prop :=
  ((who = .pointer ∧ op = 1) ∨ (who = .keyboard ∧ op = 2) ∨ (who = .seat ∧ op = 0)) ∧
    t.hover = some h ∧ e ∈ Validator.repairs lim t.stream

/-- An event for this window that this frame accounts for. -/
def State.Accounts (lim : Limits) (t : State) (lookup : Lookup) (who : Sender) (op : UInt16)
    (args : List Arg) (h : Handle "wl_surface") (e : Event) : Prop :=
  if e.synthetic then t.Repair lim who op h e
  else ∃ raw, t.Means lookup who op args h raw ∧ e.raw = raw.clamp lim

private theorem beginStep_begun {s : State} {c : Client.State lim} {o : Output lim}
    (ok : beginStep s c = .ok o) : (c.registry.resolve s.seat).isSome ∧ o.state = s.begun c ∧
      o.registry = c.registry ∧ o.requests = #[] ∧ o.deliveries = #[] := by
  simp only [beginStep,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i live
  have live : (c.registry.resolve s.seat).isSome := by
    cases h : c.registry.resolve s.seat <;> simp_all
  refine ⟨live,?_⟩
  unfold State.begun
  repeat' split at ok
  all_goals cases ok; simp_all

/-- In the state in which a frame begins, the windows with the pointer and the focus are shown. -/
theorem State.begun_shown (s : State) (c : Client.State lim) :
    (∀ h, (s.begun c).hover = some h → (c.presentable h).isSome) ∧
    (∀ h, (s.begun c).focus = some h → (c.presentable h).isSome) := by
  have shown {o : Option (Handle "wl_surface")} (n : ¬ o.any (fun h => (c.presentable h).isNone) = true) :
      ∀ h, o = some h → (c.presentable h).isSome := by
    rintro h rfl
    cases e : c.presentable h <;> simp_all
  unfold State.begun
  dsimp only
  split <;> split <;> constructor
  all_goals first
    | exact shown ‹_›
    | (intro h e; simp [State.depart,State.blur] at e; done)
    | (intro h e; exact shown ‹_› h (by simpa [State.depart,State.blur] using e))

private theorem send_eq (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent) (rep : Bool) :
    (o.send h raw rep).deliveries = o.deliveries ∨ ∃ d : Delivery lim,
      (o.send h raw rep).deliveries = o.deliveries.push d ∧ d.surface = h ∧ d.events ≠ [] ∧
      d.events = (Validator.run lim (if o.state.hover = some h then o.state.stream else {}) raw).events.filter
        (fun e => !rep || e.synthetic) := by
  by_cases over : o.state.hover = some h
  all_goals
    simp only [Output.send,Id.run,pure,beq_iff_eq,over,ite_true,ite_false]
    split
    · exact .inl rfl
    · rename_i some_
      exact .inr ⟨_,rfl,rfl,by simpa using some_,rfl⟩

private def Fair (c : Client.State lim) (P : Handle "wl_surface" → Event → Prop) (o : Output lim) : Prop :=
  ∀ d ∈ o.deliveries, d.events ≠ [] ∧ (c.presentable d.surface).isSome ∧ ∀ e ∈ d.events, P d.surface e

private theorem Fair.send {c : Client.State lim} {P : Handle "wl_surface" → Event → Prop} {o : Output lim}
    (fair : Fair c P o) {h : Handle "wl_surface"} (shown : (c.presentable h).isSome) (raw : List RawEvent)
    (rep : Bool) (each : ∀ e ∈ (Validator.run lim (if o.state.hover = some h then o.state.stream else {})
      raw).events, (!rep || e.synthetic) = true → P h e) : Fair c P (o.send h raw rep) := by
  rcases send_eq o h raw rep with e | ⟨d,e,at_,some_,has⟩
  · unfold Fair; rw [e]; exact fair
  · intro x m
    rw [e] at m
    rcases Array.mem_push.mp m with m | rfl
    · exact fair x m
    · refine ⟨some_,at_ ▸ shown,fun v m => ?_⟩
      rw [has,List.mem_filter] at m
      rw [at_]
      exact each v m.1 m.2

private theorem send_same (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent)
    (repairs : Bool) : (o.send h raw repairs).state.hover = o.state.hover ∧
      (o.send h raw repairs).crossing = o.crossing ∧
      (o.send h raw repairs).registry = o.registry := by
  simp only [Output.send,Id.run,pure]
  split <;> split <;> exact ⟨rfl,rfl,rfl⟩

-- The limits only refuse. What comes through is sent as it is.
private theorem strike_eq {o t : Output lim} {h : Handle "wl_surface"} {raw : List RawEvent}
    (ok : o.strike h raw = .ok t) : t = o.send h raw := by
  simp only [Output.strike,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  · cases ok; rfl

-- What the loss of the focus says to the window: the repairs of its pointer, and then the loss.
private theorem blur_fair {t : State} {c : Client.State lim} {lookup : Lookup} {who : Sender} {op : UInt16}
    {args : List Arg} {o : Output lim} (fair : Fair c (t.Accounts lim lookup who op args) o)
    (shown : ∀ h, o.state.focus = some h → (c.presentable h).isSome)
    (stream : ∀ h, o.state.hover = some h → t.hover = some h ∧ o.state.stream = t.stream)
    (kind : (who = .keyboard ∧ op = 2) ∨ (who = .seat ∧ op = 0))
    (means : ∀ h, o.state.focus = some h → t.Means lookup who op args h (.window (.focus false))) :
    Fair c (t.Accounts lim lookup who op args) o.blur := by
  simp only [Output.blur,Id.run,pure]
  split
  · rename_i h focus
    refine Fair.send fair (shown h focus) _ _ fun e m _ => ?_
    rw [Validator.run_one,Validator.step_reset _ _ _ rfl] at m
    rcases List.mem_append.mp m with m | m
    · have mark := Validator.repairs_synthetic lim _ e m
      unfold State.Accounts
      rw [ite_eq_left mark]
      split at m
      · rename_i over
        obtain ⟨a,b⟩ := stream h over
        exact ⟨.inr kind,a,b ▸ m⟩
      · cases m
    · cases List.mem_singleton.mp m
      exact ⟨_,means h focus,rfl⟩
  · exact fair

private theorem depart_fair {t : State} {c : Client.State lim} {lookup : Lookup} {who : Sender} {op : UInt16}
    {args : List Arg} {o : Output lim} {lost : Bool} (fair : Fair c (t.Accounts lim lookup who op args) o)
    (shown : ∀ h, t.hover = some h → (c.presentable h).isSome)
    (hover : o.state.hover = t.hover) (stream : o.state.stream = t.stream)
    (kind : (who = .pointer ∧ op = 1) ∨ (who = .seat ∧ op = 0 ∧ lost = true))
    (means : ∀ h, t.hover = some h → lost = false → t.stream.held = [] →
      t.Means lookup who op args h (.pointer ⟨.leave,t.stream.last,{},none⟩)) :
    Fair c (t.Accounts lim lookup who op args) (o.depart lost) := by
  simp only [Output.depart,Id.run,pure]
  split
  · rename_i h over
    rw [hover] at over
    split
    · refine Fair.send fair (shown h over) _ _ fun e m mark => ?_
      rw [Validator.run_one,Validator.step_reset _ _ _ rfl] at m
      have mark : e.synthetic = true := by simpa using mark
      rcases List.mem_append.mp m with m | m
      · unfold State.Accounts
        rw [ite_eq_left mark]
        rw [ite_eq_left (hover.trans over),stream] at m
        exact ⟨by rcases kind with k | k; exact .inl k; exact .inr (.inr ⟨k.1,k.2.1⟩),over,m⟩
      · cases List.mem_singleton.mp m
        cases mark
    · rename_i calm
      simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,Bool.not_eq_true',stream] at calm
      refine Fair.send fair (shown h over) _ _ fun e m _ => ?_
      obtain ⟨x,has,rfl⟩ := Validator.run_plain lim (by simp [RawEvent.resets]) (by simp) _ e m
      cases List.mem_singleton.mp has
      rw [stream]
      exact ⟨_,means h over calm.1 (by simpa using calm.2),rfl⟩
  · exact fair

-- The arguments of a frame, as the table of events has them.
private def Read (lim : Limits) (r : Registry.State lim) (who : Sender) (f : Frame) (args : List Arg) : Prop :=
  match who.types f.opcode with
  | some ts => Arguments.unpack lim r.endian ⟨f.objectId,f.opcode,ts⟩ f = .ok args
  | none => args = []

private theorem events_calm (map : XkbKeymap) (now : XkbKeymap.State) (code : UInt32) (down again : Bool) :
    (∀ e ∈ map.events now code down again, e.resets = false) ∧
    (∀ e ∈ map.events now code down again, ∀ p, e ≠ .magnify p) := by
  unfold XkbKeymap.events
  split
  · simp
  · constructor
    · intro e m
      rcases List.mem_cons.mp m with rfl | m
      · rfl
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
    · intro e m p
      rcases List.mem_cons.mp m with rfl | m
      · nofun
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; nofun

private theorem keyboardEvent_fair {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {b : Option ByteArray} {now : Nat} (fresh : o.deliveries = #[])
    (focus : ∀ h, o.state.focus = some h → (c.presentable h).isSome)
    (ok : keyboardEvent o c lookup f b now = .ok x) : ∃ args, Read lim o.registry .keyboard f args ∧
      Fair c (o.state.Accounts lim lookup .keyboard f.opcode args) x := by
  have none_ {P} : Fair c P o := by unfold Fair; rw [fresh]; simp
  have keep {P} {y : Output lim} (e : y.deliveries = o.deliveries) : Fair c P y := by
    unfold Fair; rw [e,fresh]; simp
  simp only [keyboardEvent,bind,Except.bind,pure,Except.pure] at ok
  unfold Read
  split at ok
  · rename_i code
    simp only [keymapHeader,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i header
    split at header <;> try contradiction
    split at header <;> try contradiction
    rename_i format size read
    rw [code] at ⊢
    refine ⟨_,read,?_⟩
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact keep rfl)
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i serial id keys_ read
    rw [code] at read ⊢
    refine ⟨_,read,?_⟩
    split at ok <;> try contradiction
    split at ok
    · rename_i h found
      split at ok <;> cases ok
      rename_i free
      have free : o.state.focus = none := by simpa using free
      simp only [target,bind,Option.bind_eq_some_iff,guard,pure] at found
      obtain ⟨w,at_,_,same,e⟩ := found
      cases e
      split at same <;> cases same
      rename_i both
      simp only [Bool.and_eq_true,beq_iff_eq] at both
      refine Fair.send ?_ both.2 _ _ fun e m _ => ?_
      · exact keep rfl
      obtain ⟨y,has,rfl⟩ := Validator.run_plain lim (by simp [RawEvent.resets]) (by simp) _ e m
      cases List.mem_singleton.mp has
      exact ⟨_,.focused free at_ both.1.symm,rfl⟩
    · cases ok; exact keep rfl
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i serial id read
    rw [code] at read ⊢
    refine ⟨_,read,?_⟩
    split at ok <;> cases ok
    · rename_i mine
      refine blur_fair none_ focus (fun h e => ⟨e,rfl⟩) (.inl ⟨rfl,rfl⟩) fun h e => ?_
      rw [e] at mine
      exact .blurred e (by simpa using mine)
    · exact none_
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i serial time key value read
    rw [code] at read ⊢
    refine ⟨_,read,?_⟩
    split at ok
    · rename_i h has
      split at ok
      · cases ok; exact none_
      rename_i new
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,beq_iff_eq] at new
      have struck {map : XkbKeymap} {y : Output lim} (mapped : o.state.keymap = some map)
          (ok : y.strike h (map.events o.state.modifiers key (value == 1)) = .ok x)
          (e : y.deliveries = o.deliveries) :
          Fair c (o.state.Accounts lim lookup .keyboard 3 [.uint serial,.uint time,.uint key,.uint value]) x := by
        rw [strike_eq ok]
        have calm := events_calm map o.state.modifiers key (value == 1) false
        refine Fair.send (keep e) (focus h has) _ _ fun e m _ => ?_
        obtain ⟨z,says,rfl⟩ := Validator.run_plain lim calm.1 calm.2 _ e m
        exact ⟨z,.struck has mapped (UInt32.not_lt.mp new.1) new.2 says,rfl⟩
      repeat' split at ok
      all_goals first
        | contradiction
        | exact struck ‹_› ok rfl
        | (cases ok; exact keep rfl)
    · cases ok; exact none_
  all_goals
    rename_i code
    first
      | (split at ok <;> try contradiction
         split at ok <;> try contradiction
         rename_i read
         rw [code] at read ⊢
         refine ⟨_,read,?_⟩
         repeat' split at ok
         all_goals first | contradiction | (cases ok; exact keep rfl))
      | (cases ok
         refine ⟨[],?_,none_⟩
         split
         · rename_i e
           unfold Sender.types at e
           split at e <;> simp_all
         · rfl)

private theorem pointerEvent_fair {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    (fresh : o.deliveries = #[]) (hover : ∀ h, o.state.hover = some h → (c.presentable h).isSome)
    (ok : pointerEvent o c lookup f = .ok x) : ∃ args, Read lim o.registry .pointer f args ∧
      Fair c (o.state.Accounts lim lookup .pointer f.opcode args) x := by
  have none_ {P} : Fair c P o := by unfold Fair; rw [fresh]; simp
  have point {op : UInt16} {args : List Arg} {e : RawEvent} (later : op ≠ 0 ∧ op ≠ 1)
      (calm : e.resets = false) (still : ∀ p, e ≠ .magnify p)
      (means : ∀ h, o.state.hover = some h → o.state.Means lookup .pointer op args h e) :
      Fair c (o.state.Accounts lim lookup .pointer op args) (match o.state.hover with
        | none => o
        | some h => o.send h (if o.state.stream.inside then [e] else
            [.pointer ⟨.enter,o.state.stream.last,mods o.state,none⟩,e])) := by
    split
    · exact none_
    · rename_i h over
      refine Fair.send none_ (hover h over) _ _ fun v m _ => ?_
      rw [ite_eq_left over] at m
      split at m
      · obtain ⟨y,has,rfl⟩ := Validator.run_plain lim (by simpa using calm) (by simpa using still) _ v m
        cases List.mem_singleton.mp has
        exact ⟨_,means h over,rfl⟩
      · rename_i closed
        obtain ⟨y,has,rfl⟩ := Validator.run_plain lim (by simpa [RawEvent.resets] using calm)
          (by simpa using still) _ v m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at has
        rcases has with rfl | rfl
        · exact ⟨_,.returned (by simpa using closed) later (means h over),rfl⟩
        · exact ⟨_,means h over,rfl⟩
  simp only [pointerEvent,bind,Except.bind,pure,Except.pure] at ok
  unfold Read
  split at ok
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i serial id x y read
    rw [code] at read ⊢
    refine ⟨_,read,?_⟩
    split at ok
    · rename_i h found
      split at ok <;> cases ok
      rename_i free
      have free : o.state.hover = none := by simpa using free
      simp only [target,bind,Option.bind_eq_some_iff,guard,pure] at found
      obtain ⟨w,at_,_,same,e⟩ := found
      cases e
      split at same <;> cases same
      rename_i both
      simp only [Bool.and_eq_true,beq_iff_eq] at both
      refine Fair.send ?_ both.2 _ _ fun e m _ => ?_
      · unfold Fair; simp [fresh]
      obtain ⟨y,has,rfl⟩ := Validator.run_plain lim (by simp [RawEvent.resets]) (by simp) _ e m
      cases List.mem_singleton.mp has
      exact ⟨_,.entered free at_ both.1.symm,rfl⟩
    · cases ok; exact none_
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i serial id read
    rw [code] at read ⊢
    refine ⟨_,read,?_⟩
    split at ok <;> cases ok
    · rename_i mine
      refine depart_fair none_ hover rfl rfl (.inl ⟨rfl,rfl⟩) fun h e _ calm => ?_
      rw [e] at mine
      exact .left e (by simpa using mine) calm
    · exact none_
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i time x y read
    rw [code] at read ⊢
    refine ⟨_,read,?_⟩
    cases ok
    exact point (by decide) rfl nofun fun h e => .moved e
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i serial time key value read
    rw [code] at read ⊢
    refine ⟨_,read,?_⟩
    split at ok
    · rename_i b known
      split at ok <;> cases ok
      · exact none_
      · rename_i small
        exact point (by decide) rfl nofun fun h e => .clicked e known (UInt32.not_lt.mp small)
    · cases ok; exact none_
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i time axis d read
    rw [code] at read ⊢
    refine ⟨_,read,?_⟩
    split at ok <;> cases ok
    · exact none_
    · rename_i small
      exact point (by decide) rfl nofun fun h e => .scrolled e (UInt32.not_lt.mp small)
  all_goals
    rename_i code
    first
      | (split at ok <;> try contradiction
         rename_i read
         rw [code]
         simp only [discard,Functor.discard,Functor.mapConst,Except.map,Function.comp,Function.const] at read
         split at read <;> cases read
         rename_i read
         rw [code] at read
         cases ok
         exact ⟨_,read,none_⟩)
      | (cases ok
         refine ⟨[],?_,none_⟩
         split
         · rename_i e
           unfold Sender.types at e
           split at e <;> simp_all
         · rfl)

private theorem blur_same (o : Output lim) :
    o.blur.state.hover = o.state.hover ∧ o.blur.crossing = o.crossing := by
  simp only [Output.blur,Id.run,pure]
  split
  · exact ⟨(send_same ..).1,(send_same ..).2.1⟩
  · exact ⟨rfl,rfl⟩

private theorem depart_followed (o : Output lim) (lost : Bool) :
    (o.depart lost = o ∧ o.state.hover = none) ∨
      (o.depart lost).crossing = .leave ∧ (o.depart lost).state.hover = none := by
  simp only [Output.depart,Id.run,pure]
  split
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,Option.eq_none_iff_forall_ne_some.mpr ‹_›⟩

-- No event of a seat or a keyboard is an enter event of the pointer.
private def Outward (s : State) (o : Output lim) : Prop :=
  (o.crossing = .stay ∧ o.state.hover = s.hover) ∨ (o.crossing = .leave ∧ o.state.hover = none)

private theorem Outward.followed {s : State} {r : Registry.State lim} {f : Frame} {o : Output lim}
    (h : Outward s o) : Followed s r f o := by
  unfold Followed
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a] <;> exact b

private theorem Outward.same {s : State} {o t : Output lim} (h : Outward s o)
    (a : t.crossing = o.crossing) (b : t.state.hover = o.state.hover) : Outward s t := by
  unfold Outward
  rw [a,b]
  exact h

private theorem Outward.depart {s : State} {o : Output lim} (h : Outward s o) (lost : Bool) :
    Outward s (o.depart lost) := by
  rcases depart_followed o lost with ⟨e,_⟩ | gone
  · rw [e]; exact h
  · exact .inr gone

private theorem beginStep_outward {s : State} {c : Client.State lim} {o : Output lim}
    (ok : beginStep s c = .ok o) : Outward s o ∧ o.registry = c.registry := by
  simp only [beginStep,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  repeat' split at ok
  all_goals
    cases ok
    refine ⟨?_,rfl⟩
    simp_all [Outward,State.depart,State.blur]

private theorem capabilities_outward {s : State} {o t : Output lim} {mask : UInt32}
    (h : Outward s o) (ok : capabilities o mask = .ok t) : Outward s t := by
  simp only [capabilities,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact h.same rfl rfl
         | exact (h.depart true).same rfl rfl
         | exact h.same (blur_same _).2 (blur_same _).1
         | exact (h.depart true).same (blur_same _).2 (blur_same _).1)

private theorem check_eq {o t : Output lim} (ok : o.check = .ok t) : t = o := by
  simp only [Output.check,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem Outward.send {s : State} {o : Output lim} (h : Outward s o) (w : Handle "wl_surface")
    (raw : List RawEvent) (repairs : Bool) : Outward s (o.send w raw repairs) :=
  h.same (send_same ..).2.1 (send_same ..).1

private theorem keyboardEvent_outward {s : State} {o t : Output lim} {c : Client.State lim}
    {lookup : Lookup} {f : Frame} {b : Option ByteArray} {now : Nat} (h : Outward s o)
    (ok : keyboardEvent o c lookup f b now = .ok t) : Outward s t := by
  simp only [keyboardEvent,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact h
         | exact h.same rfl rfl
         | exact h.same (blur_same _).2 (blur_same _).1
         | exact h.same (send_same ..).2.1 (send_same ..).1)
    | (rw [strike_eq ok]; exact h.same (send_same ..).2.1 (send_same ..).1)

private theorem pointerEvent_followed {s : State} {o t : Output lim} {c : Client.State lim}
    {lookup : Lookup} {f : Frame} {w : Handle "wl_pointer"} (h : Outward s o)
    (live : s.pointer = some w) (sender : f.objectId = w.id) (valid : (o.registry.resolve w).isSome)
    (ok : pointerEvent o c lookup f = .ok t) : Followed s o.registry f t := by
  simp only [pointerEvent,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | with_reducible exact h.followed
         | with_reducible exact (h.depart false).followed
         | with_reducible exact (h.send ..).followed
         | (rename_i code _ _ serial id x y read _ _ _ _
            rw [sender,code] at read
            simp only [Followed,(send_same ..).2.1,(send_same ..).1]
            exact ⟨rfl,w,id,x,y,live,sender,valid,read⟩))

private theorem dispatch_followed {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.dispatch c lookup f keymap now = .ok o) :
    Followed s c.registry f o := by
  simp only [State.dispatch,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals
    have b := beginStep_outward ‹beginStep s c = _›
    first
      | (cases ok; exact b.1.followed)
      | (rw [check_eq ok]; exact (keyboardEvent_outward b.1 ‹_›).followed)
      | (rw [check_eq ok]; exact (capabilities_outward b.1 ‹_›).followed)
      | (rename_i w live sender stale _ _ step
         rw [check_eq ok,← b.2]
         refine pointerEvent_followed b.1 live (eq_of_beq sender) ?_ step
         rw [b.2]
         cases found : c.registry.resolve w <;> simp_all)

private theorem receive_dispatch {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.receive c lookup f keymap now = .ok o) :
    ∃ x, s.dispatch c lookup f keymap now = .ok x ∧
      o = {x with state := {x.state with serial := s.stamp c.registry f <|> s.serial}} := by
  simp only [State.receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨_,‹_›,rfl⟩

/-- A step follows the pointer. -/
theorem State.receive_followed {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.receive c lookup f keymap now = .ok o) :
    Followed s c.registry f o := by
  obtain ⟨x,made,rfl⟩ := receive_dispatch ok
  have h := dispatch_followed made
  exact h

/-- A step remembers the serial of its frame, or else the one before. -/
theorem State.receive_serial {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.receive c lookup f keymap now = .ok o) :
    o.state.serial = (s.stamp c.registry f <|> s.serial) := by
  obtain ⟨_,_,rfl⟩ := receive_dispatch ok
  rfl

/-- A new seat has no pointer yet. -/
theorem bindSeat_outside {r : Registry.State lim} {o : Output lim} (ok : bindSeat r = .ok o) :
    o.crossing = .stay ∧ o.state.hover = none := by
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  exact ⟨rfl,rfl⟩

/-- A seat that goes away has no enter event. -/
theorem State.release_followed {s : State} {c : Client.State lim} {o : Output lim}
    (ok : s.release c = .ok o) :
    (o.crossing = .stay ∧ o.state.hover = s.hover) ∨ (o.crossing = .leave ∧ o.state.hover = none) := by
  simp only [release,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  have h := capabilities_outward (beginStep_outward ‹beginStep s c = _›).1 ‹_›
  rw [check_eq ok]
  exact h

/-- A repeat is no event of the pointer. It leaves only if its window is not shown any more. -/
theorem State.again_followed {s : State} {c : Client.State lim} {now : Nat} {o : Output lim}
    (ok : s.again c now = .ok o) :
    (o.crossing = .stay ∧ o.state.hover = s.hover) ∨ (o.crossing = .leave ∧ o.state.hover = none) := by
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  have h := (beginStep_outward ‹beginStep s c = _›).1
  split at ok
  · split at ok <;> try contradiction
    rename_i struck
    rw [check_eq ok,strike_eq struck]
    exact h.same (send_same ..).2.1 (send_same ..).1
  · cases ok
    exact h

/-! ## Interfaces of other handlers -/

/-- `names` has neither of the two interfaces of the devices of a seat. -/
abbrev Foreign (names : List String) : Prop := ∀ n ∈ ["wl_pointer","wl_keyboard"], n ∉ names

variable {names : List String}

open Registry.State (Spares)

-- The seat stays the same object, and only its devices come and go.
private def Keeps (names : List String) (s : State) (r : Registry.State lim) (o : Output lim) : Prop :=
  o.state.seat = s.seat ∧ Spares names r o.registry

private theorem Keeps.same {s : State} {r : Registry.State lim} {o t : Output lim} (h : Keeps names s r o)
    (a : t.state.seat = o.state.seat) (b : t.registry = o.registry) : Keeps names s r t :=
  ⟨a.trans h.1,b ▸ h.2⟩

private theorem send_seat (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent)
    (repairs : Bool) : (o.send h raw repairs).state.seat = o.state.seat := by
  simp only [Output.send,Id.run,pure]
  split <;> split <;> rfl

private theorem blur_seat (o : Output lim) :
    o.blur.state.seat = o.state.seat ∧ o.blur.registry = o.registry := by
  simp only [Output.blur,Id.run,pure]
  split
  · exact ⟨send_seat ..,(send_same ..).2.2⟩
  · exact ⟨rfl,rfl⟩

private theorem depart_seat (o : Output lim) (lost : Bool) :
    (o.depart lost).state.seat = o.state.seat ∧ (o.depart lost).registry = o.registry := by
  simp only [Output.depart,Id.run,pure]
  split
  · split
    · exact ⟨send_seat ..,(send_same ..).2.2⟩
    · exact ⟨send_seat ..,(send_same ..).2.2⟩
  · exact ⟨rfl,rfl⟩

private theorem beginStep_seat {s : State} {c : Client.State lim} {o : Output lim}
    (ok : beginStep s c = .ok o) : o.state.seat = s.seat ∧ o.registry = c.registry := by
  simp only [beginStep,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl⟩)

private theorem pointer_keeps (foreign : Foreign names) {s : State} {r : Registry.State lim}
    {o t : Output lim} {mask : UInt32} (h : Keeps names s r o) (ok : capabilities o mask = .ok t) :
    Keeps names s r t := by
  have p := foreign "wl_pointer" (by decide)
  have k := foreign "wl_keyboard" (by decide)
  obtain ⟨a,b⟩ := h
  simp only [capabilities,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       simp only [Keeps,(depart_seat _ _).1,(depart_seat _ _).2,(blur_seat _).1,(blur_seat _).2,
         State.blur] at *
       refine ⟨a,?_⟩
       first
         | exact b
         | exact b.child ‹_› p
         | exact b.child ‹_› k
         | exact b.retire ‹_› p
         | exact b.retire ‹_› k
         | exact (b.child ‹_› p).child ‹_› k
         | exact (b.child ‹_› p).retire ‹_› k
         | exact (b.retire ‹_› p).child ‹_› k
         | exact (b.retire ‹_› p).retire ‹_› k)

private theorem event_seat {o t : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame} :
    (∀ {b now}, keyboardEvent o c lookup f b now = .ok t → t.state.seat = o.state.seat ∧ t.registry = o.registry) ∧
    (pointerEvent o c lookup f = .ok t → t.state.seat = o.state.seat ∧ t.registry = o.registry) := by
  constructor
  · intro b now ok
    simp only [keyboardEvent,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok
         first
           | exact ⟨rfl,rfl⟩
           | exact blur_seat _
           | exact ⟨send_seat ..,(send_same ..).2.2⟩)
      | (rw [strike_eq ok]; exact ⟨send_seat ..,(send_same ..).2.2⟩)
  · intro ok
    simp only [pointerEvent,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok
         first
           | with_reducible exact ⟨rfl,rfl⟩
           | with_reducible exact depart_seat _ _
           | exact ⟨send_seat ..,(send_same ..).2.2⟩)

/-- A frame changes only the devices of the seat. -/
theorem State.receive_spares (foreign : Foreign names) {s : State} {c : Client.State lim}
    {lookup : Lookup} {f : Frame} {keymap : Option ByteArray} {now : Nat} {o : Output lim}
    (ok : s.receive c lookup f keymap now = .ok o) :
    o.state.seat = s.seat ∧ Spares names c.registry o.registry := by
  obtain ⟨x,made,rfl⟩ := receive_dispatch ok
  suffices h : Keeps names s c.registry x from h
  simp only [State.dispatch,bind,Except.bind,pure,Except.pure] at made
  repeat' split at made
  all_goals try contradiction
  all_goals
    have b := beginStep_seat ‹beginStep s c = _›
    have b : Keeps names s c.registry _ := ⟨b.1,b.2 ▸ .refl _⟩
    first
      | (cases made; exact b)
      | (rw [check_eq made]; exact b.same (event_seat.1 ‹_›).1 (event_seat.1 ‹_›).2)
      | (rw [check_eq made]; exact b.same (event_seat.2 ‹_›).1 (event_seat.2 ‹_›).2)
      | (rw [check_eq made]; exact pointer_keeps foreign b ‹_›)

/-- At the end the devices go first, and then the seat. -/
theorem State.release_spares (foreign : Foreign names) {s : State} {c : Client.State lim}
    {o : Output lim} (ok : s.release c = .ok o) :
    ∃ r, Spares names c.registry r ∧ r.retire s.seat = .ok o.registry := by
  simp only [release,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  have b := beginStep_seat ‹beginStep s c = _›
  have k := pointer_keeps foreign (s := s) (r := c.registry) ⟨b.1,b.2 ▸ .refl _⟩ ‹_›
  rw [check_eq ok]
  exact ⟨_,k.2,‹_›⟩

/-- A new seat is bound from an offer and has no serial. -/
theorem bindSeat_fresh {r : Registry.State lim} {o : Output lim} (ok : bindSeat r = .ok o) :
    o.state.serial = none ∧
      ∃ g b, r.bindGlobal g "wl_seat" 5 5 = .ok (o.registry,o.state.seat,b) := by
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  exact ⟨rfl,_,_,‹_›⟩

/-! ## What becomes of the held key -/

/-- The key that repeats is down on the keyboard that has the focus, and the keymap lets it repeat. -/
def State.Sound (s : State) : Prop :=
  ∀ key, s.repeats.held = some key → s.keyboard.isSome ∧ s.focus.isSome ∧
    s.held.contains key.code = true ∧ s.keymap.any (·.repeats key.code) = true

-- Everything that `Sound` speaks of.
private def State.board (s : State) := (s.repeats,s.keyboard,s.focus,s.held,s.keymap)

private theorem Sound.like {s t : State} (h : s.Sound) (e : t.board = s.board) : t.Sound := by
  simp only [State.board,Prod.mk.injEq] at e
  obtain ⟨a,b,c,d,f⟩ := e
  unfold State.Sound at *
  rw [a,b,c,d,f]
  exact h

-- The key goes on repeating from `s` to `t`.
private def Goes (s t : State) (key : KeyRepeat.Held) : Prop :=
  t.repeats.held = some key → s.repeats.held = some key

private theorem send_rest (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent)
    (repairs : Bool) : (o.send h raw repairs).requests = o.requests ∧
      (o.send h raw repairs).state.serial = o.state.serial ∧
      (o.send h raw repairs).state.pointer = o.state.pointer := by
  simp only [Output.send,Id.run,pure]
  split <;> split <;> exact ⟨rfl,rfl,rfl⟩

private theorem send_board (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent)
    (repairs : Bool) : (o.send h raw repairs).state.board = o.state.board := by
  simp only [Output.send,Id.run,pure]
  split <;> split <;> rfl

private theorem depart_board (o : Output lim) (lost : Bool) :
    (o.depart lost).state.board = o.state.board := by
  simp only [Output.depart,Id.run,pure]
  split
  · split <;> exact send_board ..
  · rfl

-- Without the focus nothing repeats.
private theorem blur_quiet (o : Output lim) (sound : o.state.Sound) :
    o.blur.state.repeats.held = none := by
  simp only [Output.blur,Id.run,pure]
  split
  · rfl
  · rename_i away
    cases h : o.state.repeats.held with
    | none => rfl
    | some key =>
      obtain ⟨w,has⟩ := Option.isSome_iff_exists.mp (sound key h).2.1
      exact absurd has (away w)

private theorem Sound.quiet {s : State} (h : s.repeats.held = none) : s.Sound := by
  intro key e
  rw [h] at e
  cases e

private theorem beginStep_board {s : State} {c : Client.State lim} {o : Output lim}
    (ok : beginStep s c = .ok o) : o.state.board = s.board ∧ (∀ w, s.focus = some w →
      (c.presentable w).isSome) ∨ o.state.repeats.held = none ∧ o.state.focus = none ∧
      ∃ w, s.focus = some w ∧ (c.presentable w).isNone := by
  simp only [beginStep,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals
    cases ok
    rename_i gone
    first
      | (refine .inl ⟨rfl,fun w has => ?_⟩
         cases shown : c.presentable w with
         | some => rfl
         | none => exact absurd (by simp [State.depart,has,shown]) gone)
      | (obtain ⟨w,has,shown⟩ := (Option.any_eq_true ..).mp gone
         exact .inr ⟨rfl,rfl,w,has,shown⟩)

private theorem beginStep_sound {s : State} {c : Client.State lim} {o : Output lim} (h : s.Sound)
    (ok : beginStep s c = .ok o) : o.state.Sound ∧ ∀ key, Goes s o.state key := by
  rcases beginStep_board ok with ⟨e,_⟩ | ⟨e,_⟩
  · refine ⟨Sound.like h e,fun key => ?_⟩
    simp only [State.board,Prod.mk.injEq] at e
    unfold Goes
    rw [e.1]
    exact id
  · refine ⟨Sound.quiet e,fun key a => ?_⟩
    rw [e] at a
    cases a

-- A key and its text go through the validator as they are.
private theorem events_plain (lim : Limits) (map : XkbKeymap) (now : XkbKeymap.State) (code : UInt32)
    (down again : Bool) (s : Validator.State) : Validator.run lim s (map.events now code down again) =
      ⟨s,(map.events now code down again).map (⟨·,false⟩)⟩ := by
  have key (k : KeyEvent) : Validator.step lim s (.key k) = ⟨s,[⟨.key k,false⟩]⟩ := by
    simp [Validator.step,RawEvent.clamp,RawEvent.resets,Validator.State.Allows,Validator.State.advance]
  have text (t : TextEvent) : Validator.step lim s (.text t) = ⟨s,[⟨.text t,false⟩]⟩ := by
    simp [Validator.step,RawEvent.clamp,RawEvent.resets,Validator.State.Allows,Validator.State.advance]
  unfold XkbKeymap.events
  split
  · rfl
  · rename_i k _
    cases X11.Keymap.text? k with
    | none =>
      show Validator.Batch.mk (Validator.step lim s (.key k)).state
        ((Validator.step lim s (.key k)).events.reverseAux []).reverse = _
      rw [key]; rfl
    | some t =>
      show Validator.Batch.mk (Validator.step lim (Validator.step lim s (.key k)).state (.text (.commit t))).state
        ((Validator.step lim (Validator.step lim s (.key k)).state (.text (.commit t))).events.reverseAux
          ((Validator.step lim s (.key k)).events.reverseAux [])).reverse = _
      rw [key,text]; rfl

private theorem send_plain (o : Output lim) (h : Handle "wl_surface") (map : XkbKeymap)
    (now : XkbKeymap.State) (code : UInt32) (none_ : o.deliveries = #[]) :
    (o.send h (map.events now code true true)).deliveries.toList.flatMap (·.events) =
      (map.events now code true true).map (⟨·,false⟩) := by
  have all (l : List Event) : l.filter (fun e => !false || e.synthetic) = l := by simp
  simp only [Output.send,Id.run,pure,events_plain,all]
  split
  · rename_i empty
    simp only [none_]
    simpa using empty
  · simp [none_]

/-- What a repeat is, exactly. At the time that `KeyRepeat` says, while the window of the focus is shown,
it gets the events that the keymap has for the key with the present modifiers, marked as repeated.
Otherwise nobody gets anything. No request is sent, no object is made or destroyed, and the serial for a
copy and the devices stay. -/
theorem State.again_exact {s : State} {c : Client.State lim} {now : Nat} {o : Output lim}
    (ok : s.again c now = .ok o) :
    (o.deliveries.toList.flatMap (·.events) = match (s.repeats.step now).1,s.focus,s.keymap with
      | some code,some w,some map => if (c.presentable w).isSome then
          (map.events s.modifiers code true true).map (⟨·,false⟩) else []
      | _,_,_ => []) ∧
    o.requests = #[] ∧ o.registry = c.registry ∧ o.state.serial = s.serial ∧ o.state.seat = s.seat ∧
    o.state.pointer = s.pointer := by
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i b began
  have same := beginStep_seat began
  have kept : b.requests = #[] ∧ b.deliveries = #[] ∧ b.state.serial = s.serial ∧
      b.state.pointer = s.pointer ∧ (b.state.focus.isSome → b.state.modifiers = s.modifiers) := by
    simp only [beginStep,bind,Except.bind,pure,Except.pure] at began
    repeat' split at began
    all_goals first | contradiction | (cases began; exact ⟨rfl,rfl,rfl,rfl,by simp [State.blur,State.depart]⟩)
  obtain ⟨requests,deliveries,serial,pointer,modifiers⟩ := kept
  have board := beginStep_board began
  split at ok
  · rename_i code w map due focus keymap
    split at ok <;> try contradiction
    rename_i t struck
    rw [check_eq ok,strike_eq struck]
    refine ⟨?_,(send_rest ..).1.trans requests,(send_same ..).2.2.trans same.2,(send_rest ..).2.1.trans serial,
      (send_seat ..).trans same.1,(send_rest ..).2.2.trans pointer⟩
    rcases board with ⟨board,shown⟩ | ⟨_,gone,_⟩
    · simp only [State.board,Prod.mk.injEq] at board
      obtain ⟨repeats,_,focused,_,mapped⟩ := board
      rw [repeats] at due
      have now_ := modifiers (by rw [focus]; rfl)
      rw [focused] at focus
      rw [mapped] at keymap
      simp only [due,focus,keymap,shown w focus,ite_true]
      rw [← now_]
      exact send_plain _ _ _ _ _ deliveries
    · rw [gone] at focus; cases focus
  · rename_i none_
    cases ok
    refine ⟨?_,requests,same.2,serial,same.1,pointer⟩
    simp only [deliveries,List.flatMap_nil]
    split
    · rename_i code w map due focus keymap
      split
      · rename_i shown
        rcases board with ⟨board,_⟩ | ⟨_,_,v,has,gone⟩
        · simp only [State.board,Prod.mk.injEq] at board
          obtain ⟨repeats,_,focused,_,mapped⟩ := board
          exact absurd (mapped.trans keymap) (none_ code w map (by rw [repeats]; exact due) (focused.trans focus))
        · cases has.symm.trans focus
          rw [Option.isNone_iff_eq_none.mp gone] at shown
          cases shown
      · rfl
    · rfl

private theorem step_held {s : KeyRepeat} {now : Nat} {key : KeyRepeat.Held}
    (h : (s.step now).2.held = some key) :
    (∃ old, s.held = some old ∧ old.code = key.code) ∧ now < key.due := by
  unfold KeyRepeat.step at h
  split at h
  · rename_i none_; rw [none_] at h; cases h
  · rename_i old has
    split at h
    · cases h
      refine ⟨⟨old,has,rfl⟩,Nat.lt_add_of_pos_right (Nat.div_pos ?_ ?_)⟩ <;>
        simp only [KeyRepeat.highestRate] <;> omega
    · rename_i early
      dsimp only at h
      rw [has] at h
      cases h
      exact ⟨⟨_,has,rfl⟩,Nat.lt_of_not_le early⟩

/-- After a look at the time the same key repeats or none, and the next repeat is later. -/
theorem State.again_sound {s : State} {c : Client.State lim} {now : Nat} {o : Output lim} (h : s.Sound)
    (ok : s.again c now = .ok o) : o.state.Sound ∧ ∀ key, o.state.repeats.held = some key →
      now < key.due ∧ ∃ old, s.repeats.held = some old ∧ old.code = key.code := by
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i b began
  have start := beginStep_sound h began
  have after {t : State} (e : t.board = {b.state with repeats := (b.state.repeats.step now).2}.board) :
      t.Sound ∧ ∀ key, t.repeats.held = some key →
        now < key.due ∧ ∃ old, s.repeats.held = some old ∧ old.code = key.code := by
    refine ⟨Sound.like (s := {b.state with repeats := (b.state.repeats.step now).2}) ?_ e,?_⟩
    · intro key has
      obtain ⟨⟨old,held,same⟩,_⟩ := step_held has
      have := start.1 old held
      rw [same] at this
      exact this
    · intro key has
      simp only [State.board,Prod.mk.injEq] at e
      rw [e.1] at has
      obtain ⟨⟨old,held,same⟩,later⟩ := step_held has
      exact ⟨later,old,start.2 old held,same⟩
  split at ok
  · split at ok <;> try contradiction
    rename_i struck
    rw [check_eq ok,strike_eq struck]
    exact after (send_board ..)
  · cases ok
    exact after rfl

/-- After a look at the time the next repeat is later, so nothing asks for it again at once. -/
theorem State.again_later {s : State} {c : Client.State lim} {now : Nat} {o : Output lim}
    (ok : s.again c now = .ok o) {due : Nat} (has : o.state.repeats.due = some due) : now < due := by
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i b began
  have after {t : State} (e : t.repeats = (b.state.repeats.step now).2)
      (has : t.repeats.due = some due) : now < due := by
    rw [e] at has
    obtain ⟨key,held,rfl⟩ := Option.map_eq_some_iff.mp has
    exact (step_held held).2
  split at ok
  · split at ok <;> try contradiction
    rename_i struck
    rw [check_eq ok,strike_eq struck] at has
    exact after (congrArg Prod.fst (send_board ..)) has
  · cases ok
    exact after rfl has

/-- What a frame leaves of the held key. It repeats only if this frame says that it went down, or if it
repeated before and the frame neither releases it nor takes the focus, the keymap or the keyboard. -/
def Held (s : State) (r : Registry.State lim) (f : Frame) (t : State) : Prop :=
  t.Sound ∧ ∀ key, t.repeats.held = some key → s.stroke r f = some (.down key.code) ∨
    (s.stroke r f ≠ some .off ∧ s.stroke r f ≠ some (.up key.code) ∧
      ∃ old, s.repeats.held = some old ∧ old.code = key.code)

private theorem Held.quiet {s t : State} {r : Registry.State lim} {f : Frame}
    (h : t.repeats.held = none) : Held s r f t :=
  ⟨Sound.quiet h,fun key e => by rw [h] at e; cases e⟩

-- The frame does nothing to the keyboard.
private theorem Held.stay {s t : State} {r : Registry.State lim} {f : Frame} (h : t.Sound)
    (goes : ∀ key, Goes s t key)
    (calm : t.repeats.held ≠ none → s.stroke r f ≠ some .off ∧ ∀ code, s.stroke r f ≠ some (.up code)) :
    Held s r f t :=
  ⟨h,fun key e => .inr <| by
    have := calm (by rw [e]; nofun)
    exact ⟨this.1,this.2 _,key,goes key e,rfl⟩⟩

private theorem press_held {s : KeyRepeat} {now : Nat} {code : UInt32} {repeats : Bool}
    {key : KeyRepeat.Held} (h : (s.press now code repeats).held = some key) :
    (key.code = code ∧ repeats = true) ∨ s.held = some key := by
  unfold KeyRepeat.press at h
  split at h
  · rename_i both
    cases h
    exact .inl ⟨rfl,(Bool.and_eq_true_iff.mp both).1⟩
  · exact .inr h

private theorem release_held {s : KeyRepeat} {code : UInt32} {key : KeyRepeat.Held}
    (h : (s.release code).held = some key) : key.code ≠ code ∧ s.held = some key := by
  unfold KeyRepeat.release at h
  split at h
  · cases h
  · rename_i other
    rw [h] at other
    exact ⟨by simpa using other,h⟩

private theorem keyboardEvent_held {s : State} {o t : Output lim} {c : Client.State lim}
    {lookup : Lookup} {f : Frame} {b : Option ByteArray} {now : Nat} {w : Handle "wl_keyboard"}
    (sound : o.state.Sound) (goes : ∀ key, Goes s o.state key) (live : s.keyboard = some w)
    (sender : f.objectId = w.id) (wired : o.state.keyboard = s.keyboard)
    (same : o.state.focus.isSome → o.state.focus = s.focus)
    (ok : keyboardEvent o c lookup f b now = .ok t) : Held s o.registry f t.state := by
  have mine : s.keyboard.any (·.id == f.objectId) = true := by simp [live,sender]
  -- Only the numbers 0, 2 and 3 are strokes.
  have silent (a : f.opcode ≠ 0) (b : f.opcode ≠ 2) (d : f.opcode ≠ 3) :
      s.stroke o.registry f = none := by
    unfold State.stroke
    rw [ite_eq_left mine]
    split <;> first | contradiction | rfl
  have stay {u : State} (e : u.board = o.state.board) (a : f.opcode ≠ 0) (b : f.opcode ≠ 2)
      (d : f.opcode ≠ 3) : Held s o.registry f u := by
    refine .stay (Sound.like sound e) (fun key has => goes key ?_) (fun _ => by simp [silent a b d])
    simp only [State.board,Prod.mk.injEq] at e
    exact e.1 ▸ has
  simp only [keyboardEvent,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · -- keymap
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact .quiet rfl)
  · -- enter
    rename_i code
    repeat' split at ok
    all_goals try contradiction
    all_goals cases ok
    · rename_i v _ _ h _ free
      have none_ : o.state.repeats.held = none := by
        cases h : o.state.repeats.held with
        | none => rfl
        | some key => exact absurd (sound key h).2.1 free
      refine .quiet ?_
      have e := congrArg Prod.fst (send_board {o with state := {o.state with focus := some h,held := v}} h
        [.window (.focus true)] false)
      exact (congrArg KeyRepeat.held e).trans none_
    · exact stay rfl (by rw [code]; decide) (by rw [code]; decide) (by rw [code]; decide)
  · -- leave
    rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i id read
    split at ok <;> cases ok
    · exact .quiet (blur_quiet _ sound)
    · rename_i other
      refine .stay sound goes fun has => ?_
      obtain ⟨key,has⟩ := Option.ne_none_iff_exists'.mp has
      rw [same (sound key has).2.1] at other
      have : s.stroke o.registry f = none := by
        unfold State.stroke
        rw [ite_eq_left mine,code]
        rw [code] at read
        simp only [read,Except.toOption,other]
        rfl
      simp [this]
  · -- key
    rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i key value read
    split at ok
    · rename_i h focus
      have stroke : s.stroke o.registry f = if value == 1 then some (.down key)
          else if value == 0 then some (.up key) else none := by
        unfold State.stroke
        rw [ite_eq_left mine,code]
        rw [code] at read
        simp only [read,Except.toOption,← same (by rw [focus]; rfl),focus]
      split at ok
      · -- Nothing new: the key was down already, or was not down at all.
        rename_i old
        cases ok
        refine ⟨sound,fun k has => .inr ⟨?_,?_,k,goes k has,rfl⟩⟩
        · rw [stroke]; repeat' split
          all_goals nofun
        · intro up
          rw [stroke] at up
          split at up
          · cases up
          split at up <;> cases up
          rename_i up_ _
          have zero : value = 0 := by simpa using ‹(value == 0) = true›
          rw [(sound k has).2.2.1,zero] at old
          exact absurd old (by decide)
      · rename_i new
        have after {u : State} (e : u.board = {o.state with
              held := if value == 1 then o.state.held.insert key () else o.state.held.erase key
              repeats := if value == 1 then
                  o.state.repeats.press now key (o.state.keymap.any fun (m : XkbKeymap) => m.repeats key)
                else o.state.repeats.release key}.board) : Held s o.registry f u := by
          simp only [State.board,Prod.mk.injEq] at e
          obtain ⟨repeats,keyboard,focused,held,keymap⟩ := e
          have old (k : KeyRepeat.Held) (has : o.state.repeats.held = some k) := sound k has
          have both (k : KeyRepeat.Held) (has : u.repeats.held = some k) :
              (u.held.contains k.code = true ∧ u.keymap.any (·.repeats k.code) = true) ∧
              (s.stroke o.registry f = some (.down k.code) ∨
                (s.stroke o.registry f ≠ some .off ∧ s.stroke o.registry f ≠ some (.up k.code) ∧
                  o.state.repeats.held = some k)) := by
            rw [repeats] at has
            rw [held,keymap,stroke]
            by_cases down : (value == 1) = true
            · rw [ite_eq_left down] at has ⊢
              rw [ite_eq_left down]
              rcases press_held has with ⟨same,yes⟩ | has
              · rw [same]
                exact ⟨⟨by simp,yes⟩,.inl rfl⟩
              · refine ⟨⟨?_,(old k has).2.2.2⟩,.inr ⟨nofun,nofun,has⟩⟩
                simp [Std.TreeMap.contains_insert,(old k has).2.2.1]
            · rw [ite_eq_right down] at has ⊢
              rw [ite_eq_right down]
              obtain ⟨other,has⟩ := release_held has
              refine ⟨⟨?_,(old k has).2.2.2⟩,.inr ⟨?_,?_,has⟩⟩
              · have : key ≠ k.code := fun e => other e.symm
                simp [Std.TreeMap.contains_erase,(old k has).2.2.1,this]
              · split <;> nofun
              · split
                · intro e; cases e; exact other rfl
                · nofun
          refine ⟨fun k has => ⟨?_,?_,(both k has).1⟩,fun k has => ?_⟩
          · rw [keyboard]; exact wired ▸ live ▸ rfl
          · rw [focused]; exact focus ▸ rfl
          · exact (both k has).2.imp_right fun ⟨a,b,has⟩ => ⟨a,b,k,goes k has,rfl⟩
        split at ok <;> rename_i down
        · split at ok <;> try contradiction
          simp only [down,ite_true] at after
          split at ok
          · rw [strike_eq ok]; exact after (send_board ..)
          · cases ok; exact after rfl
        · simp only [down] at after
          split at ok
          · rw [strike_eq ok]; exact after (send_board ..)
          · cases ok; exact after rfl
    · cases ok
      rename_i away
      refine .quiet ?_
      cases h : o.state.repeats.held with
      | none => rfl
      | some k =>
        obtain ⟨w,has⟩ := Option.isSome_iff_exists.mp (sound k h).2.1
        exact absurd has (away w)
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> cases ok
    exact stay rfl (by rw [code]; decide) (by rw [code]; decide) (by rw [code]; decide)
  · rename_i code
    repeat' split at ok
    all_goals try contradiction
    all_goals
      cases ok
      refine .stay ?_ ?_ (fun _ => by
        simp [silent (by rw [code]; decide) (by rw [code]; decide) (by rw [code]; decide)])
      · intro key has
        simp only [KeyRepeat.info] at has
        split at has
        · cases has
        · exact sound key has
      · intro key has
        simp only [KeyRepeat.info] at has
        split at has
        · cases has
        · exact goes key has
  · cases ok
    exact stay rfl (by assumption) (by assumption) (by assumption)

private theorem pointerEvent_board {o t : Output lim} {c : Client.State lim} {lookup : Lookup}
    {f : Frame} (ok : pointerEvent o c lookup f = .ok t) : t.state.board = o.state.board := by
  simp only [pointerEvent,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | with_reducible rfl
         | with_reducible exact depart_board _ _
         | exact send_board ..)

-- With a keyboard the held key goes on, and without one there is none.
private theorem capabilities_board {o t : Output lim} {mask : UInt32} (sound : o.state.Sound)
    (ok : capabilities o mask = .ok t) : t.state.Sound ∧
      (t.state.repeats.held = none ∨ mask &&& 2 ≠ 0 ∧ t.state.repeats = o.state.repeats) := by
  have on {u : State} (some_ : mask &&& 2 ≠ 0) (e : (u.repeats,u.focus,u.held,u.keymap) =
      (o.state.repeats,o.state.focus,o.state.held,o.state.keymap))
      (wired : u.keyboard.isSome) : u.Sound ∧
      (u.repeats.held = none ∨ mask &&& 2 ≠ 0 ∧ u.repeats = o.state.repeats) := by
    simp only [Prod.mk.injEq] at e
    refine ⟨fun key has => ⟨wired,?_⟩,.inr ⟨some_,e.1⟩⟩
    rw [e.1] at has
    rw [e.2.1,e.2.2.1,e.2.2.2]
    exact (sound key has).2
  have off {u : State} (e : u.repeats.held = none) : u.Sound ∧
      (u.repeats.held = none ∨ mask &&& 2 ≠ 0 ∧ u.repeats = o.state.repeats) := ⟨Sound.quiet e,.inl e⟩
  have unplugged (e : ∀ w, o.state.keyboard ≠ some w) : o.state.repeats.held = none := by
    cases h : o.state.repeats.held with
    | none => rfl
    | some key =>
      obtain ⟨w,has⟩ := Option.isSome_iff_exists.mp (sound key h).1
      exact absurd has (e w)
  have plug {k : Option (Handle "wl_keyboard")} (h : ¬ k.isNone = true) : k.isSome := by
    cases k <;> simp_all
  have gone := depart_board o true
  simp only [State.board,Prod.mk.injEq] at gone
  simp only [capabilities,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals cases ok
  all_goals first
    | exact off rfl
    | exact off (unplugged ‹_›)
    | exact off (gone.1 ▸ unplugged (gone.2.1 ▸ ‹_›))
    | exact on (by simpa using ‹(mask &&& 2 != 0) = true›) rfl rfl
    | exact on (by simpa using ‹(mask &&& 2 != 0) = true›)
        (by simp only [gone.1,gone.2.2.1,gone.2.2.2.1,gone.2.2.2.2]) rfl
    | exact on (by simpa using ‹(mask &&& 2 != 0) = true›) rfl (plug ‹_›)
    | exact on (by simpa using ‹(mask &&& 2 != 0) = true›)
        (by simp only [gone.1,gone.2.2.1,gone.2.2.2.1,gone.2.2.2.2]) (plug ‹_›)

/-- That is what `receive` does. -/
theorem State.receive_held {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (h : s.Sound)
    (ok : s.receive c lookup f keymap now = .ok o) : Held s c.registry f o.state := by
  obtain ⟨x,made,rfl⟩ := receive_dispatch ok
  suffices k : Held s c.registry f x.state from ⟨Sound.like k.1 rfl,k.2⟩
  simp only [State.dispatch,bind,Except.bind,pure,Except.pure] at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  rename_i b began
  have registry := (beginStep_seat began).2
  have start := beginStep_sound h began
  have still := beginStep_board began
  have wired : b.state.keyboard = s.keyboard := by
    simp only [beginStep,bind,Except.bind,pure,Except.pure] at began
    repeat' split at began
    all_goals first | contradiction | (cases began; rfl)
  have same (some_ : b.state.focus.isSome) : b.state.focus = s.focus := by
    rcases still with ⟨e,_⟩ | ⟨_,e,_⟩
    · simp only [State.board,Prod.mk.injEq] at e
      exact e.2.2.1
    · rw [e] at some_; cases some_
  have like {u : State} (e : u.board = b.state.board) : ∀ key, Goes s u key := fun key has => by
    simp only [State.board,Prod.mk.injEq] at e
    exact start.2 key (e.1 ▸ has)
  have rest (away : s.keyboard.any (·.id == f.objectId) = false)
      (made : (do
        if keymap.isSome then throw (bad "unexpected descriptor")
        if let some h := s.pointer then
          if f.objectId == h.id then
            if (c.registry.resolve h).isNone then throw (bad "stale pointer")
            return ← (← pointerEvent b c lookup f).check
        if f.objectId != s.seat.id then throw (bad "foreign seat event")
        match f.opcode with
        | 0 =>
          let [.uint mask] ← Arguments.unpack lim c.registry.endian ⟨s.seat.id,0,[.uint]⟩ f
            | throw (bad "capabilities")
          return ← (← capabilities b mask).check
        | 1 =>
          discard (Arguments.unpack lim c.registry.endian ⟨s.seat.id,1,[.string false]⟩ f)
          return b
        | _ => return b : Result (Output lim)) = .ok x) : Held s c.registry f x.state := by
    simp only [bind,Except.bind,pure,Except.pure] at made
    split at made <;> try contradiction
    -- Without a frame of `wl_seat` nothing is a stroke.
    have stays (e : x.state.board = b.state.board) (none_ : s.stroke c.registry f = none) :
        Held s c.registry f x.state :=
      .stay (Sound.like start.1 e) (like e) fun _ => by simp [none_]
    have seated : (match f.opcode with
        | 0 => (do
          let [.uint mask] ← Arguments.unpack lim c.registry.endian ⟨s.seat.id,0,[.uint]⟩ f
            | throw (bad "capabilities")
          return ← (← capabilities b mask).check)
        | 1 => do
          discard (Arguments.unpack lim c.registry.endian ⟨s.seat.id,1,[.string false]⟩ f)
          return b
        | _ => return b : Result (Output lim)) = .ok x →
        s.pointer.any (·.id == f.objectId) = false → f.objectId = s.seat.id →
          Held s c.registry f x.state := by
      intro made elsewhere sender
      simp only [bind,Except.bind,pure,Except.pure] at made
      have calm (n : f.opcode ≠ 0) : s.stroke c.registry f = none := by
        unfold State.stroke
        simp [away,elsewhere,n]
      split at made
      · rename_i code
        split at made <;> try contradiction
        split at made <;> try contradiction
        rename_i mask read
        split at made <;> try contradiction
        rename_i y changed
        rw [check_eq made]
        have k := capabilities_board start.1 changed
        rcases k.2 with none_ | ⟨on,e⟩
        · exact .quiet none_
        · refine .stay k.1 (fun key has => start.2 key (e ▸ has)) fun _ => ?_
          have : s.stroke c.registry f = none := by
            unfold State.stroke
            rw [code,sender]
            simp [sender ▸ away,sender ▸ elsewhere,read,Except.toOption,on]
          simp [this]
      · rename_i code
        split at made <;> cases made
        exact stays rfl (calm (by rw [code]; decide))
      · cases made; exact stays rfl (calm (by assumption))
    split at made
    · rename_i h pointer
      split at made
      · rename_i sender
        repeat (split at made <;> try contradiction)
        rw [check_eq made]
        have e := pointerEvent_board ‹_›
        refine .stay (Sound.like start.1 e) (like e) fun _ => ?_
        have : s.stroke c.registry f = none := by
          have there : s.pointer.any (·.id == f.objectId) = true := by simp [pointer,beq_iff_eq.mp sender]
          unfold State.stroke
          simp [away,there]
        simp [this]
      · rename_i other
        split at made <;> try contradiction
        rename_i sender
        refine seated made ?_ (by simpa using sender)
        simp only [pointer,Option.any_some,beq_eq_false_iff_ne]
        exact fun e => other (beq_iff_eq.mpr e.symm)
    · rename_i none_
      split at made <;> try contradiction
      rename_i sender
      refine seated made ?_ (by simpa using sender)
      cases h : s.pointer with
      | none => rfl
      | some w => exact absurd h (none_ w)
  split at made
  · rename_i w live
    split at made
    · rename_i sender
      repeat (split at made <;> try contradiction)
      rw [check_eq made,← registry]
      exact keyboardEvent_held start.1 start.2 live (eq_of_beq sender) wired same ‹_›
    · rename_i other
      refine rest ?_ made
      simp only [live,Option.any_some,beq_eq_false_iff_ne]
      exact fun e => other (beq_iff_eq.mpr e.symm)
  · rename_i none_
    refine rest ?_ made
    cases h : s.keyboard with
    | none => rfl
    | some w => exact absurd h (none_ w)

/-- A new seat holds no key. -/
theorem bindSeat_sound {r : Registry.State lim} {o : Output lim} (ok : bindSeat r = .ok o) :
    o.state.repeats.held = none := by
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  rfl

/-! ## What a frame delivers -/

private theorem blur_devices (o : Output lim) : o.blur.state.pointer = o.state.pointer ∧
    o.blur.state.keyboard = o.state.keyboard := by
  simp only [Output.blur,Id.run,pure]
  split
  · exact ⟨(send_rest ..).2.2,congrArg (·.2.1) (send_board ..)⟩
  · exact ⟨rfl,rfl⟩

private theorem depart_devices (o : Output lim) (lost : Bool) : (o.depart lost).state.pointer = o.state.pointer ∧
    (o.depart lost).state.keyboard = o.state.keyboard := by
  refine ⟨?_,congrArg (·.2.1) (depart_board o lost)⟩
  simp only [Output.depart,Id.run,pure]
  split
  · split <;> exact (send_rest ..).2.2
  · rfl

private theorem capabilities_fair {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {mask : UInt32}
    (fresh : o.deliveries = #[]) (hover : ∀ h, o.state.hover = some h → (c.presentable h).isSome)
    (focus : ∀ h, o.state.focus = some h → (c.presentable h).isSome) (ok : capabilities o mask = .ok x) :
    Fair c (o.state.Accounts lim lookup .seat 0 [.uint mask]) x := by
  have none_ : Fair c (o.state.Accounts lim lookup .seat 0 [.uint mask]) o := by unfold Fair; rw [fresh]; simp
  have away := depart_fair (lost := true) none_ hover rfl rfl (.inr ⟨rfl,rfl,rfl⟩) fun _ _ e => by cases e
  have over : ∀ h, (o.depart true).state.hover = some h → False := by
    intro h e
    rcases depart_followed o true with ⟨a,b⟩ | ⟨_,b⟩
    · rw [a,b] at e; cases e
    · rw [b] at e; cases e
  have still : (o.depart true).state.focus = o.state.focus := congrArg (·.2.2.1) (depart_board o true)
  -- The second half, from any state after the first.
  have second {y z : Output lim} (fair : Fair c (o.state.Accounts lim lookup .seat 0 [.uint mask]) y)
      (a : y.state.focus = o.state.focus)
      (b : ∀ h, y.state.hover = some h → o.state.hover = some h ∧ y.state.stream = o.state.stream)
      (off : ¬ (mask &&& 2 != 0) = true) (e : z.deliveries = y.blur.deliveries) :
      Fair c (o.state.Accounts lim lookup .seat 0 [.uint mask]) z := by
    have k := blur_fair fair (fun h e => focus h (a ▸ e)) b (.inr ⟨rfl,rfl⟩) fun h e =>
      .unplugged (a ▸ e) (by simpa using off)
    unfold Fair at k ⊢
    rw [e]; exact k
  by_cases on : (mask &&& 1 != 0) = true <;> by_cases off : (mask &&& 2 != 0) = true
  all_goals
    simp only [capabilities,bind,Except.bind,pure,Except.pure,on,off,ite_true] at ok
    repeat' split at ok
  all_goals try contradiction
  all_goals cases ok
  all_goals first
    | with_reducible exact none_
    | with_reducible exact away
    | exact none_
    | exact away
    | (refine second ?_ ?_ ?_ off (Eq.refl _)
       · first | exact none_ | exact away
       · first | exact rfl | exact still
       · first | exact fun h e => ⟨e,rfl⟩ | exact fun h e => (over h e).elim)

-- The seat has each device if the mask has its bit.
private theorem capabilities_devices {o x : Output lim} {mask : UInt32} (ok : capabilities o mask = .ok x) :
    x.state.pointer.isSome = (mask &&& 1 != 0) ∧ x.state.keyboard.isSome = (mask &&& 2 != 0) := by
  have there {α : Type} {d : Option α} (h : ¬ d.isNone = true) : d.isSome = true := by cases d <;> simp_all
  have gone {α : Type} {d : Option α} (h : ∀ x, d = some x → False) : d.isSome = false := by
    cases d with
    | none => rfl
    | some x => exact absurd rfl (h x)
  have d := depart_devices o true
  have e := blur_devices o
  have g := blur_devices (o.depart true)
  by_cases on : (mask &&& 1 != 0) = true <;> by_cases off : (mask &&& 2 != 0) = true
  all_goals
    simp only [capabilities,bind,Except.bind,pure,Except.pure,on,off,ite_true] at ok ⊢
    repeat' split at ok
  all_goals try contradiction
  all_goals cases ok
  all_goals constructor
  all_goals first
    | with_reducible rfl
    | with_reducible exact there ‹_›
    | with_reducible exact gone ‹_›
    | (simp only [State.blur,(blur_devices _).1,(blur_devices _).2,(depart_devices _ _).2,
         Option.isSome_some,Option.isSome_none]
       first | done | exact there ‹_› | exact gone ‹_› | simp_all)

-- Which handler a frame has, and what was checked before.
private inductive Handled (s : State) (c : Client.State lim) (lookup : Lookup) (f : Frame)
    (keymap : Option ByteArray) (now : Nat) (b o : Output lim) : Sender → Prop where
  | keyboard {h : Handle "wl_keyboard"} (has : s.keyboard = some h) (mine : f.objectId = h.id)
      (live : (c.registry.resolve h).isSome) (bare : f.opcode ≠ 0 → keymap = none)
      (ok : keyboardEvent b c lookup f keymap now = .ok o) : Handled s c lookup f keymap now b o .keyboard
  | pointer {h : Handle "wl_pointer"} (has : s.pointer = some h) (mine : f.objectId = h.id)
      (live : (c.registry.resolve h).isSome) (bare : keymap = none)
      (ok : pointerEvent b c lookup f = .ok o) : Handled s c lookup f keymap now b o .pointer
  | devices {mask : UInt32} (bare : keymap = none) (code : f.opcode = 0)
      (read : Arguments.unpack lim c.registry.endian ⟨f.objectId,0,[.uint]⟩ f = .ok [.uint mask])
      (ok : capabilities b mask = .ok o) : Handled s c lookup f keymap now b o .seat
  | name {args : List Arg} (bare : keymap = none) (code : f.opcode = 1)
      (read : Arguments.unpack lim c.registry.endian ⟨f.objectId,1,[.string false]⟩ f = .ok args)
      (same : o = b) : Handled s c lookup f keymap now b o .seat
  | unknown (bare : keymap = none) (code : f.opcode ≠ 0 ∧ f.opcode ≠ 1) (same : o = b) :
      Handled s c lookup f keymap now b o .seat

private theorem discard_ok {α : Type} {x : Result α} {u : Unit} (ok : discard x = .ok u) : ∃ a, x = .ok a := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a,rfl⟩

private theorem live_of {α : Type} {x : Option α} (h : ¬ x.isNone = true) : x.isSome = true := by
  cases x <;> simp_all

private theorem dispatch_handled {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.dispatch c lookup f keymap now = .ok o) :
    f.header.Valid lim ∧ ∃ b who, beginStep s c = .ok b ∧ s.sender f = some who ∧
      Handled s c lookup f keymap now b o who := by
  have seated {b : Output lim} (bare : keymap = none) (sender : f.objectId = s.seat.id)
      (ok : (match f.opcode with
        | 0 => (do
          let [.uint mask] ← Arguments.unpack lim c.registry.endian ⟨s.seat.id,0,[.uint]⟩ f
            | throw (bad "capabilities")
          return ← (← capabilities b mask).check)
        | 1 => do
          discard (Arguments.unpack lim c.registry.endian ⟨s.seat.id,1,[.string false]⟩ f)
          return b
        | _ => return b : Result (Output lim)) = .ok o) : Handled s c lookup f keymap now b o .seat := by
    simp only [bind,Except.bind,pure,Except.pure] at ok
    rw [← sender] at ok
    split at ok
    · rename_i code
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i read
      split at ok <;> try contradiction
      rename_i changed
      rw [check_eq ok]
      exact .devices bare code read changed
    · rename_i code
      split at ok <;> cases ok
      rename_i got
      obtain ⟨args,read⟩ := discard_ok got
      exact .name bare code read rfl
    · cases ok; exact .unknown bare ⟨by assumption,by assumption⟩ rfl
  have rest {b : Output lim} (away : s.keyboard.any (·.id == f.objectId) = false)
      (made : (do
        if keymap.isSome then throw (bad "unexpected descriptor")
        if let some h := s.pointer then
          if f.objectId == h.id then
            if (c.registry.resolve h).isNone then throw (bad "stale pointer")
            return ← (← pointerEvent b c lookup f).check
        if f.objectId != s.seat.id then throw (bad "foreign seat event")
        match f.opcode with
        | 0 =>
          let [.uint mask] ← Arguments.unpack lim c.registry.endian ⟨s.seat.id,0,[.uint]⟩ f
            | throw (bad "capabilities")
          return ← (← capabilities b mask).check
        | 1 =>
          discard (Arguments.unpack lim c.registry.endian ⟨s.seat.id,1,[.string false]⟩ f)
          return b
        | _ => return b : Result (Output lim)) = .ok o) :
      ∃ who, s.sender f = some who ∧ Handled s c lookup f keymap now b o who := by
    simp only [bind,Except.bind,pure,Except.pure] at made
    split at made <;> try contradiction
    rename_i bare
    have bare : keymap = none := by
      cases keymap with
      | none => rfl
      | some => exact absurd rfl bare
    have other (h : s.pointer.any (·.id == f.objectId) = false) (sender : f.objectId = s.seat.id) :
        s.sender f = some .seat := by
      unfold State.sender
      rw [ite_eq_right (by rw [away]; decide),ite_eq_right (by rw [h]; decide),ite_eq_left (by simp [sender])]
    split at made
    · rename_i h pointer
      split at made
      · rename_i sender
        repeat (split at made <;> try contradiction)
        rename_i live _ _ _
        rw [check_eq made]
        refine ⟨.pointer,?_,.pointer pointer (eq_of_beq sender) (live_of live) bare ‹_›⟩
        unfold State.sender
        rw [ite_eq_right (by rw [away]; decide),ite_eq_left (by simp [pointer,eq_of_beq sender])]
      · rename_i no
        split at made <;> try contradiction
        rename_i sender
        have sender : f.objectId = s.seat.id := by simpa using sender
        refine ⟨.seat,other ?_ sender,seated bare sender made⟩
        simp only [pointer,Option.any_some,beq_eq_false_iff_ne]
        exact fun e => no (beq_iff_eq.mpr e.symm)
    · rename_i none_
      split at made <;> try contradiction
      rename_i sender
      have sender : f.objectId = s.seat.id := by simpa using sender
      refine ⟨.seat,other ?_ sender,seated bare sender made⟩
      cases h : s.pointer with
      | none => rfl
      | some w => exact absurd h (none_ w)
  simp only [State.dispatch,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i header
  split at ok <;> try contradiction
  rename_i b began
  refine ⟨(Frame.Header.check_iff ..).mp header,b,?_⟩
  split at ok
  · rename_i w live
    split at ok
    · rename_i sender
      split at ok <;> try contradiction
      rename_i there
      split at ok <;> try contradiction
      rename_i bare
      split at ok <;> try contradiction
      rename_i made
      rw [check_eq ok]
      refine ⟨.keyboard,began,?_,.keyboard live (eq_of_beq sender) (live_of there) ?_ made⟩
      · unfold State.sender
        simp [live,eq_of_beq sender]
      · intro n
        simpa [n] using bare
    · rename_i other
      obtain ⟨who,a,b⟩ := rest (by
        simp only [live,Option.any_some,beq_eq_false_iff_ne]
        exact fun e => other (beq_iff_eq.mpr e.symm)) ok
      exact ⟨who,began,a,b⟩
  · rename_i none_
    obtain ⟨who,a,b⟩ := rest (by
      cases h : s.keyboard with
      | none => rfl
      | some w => exact absurd h (none_ w)) ok
    exact ⟨who,began,a,b⟩

private theorem Handled.live {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {b o : Output lim} {who : Sender}
    (h : Handled s c lookup f keymap now b o who) (seat : (c.registry.resolve s.seat).isSome) :
    who.Live s c.registry := by
  cases h with
  | keyboard has _ live => exact ⟨_,has,live⟩
  | pointer has _ live => exact ⟨_,has,live⟩
  | _ => exact seat

private theorem keyboardEvent_payload {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {b : Option ByteArray} {now : Nat} (ok : keyboardEvent o c lookup f b now = .ok x) (code : f.opcode = 0) :
    ∃ format size bytes, b = some bytes ∧
      Arguments.unpack lim o.registry.endian ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f =
        .ok [.uint format,.fd 0,.uint size] ∧
      bytes.size = size.toNat ∧ bytes.size ≤ lim.displayReply ∧ bytes.size ≤ 262144 ∧
      (if format = 1 then ∃ map, XkbKeymap.decode lim bytes = .ok map ∧ x.state.keymap = some map
       else x.state.keymap = none) ∧
      x.state.repeats.held = none ∧ x.deliveries = o.deliveries ∧ x.requests = o.requests := by
  simp only [keyboardEvent,code,keymapHeader,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i header
  split at header <;> try contradiction
  split at header <;> try contradiction
  rename_i format size read
  split at header <;> try contradiction
  rename_i fits
  split at header <;> cases header
  rename_i small
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i bytes
  split at ok <;> try contradiction
  rename_i length
  have length : bytes.size = size.toNat := by simpa using length
  refine ⟨format,size,bytes,rfl,read,length,length ▸ (Limits.check_eq_ok_iff ..).mp fits,
    length ▸ Nat.le_of_not_lt small,?_⟩
  by_cases one : format = 1
  · rw [ite_eq_left (by simp [one])] at ok
    rw [ite_eq_left one]
    cases got : XkbKeymap.decode lim bytes with
    | error => rw [got] at ok; cases ok
    | ok map => rw [got] at ok; cases ok; exact ⟨⟨map,rfl,rfl⟩,rfl,rfl,rfl⟩
  · rw [ite_eq_right (by simp [one])] at ok
    rw [ite_eq_right one]
    cases ok
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- Everything that was checked before a frame changed the seat or reached a window. -/
theorem State.receive_checked {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.receive c lookup f keymap now = .ok o) :
    f.header.Valid lim ∧ (c.registry.resolve s.seat).isSome ∧
    ∃ who args, s.sender f = some who ∧ who.Live s c.registry ∧
      (keymap.isSome = true ↔ who = .keyboard ∧ f.opcode = 0) ∧
      (match who.types f.opcode with
        | some ts => Arguments.unpack lim c.registry.endian ⟨f.objectId,f.opcode,ts⟩ f = .ok args
        | none => args = []) ∧
      ∀ d ∈ o.deliveries, d.events ≠ [] ∧ (c.presentable d.surface).isSome ∧
        ∀ e ∈ d.events, e.raw.InRange lim ∧
          (s.begun c).Accounts lim lookup who f.opcode args d.surface e := by
  obtain ⟨x,made,rfl⟩ := receive_dispatch ok
  obtain ⟨header,b,who,began,sender,h⟩ := dispatch_handled made
  obtain ⟨seat,state,registry,_,fresh⟩ := beginStep_begun began
  have shown := s.begun_shown c
  rw [← state] at shown
  suffices k : ∃ args, (keymap.isSome = true ↔ who = .keyboard ∧ f.opcode = 0) ∧
      Read lim c.registry who f args ∧ Fair c ((s.begun c).Accounts lim lookup who f.opcode args) x by
    obtain ⟨args,a,read,fair⟩ := k
    refine ⟨header,seat,who,args,sender,h.live seat,a,read,fun d m => ?_⟩
    obtain ⟨p,q,r⟩ := fair d m
    exact ⟨p,q,fun e m => ⟨d.bounded e m,r e m⟩⟩
  cases h with
  | keyboard has mine live bare ok =>
    obtain ⟨args,read,fair⟩ := keyboardEvent_fair (lookup := lookup) fresh shown.2 ok
    rw [registry] at read
    rw [state] at fair
    refine ⟨args,⟨fun some_ => ⟨rfl,?_⟩,fun ⟨_,code⟩ => ?_⟩,read,fair⟩
    · by_cases code : f.opcode = 0
      · exact code
      · rw [bare code] at some_; cases some_
    · obtain ⟨_,_,_,e,_⟩ := keyboardEvent_payload ok code
      rw [e]; rfl
  | pointer has mine live bare ok =>
    obtain ⟨args,read,fair⟩ := pointerEvent_fair (lookup := lookup) fresh shown.1 ok
    rw [registry] at read
    rw [state] at fair
    exact ⟨args,by simp [bare],read,fair⟩
  | devices bare code read ok =>
    have fair := capabilities_fair (lookup := lookup) fresh shown.1 shown.2 ok
    rw [state] at fair
    refine ⟨_,by simp [bare],?_,code ▸ fair⟩
    unfold Read
    rw [code]
    exact read
  | @name args bare code read same =>
    refine ⟨args,by simp [bare],?_,?_⟩
    · unfold Read; rw [code]; exact read
    · unfold Fair; rw [same,fresh]; simp
  | unknown bare code same =>
    refine ⟨[],by simp [bare],?_,?_⟩
    · unfold Read
      split
      · rename_i e
        unfold Sender.types at e
        split at e <;> simp_all
      · rfl
    · unfold Fair; rw [same,fresh]; simp

private theorem bind_ok {α β : Type} {x : Result α} {g : α → Result β} {b : β} (ok : (x >>= g) = .ok b) :
    ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

private theorem read32_step {e : Endian} {r s : Bytes.Reader} {x : UInt32} (ok : e.read32 r = .ok (x,s)) :
    r.Step 4 s := by
  cases e
  · exact Bytes.Reader.u32le_step ok
  · exact Bytes.Reader.u32be_step ok

private theorem read32_has {e : Endian} {r : Bytes.Reader} (room : 4 ≤ r.remaining) :
    ∃ x s, e.read32 r = .ok (x,s) := by
  have : (e.read32 r).isOk = true := by
    cases e
    · exact (Bytes.Reader.u32le_isOk_iff r).mpr room
    · exact (Bytes.Reader.u32be_isOk_iff r).mpr room
  cases h : e.read32 r with
  | error => rw [h] at this; cases this
  | ok v => exact ⟨v.1,v.2,rfl⟩

-- The loop of `keys` reads the words and stops at the first one that it has already.
private theorem keys_loop {e : Endian} (xs : List Nat) : ∀ (held : Std.TreeMap UInt32 Unit) (r : Bytes.Reader),
    4 * xs.length ≤ r.remaining →
    let run := forIn (m := Result) xs (held,r) fun _ s => do
      let (code,next) ← e.read32 s.2
      if s.1.contains code then throw (bad "duplicate snapshot key")
      return .yield (s.1.insert code (),next)
    ((∃ t, run = .ok t) ↔ (words e xs.length r).Nodup ∧ ∀ x ∈ words e xs.length r, held.contains x = false) ∧
    ∀ t, run = .ok t → ∀ x, t.1.contains x = (held.contains x || (words e xs.length r).contains x) := by
  induction xs with
  | nil =>
    intro held r _
    refine ⟨by simp [words,pure,Except.pure],?_⟩
    intro t ok x
    cases ok
    simp [words]
  | cons a xs ih =>
    intro held r room
    simp only [List.length_cons] at room
    obtain ⟨x,s,read⟩ := read32_has (e := e) (r := r) (by omega)
    have left := (read32_step read).remaining
    simp only [List.forIn_cons,List.length_cons,words,read,bind,Except.bind,pure,Except.pure]
    by_cases old : held.contains x = true
    · simp [old,throw,throwThe,MonadExceptOf.throw]
    · obtain ⟨a,b⟩ := ih (held.insert x ()) s (by omega)
      simp only [bind,Except.bind,pure,Except.pure] at a b
      simp only [old,Bool.false_eq_true,ite_false]
      refine ⟨a.trans ?_,fun t ok y => ?_⟩
      · simp only [Std.TreeMap.contains_insert,List.nodup_cons,List.mem_cons,forall_eq_or_imp]
        constructor
        · rintro ⟨p,q⟩
          refine ⟨⟨fun m => ?_,p⟩,Bool.eq_false_iff.mpr old,fun y m => ?_⟩
          · simpa using q x m
          · have := q y m; simp_all
        · rintro ⟨⟨p,q⟩,_,k⟩
          refine ⟨q,fun y m => ?_⟩
          have : x ≠ y := fun e => p (e ▸ m)
          simp [this,k y m]
      · rw [b t ok y,Std.TreeMap.contains_insert,List.contains_cons]
        by_cases e : x = y
        · subst e; simp
        · have a : (y == x) = false := beq_eq_false_iff_ne.mpr fun k => e k.symm
          have b : (compare x y == .eq) = false := by simpa using e
          rw [a,b]
          simp

private theorem keys_iff {lim : Limits} {e : Endian} {bytes : ByteArray} :
    ((∃ held, keys lim e bytes = .ok held) ↔ Snapshot lim e bytes) ∧
    ∀ held, keys lim e bytes = .ok held → ∀ x, held.contains x = (announced e bytes).contains x := by
  unfold Snapshot
  by_cases whole : bytes.size % 4 = 0
  · by_cases room : bytes.size / 4 ≤ lim.eventQueue
    · obtain ⟨a,b⟩ := keys_loop (e := e) (List.range' 0 (bytes.size / 4) 1) ∅
        (.ofBytes bytes "Wayland key array") (by
          simp only [List.length_range',Bytes.Reader.remaining,Bytes.Reader.ofBytes]
          omega)
      have free (x : UInt32) : (∅ : Std.TreeMap UInt32 Unit).contains x = false := by simp
      rw [List.length_range'] at a b
      have run : keys lim e bytes = (do
          let t ← forIn (m := Result) (List.range' 0 (bytes.size / 4) 1)
            ((∅ : Std.TreeMap UInt32 Unit),Bytes.Reader.ofBytes bytes "Wayland key array") fun _ s => do
              let (code,next) ← e.read32 s.2
              if s.1.contains code then throw (bad "duplicate snapshot key")
              return .yield (s.1.insert code (),next)
          return t.1) := by
        unfold keys
        rw [ite_eq_right (by simp [whole]),(Limits.check_eq_ok_iff ..).mpr room]
        simp [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
        rfl
      rw [run]
      constructor
      · constructor
        · rintro ⟨held,ok⟩
          obtain ⟨t,ok,_⟩ := bind_ok ok
          exact ⟨whole,room,(a.mp ⟨t,ok⟩).1⟩
        · rintro ⟨_,_,once⟩
          obtain ⟨t,ok⟩ := a.mpr ⟨once,fun x _ => free x⟩
          exact ⟨t.1,by rw [ok]; rfl⟩
      · intro held ok
        obtain ⟨t,ran,last⟩ := bind_ok ok
        cases last
        intro x
        have k := b t ran x
        rw [free,Bool.false_or] at k
        exact k
    · have no : ∀ held, keys lim e bytes ≠ .ok held := by
        intro held ok
        unfold keys at ok
        rw [ite_eq_right (by simp [whole])] at ok
        obtain ⟨_,fits,_⟩ := bind_ok ok
        exact room ((Limits.check_eq_ok_iff ..).mp fits)
      exact ⟨⟨fun ⟨h,ok⟩ => absurd ok (no h),fun h => absurd h.2.1 room⟩,fun h ok => absurd ok (no h)⟩
  · have no : ∀ held, keys lim e bytes ≠ .ok held := by
      intro held ok
      unfold keys at ok
      rw [ite_eq_left (by simp [whole])] at ok
      cases ok
    exact ⟨⟨fun ⟨h,ok⟩ => absurd ok (no h),fun h => absurd h.1 whole⟩,fun h ok => absurd ok (no h)⟩

/-- What a frame needs of the limits and of its array, besides the rules of the protocol. -/
def State.Room (lim : Limits) (e : Endian) (t : State) (who : Sender) (args : List Arg) : Prop :=
  2 + (Validator.repairs lim t.stream).length ≤ lim.eventQueue ∧
  match who,args with
  | .keyboard,[.uint _,.object _,.array keys] => Snapshot lim e keys
  | .keyboard,[.uint _,.uint _,.uint code,.uint value] => t.keysDown + 1 ≤ lim.eventQueue ∧
    ∀ map, t.keymap = some map → ∀ text, RawEvent.text (.commit text) ∈ map.events t.modifiers code (value == 1) →
      text.utf8ByteSize ≤ lim.paragraphBytes
  | _,_ => True

/-- The stream of the pointer has a place for this event: a button goes down that was up, or up that was
down, and only a crossing that is open can end. -/
def State.Fits (t : State) : RawEvent → Prop
  | .pointer p => match p.action with
    | .down b => b ∉ t.stream.held
    | .up b => b ∈ t.stream.held
    | .leave => t.stream.inside = true
    | _ => True
  | _ => True

/-- Without a window under the pointer its stream has nothing open. -/
def State.Closed (s : State) : Prop := s.hover = none → s.stream = {}

/-! ## What is accepted -/

private theorem beginStep_ok {s : State} {c : Client.State lim} (live : (c.registry.resolve s.seat).isSome) :
    ∃ o, beginStep s c = .ok o := by
  have no : (c.registry.resolve s.seat).isNone = false := by cases h : c.registry.resolve s.seat <;> simp_all
  simp only [beginStep,no,bind,Except.bind,pure,Except.pure,Bool.false_eq_true,ite_false]
  split <;> split <;> exact ⟨_,rfl⟩

private theorem check_ok {o : Output lim} (few : o.requests.size ≤ lim.eventQueue)
    (short : o.requests.foldl (fun n b => n + b.size) 0 ≤ lim.displayReply)
    (room : o.deliveries.foldl (fun n d => n + d.events.length) 0 ≤ lim.eventQueue) : o.check = .ok o := by
  unfold Output.check
  rw [(Limits.check_eq_ok_iff ..).mpr few,(Limits.check_eq_ok_iff ..).mpr short,
    (Limits.check_eq_ok_iff ..).mpr room]
  rfl

private theorem receive_ok {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.dispatch c lookup f keymap now = .ok o) :
    s.receive c lookup f keymap now =
      .ok {o with state := {o.state with serial := s.stamp c.registry f <|> s.serial}} := by
  unfold State.receive
  rw [ok]
  rfl

private theorem dispatch_keyboard {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {b o : Output lim} (header : f.header.Valid lim)
    (began : beginStep s c = .ok b) (sender : s.sender f = some .keyboard)
    (live : Sender.keyboard.Live s c.registry) (bare : f.opcode ≠ 0 → keymap = none)
    (ok : keyboardEvent b c lookup f keymap now = .ok o) (fits : o.check = .ok o) :
    s.dispatch c lookup f keymap now = .ok o := by
  obtain ⟨h,has,there⟩ := live
  have mine : f.objectId = h.id := by
    unfold State.sender at sender
    split at sender
    · rename_i k; rw [has] at k; exact (beq_iff_eq.mp k).symm
    · repeat' split at sender
      all_goals cases sender
  have there : (c.registry.resolve h).isNone = false := by cases e : c.registry.resolve h <;> simp_all
  have quiet : (f.opcode != 0 && keymap.isSome) = false := by
    by_cases z : f.opcode = 0
    · simp [z]
    · simp [bare z]
  simp only [State.dispatch,(Frame.Header.check_iff ..).mpr header,began,has,mine,there,quiet,ok,fits,bind,
    Except.bind,pure,Except.pure,beq_self_eq_true,ite_true,Bool.false_eq_true,ite_false]

private theorem dispatch_pointer {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {now : Nat} {b o : Output lim} (header : f.header.Valid lim)
    (began : beginStep s c = .ok b) (sender : s.sender f = some .pointer)
    (live : Sender.pointer.Live s c.registry)
    (ok : pointerEvent b c lookup f = .ok o) (fits : o.check = .ok o) :
    s.dispatch c lookup f none now = .ok o := by
  obtain ⟨h,has,there⟩ := live
  have away : s.keyboard.any (·.id == f.objectId) = false := by
    unfold State.sender at sender
    split at sender
    · cases sender
    · exact Bool.eq_false_iff.mpr ‹_›
  have mine : f.objectId = h.id := by
    unfold State.sender at sender
    rw [ite_eq_right (by simp [away])] at sender
    split at sender
    · rename_i k; rw [has] at k; exact (beq_iff_eq.mp k).symm
    · split at sender <;> cases sender
  have there : (c.registry.resolve h).isNone = false := by cases e : c.registry.resolve h <;> simp_all
  have other : ∀ w, s.keyboard = some w → (h.id == w.id) = false := by
    intro w k
    rw [k,mine] at away
    exact beq_eq_false_iff_ne.mpr fun e => absurd away (by simp [e])
  cases k : s.keyboard with
  | none =>
    simp only [State.dispatch,(Frame.Header.check_iff ..).mpr header,began,has,mine,there,ok,fits,bind,k,
      Except.bind,pure,Except.pure,beq_self_eq_true,ite_true,Bool.false_eq_true,ite_false,Option.isSome_none]
  | some w =>
    simp only [State.dispatch,(Frame.Header.check_iff ..).mpr header,began,has,mine,there,ok,fits,bind,k,
      other w k,Except.bind,pure,Except.pure,beq_self_eq_true,ite_true,Bool.false_eq_true,ite_false,
      Option.isSome_none]

/-- A keymap frame that keeps the rules is accepted. -/
theorem State.receive_keymap {s : State} {c : Client.State lim} (lookup : Lookup) {f : Frame} (now : Nat)
    {format size : UInt32} {b : ByteArray} (header : f.header.Valid lim)
    (seat : (c.registry.resolve s.seat).isSome) (sender : s.sender f = some .keyboard)
    (live : Sender.keyboard.Live s c.registry) (code : f.opcode = 0)
    (read : Arguments.unpack lim c.registry.endian ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f =
      .ok [.uint format,.fd 0,.uint size])
    (length : b.size = size.toNat) (fits : b.size ≤ lim.displayReply) (small : b.size ≤ 262144)
    (good : format = 1 → ∃ map, XkbKeymap.decode lim b = .ok map) :
    ∃ o, s.receive c lookup f (some b) now = .ok o := by
  obtain ⟨o,began⟩ := beginStep_ok seat
  have registry := (beginStep_begun began).2.2.1
  have none_ := (beginStep_begun began).2.2.2.1
  have fresh := (beginStep_begun began).2.2.2.2
  rw [← registry] at read
  have header' : keymapHeader lim o.registry.endian f.objectId f = .ok (format,size.toNat) := by
    unfold keymapHeader
    rw [read]
    change (do lim.check .displayReply size.toNat; _) = _
    rw [(Limits.check_eq_ok_iff ..).mpr (length ▸ fits)]
    change (if size.toNat > 262144 then _ else _) = _
    rw [ite_eq_right (by omega)]
    rfl
  suffices k : ∃ x, keyboardEvent o c lookup f (some b) now = .ok x ∧ x.requests = #[] ∧ x.deliveries = #[] by
    obtain ⟨x,ok,r,d⟩ := k
    refine ⟨_,receive_ok (dispatch_keyboard header began sender live (fun n => absurd code n) ok
      (check_ok (by simp [r]) (by simp [r]) (by simp [d])))⟩
  simp only [keyboardEvent,code,header',bind,Except.bind,pure,Except.pure]
  rw [ite_eq_right (by simp [length])]
  by_cases one : format = 1
  · obtain ⟨map,decoded⟩ := good one
    rw [ite_eq_left (by simp [one]),decoded]
    exact ⟨_,rfl,none_,fresh⟩
  · rw [ite_eq_right (by simp [one])]
    exact ⟨_,rfl,none_,fresh⟩


/-- What an accepted keymap frame had, and what it did. -/
theorem State.receive_keymapped {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {payload : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.receive c lookup f payload now = .ok o)
    (sender : s.sender f = some .keyboard) (code : f.opcode = 0) :
    ∃ format size b, payload = some b ∧
      Arguments.unpack lim c.registry.endian ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f =
        .ok [.uint format,.fd 0,.uint size] ∧
      b.size = size.toNat ∧ b.size ≤ lim.displayReply ∧ b.size ≤ 262144 ∧
      (if format = 1 then ∃ map, XkbKeymap.decode lim b = .ok map ∧ o.state.keymap = some map
       else o.state.keymap = none) ∧
      o.state.repeats.held = none ∧ o.deliveries = #[] ∧ o.requests = #[] := by
  obtain ⟨x,made,rfl⟩ := receive_dispatch ok
  obtain ⟨_,b,who,began,same,h⟩ := dispatch_handled made
  cases sender.symm.trans same
  obtain ⟨_,_,registry,none_,fresh⟩ := beginStep_begun began
  cases h with
  | keyboard _ _ _ _ ok =>
    obtain ⟨format,size,bytes,p,read,length,fits,small,map,quiet,d,r⟩ := keyboardEvent_payload ok code
    rw [registry] at read
    exact ⟨format,size,bytes,p,read,length,fits,small,map,quiet,d.trans fresh,r.trans none_⟩

/-! ## What is delivered -/

-- The validator lets an event through that fits, and says first that the pointer enters if it has to.
private theorem send_has {o : Output lim} {h : Handle "wl_surface"} {raw : List RawEvent} {e : Event}
    (has : e ∈ (Validator.run lim (if o.state.hover = some h then o.state.stream else {}) raw).events) :
    ∃ d : Delivery lim, (o.send h raw).deliveries = o.deliveries.push d ∧ d.surface = h ∧ e ∈ d.events ∧
      d.events.length = (Validator.run lim (if o.state.hover = some h then o.state.stream else {})
        raw).events.length := by
  have plain (l : List Event) : l.filter (fun e => !false || e.synthetic) = l := by simp
  by_cases over : o.state.hover = some h
  all_goals
    simp only [over,ite_true,ite_false] at has
    simp only [Output.send,Id.run,pure,beq_iff_eq,over,ite_true,ite_false]
    split
    · rename_i empty
      rw [plain] at empty
      rw [List.isEmpty_iff.mp empty] at has
      cases has
    · refine ⟨_,rfl,rfl,?_,congrArg List.length (plain _)⟩
      dsimp only
      rw [plain]
      exact has

private def Delivers (lim : Limits) (h : Handle "wl_surface") (raw : RawEvent) (x : Output lim) : Prop :=
  x.requests = #[] ∧ ∃ d : Delivery lim, x.deliveries = #[d] ∧ d.surface = h ∧
    ⟨raw.clamp lim,false⟩ ∈ d.events ∧ d.events.length ≤ lim.eventQueue

private theorem Delivers.check {h : Handle "wl_surface"} {raw : RawEvent} {x : Output lim}
    (k : Delivers lim h raw x) : x.check = .ok x := by
  obtain ⟨r,d,e,_,_,room⟩ := k
  exact check_ok (by simp [r]) (by simp [r]) (by simpa [e] using room)

private theorem Delivers.send {o : Output lim} {h : Handle "wl_surface"} {raw : List RawEvent} {e : RawEvent}
    (none_ : o.requests = #[]) (fresh : o.deliveries = #[])
    (has : ⟨e.clamp lim,false⟩ ∈
      (Validator.run lim (if o.state.hover = some h then o.state.stream else {}) raw).events)
    (room : (Validator.run lim (if o.state.hover = some h then o.state.stream else {}) raw).events.length ≤
      lim.eventQueue) : Delivers lim h e (o.send h raw) := by
  obtain ⟨d,a,b,m,n⟩ := send_has has
  refine ⟨?_,d,by rw [a,fresh]; rfl,b,m,n ▸ room⟩
  simp only [Output.send,Id.run,pure]
  split <;> split <;> exact none_

private theorem strike_ok {o : Output lim} {h : Handle "wl_surface"} {raw : List RawEvent}
    (room : ∀ text, RawEvent.text (.commit text) ∈ raw → text.utf8ByteSize ≤ lim.paragraphBytes) :
    o.strike h raw = .ok (o.send h raw) := by
  have go : ∀ l : List RawEvent, (∀ text, RawEvent.text (.commit text) ∈ l →
      text.utf8ByteSize ≤ lim.paragraphBytes) → (forIn (m := Result) l PUnit.unit fun ev _ => do
        if let .text (.commit text) := ev then lim.check .paragraphBytes text.utf8ByteSize
        return .yield PUnit.unit) = .ok PUnit.unit := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e l ih =>
      intro room
      have rest := ih fun t m => room t (.tail _ m)
      rw [List.forIn_cons]
      split
      · rename_i text
        rw [(Limits.check_eq_ok_iff ..).mpr (room text (.head _))]
        exact rest
      · exact rest
  unfold Output.strike
  exact congrArg (· >>= fun _ => pure (o.send h raw)) (go raw room)

-- What the pointer over the window does arrives, and before it the enter that it may need.
private theorem point_run {v : Validator.State} {last : Point} {m : Modifiers} {e : RawEvent}
    (calm : e.resets = false) (still : ∀ p, e ≠ .magnify p) :
    let raw := if v.inside then [e] else [.pointer ⟨.enter,last,m,none⟩,e]
    (Validator.run lim v raw).events.length ≤ 2 ∧
      ((∀ w : Validator.State, w.inside = true → w.held = v.held → w.Allows (e.clamp lim)) →
        ⟨e.clamp lim,false⟩ ∈ (Validator.run lim v raw).events) ∧
      (v.inside = false → ⟨RawEvent.clamp lim (.pointer ⟨.enter,last,m,none⟩),false⟩ ∈
        (Validator.run lim v raw).events) := by
  dsimp only
  have short := Validator.run_plain_length lim (raw := if v.inside then [e] else [.pointer ⟨.enter,last,m,none⟩,e])
    (by split
        · simpa using calm
        · simpa using ⟨rfl,calm⟩) (by split <;> simp [still]) v
  refine ⟨Nat.le_trans short (by split <;> simp),?_⟩
  by_cases inside : v.inside = true
  · rw [ite_eq_left inside,Validator.run_one,Validator.step_plain lim _ _ calm still]
    refine ⟨fun allowed => ?_,fun n => by rw [inside] at n; cases n⟩
    rw [ite_eq_left (allowed v inside rfl)]
    exact .head _
  · have closed : v.Allows (RawEvent.clamp lim (.pointer ⟨.enter,last,m,none⟩)) := Bool.eq_false_iff.mpr inside
    rw [ite_eq_right inside,Validator.run_cons,Validator.step_plain lim _ _ rfl (fun p e => by cases e),
      ite_eq_left closed]
    refine ⟨fun allowed => ?_,fun _ => .head _⟩
    dsimp only
    rw [Validator.run_one,Validator.step_plain lim _ _ calm still,ite_eq_left
      (allowed (v.advance ⟨RawEvent.clamp lim (.pointer ⟨.enter,last,m,none⟩),false⟩) rfl rfl)]
    exact .tail _ (.head _)

-- The events after the enter go one way: one event for the window, after an enter if the crossing is closed.
private theorem pointerEvent_sends {o : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {who : Sender} {op : UInt16} {args : List Arg} {h : Handle "wl_surface"} {raw : RawEvent}
    (means : o.state.Means lookup who op args h raw) (mine : who = .pointer) (code : f.opcode = op)
    (later : op ≠ 0 ∧ op ≠ 1) (read : Read lim o.registry .pointer f args) :
    o.state.hover = some h ∧ ∃ e, e.resets = false ∧ (∀ p, e ≠ .magnify p) ∧
      pointerEvent o c lookup f = .ok (o.send h (if o.state.stream.inside then [e] else
        [.pointer ⟨.enter,o.state.stream.last,mods o.state,none⟩,e])) ∧
      ((raw = e ∧ (o.state.Fits e → ∀ w : Validator.State, w.inside = true →
          w.held = o.state.stream.held → w.Allows (e.clamp lim))) ∨
        o.state.stream.inside = false ∧ raw = .pointer ⟨.enter,o.state.stream.last,mods o.state,none⟩) := by
  unfold Read at read
  induction means with
  | entered => exact absurd rfl later.1
  | left => exact absurd rfl later.2
  | returned closed _ _ ih =>
    obtain ⟨over,e,calm,still,ok,_⟩ := ih mine code later read
    exact ⟨over,e,calm,still,ok,.inr ⟨closed,rfl⟩⟩
  | moved over =>
    rw [code] at read
    refine ⟨over,_,rfl,(fun p e => by cases e),?_,.inl ⟨rfl,fun _ w inside _ => .inl inside⟩⟩
    simp only [pointerEvent,code,bind,Except.bind,pure,Except.pure,show Arguments.unpack lim o.registry.endian
      ⟨f.objectId,2,[.uint,.fixed,.fixed]⟩ f = _ from read,over]
  | scrolled over small =>
    rw [code] at read
    refine ⟨over,_,rfl,(fun p e => by cases e),?_,.inl ⟨rfl,fun _ w inside _ => .inl inside⟩⟩
    simp only [pointerEvent,code,bind,Except.bind,pure,Except.pure,show Arguments.unpack lim o.registry.endian
      ⟨f.objectId,4,[.uint,.uint,.fixed]⟩ f = _ from read,over]
    rw [ite_eq_right (UInt32.not_lt.mpr small)]
  | @clicked _ _ _ value _ _ over known small =>
    rw [code] at read
    refine ⟨over,_,rfl,(fun p e => by cases e),?_,.inl ⟨rfl,fun fits w inside held => ?_⟩⟩
    · simp only [pointerEvent,code,bind,Except.bind,pure,Except.pure,show Arguments.unpack lim o.registry.endian
        ⟨f.objectId,3,[.uint,.uint,.uint,.uint]⟩ f = _ from read,over,known]
      rw [ite_eq_right (UInt32.not_lt.mpr small)]
    · by_cases down : (value == 1) = true
      · simp only [down,ite_true] at fits ⊢
        exact fun m => fits (held ▸ m)
      · simp only [down,Bool.false_eq_true,ite_false] at fits ⊢
        change _ ∈ w.held
        rw [held]
        exact fits
  | _ => cases mine

private theorem target_ok {c : Client.State lim} {lookup : Lookup} {id : UInt32} {h : Handle "wl_surface"}
    (found : lookup id = some h) (same : h.id = id) (shown : (c.presentable h).isSome) :
    target c lookup id = some h := by
  simp [target,found,same,shown,guard]

private theorem pointerEvent_delivers {o : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {args : List Arg} {h : Handle "wl_surface"} {raw : RawEvent}
    (none_ : o.requests = #[]) (fresh : o.deliveries = #[])
    (closed : o.state.Closed) (read : Read lim o.registry .pointer f args)
    (room : 2 ≤ lim.eventQueue) (shown : (c.presentable h).isSome)
    (means : o.state.Means lookup .pointer f.opcode args h raw) (fits : o.state.Fits raw) :
    ∃ x, pointerEvent o c lookup f = .ok x ∧ Delivers lim h raw x := by
  by_cases later : f.opcode ≠ 0 ∧ f.opcode ≠ 1
  · obtain ⟨over,e,calm,still,ok,what⟩ := pointerEvent_sends (c := c) means rfl rfl later read
    obtain ⟨short,a,b⟩ := point_run (lim := lim) (v := o.state.stream) (last := o.state.stream.last)
      (m := mods o.state) calm still
    refine ⟨_,ok,Delivers.send none_ fresh ?_ ?_⟩
    · rw [ite_eq_left over]
      rcases what with ⟨rfl,k⟩ | ⟨shut,rfl⟩
      · exact a (k fits)
      · exact b shut
    · rw [ite_eq_left over]
      exact Nat.le_trans short room
  · unfold Read at read
    generalize code : f.opcode = op at read means later
    cases means with
    | @entered serial id x y _ free found same =>
      have empty : o.state.stream = {} := closed free
      have ran := Validator.step_plain lim {} (.pointer ⟨.enter,⟨fixed x,fixed y⟩,mods o.state,none⟩) rfl
        (fun p e => by cases e)
      rw [ite_eq_left (show Validator.State.Allows {} (RawEvent.clamp lim
        (.pointer ⟨.enter,⟨fixed x,fixed y⟩,mods o.state,none⟩)) from rfl)] at ran
      have d := Delivers.send (o := {o with state := {o.state with hover := some h},crossing := .enter serial})
        (h := h) (raw := [.pointer ⟨.enter,⟨fixed x,fixed y⟩,mods o.state,none⟩])
        (e := .pointer ⟨.enter,⟨fixed x,fixed y⟩,mods o.state,none⟩) none_ fresh
        (by dsimp only; rw [ite_eq_left rfl,empty,Validator.run_one,ran]; exact .head _)
        (by dsimp only; rw [ite_eq_left rfl,empty,Validator.run_one,ran]; exact Nat.le_of_succ_le room)
      refine ⟨_,?_,d⟩
      simp only [pointerEvent,code,bind,Except.bind,pure,Except.pure,show Arguments.unpack lim o.registry.endian
        ⟨f.objectId,0,[.uint,.object false,.fixed,.fixed]⟩ f = _ from read,target_ok found same shown,free,
        Option.isSome_none,Bool.false_eq_true,ite_false]
    | left over same calm =>
      have run : pointerEvent o c lookup f = .ok (o.depart false) := by
        simp only [pointerEvent,code,bind,Except.bind,pure,Except.pure,show Arguments.unpack lim o.registry.endian
          ⟨f.objectId,1,[.uint,.object false]⟩ f = _ from read,over]
        rw [ite_eq_left (by simp [same])]
      have ran := Validator.step_plain lim o.state.stream (.pointer ⟨.leave,o.state.stream.last,{},none⟩) rfl
        (fun p e => by cases e)
      rw [ite_eq_left (show Validator.State.Allows _ (RawEvent.clamp lim (.pointer ⟨.leave,_,_,_⟩)) from fits)] at ran
      refine ⟨_,run,?_⟩
      have d := Delivers.send (o := o) (h := h) (raw := [.pointer ⟨.leave,o.state.stream.last,{},none⟩])
        (e := .pointer ⟨.leave,o.state.stream.last,{},none⟩) none_ fresh
        (by rw [ite_eq_left over,Validator.run_one,ran]; exact .head _)
        (by rw [ite_eq_left over,Validator.run_one,ran]; exact Nat.le_of_succ_le room)
      simp only [Output.depart,Id.run,pure,over,calm,List.isEmpty_nil,Bool.not_true,Bool.or_false,
        Bool.false_eq_true,ite_false]
      exact d
    | returned _ l => exact absurd l later
    | _ => exact absurd ⟨by decide,by decide⟩ later

private theorem events_short (map : XkbKeymap) (now : XkbKeymap.State) (code : UInt32) (down again : Bool) :
    (map.events now code down again).length ≤ 2 := by
  unfold XkbKeymap.events
  split
  · decide +revert
  · rename_i k _
    cases X11.Keymap.text? k <;> simp

private theorem keyboardEvent_delivers {o : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {args : List Arg} {h : Handle "wl_surface"} {raw : RawEvent} {now : Nat}
    (none_ : o.requests = #[]) (fresh : o.deliveries = #[])
    (read : Read lim o.registry .keyboard f args)
    (room : o.state.Room lim o.registry.endian .keyboard args) (shown : (c.presentable h).isSome)
    (means : o.state.Means lookup .keyboard f.opcode args h raw) :
    ∃ x, keyboardEvent o c lookup f none now = .ok x ∧ Delivers lim h raw x := by
  unfold Read at read
  generalize code : f.opcode = op at read means
  obtain ⟨room,more⟩ := room
  cases means with
  | @focused serial id bytes _ free found same =>
    obtain ⟨held,has⟩ := keys_iff.1.mpr more
    have ran (v : Validator.State) := Validator.step_plain lim v (.window (.focus true)) rfl
      (fun p e => by cases e)
    have open_ (v : Validator.State) : v.Allows (RawEvent.clamp lim (.window (.focus true))) := fun e => by cases e
    have d := Delivers.send (o := {o with state := {o.state with focus := some h,held}}) (h := h)
      (raw := [.window (.focus true)]) (e := .window (.focus true)) none_ fresh
      (by rw [Validator.run_one,ran,ite_eq_left (open_ _)]; exact .head _)
      (by rw [Validator.run_one,ran,ite_eq_left (open_ _)]; exact Nat.le_trans (Nat.le_add_right 1 _)
            (Nat.le_trans (Nat.add_le_add_right (Nat.le_succ 1) _) room))
    refine ⟨_,?_,d⟩
    simp only [keyboardEvent,code,bind,Except.bind,pure,Except.pure,show Arguments.unpack lim o.registry.endian
      ⟨f.objectId,1,[.uint,.object false,.array]⟩ f = _ from read,has,target_ok found same shown,free,
      Option.isSome_none,Bool.false_eq_true,ite_false]
  | @blurred serial id _ has same =>
    have few : (Validator.repairs lim (if o.state.hover = some h then o.state.stream else {})).length + 1 ≤
        lim.eventQueue := by
      split
      · omega
      · exact Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_add_right 2 _) room)
    have d := Delivers.send (o := o) (h := h) (raw := [.window (.focus false)]) (e := .window (.focus false))
      none_ fresh
      (by rw [Validator.run_one,Validator.step_reset _ _ _ rfl]; exact List.mem_append_right _ (.head _))
      (by rw [Validator.run_one,Validator.step_reset _ _ _ rfl,List.length_append]; exact few)
    refine ⟨o.blur,?_,?_⟩
    · simp only [keyboardEvent,code,bind,Except.bind,pure,Except.pure,show Arguments.unpack lim o.registry.endian
        ⟨f.objectId,2,[.uint,.object false]⟩ f = _ from read,has]
      rw [ite_eq_left (by simp [same])]
    · simp only [Output.blur,Id.run,pure,has]
      exact d
  | @struck serial time key value _ map _ has mapped small new says =>
    obtain ⟨fits,texts⟩ := more
    have sent (y : Output lim) (a : y.requests = #[]) (b : y.deliveries = #[]) :
        ∃ x, y.strike h (map.events o.state.modifiers key (value == 1)) = .ok x ∧ Delivers lim h raw x := by
      refine ⟨_,strike_ok (texts map mapped),Delivers.send a b ?_ ?_⟩
      · rw [events_plain]
        have same : raw.clamp lim = raw := by
          revert says
          unfold XkbKeymap.events
          split
          · intro m; cases m
          · intro m
            rcases List.mem_cons.mp m with rfl | m
            · rfl
            · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
        rw [same]
        exact List.mem_map.mpr ⟨raw,says,rfl⟩
      · rw [events_plain,List.length_map]
        exact Nat.le_trans (events_short ..) (Nat.le_trans (Nat.le_add_right 2 _) room)
    simp only [keyboardEvent,code,bind,Except.bind,pure,Except.pure,show Arguments.unpack lim o.registry.endian
      ⟨f.objectId,3,[.uint,.uint,.uint,.uint]⟩ f = _ from read,has]
    have changes : (decide (value > 1) || o.state.held.contains key == (value == 1)) = false := by
      rw [Bool.or_eq_false_iff]
      exact ⟨decide_eq_false (UInt32.not_lt.mpr small),beq_eq_false_iff_ne.mpr new⟩
    rw [changes]
    by_cases down : (value == 1) = true
    · rw [down] at sent
      simp only [down,Bool.false_eq_true,ite_false,ite_true,
        (Limits.check_eq_ok_iff lim .eventQueue (o.state.held.size + 1)).mpr fits,mapped]
      exact sent _ none_ fresh
    · have down : (value == 1) = false := Bool.eq_false_iff.mpr down
      rw [down] at sent
      simp only [down,Bool.false_eq_true,ite_false,mapped]
      exact sent _ none_ fresh

/-- An event that the protocol has here, of a live object and within the limits, is delivered. -/
theorem State.receive_delivers {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {who : Sender} {args : List Arg} {h : Handle "wl_surface"} {raw : RawEvent} (now : Nat)
    (closed : s.Closed) (header : f.header.Valid lim) (seat : (c.registry.resolve s.seat).isSome)
    (sender : s.sender f = some who) (live : who.Live s c.registry) (device : who ≠ .seat)
    (read : match who.types f.opcode with
      | some ts => Arguments.unpack lim c.registry.endian ⟨f.objectId,f.opcode,ts⟩ f = .ok args
      | none => args = [])
    (shown : (c.presentable h).isSome) (room : (s.begun c).Room lim c.registry.endian who args)
    (means : (s.begun c).Means lookup who f.opcode args h raw) (fits : (s.begun c).Fits raw) :
    ∃ o, s.receive c lookup f none now = .ok o ∧
      ∃ d ∈ o.deliveries, d.surface = h ∧ ⟨raw.clamp lim,false⟩ ∈ d.events := by
  obtain ⟨b,began⟩ := beginStep_ok seat
  obtain ⟨_,state,registry,none_,fresh⟩ := beginStep_begun began
  have begun : (s.begun c).Closed := by
    unfold State.begun State.Closed
    dsimp only
    repeat' split
    all_goals first | exact closed | exact fun _ => rfl
  rw [← state] at room means fits begun
  rw [← registry] at read room
  cases who with
  | seat => exact absurd rfl device
  | pointer =>
    obtain ⟨x,ok,k⟩ := pointerEvent_delivers (c := c) none_ fresh begun read
      (Nat.le_trans (Nat.le_add_right 2 _) room.1) shown means fits
    refine ⟨_,receive_ok (dispatch_pointer header began sender live ok k.check),?_⟩
    obtain ⟨_,d,e,at_,m,_⟩ := k
    exact ⟨d,by simp [e],at_,m⟩
  | keyboard =>
    obtain ⟨x,ok,k⟩ := keyboardEvent_delivers (c := c) (now := now) none_ fresh read room shown means
    refine ⟨_,receive_ok (dispatch_keyboard header began sender live (fun _ => rfl) ok k.check),?_⟩
    obtain ⟨_,d,e,at_,m,_⟩ := k
    exact ⟨d,by simp [e],at_,m⟩

/-! ## The devices, the focus and the pointer after a frame -/

private theorem send_closed {o : Output lim} (h : o.state.Closed) (w : Handle "wl_surface")
    (raw : List RawEvent) (rep : Bool) : (o.send w raw rep).state.Closed := by
  unfold State.Closed at *
  simp only [Output.send,Id.run,pure,beq_iff_eq]
  split <;> split <;> rename_i a b
  all_goals first
    | exact h
    | exact fun e => absurd (b.symm.trans e) nofun
    | exact fun e => absurd (a.symm.trans e) nofun

private theorem blur_closed {o : Output lim} (h : o.state.Closed) : o.blur.state.Closed := by
  simp only [Output.blur,Id.run,pure]
  split
  · exact send_closed h _ _ _
  · exact h

private theorem depart_closed {o : Output lim} (h : o.state.Closed) (lost : Bool) :
    (o.depart lost).state.Closed := by
  simp only [Output.depart,Id.run,pure]
  split
  · exact fun _ => rfl
  · exact h

private theorem begun_closed {s : State} (c : Client.State lim) (h : s.Closed) : (s.begun c).Closed := by
  unfold State.begun State.Closed
  dsimp only
  repeat' split
  all_goals first | exact h | exact fun _ => rfl

private theorem capabilities_closed {o x : Output lim} {mask : UInt32} (h : o.state.Closed)
    (ok : capabilities o mask = .ok x) : x.state.Closed := by
  simp only [capabilities,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact h
         | exact depart_closed h true
         | exact blur_closed h
         | exact blur_closed (depart_closed h true))

private theorem keyboardEvent_closed {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {b : Option ByteArray} {now : Nat} (h : o.state.Closed) (ok : keyboardEvent o c lookup f b now = .ok x) :
    x.state.Closed := by
  simp only [keyboardEvent,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact h
         | exact blur_closed h
         | (refine send_closed ?_ _ _ _; exact h))
    | (rw [strike_eq ok]; refine send_closed ?_ _ _ _; exact h)

private theorem pointerEvent_closed {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    (h : o.state.Closed) (ok : pointerEvent o c lookup f = .ok x) : x.state.Closed := by
  simp only [pointerEvent,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | with_reducible exact h
         | with_reducible exact depart_closed h false
         | with_reducible exact send_closed h _ _ _
         | (refine send_closed (fun e => ?_) _ _ _; cases e))

/-- A frame leaves the stream of the pointer closed when no window has it. -/
theorem State.receive_closed {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (h : s.Closed)
    (ok : s.receive c lookup f keymap now = .ok o) : o.state.Closed := by
  obtain ⟨x,made,rfl⟩ := receive_dispatch ok
  obtain ⟨_,b,who,began,_,k⟩ := dispatch_handled made
  have shut := begun_closed c h
  rw [← (beginStep_begun began).2.1] at shut
  suffices last : x.state.Closed from last
  cases k with
  | keyboard _ _ _ _ ok => exact keyboardEvent_closed shut ok
  | pointer _ _ _ _ ok => exact pointerEvent_closed shut ok
  | devices _ _ _ ok => exact capabilities_closed shut ok
  | name _ _ _ same => rw [same]; exact shut
  | unknown _ _ same => rw [same]; exact shut

/-- So does a repeat. -/
theorem State.again_closed {s : State} {c : Client.State lim} {now : Nat} {o : Output lim} (h : s.Closed)
    (ok : s.again c now = .ok o) : o.state.Closed := by
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i b began
  have shut := begun_closed c h
  rw [← (beginStep_begun began).2.1] at shut
  split at ok
  · split at ok <;> try contradiction
    rename_i struck
    rw [check_eq ok,strike_eq struck]
    refine send_closed ?_ _ _ _
    exact shut
  · cases ok
    exact shut

/-- A new seat has no window under the pointer, and nothing is open. -/
theorem bindSeat_closed {r : Registry.State lim} {o : Output lim} (ok : bindSeat r = .ok o) :
    o.state.Closed ∧ o.state.pointer = none ∧ o.state.keyboard = none ∧ o.state.focus = none := by
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  exact ⟨fun _ => rfl,rfl,rfl,rfl⟩

private theorem keyboardEvent_devices {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {b : Option ByteArray} {now : Nat} (ok : keyboardEvent o c lookup f b now = .ok x) :
    x.state.pointer = o.state.pointer ∧ x.state.keyboard = o.state.keyboard := by
  have sent (y : Output lim) (h raw) : (y.send h raw).state.pointer = y.state.pointer ∧
      (y.send h raw).state.keyboard = y.state.keyboard :=
    ⟨(send_rest ..).2.2,congrArg (·.2.1) (send_board ..)⟩
  simp only [keyboardEvent,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact ⟨rfl,rfl⟩
         | exact blur_devices o
         | exact sent _ _ _)
    | (rw [strike_eq ok]; exact sent _ _ _)

private theorem pointerEvent_devices {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    (ok : pointerEvent o c lookup f = .ok x) :
    x.state.pointer = o.state.pointer ∧ x.state.keyboard = o.state.keyboard := by
  refine ⟨?_,congrArg (·.2.1) (pointerEvent_board ok)⟩
  simp only [pointerEvent,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | with_reducible rfl
         | with_reducible exact (depart_devices o false).1
         | exact (send_rest ..).2.2)

private theorem begun_devices (s : State) (c : Client.State lim) :
    (s.begun c).pointer = s.pointer ∧ (s.begun c).keyboard = s.keyboard := by
  unfold State.begun
  dsimp only
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

/-- The mask of a `wl_seat.capabilities` event of this seat. -/
def State.capability (s : State) (r : Registry.State lim) (f : Frame) : Option UInt32 :=
  if s.sender f = some .seat ∧ f.opcode = 0 then
    match Arguments.unpack lim r.endian ⟨f.objectId,0,[.uint]⟩ f with
    | .ok [.uint mask] => some mask
    | _ => none
  else none

/-- `wl_seat.capabilities` decides which devices the seat has. No other frame changes them. -/
theorem State.receive_devices {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.receive c lookup f keymap now = .ok o) :
    (s.sender f = some .seat ∧ f.opcode = 0 → (s.capability c.registry f).isSome) ∧
    match s.capability c.registry f with
    | some mask => o.state.pointer.isSome = (mask &&& 1 != 0) ∧ o.state.keyboard.isSome = (mask &&& 2 != 0)
    | none => o.state.pointer = s.pointer ∧ o.state.keyboard = s.keyboard := by
  obtain ⟨x,made,rfl⟩ := receive_dispatch ok
  obtain ⟨_,b,who,began,sender,k⟩ := dispatch_handled made
  have same := begun_devices s c
  rw [← (beginStep_begun began).2.1] at same
  unfold State.capability
  cases k with
  | keyboard _ _ _ _ ok =>
    rw [ite_eq_right (by rw [sender]; exact fun e => by cases e.1)]
    have held := keyboardEvent_devices ok
    exact ⟨by rw [sender]; exact fun e => (by cases e.1),held.1.trans same.1,held.2.trans same.2⟩
  | pointer _ _ _ _ ok =>
    rw [ite_eq_right (by rw [sender]; exact fun e => by cases e.1)]
    have held := pointerEvent_devices ok
    exact ⟨by rw [sender]; exact fun e => (by cases e.1),held.1.trans same.1,held.2.trans same.2⟩
  | devices _ code read ok =>
    rw [ite_eq_left ⟨sender,code⟩,read]
    have held := capabilities_devices ok
    exact ⟨fun _ => rfl,held⟩
  | name _ code _ kept =>
    rw [ite_eq_right (by rw [code]; exact fun e => by cases e.2),kept]
    exact ⟨by rw [code]; exact fun e => (by cases e.2),same⟩
  | unknown _ code kept =>
    rw [ite_eq_right (fun e => code.1 e.2),kept]
    exact ⟨fun e => absurd e.2 code.1,same⟩

/-- A repeat keeps the devices. -/
theorem State.again_devices {s : State} {c : Client.State lim} {now : Nat} {o : Output lim}
    (ok : s.again c now = .ok o) : o.state.pointer = s.pointer ∧ o.state.keyboard = s.keyboard := by
  refine ⟨(again_exact ok).2.2.2.2.2,?_⟩
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i b began
  have same := (begun_devices s c).2
  rw [← (beginStep_begun began).2.1] at same
  split at ok
  · split at ok <;> try contradiction
    rename_i struck
    rw [check_eq ok,strike_eq struck]
    refine (congrArg (·.2.1) (send_board ..) : _ = _).trans ?_
    exact same
  · cases ok
    exact same

/-- `wl_keyboard.repeat_info` gives the rate and the delay of the repeats, and neither is negative. -/
theorem State.receive_info {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.receive c lookup f keymap now = .ok o)
    (sender : s.sender f = some .keyboard) (code : f.opcode = 5) :
    ∃ rate delay, Arguments.unpack lim c.registry.endian ⟨f.objectId,5,[.int,.int]⟩ f = .ok [.int rate,.int delay] ∧
      0 ≤ rate.toInt ∧ 0 ≤ delay.toInt ∧
      o.state.repeats = (s.begun c).repeats.info rate.toInt.toNat delay.toInt.toNat := by
  obtain ⟨x,made,rfl⟩ := receive_dispatch ok
  obtain ⟨_,b,who,began,same,k⟩ := dispatch_handled made
  cases sender.symm.trans same
  obtain ⟨_,state,registry,_,_⟩ := beginStep_begun began
  cases k with
  | keyboard _ _ _ _ ok =>
    simp only [keyboardEvent,code,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i rate delay read
    split at ok <;> try contradiction
    rename_i good
    cases ok
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    rw [registry] at read
    refine ⟨rate,delay,read,?_,?_,by rw [← state]⟩
    · exact Int.not_lt.mp fun l => good.1 (Int32.lt_iff_toInt_lt.mpr l)
    · exact Int.not_lt.mp fun l => good.2 (Int32.lt_iff_toInt_lt.mpr l)

private theorem send_place (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent) (rep : Bool) :
    (o.send h raw rep).state.focus = o.state.focus ∧ (o.send h raw rep).state.held = o.state.held :=
  ⟨congrArg (·.2.2.1) (send_board ..),congrArg (·.2.2.2.1) (send_board ..)⟩

private theorem blur_focus (o : Output lim) : o.blur.state.focus = none := by
  simp only [Output.blur,Id.run,pure]
  split
  · rfl
  · exact Option.eq_none_iff_forall_ne_some.mpr ‹_›

private theorem target_some {c : Client.State lim} {lookup : Lookup} {id : UInt32} {h : Handle "wl_surface"}
    (found : target c lookup id = some h) : id = h.id ∧ lookup id = some h ∧ (c.presentable h).isSome := by
  simp only [target,bind,Option.bind_eq_some_iff,guard,pure] at found
  obtain ⟨w,at_,_,same,e⟩ := found
  cases e
  split at same <;> cases same
  rename_i both
  simp only [Bool.and_eq_true,beq_iff_eq] at both
  exact ⟨both.1,at_,both.2⟩

private theorem keyboardEvent_place {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {b : Option ByteArray} {now : Nat} (ok : keyboardEvent o c lookup f b now = .ok x) :
    x.state.hover = o.state.hover ∧ ∀ h, x.state.focus = some h → o.state.focus = some h ∨
      f.opcode = 1 ∧ (c.presentable h).isSome ∧ lookup h.id = some h ∧
      ∃ serial keys, Arguments.unpack lim o.registry.endian ⟨f.objectId,1,[.uint,.object false,.array]⟩ f =
          .ok [.uint serial,.object h.id,.array keys] ∧ Snapshot lim o.registry.endian keys ∧
        ∀ code, x.state.pressed code = (announced o.registry.endian keys).contains code := by
  have same {y : Output lim} (a : y.state.hover = o.state.hover) (b : y.state.focus = o.state.focus) :
      y.state.hover = o.state.hover ∧ ∀ h, y.state.focus = some h → o.state.focus = some h ∨
        f.opcode = 1 ∧ (c.presentable h).isSome ∧ lookup h.id = some h ∧
        ∃ serial keys, Arguments.unpack lim o.registry.endian ⟨f.objectId,1,[.uint,.object false,.array]⟩ f =
            .ok [.uint serial,.object h.id,.array keys] ∧ Snapshot lim o.registry.endian keys ∧
          ∀ code, y.state.pressed code = (announced o.registry.endian keys).contains code :=
    ⟨a,fun h e => .inl (b ▸ e)⟩
  simp only [keyboardEvent,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · repeat' split at ok
    all_goals first | contradiction | (cases ok; exact same rfl rfl)
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i serial id bytes read
    split at ok <;> try contradiction
    rename_i held has
    split at ok
    · rename_i w found
      split at ok <;> cases ok
      obtain ⟨rfl,at_,shown⟩ := target_some found
      rw [code] at read
      refine ⟨(send_same ..).1,fun h e => .inr ?_⟩
      rw [(send_place ..).1] at e
      cases e
      refine ⟨code,shown,at_,serial,bytes,read,keys_iff.1.mp ⟨held,has⟩,fun key => ?_⟩
      unfold State.pressed
      rw [(send_place ..).2]
      exact keys_iff.2 held has key
    · cases ok; exact same rfl rfl
  · repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok
         first
           | exact same rfl rfl
           | exact ⟨(blur_same o).1,fun h e => by rw [blur_focus] at e; cases e⟩)
  · repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact same rfl rfl)
      | (rw [strike_eq ok]; exact same (send_same ..).1 (send_place ..).1)
  all_goals
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact same rfl rfl)

private theorem pointerEvent_place {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    (ok : pointerEvent o c lookup f = .ok x) :
    x.state.focus = o.state.focus ∧ ∀ h, x.state.hover = some h → o.state.hover = some h ∨
      f.opcode = 0 ∧ (c.presentable h).isSome ∧ lookup h.id = some h ∧
      ∃ serial x y, Arguments.unpack lim o.registry.endian
        ⟨f.objectId,0,[.uint,.object false,.fixed,.fixed]⟩ f =
          .ok [.uint serial,.object h.id,.fixed x,.fixed y] := by
  refine ⟨congrArg (·.2.2.1) (pointerEvent_board ok),fun h => ?_⟩
  simp only [pointerEvent,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i code
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i serial id x y read
    split at ok
    · rename_i w found
      split at ok <;> cases ok
      obtain ⟨rfl,at_,shown⟩ := target_some found
      rw [code] at read
      intro e
      rw [(send_same ..).1] at e
      cases e
      exact .inr ⟨code,shown,at_,serial,x,y,read⟩
    · cases ok; exact .inl
  all_goals
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok
         first
           | with_reducible exact .inl
           | (rw [(send_same ..).1]; exact .inl)
           | (intro e
              rcases depart_followed o false with ⟨a,b⟩ | ⟨_,b⟩
              · rw [a,b] at e; cases e
              · rw [b] at e; cases e))

private theorem capabilities_place {o x : Output lim} {mask : UInt32} (ok : capabilities o mask = .ok x)
    (h : Handle "wl_surface") : (x.state.hover = some h → o.state.hover = some h) ∧
      (x.state.focus = some h → o.state.focus = some h) := by
  have away : (o.depart true).state.hover = some h → o.state.hover = some h := by
    intro e
    rcases depart_followed o true with ⟨a,b⟩ | ⟨_,b⟩
    · rw [a,b] at e; cases e
    · rw [b] at e; cases e
  have still : (o.depart true).state.focus = o.state.focus := congrArg (·.2.2.1) (depart_board o true)
  -- After the pointer the keyboard goes, from any state that has the same or less.
  have second {y z : Output lim} (a : y.state.hover = some h → o.state.hover = some h)
      (e : z.state.hover = y.blur.state.hover) (n : z.state.focus = none) :
      (z.state.hover = some h → o.state.hover = some h) ∧ (z.state.focus = some h → o.state.focus = some h) := by
    rw [e,n,(blur_same y).1]
    exact ⟨a,fun e => by cases e⟩
  by_cases on : (mask &&& 1 != 0) = true <;> by_cases off : (mask &&& 2 != 0) = true
  all_goals
    simp only [capabilities,bind,Except.bind,pure,Except.pure,on,off,ite_true] at ok
    repeat' split at ok
  all_goals try contradiction
  all_goals cases ok
  all_goals first
    | exact ⟨id,id⟩
    | exact ⟨away,fun e => still ▸ e⟩
    | (refine second ?_ (Eq.refl _) (Eq.refl _)
       first | exact id | exact away)

/-- A window gets the pointer only from `wl_pointer.enter`, and the focus only from `wl_keyboard.enter`,
which also says what keys are down. Both name a window of the table that is shown. -/
theorem State.receive_place {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (ok : s.receive c lookup f keymap now = .ok o)
    (h : Handle "wl_surface") :
    (o.state.hover = some h → (s.begun c).hover = some h ∨
      s.sender f = some .pointer ∧ f.opcode = 0 ∧ (c.presentable h).isSome ∧ lookup h.id = some h ∧
      ∃ serial x y, Arguments.unpack lim c.registry.endian
        ⟨f.objectId,0,[.uint,.object false,.fixed,.fixed]⟩ f =
          .ok [.uint serial,.object h.id,.fixed x,.fixed y]) ∧
    (o.state.focus = some h → (s.begun c).focus = some h ∨
      s.sender f = some .keyboard ∧ f.opcode = 1 ∧ (c.presentable h).isSome ∧ lookup h.id = some h ∧
      ∃ serial keys, Arguments.unpack lim c.registry.endian ⟨f.objectId,1,[.uint,.object false,.array]⟩ f =
          .ok [.uint serial,.object h.id,.array keys] ∧ Snapshot lim c.registry.endian keys ∧
        ∀ code, o.state.pressed code = (announced c.registry.endian keys).contains code) := by
  obtain ⟨x,made,rfl⟩ := receive_dispatch ok
  obtain ⟨_,b,who,began,sender,k⟩ := dispatch_handled made
  obtain ⟨_,state,registry,_,_⟩ := beginStep_begun began
  rw [← state,← registry]
  cases k with
  | keyboard _ _ _ _ ok =>
    have p := keyboardEvent_place ok
    refine ⟨fun e => .inl (p.1 ▸ e),fun e => ?_⟩
    rcases p.2 h e with e | e
    · exact .inl e
    · exact .inr ⟨sender,e⟩
  | pointer _ _ _ _ ok =>
    have p := pointerEvent_place ok
    refine ⟨fun e => ?_,fun e => .inl (p.1 ▸ e)⟩
    rcases p.2 h e with e | e
    · exact .inl e
    · exact .inr ⟨sender,e⟩
  | devices _ _ _ ok =>
    have p := capabilities_place ok h
    exact ⟨fun e => .inl (p.1 e),fun e => .inl (p.2 e)⟩
  | name _ _ _ kept => rw [kept]; exact ⟨.inl,.inl⟩
  | unknown _ _ kept => rw [kept]; exact ⟨.inl,.inl⟩

/-! ## The work of a step (Plan.md §4.10 B-1, review/PLAN.md §8b)

`Work.receiveW` is the text of `State.receive` with charges, like `XkbKeymap.Work.decodeW`. The loops over the
keys of a snapshot and over the inputs of the stream are counted round by round, and so is the decoder of the
keymap. An operation on the keys that are down, or on the keymap, is charged all of their entries. The
reader of the arguments and the operations on the tables of the client bring their own counts
(`Arguments.unpackW`, `Registry.State.resolveW`, `Client.State.presentableW`). The caller's `lookup` is a
function that nothing here knows: a call of it is one unit. -/

namespace Work
open Count

/-- The bound for reading at most five arguments of a frame. -/
def argsCost (f : Frame) : Nat := 3 * f.body.size + 69

private theorem argsCost_le (lim : Limits) (e : Endian) (s : Schema) (f : Frame) (few : s.types.length ≤ 5) :
    (Arguments.unpackW lim e s f).cost ≤ argsCost f := by
  have := Arguments.unpackW_cost lim e s f
  unfold argsCost; omega

open Arguments (unpackW unpackW_result)

-- `target` with charges.
private def targetW (c : Client.State lim) (lookup : Lookup) (id : UInt32) : Count (Option (Handle "wl_surface")) := do
  tick 2
  let some h := lookup id | return none
  let w ← c.presentableW h
  return if id == h.id && w.isSome then some h else none

-- Whether a surface that the seat knows cannot be presented any more.
private def lostW (c : Client.State lim) (h : Option (Handle "wl_surface")) : Count Bool := do
  let some h := h | return false
  let w ← c.presentableW h
  return w.isNone

-- `beginStep` with charges.
private def beginStepW (s : State) (c : Client.State lim) : Count (Output lim) := do
  let there ← c.registry.resolveW s.seat
  tick 16
  if there.isNone then throw (bad "stale seat")
  let mut t := s
  let gone ← lostW c t.hover
  if gone then t := t.depart
  let away ← lostW c t.focus
  if away then t := t.blur
  return {state := t,registry := c.registry,crossing := if gone then .leave else .stay}

-- The inputs are validated with the count of the validator. The events are filtered once.
private def sendW (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent)
    (repairsOnly := false) : Count (Output lim) :=
  let before := if o.state.hover == some h then o.state.stream else {}
  lump ((Validator.runW lim before raw).2 + 2 * (Validator.runW lim before raw).1.events.length + 16)
    (.ok (o.send h raw repairsOnly))

private def blurW (o : Output lim) : Count (Output lim) := do
  tick 8
  let some h := o.state.focus | return o
  let o ← sendW o h [.window (.focus false)]
  return {o with state := o.state.blur}

private def departW (o : Output lim) (lost : Bool) : Count (Output lim) := do
  tick 8
  let some h := o.state.hover | return o
  let o ← if lost || !o.state.stream.held.isEmpty then
      sendW o h [.window .disconnected] true
    else sendW o h [.pointer ⟨.leave,o.state.stream.last,{},none⟩]
  return {o with state := o.state.depart,crossing := .leave}

-- What `check` adds up.
private def load (o : Output lim) : Nat :=
  o.requests.size + (o.deliveries.toList.map fun d => d.events.length + 1).sum

private def checkW (o : Output lim) : Count (Output lim) := lump (4 * load o + 8) o.check

-- The two halves of `capabilities`: the bit of the pointer, then that of the keyboard.
private def pointersW (o : Output lim) (mask : UInt32) : Count (Output lim) := do
  tick 8
  if mask &&& 1 != 0 then
    if o.state.pointer.isNone then
      let (r,h) ← o.registry.childW o.state.seat "wl_pointer" 5
      let b ← lump 256 (Arguments.encode lim r.endian ⟨o.state.seat.id,0,[.newId]⟩ [.newId h.id])
      return {o with state := {o.state with pointer := some h},registry := r,requests := o.requests.push b}
    return o
  let some h := o.state.pointer | return o
  let o ← departW o true
  let b ← lump 256 (Arguments.encode lim o.registry.endian ⟨h.id,1,[]⟩ [])
  let registry ← o.registry.retireW h
  return {o with state := {o.state with pointer := none},registry,requests := o.requests.push b}

private def keyboardsW (o : Output lim) (mask : UInt32) : Count (Output lim) := do
  tick 8
  if mask &&& 2 != 0 then
    if o.state.keyboard.isNone then
      let (r,h) ← o.registry.childW o.state.seat "wl_keyboard" 5
      let b ← lump 256 (Arguments.encode lim r.endian ⟨o.state.seat.id,1,[.newId]⟩ [.newId h.id])
      return {o with state := {o.state with keyboard := some h},registry := r,requests := o.requests.push b}
    return o
  let some h := o.state.keyboard | return o
  let o ← blurW o
  let b ← lump 256 (Arguments.encode lim o.registry.endian ⟨h.id,0,[]⟩ [])
  let registry ← o.registry.retireW h
  return {o with
    state := {o.state.blur with keyboard := none,keymap := none,repeats := {}},
    registry,requests := o.requests.push b}

private def capabilitiesW (o : Output lim) (mask : UInt32) : Count (Output lim) := do
  keyboardsW (← pointersW o mask) mask

private def pointerEventW (o : Output lim) (c : Client.State lim) (lookup : Lookup)
    (f : Frame) : Count (Output lim) := do
  let args := fun ts => unpackW lim o.registry.endian ⟨f.objectId,f.opcode,ts⟩ f
  let s := o.state
  let last := s.stream.last
  let sample := fun a p time => RawEvent.pointer ⟨a,p,mods s,time⟩
  let send : RawEvent → Count (Output lim) := fun event =>
    match s.hover with
    | none => pure o
    | some h => sendW o h (if s.stream.inside then [event] else [sample .enter last none,event])
  match f.opcode with
  | 0 =>
    let [.uint serial,.object id,.fixed x,.fixed y] ← args [.uint,.object false,.fixed,.fixed]
      | throw (bad "pointer enter")
    let some h ← targetW c lookup id | return o
    if s.hover.isSome then throw (bad "missing pointer leave")
    let t := {o with state := {s with hover := some h},crossing := .enter serial}
    sendW t h [sample .enter ⟨fixed x,fixed y⟩ none]
  | 1 =>
    let [.uint _,.object id] ← args [.uint,.object false] | throw (bad "pointer leave")
    if s.hover.any (·.id == id) then departW o false else return o
  | 2 =>
    let [.uint time,.fixed x,.fixed y] ← args [.uint,.fixed,.fixed] | throw (bad "motion")
    send (sample .move ⟨fixed x,fixed y⟩ (some time))
  | 3 =>
    let [.uint _,.uint time,.uint code,.uint value] ← args [.uint,.uint,.uint,.uint]
      | throw (bad "button")
    let some b := button code | return o
    if value > 1 then return o
    send (sample (if value == 1 then .down b else .up b) last (some time))
  | 4 =>
    let [.uint _,.uint axis,.fixed d] ← args [.uint,.uint,.fixed] | throw (bad "axis")
    if axis > 1 then return o
    let delta : Point := if axis == 0 then ⟨0,fixed d⟩ else ⟨fixed d,0⟩
    send (.scroll ⟨last,delta,mods s,true⟩)
  | 5 => let _ ← args []; return o
  | 6 => let _ ← args [.uint]; return o
  | 7 => let _ ← args [.uint,.uint]; return o
  | 8 => let _ ← args [.uint,.int]; return o
  | _ => return o

private def keymapHeaderW (lim : Limits) (e : Endian) (id : UInt32) (f : Frame) : Count (UInt32 × Nat) := do
  let [.uint format,.fd 0,.uint size] ← unpackW lim e ⟨id,0,[.uint,.fd,.uint]⟩ f
    | throw (bad "keymap")
  tick 8
  lump 0 (lim.check .displayReply size.toNat)
  if size.toNat > 262144 then throw (.limitExceeded .displayReply size.toNat 262144)
  return (format,size.toNat)

private def keysW (lim : Limits) (e : Endian) (bytes : ByteArray) :
    Count (Std.TreeMap UInt32 Unit) := do
  tick 8
  if bytes.size % 4 != 0 then throw (bad "misaligned keyboard snapshot")
  lump 1 (lim.check .eventQueue (bytes.size / 4))
  let mut held : Std.TreeMap UInt32 Unit := ∅
  let mut r := Bytes.Reader.ofBytes bytes "Wayland key array"
  for _ in [:bytes.size / 4] do
    tick (2 * held.size + 8)
    let (code,next) ← lump 0 (e.read32 r)
    if held.contains code then throw (bad "duplicate snapshot key")
    held := held.insert code ()
    r := next
  return held

private def strikeW (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent) :
    Count (Output lim) := do
  for ev in raw do
    tick 2
    if let .text (.commit text) := ev then lump 1 (lim.check .paragraphBytes text.utf8ByteSize)
  sendW o h raw

private def keyboardEventW (o : Output lim) (c : Client.State lim) (lookup : Lookup)
    (f : Frame) (payload : Option ByteArray) (now : Nat) : Count (Output lim) := do
  let e := o.registry.endian
  let args := fun ts => unpackW lim e ⟨f.objectId,f.opcode,ts⟩ f
  let s := o.state
  match f.opcode with
  | 0 =>
    let (format,size) ← keymapHeaderW lim e f.objectId f
    let some b := payload | throw (bad "missing keymap descriptor")
    if b.size != size then throw (bad "keymap descriptor length")
    if format == 1 then
      let map ← XkbKeymap.Work.decodeW lim b
      return {o with state := {s with keymap := some map,repeats := s.repeats.stop}}
    return {o with state := {s with keymap := none,repeats := s.repeats.stop}}
  | 1 =>
    let [.uint _,.object id,.array snapshot] ← args [.uint,.object false,.array]
      | throw (bad "keyboard enter")
    let held ← keysW lim e snapshot
    let some h ← targetW c lookup id | return o
    if s.focus.isSome then throw (bad "missing keyboard leave")
    let t := {o with state := {s with focus := some h,held}}
    sendW t h [.window (.focus true)]
  | 2 =>
    let [.uint _,.object id] ← args [.uint,.object false] | throw (bad "keyboard leave")
    if s.focus.any (·.id == id) then blurW o else return o
  | 3 =>
    let [.uint _,.uint _,.uint code,.uint value] ← args [.uint,.uint,.uint,.uint]
      | throw (bad "key")
    let some h := s.focus | return o
    let down := value == 1
    tick (s.held.size + 1)
    if value > 1 || s.held.contains code == down then return o
    if down then lump 1 (lim.check .eventQueue (s.held.size + 1))
    tick (s.held.size + (s.keymap.map XkbKeymap.size).getD 0 + 16)
    let held := if down then s.held.insert code () else s.held.erase code
    let repeats := if down then s.repeats.press now code (s.keymap.any (·.repeats code))
      else s.repeats.release code
    let t := {o with state := {s with held,repeats}}
    let some map := s.keymap | return t
    tick (map.size + 128)
    strikeW t h (map.events s.modifiers code down)
  | 4 =>
    let [.uint _,.uint d,.uint l,.uint k,.uint g] ← args [.uint,.uint,.uint,.uint,.uint]
      | throw (bad "modifiers")
    return {o with state := {s with modifiers := ⟨d,l,k,g⟩}}
  | 5 =>
    let [.int rate,.int delay] ← args [.int,.int] | throw (bad "repeat info")
    if rate < 0 || delay < 0 then throw (bad "negative keyboard repeat info")
    return {o with state := {s with repeats := s.repeats.info rate.toInt.toNat delay.toInt.toNat}}
  | _ => return o

-- `State.stamp` with charges: at most one look at the arguments.
private def _root_.LeanGtk.Wayland.Seat.State.stampW (s : State) (r : Registry.State lim) (f : Frame) : Count (Option UInt32) := do
  tick 8
  let serial := fun types =>
    lump (unpackW lim r.endian ⟨f.objectId,f.opcode,.uint :: types⟩ f).cost
      (.ok (match (unpackW lim r.endian ⟨f.objectId,f.opcode,.uint :: types⟩ f).result with
        | .ok (.uint n :: _) => some n
        | _ => none))
  if s.keyboard.any (·.id == f.objectId) then
    match f.opcode with
    | 1 => serial [.object false,.array]
    | 3 => serial [.uint,.uint,.uint]
    | _ => return none
  else if s.pointer.any (·.id == f.objectId) && f.opcode == 3 then serial [.uint,.uint,.uint]
  else return none

private def dispatchW (s : State) (c : Client.State lim) (lookup : Lookup) (f : Frame)
    (keymap : Option ByteArray) (now : Nat) : Count (Output lim) := do
  lump 8 (f.header.check lim 0)
  let o ← beginStepW s c
  let r := c.registry
  tick 16
  if let some h := s.keyboard then
    if f.objectId == h.id then
      let there ← r.resolveW h
      if there.isNone then throw (bad "stale keyboard")
      if f.opcode != 0 && keymap.isSome then throw (bad "unexpected descriptor")
      return ← checkW (← keyboardEventW o c lookup f keymap now)
  if keymap.isSome then throw (bad "unexpected descriptor")
  if let some h := s.pointer then
    if f.objectId == h.id then
      let there ← r.resolveW h
      if there.isNone then throw (bad "stale pointer")
      return ← checkW (← pointerEventW o c lookup f)
  if f.objectId != s.seat.id then throw (bad "foreign seat event")
  match f.opcode with
  | 0 =>
    let [.uint mask] ← unpackW lim r.endian ⟨s.seat.id,0,[.uint]⟩ f
      | throw (bad "capabilities")
    return ← checkW (← capabilitiesW o mask)
  | 1 =>
    let _ ← unpackW lim r.endian ⟨s.seat.id,1,[.string false]⟩ f
    return o
  | _ => return o

/-- `State.receive` with charges. -/
def receiveW (s : State) (c : Client.State lim) (lookup : Lookup) (f : Frame)
    (keymap : Option ByteArray := none) (now : Nat := 0) : Count (Output lim) := do
  let o ← dispatchW s c lookup f keymap now
  let serial ← s.stampW c.registry f
  return {o with state := {o.state with serial := serial <|> s.serial}}

local macro "twin" : tactic => `(tactic| repeat' first
  | exact twin_throw | exact result_pure _ | exact result_throw _ | exact twin_lump
  | with_reducible apply twin_tick
  | (refine twin_ite (fun _ => ?_) (fun _ => ?_)) | (refine twin_forIn fun _ _ => ?_)
  | (refine twin_bind ?_ fun _ => ?_))

private theorem twin_drop {α β : Type} {x : Count α} {y : Result α} {b : β} (h : x.result = y) :
    ((x >>= fun _ => pure b : Count β)).result = (Functor.mapConst () y >>= fun _ => pure b) := by
  rw [result_bind,h]
  cases y <;> rfl

private theorem targetW_result (c : Client.State lim) (lookup : Lookup) (id : UInt32) :
    (targetW c lookup id).result = .ok (target c lookup id) := by
  unfold targetW target
  refine twin_tick ?_
  cases lookup id with
  | none => rfl
  | some h =>
    dsimp only
    rw [result_bind,Client.State.presentableW_result]
    change Except.ok (if (id == h.id && (c.presentable h).isSome) = true then some h else none) = _
    simp only [bind,Option.bind,guard]
    split <;> rfl

private theorem lostW_result (c : Client.State lim) (h : Option (Handle "wl_surface")) :
    (lostW c h).result = .ok (h.any fun h => (c.presentable h).isNone) := by
  unfold lostW
  cases h with
  | none => rfl
  | some h =>
    dsimp only
    rw [result_bind,Client.State.presentableW_result]
    rfl

private theorem go {α β : Type} {a : α} {g : α → Result β} : ((.ok a : Result α) >>= g) = g a := rfl

private theorem beginStepW_result (s : State) (c : Client.State lim) : (beginStepW s c).result = beginStep s c := by
  unfold beginStepW beginStep
  rw [result_bind,Registry.State.resolveW_result,go]
  refine twin_tick (twin_ite (fun _ => rfl) fun _ => ?_)
  dsimp only
  rw [result_bind,lostW_result,go]
  split <;> (rw [result_bind,lostW_result,go]; split <;> rfl)

private theorem stampW_result (s : State) (r : Registry.State lim) (f : Frame) :
    (s.stampW r f).result = .ok (s.stamp r f) := by
  unfold State.stampW State.stamp
  refine twin_tick ?_
  dsimp only
  simp only [unpackW_result]
  split
  · split <;> rfl
  · split <;> rfl

private theorem keymapHeaderW_result (e : Endian) (id : UInt32) (f : Frame) :
    (keymapHeaderW lim e id f).result = keymapHeader lim e id f := by
  unfold keymapHeaderW keymapHeader
  refine twin_bind (unpackW_result ..) fun _ => ?_
  split
  · exact twin_tick (twin_bind rfl fun _ => twin_ite (fun _ => rfl) fun _ => rfl)
  · rfl

private theorem departW_result (o : Output lim) (lost : Bool) : (departW o lost).result = .ok (o.depart lost) := by
  unfold departW Output.depart
  cases o.state.hover with
  | none => rfl
  | some h =>
    refine twin_tick ?_
    simp only []
    dsimp only [Id.run]
    split <;> rfl

private theorem blurW_result (o : Output lim) : (blurW o).result = .ok o.blur := by
  unfold blurW Output.blur
  cases o.state.focus <;> rfl

private theorem keysW_result (e : Endian) (bytes : ByteArray) : (keysW lim e bytes).result = keys lim e bytes := by
  unfold keysW keys
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  twin

private theorem strikeW_result (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent) :
    (strikeW o h raw).result = o.strike h raw := by
  unfold strikeW Output.strike
  refine twin_bind (twin_forIn fun ev _ => twin_tick ?_) fun _ => rfl
  split
  · exact twin_bind rfl fun _ => rfl
  · rfl

-- The second half of `capabilities` as it is written there.
private def keyboards (o : Output lim) (mask : UInt32) : Result (Output lim) := do
  let mut o := o
  if mask &&& 2 != 0 then
    if o.state.keyboard.isNone then
      let (r,h) ← o.registry.child o.state.seat "wl_keyboard" 5
      let b ← Arguments.encode lim r.endian ⟨o.state.seat.id,1,[.newId]⟩ [.newId h.id]
      o := {o with state := {o.state with keyboard := some h},registry := r,requests := o.requests.push b}
  else if let some h := o.state.keyboard then
    o := o.blur
    let b ← Arguments.encode lim o.registry.endian ⟨h.id,0,[]⟩ []
    o := {o with
      state := {o.state.blur with keyboard := none,keymap := none,repeats := {}},
      registry := ← o.registry.retire h,requests := o.requests.push b}
  return o

private theorem keyboardsW_result (o : Output lim) (mask : UInt32) :
    (keyboardsW o mask).result = keyboards o mask := by
  unfold keyboardsW keyboards
  refine twin_tick (twin_ite (fun _ => ?_) fun _ => ?_)
  · exact twin_ite (fun _ => twin_bind (Registry.State.childW_result ..) fun _ => twin_bind rfl fun _ => rfl) fun _ => rfl
  · cases o.state.keyboard with
    | none => rfl
    | some h =>
      dsimp only
      rw [result_bind,blurW_result]
      exact twin_bind rfl fun _ => twin_bind (Registry.State.retireW_result ..) fun _ => rfl

private theorem capabilitiesW_result (o : Output lim) (mask : UInt32) :
    (capabilitiesW o mask).result = capabilities o mask := by
  unfold capabilitiesW pointersW capabilities
  rw [bind_assoc]
  refine twin_tick ?_
  dsimp only
  by_cases p : (mask &&& 1 != 0) = true
  · rw [ite_eq_left p,ite_eq_left p]
    by_cases n : o.state.pointer.isNone = true
    · rw [ite_eq_left n,ite_eq_left n]
      simp only [bind_assoc,pure_bind]
      exact twin_bind (Registry.State.childW_result ..) fun _ => twin_bind rfl fun _ => keyboardsW_result ..
    · rw [ite_eq_right n,ite_eq_right n,pure_bind]
      exact keyboardsW_result ..
  · rw [ite_eq_right p,ite_eq_right p]
    obtain ⟨⟨g,seat,pointer,k,hover,focus,stream,map,m,serial,again,held⟩,r,q,d,x⟩ := o
    cases pointer with
    | none => dsimp only; rw [pure_bind]; exact keyboardsW_result ..
    | some h =>
      dsimp only
      simp only [bind_assoc,pure_bind]
      rw [result_bind,departW_result]
      exact twin_bind rfl fun _ => twin_bind (Registry.State.retireW_result ..) fun _ => keyboardsW_result ..

private theorem pointerEventW_result (o : Output lim) (c : Client.State lim) (lookup : Lookup)
    (f : Frame) : (pointerEventW o c lookup f).result = pointerEvent o c lookup f := by
  unfold pointerEventW pointerEvent
  dsimp only
  have sends (raw : Handle "wl_surface" → List RawEvent) : (match o.state.hover with
      | none => pure o
      | some h => sendW o h (raw h) : Count (Output lim)).result = pure (match o.state.hover with
      | none => o
      | some h => o.send h (raw h)) := by cases o.state.hover <;> rfl
  split
  · refine twin_bind (unpackW_result ..) fun _ => ?_
    split
    · rw [result_bind,targetW_result,go]
      split
      · exact twin_ite (fun _ => rfl) fun _ => rfl
      · rfl
    · rfl
  · refine twin_bind (unpackW_result ..) fun _ => ?_
    split
    · split
      · exact departW_result ..
      · rfl
    · rfl
  · refine twin_bind (unpackW_result ..) fun _ => ?_
    split
    · exact sends _
    · rfl
  · refine twin_bind (unpackW_result ..) fun _ => ?_
    split
    · split
      · exact twin_ite (fun _ => rfl) fun _ => sends _
      · rfl
    · rfl
  · refine twin_bind (unpackW_result ..) fun _ => ?_
    split
    · exact twin_ite (fun _ => rfl) fun _ => sends _
    · rfl
  all_goals first | rfl | (simp only [discard,Functor.discard]; exact twin_drop (unpackW_result ..))

private theorem keyboardEventW_result (o : Output lim) (c : Client.State lim) (lookup : Lookup)
    (f : Frame) (payload : Option ByteArray) (now : Nat) :
    (keyboardEventW o c lookup f payload now).result = keyboardEvent o c lookup f payload now := by
  unfold keyboardEventW keyboardEvent
  dsimp only
  split
  · refine twin_bind (keymapHeaderW_result ..) fun _ => ?_
    split
    · refine twin_ite (fun _ => rfl) fun _ => ?_
      split
      · rw [result_bind,XkbKeymap.Work.decodeW_result]
        cases XkbKeymap.decode lim _ <;> rfl
      · rfl
    · rfl
  · refine twin_bind (unpackW_result ..) fun _ => ?_
    split
    · refine twin_bind (keysW_result ..) fun _ => ?_
      rw [result_bind,targetW_result,go]
      split
      · exact twin_ite (fun _ => rfl) fun _ => rfl
      · rfl
    · rfl
  · refine twin_bind (unpackW_result ..) fun _ => ?_
    split
    · split
      · exact blurW_result ..
      · rfl
    · rfl
  · refine twin_bind (unpackW_result ..) fun _ => ?_
    split
    · split
      · refine twin_tick (twin_ite (fun _ => rfl) fun _ => ?_)
        repeat' first
          | exact strikeW_result ..
          | rfl
          | refine twin_ite (fun _ => ?_) fun _ => ?_
          | refine twin_bind rfl fun _ => ?_
          | refine twin_tick ?_
          | split
      · rfl
    · rfl
  · exact twin_bind (unpackW_result ..) fun _ => by split <;> rfl
  · refine twin_bind (unpackW_result ..) fun _ => ?_
    split
    · exact twin_ite (fun _ => rfl) fun _ => rfl
    · rfl
  · rfl

private theorem dispatchW_result (s : State) (c : Client.State lim) (lookup : Lookup) (f : Frame)
    (keymap : Option ByteArray) (now : Nat) :
    (dispatchW s c lookup f keymap now).result = s.dispatch c lookup f keymap now := by
  unfold dispatchW State.dispatch
  refine twin_bind rfl fun _ => twin_bind (beginStepW_result ..) fun o => twin_tick ?_
  dsimp only
  repeat' first
    | exact twin_throw
    | exact twin_bind (keyboardEventW_result ..) fun _ => rfl
    | exact twin_bind (pointerEventW_result ..) fun _ => rfl
    | exact twin_bind (capabilitiesW_result ..) fun _ => rfl
    | refine twin_ite (fun _ => ?_) fun _ => ?_
    | rfl
    | (simp only [discard,Functor.discard]; exact twin_drop (unpackW_result ..))
    | refine twin_bind (unpackW_result ..) fun _ => ?_
    | rw [result_bind,Registry.State.resolveW_result,go]
    | split

/-- The counted text gives what `State.receive` gives, also the error. -/
theorem receiveW_result (s : State) (c : Client.State lim) (lookup : Lookup) (f : Frame)
    (keymap : Option ByteArray) (now : Nat) :
    (receiveW s c lookup f keymap now).result = s.receive c lookup f keymap now :=
  twin_bind (dispatchW_result ..) fun _ => by rw [result_bind,stampW_result]; rfl

/-! ### Bounds -/

-- At most `H` buttons are held, and `check` adds up at most `L`.
private def Fits (H L : Nat) (o : Output lim) : Prop := o.state.stream.held.length ≤ H ∧ load o ≤ L

private theorem Fits.push {H L : Nat} {o t : Output lim} {b : ByteArray} (h : Fits H L o)
    (a : t.state.stream = o.state.stream) (r : t.requests = o.requests.push b) (d : t.deliveries = o.deliveries) :
    Fits H (L + 1) t := by
  unfold Fits load at *
  rw [a,r,d,Array.size_push]; omega

private theorem Fits.same {H L : Nat} {o t : Output lim} (h : Fits H L o)
    (a : t.state.stream = o.state.stream) (r : t.requests = o.requests) (d : t.deliveries = o.deliveries) :
    Fits H L t := by
  unfold Fits load at *
  rw [a,r,d]; exact h

private theorem send_requests (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent) (rep : Bool) :
    (o.send h raw rep).requests = o.requests := by
  simp only [Output.send,Id.run,pure]
  split <;> split <;> rfl

private theorem send_held (o : Output lim) (h : Handle "wl_surface") (raw : List RawEvent) (rep : Bool) :
    (o.send h raw rep).state.stream.held.length ≤ o.state.stream.held.length + raw.length := by
  have grown := (Validator.run_size lim raw o.state.stream).2
  by_cases over : (o.state.hover == some h) = true
  all_goals
    simp only [Output.send,Id.run,pure,over,ite_true,ite_false,Bool.false_eq_true]
    split <;> first | exact grown | exact Nat.le_add_right ..

-- A list of at most two inputs.
private theorem sendW_pays {H L : Nat} {o : Output lim} (fits : Fits H L o) (h : Handle "wl_surface")
    {raw : List RawEvent} (few : raw.length ≤ 2) (rep : Bool) :
    Pays (sendW o h raw rep) (24 * H + 160) (Fits (H + 2) (L + 2 * H + 11)) (fun _ => 0) := by
  have start : (if o.state.hover == some h then o.state.stream else {}).held.length ≤ H := by
    split
    · exact fits.1
    · exact Nat.zero_le _
  have start' : (if o.state.hover = some h then o.state.stream else {}).held.length ≤ H := by
    split
    · exact fits.1
    · exact Nat.zero_le _
  have events (s : Validator.State) (small : s.held.length ≤ H) : (Validator.run lim s raw).events.length ≤ 2 * H + 10 := by
    refine Nat.le_trans (Validator.run_size lim raw s).1 (Nat.le_trans (Nat.mul_le_mul few
      (show _ ≤ H + 5 by omega)) (by omega))
  refine Pays.of ?_ fun t ok => ?_
  · have cost := Validator.runW_cost lim (if o.state.hover == some h then o.state.stream else {}) raw
    have more := Nat.le_trans cost (Nat.add_le_add_right (Nat.mul_le_mul few
      (show _ ≤ 10 * (H + 2) + 40 by omega)) 1)
    have := events _ start
    change (Validator.runW lim (if o.state.hover == some h then o.state.stream else {}) raw).2 +
      2 * (Validator.runW lim (if o.state.hover == some h then o.state.stream else {}) raw).1.events.length + 16 ≤ _
    rw [Validator.runW_result]
    omega
  · cases ok
    refine ⟨Nat.le_trans (send_held ..) (Nat.add_le_add fits.1 few),?_⟩
    have old := fits.2
    unfold load at old ⊢
    rw [send_requests]
    rcases send_eq o h raw rep with e | ⟨d,e,_,_,has⟩
    · rw [e]; omega
    · have := events _ start'
      have := List.length_filter_le (fun e : Event => !rep || e.synthetic)
        (Validator.run lim (if o.state.hover = some h then o.state.stream else {}) raw).events
      rw [← has] at this
      rw [e]
      simp only [Array.toList_push,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil]
      omega

private theorem blurW_pays {H L : Nat} {o : Output lim} (fits : Fits H L o) :
    Pays (blurW o) (24 * H + 168) (Fits (H + 2) (L + 2 * H + 11)) (fun _ => 0) := by
  unfold blurW
  refine Pays.charge (m := 24 * H + 160) ?_ (by omega)
  split
  · exact Pays.within (Pays.seq 0 (sendW_pays fits _ (by decide) _) fun _ _ g =>
      Pays.pure (g.same rfl rfl rfl) (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g
  · exact Pays.pure ⟨by have := fits.1; omega,by have := fits.2; omega⟩ (Nat.zero_le _)

private theorem departW_pays {H L : Nat} {o : Output lim} (fits : Fits H L o) (lost : Bool) :
    Pays (departW o lost) (24 * H + 168) (Fits (H + 2) (L + 2 * H + 11)) (fun _ => 0) := by
  unfold departW
  refine Pays.charge (m := 24 * H + 160) ?_ (by omega)
  have gone {t : Output lim} (g : Fits (H + 2) (L + 2 * H + 11) t) :
      Fits (H + 2) (L + 2 * H + 11) {t with state := t.state.depart,crossing := .leave} := ⟨Nat.zero_le _,g.2⟩
  split
  · refine Pays.ite (fun _ => ?_) fun _ => ?_
    · exact Pays.within (Pays.seq 0 (sendW_pays fits _ (by decide) _) fun _ _ g =>
        Pays.pure (gone g) (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g
    · exact Pays.within (Pays.seq 0 (sendW_pays fits _ (by simp) _) fun _ _ g =>
        Pays.pure (gone g) (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g
  · exact Pays.pure ⟨by have := fits.1; omega,by have := fits.2; omega⟩ (Nat.zero_le _)

private theorem lump_pays {α : Type} {n : Nat} {x : Result α} : Pays (lump n x) n (fun _ => True) (fun _ => 0) :=
  Pays.of (Nat.le_refl _) fun _ _ => trivial

private theorem child_pays (c : Client.State lim) (r : Registry.State lim) {iface name : String} (h : Handle iface)
    (v : UInt32) (a : iface.utf8ByteSize ≤ 12) (b : name.length ≤ 12) :
    Pays (r.childW h name v) c.price (fun _ => True) (fun _ => 0) :=
  Pays.of (c.price_objects r h v a b).1 fun _ _ => trivial

private theorem retire_pays (c : Client.State lim) (r : Registry.State lim) {iface : String} (h : Handle iface)
    (a : iface.utf8ByteSize ≤ 12) : Pays (r.retireW h) c.price (fun _ => True) (fun _ => 0) :=
  Pays.of (c.price_objects r (name := "") h 0 a (by decide)).2 fun _ _ => trivial

private theorem price_some (c : Client.State lim) : 100 ≤ c.price := by unfold Client.State.price; omega

private theorem resolve_pays (c : Client.State lim) (r : Registry.State lim) {iface : String} (h : Handle iface)
    (a : iface.utf8ByteSize ≤ 12) : Pays (r.resolveW h) c.price (fun _ => True) (fun _ => 0) :=
  Pays.of (by have := r.resolveW_cost h; unfold Client.State.price; omega) fun _ _ => trivial

private theorem unpack_pays {e : Endian} {s : Schema} {f : Frame} (few : s.types.length ≤ 5) :
    Pays (unpackW lim e s f) (argsCost f) (fun _ => True) (fun _ => 0) :=
  Pays.of (argsCost_le lim e s f few) fun _ _ => trivial

private theorem target_pays (c : Client.State lim) (lookup : Lookup) (id : UInt32) :
    Pays (targetW c lookup id) (2 * c.price) (fun _ => True) (fun _ => 0) := by
  have := price_some c
  unfold targetW
  refine Pays.charge (m := c.price) ?_ (by omega)
  split
  · exact Pays.within (Pays.seq 0 (Pays.of (good := fun _ => True) (c.presentableW_cost _) fun _ _ => trivial)
      fun _ _ _ => Pays.pure trivial (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g
  · exact Pays.pure trivial (Nat.zero_le _)

private theorem lost_pays (c : Client.State lim) (h : Option (Handle "wl_surface")) :
    Pays (lostW c h) c.price (fun _ => True) (fun _ => 0) := by
  unfold lostW
  split
  · exact Pays.within (Pays.seq 0 (Pays.of (good := fun _ => True) (c.presentableW_cost _) fun _ _ => trivial)
      fun _ _ _ => Pays.pure trivial (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g
  · exact Pays.pure trivial (Nat.zero_le _)

private theorem beginStepW_cost (s : State) (c : Client.State lim) :
    (beginStepW s c).cost ≤ 3 * c.price + 16 := by
  suffices Pays (beginStepW s c) (c.price + (2 * c.price + 16)) (fun _ => True) (fun _ => 0) from
    Nat.le_trans this.1 (by omega)
  unfold beginStepW
  refine Pays.seq _ (resolve_pays c _ _ (by decide)) fun _ _ _ => Pays.charge (m := c.price + c.price) ?_ (by omega)
  refine Pays.ite (fun _ => Pays.fail) fun _ => Pays.seq _ (lost_pays c _) fun _ _ _ => ?_
  split <;> exact Pays.within (Pays.seq 0 (lost_pays c _) fun _ _ _ => by
    split <;> exact Pays.pure trivial (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g

private theorem stampW_cost (s : State) (r : Registry.State lim) (f : Frame) :
    (s.stampW r f).cost ≤ argsCost f + 8 := by
  suffices Pays (s.stampW r f) (argsCost f + 8) (fun _ => True) (fun _ => 0) from this.1
  have one {ts : List ArgType} {x : Result (Option UInt32)} (few : ts.length ≤ 5) :
      Pays (lump (unpackW lim r.endian ⟨f.objectId,f.opcode,ts⟩ f).cost x) (argsCost f) (fun _ => True) fun _ => 0 :=
    Pays.of (argsCost_le lim _ ⟨f.objectId,f.opcode,ts⟩ f few) fun _ _ => trivial
  have none_ : Pays (pure none : Count (Option UInt32)) (argsCost f) (fun _ => True) fun _ => 0 :=
    Pays.pure trivial (Nat.zero_le _)
  unfold State.stampW
  refine Pays.charge (m := argsCost f) ?_ (by omega)
  dsimp only
  refine Pays.ite (fun _ => ?_) fun _ => Pays.ite (fun _ => one (by simp)) fun _ => none_
  split
  · exact one (by simp)
  · exact one (by simp)
  · exact none_

private theorem keymapHeaderW_cost (e : Endian) (id : UInt32) (f : Frame) :
    (keymapHeaderW lim e id f).cost ≤ argsCost f + 8 := by
  suffices Pays (keymapHeaderW lim e id f) (argsCost f + 8) (fun _ => True) (fun _ => 0) from this.1
  unfold keymapHeaderW
  refine Pays.seq 8 (unpack_pays (by simp)) fun _ _ _ => ?_
  split
  · exact Pays.charge (m := 0) (Pays.within (Pays.seq 0 (n := 0) lump_pays fun _ _ _ =>
      Pays.ite (fun _ => Pays.throw) fun _ => Pays.pure trivial (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g) (Nat.le_refl _)
  · exact Pays.throw

private theorem pointersW_pays (c : Client.State lim) {H L : Nat} {o : Output lim} (fits : Fits H L o) (mask : UInt32) :
    Pays (pointersW o mask) (c.price + 24 * H + 440) (Fits (H + 2) (L + 2 * H + 12)) (fun _ => 0) := by
  have wide {t : Output lim} (g : Fits H (L + 1) t) : Fits (H + 2) (L + 2 * H + 12) t :=
    ⟨by have := g.1; omega,by have := g.2; omega⟩
  have still : Fits H (L + 1) o := ⟨fits.1,Nat.le_succ_of_le fits.2⟩
  unfold pointersW
  refine Pays.charge (m := c.price + 24 * H + 432) ?_ (by omega)
  refine Pays.ite (fun _ => Pays.ite (fun _ => ?_) fun _ => ?_) fun _ => ?_
  · exact Pays.within (Pays.seq 256 (child_pays c _ _ _ (by decide) (by decide)) fun _ _ _ => Pays.within (Pays.seq 0 lump_pays fun _ _ _ =>
      Pays.pure (wide (fits.push rfl rfl rfl)) (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g) (by omega) fun _ g => g
  · exact Pays.pure (wide still) (Nat.zero_le _)
  · split
    · refine Pays.within (Pays.seq (256 + c.price) (departW_pays fits true) fun _ _ g => Pays.seq c.price lump_pays
        fun _ _ _ => Pays.within (Pays.seq 0 (retire_pays c _ _ (by decide)) fun _ _ _ =>
          Pays.pure (g.push rfl rfl rfl) (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g) (by omega) fun _ g => g
    · exact Pays.pure (wide still) (Nat.zero_le _)

private theorem keyboardsW_pays (c : Client.State lim) {H L : Nat} {o : Output lim} (fits : Fits H L o) (mask : UInt32) :
    Pays (keyboardsW o mask) (c.price + 24 * H + 440) (Fits (H + 2) (L + 2 * H + 12)) (fun _ => 0) := by
  have wide {t : Output lim} (g : Fits H (L + 1) t) : Fits (H + 2) (L + 2 * H + 12) t :=
    ⟨by have := g.1; omega,by have := g.2; omega⟩
  have still : Fits H (L + 1) o := ⟨fits.1,Nat.le_succ_of_le fits.2⟩
  unfold keyboardsW
  refine Pays.charge (m := c.price + 24 * H + 432) ?_ (by omega)
  refine Pays.ite (fun _ => Pays.ite (fun _ => ?_) fun _ => ?_) fun _ => ?_
  · exact Pays.within (Pays.seq 256 (child_pays c _ _ _ (by decide) (by decide)) fun _ _ _ => Pays.within (Pays.seq 0 lump_pays fun _ _ _ =>
      Pays.pure (wide (fits.push rfl rfl rfl)) (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g) (by omega) fun _ g => g
  · exact Pays.pure (wide still) (Nat.zero_le _)
  · split
    · refine Pays.within (Pays.seq (256 + c.price) (blurW_pays fits) fun _ _ g => Pays.seq c.price lump_pays
        fun _ _ _ => Pays.within (Pays.seq 0 (retire_pays c _ _ (by decide)) fun _ _ _ =>
          Pays.pure (g.push rfl rfl rfl) (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g) (by omega) fun _ g => g
    · exact Pays.pure (wide still) (Nat.zero_le _)

private theorem capabilitiesW_pays (c : Client.State lim) {H : Nat} {o : Output lim} (fits : Fits H 0 o) (mask : UInt32) :
    Pays (capabilitiesW o mask) (2 * c.price + 48 * H + 928) (fun t => load t ≤ 4 * H + 28) (fun _ => 0) := by
  unfold capabilitiesW
  exact Pays.within (Pays.seq (c.price + 24 * (H + 2) + 440) (pointersW_pays c fits mask) fun _ _ g =>
    keyboardsW_pays c g mask) (by omega) fun _ g => by have := g.2; omega

private theorem pointerEventW_pays {H : Nat} {o : Output lim} (fits : Fits H 0 o)
    (c : Client.State lim) (lookup : Lookup) (f : Frame) :
    Pays (pointerEventW o c lookup f) (argsCost f + 2 * c.price + 24 * H + 168)
      (fun t => load t ≤ 4 * H + 28) (fun _ => 0) := by
  have small {t : Output lim} (g : Fits (H + 2) (0 + 2 * H + 11) t) : load t ≤ 4 * H + 28 := by
    have := g.2; omega
  have none_ : load o ≤ 4 * H + 28 := by have := fits.2; omega
  have rest {x : Count (Output lim)} {n : Nat} (h : Pays x n (Fits (H + 2) (0 + 2 * H + 11)) fun _ => 0)
      (less : n ≤ 24 * H + 168) : Pays x (2 * c.price + 24 * H + 168) (fun t => load t ≤ 4 * H + 28) fun _ => 0 :=
    Pays.within h (by omega) fun _ => small
  have sends (raw : Handle "wl_surface" → List RawEvent) (few : ∀ h, (raw h).length ≤ 2) :
      Pays (match o.state.hover with
        | none => pure o
        | some h => sendW o h (raw h) : Count (Output lim)) (2 * c.price + 24 * H + 168)
        (fun t => load t ≤ 4 * H + 28) fun _ => 0 := by
    split
    · exact Pays.pure none_ (Nat.zero_le _)
    · exact rest (sendW_pays fits _ (few _) _) (by omega)
  have pair (a b : RawEvent) (p : Bool) : (if p then [b] else [a,b]).length ≤ 2 := by
    cases p <;> simp
  have last {ts : List ArgType} (few : ts.length ≤ 5) : Pays (unpackW lim o.registry.endian ⟨f.objectId,f.opcode,ts⟩ f >>= fun _ => pure o)
      (argsCost f + 2 * c.price + 24 * H + 168) (fun t => load t ≤ 4 * H + 28) fun _ => 0 :=
    Pays.within (Pays.seq 0 (unpack_pays few) fun _ _ _ => Pays.pure none_ (Nat.le_refl _)) (by omega) fun _ g => g
  have args {β : Type} {ts : List ArgType} {k : List Arg → Count β} {good : β → Prop}
      (few : ts.length ≤ 5) (h : ∀ a, Pays (k a) (2 * c.price + 24 * H + 168) good fun _ => 0) :
      Pays (unpackW lim o.registry.endian ⟨f.objectId,f.opcode,ts⟩ f >>= k)
        (argsCost f + 2 * c.price + 24 * H + 168) good fun _ => 0 :=
    Pays.within (Pays.seq _ (unpack_pays few) fun a _ _ => h a) (by omega) fun _ g => g
  unfold pointerEventW
  dsimp only
  split
  · refine args (by simp) fun _ => ?_
    split
    · refine Pays.within (Pays.seq (24 * H + 168) (target_pays c _ _) fun _ _ _ => ?_) (by omega) fun _ g => g
      split
      · refine Pays.ite (fun _ => Pays.fail) fun _ => ?_
        refine Pays.within (sendW_pays (H := H) (L := 0) ?_ _ (by simp) _) (by omega) fun _ => small
        exact fits
      · exact Pays.pure none_ (Nat.zero_le _)
    · exact Pays.throw
  · refine args (by simp) fun _ => ?_
    split
    · exact Pays.ite (fun _ => rest (departW_pays fits _) (Nat.le_refl _)) fun _ => Pays.pure none_ (Nat.zero_le _)
    · exact Pays.throw
  · refine args (by simp) fun _ => ?_
    split
    · exact sends _ fun _ => pair ..
    · exact Pays.throw
  · refine args (by simp) fun _ => ?_
    split
    · split
      · exact Pays.ite (fun _ => Pays.pure none_ (Nat.zero_le _)) fun _ => sends _ fun _ => pair ..
      · exact Pays.pure none_ (Nat.zero_le _)
    · exact Pays.throw
  · refine args (by simp) fun _ => ?_
    split
    · exact Pays.ite (fun _ => Pays.pure none_ (Nat.zero_le _)) fun _ => sends _ fun _ => pair ..
    · exact Pays.throw
  · exact last (by simp)
  · exact last (by simp)
  · exact last (by simp)
  · exact last (by simp)
  · exact Pays.pure none_ (Nat.zero_le _)

-- The array of a keyboard-enter event is a part of the body.
private theorem snapshot_small {e : Endian} {i : UInt32} {o : UInt16} {f : Frame} {s d : UInt32} {b : ByteArray}
    (ok : Arguments.unpack lim e ⟨i,o,[.uint,.object false,.array]⟩ f = .ok [.uint s,.object d,.array b]) :
    b.size ≤ f.body.size := by
  obtain ⟨_,_,_,_,_,_,_,r,ok,_⟩ := Arguments.unpack_ok ok
  replace ok : (if _ then _ else _) = Except.ok _ := ok
  split at ok
  · cases ok
  obtain ⟨⟨slot,args,last⟩,ok,fin⟩ := bind_ok ok
  simp only [List.forIn_cons,List.forIn_nil] at ok
  obtain ⟨x1,ok1,ok⟩ := bind_ok ok
  obtain ⟨⟨y1,r1⟩,one1,ok1⟩ := bind_ok ok1
  cases ok1
  obtain ⟨⟨w1,q1⟩,read1,one1⟩ := bind_ok one1
  cases one1
  obtain ⟨x2,ok2,ok⟩ := bind_ok ok
  obtain ⟨⟨y2,r2⟩,one2,ok2⟩ := bind_ok ok2
  cases ok2
  obtain ⟨_,word,one2⟩ := bind_ok one2
  cases one2
  obtain ⟨⟨w2,q2⟩,read2,zero⟩ := bind_ok word
  replace zero : (if _ then _ else _) = Except.ok _ := zero
  split at zero
  · cases zero
  cases zero
  obtain ⟨x3,ok3,ok⟩ := bind_ok ok
  obtain ⟨⟨y3,r3⟩,one3,ok3⟩ := bind_ok ok3
  cases ok3
  cases ok
  obtain ⟨⟨w3,q3⟩,read3,one3⟩ := bind_ok one3
  obtain ⟨_,array,one3⟩ := bind_ok one3
  cases one3
  obtain ⟨⟨a,q4⟩,got,one3⟩ := bind_ok array
  obtain ⟨_,_,one3⟩ := bind_ok one3
  cases one3
  cases fin
  have a := (read32_step read1).remaining
  have b := (read32_step read2).remaining
  have c := (read32_step read3).remaining
  have d := (Bytes.Reader.bytesN_step got).remaining
  rw [(Bytes.Reader.bytesN_ok got).1]
  simp only [Bytes.Reader.remaining,Bytes.Reader.ofBytes] at a b c d
  omega

private theorem keysW_pays (e : Endian) (bytes : ByteArray) {n : Nat}
    (cap : bytes.size / 4 ≤ lim.eventQueue → bytes.size / 4 ≤ n) : Pays (keysW lim e bytes)
    (n * (2 * n + 8) + 9) (fun held => held.size ≤ n) (fun _ => 0) := by
  unfold keysW
  refine Pays.charge (m := n * (2 * n + 8) + 1) ?_ (by omega)
  refine Pays.ite (fun _ => Pays.fail) fun _ => ?_
  refine Pays.within (Pays.seq (n * (2 * n + 8))
    (good := fun _ => bytes.size / 4 ≤ n) (Pays.of (Nat.le_refl 1) fun _ ok =>
      cap ((Limits.check_eq_ok_iff ..).mp ok)) fun _ _ few => ?_) (by omega) fun _ g => g
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  generalize count : List.range' 0 ((bytes.size / 4 - 0 + 1 - 1) / 1) 1 = xs
  have long : xs.length ≤ n := by rw [← count,List.length_range']; simpa using few
  refine Pays.within (Pays.seq 0 (Pays.mono (Pays.forIn
    (inv := fun l (s : Std.TreeMap UInt32 Unit × Bytes.Reader) => s.1.size + l.length ≤ n)
    (left := fun l _ => l.length * (2 * n + 8)) ?_ ?_) (Nat.le_refl _) (good' := fun s => s.1.size ≤ n)
      (left' := fun _ => 0) fun _ h => ⟨by simpa using h,by simp⟩) fun _ _ h => Pays.pure h (Nat.le_refl _)) ?_
      fun _ g => g
  · simpa using long
  · intro x l s inv
    simp only [List.length_cons] at inv ⊢
    have split : (l.length + 1) * (2 * n + 8) = _ := Nat.succ_mul ..
    rw [split]
    refine Pays.tick (by (try dsimp only); omega) ?_
    refine Pays.bind (good := fun _ => True) (left := fun _ => l.length * (2 * n + 8))
      ⟨by change 0 ≤ _; exact Nat.zero_le _,fun _ _ => ⟨trivial,by
        change 0 + l.length * (2 * n + 8) ≤ _; omega⟩⟩ fun a _ _ => ?_
    refine Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure ?_ (Nat.le_refl _)
    have := Std.TreeMap.size_insert_le (t := s.1) (k := a.1) (v := ())
    dsimp only
    omega
  · exact Nat.mul_le_mul_right _ long

private theorem strikeW_pays {H L : Nat} {o : Output lim} (fits : Fits H L o) (h : Handle "wl_surface")
    {raw : List RawEvent} (few : raw.length ≤ 2) :
    Pays (strikeW o h raw) (24 * H + 166) (Fits (H + 2) (L + 2 * H + 11)) (fun _ => 0) := by
  unfold strikeW
  refine Pays.within (Pays.seq (24 * H + 160) (Pays.mono (Pays.forIn (inv := fun _ _ => True)
    (left := fun l _ => 3 * l.length) trivial ?_) (show _ ≤ 6 by omega) (good' := fun _ => True)
      (left' := fun _ => 0) fun _ _ => ⟨trivial,by simp only [List.length_nil]; omega⟩)
        fun _ _ _ => sendW_pays fits _ few _) (by omega) fun _ g => g
  intro ev l _ _
  simp only [List.length_cons]
  refine Pays.tick (by (try dsimp only); omega) ?_
  split
  · refine Pays.bind (good := fun _ => True) (left := fun _ => 3 * l.length)
      ⟨by change 1 ≤ _; (try dsimp only); omega,fun _ _ => ⟨trivial,by change 1 + 3 * l.length ≤ _; (try dsimp only); omega⟩⟩ fun a _ _ => ?_
    exact Pays.pure trivial (Nat.le_refl _)
  · exact Pays.pure trivial (by (try dsimp only); omega)

/-- What the bytes of a keymap may cost. -/
def keymapCost (lim : Limits) : Option ByteArray → Nat
  | none => 0
  | some b => 115000 * min b.size (min lim.displayReply 262144) + 16000

/-- How many keys the keymap of the seat has. -/
def mapSize (s : State) : Nat := (s.keymap.map XkbKeymap.size).getD 0

/-- The largest number of keys that a snapshot in this frame can have. -/
def keysIn (lim : Limits) (f : Frame) : Nat := min (f.body.size / 4) lim.eventQueue

/-- What an event of the keyboard costs beside that of a pointer: the keys of a snapshot, the bytes of a
keymap, and the tables of the keys that are down and of the keymap. -/
def keysCost (lim : Limits) (s : State) (f : Frame) (payload : Option ByteArray) : Nat :=
  keysIn lim f * (2 * keysIn lim f + 8) + keymapCost lim payload + 2 * s.keysDown + 2 * mapSize s

private theorem keyboardEventW_pays {H : Nat} {o : Output lim} (fits : Fits H 0 o)
    (c : Client.State lim) (lookup : Lookup) (f : Frame) (payload : Option ByteArray) (now : Nat) :
    Pays (keyboardEventW o c lookup f payload now)
      (argsCost f + 2 * c.price + 24 * H + 400 + keysCost lim o.state f payload)
      (fun t => load t ≤ 4 * H + 28) (fun _ => 0) := by
  have small {t : Output lim} (g : Fits (H + 2) (0 + 2 * H + 11) t) : load t ≤ 4 * H + 28 := by
    have := g.2; omega
  have none_ : load o ≤ 4 * H + 28 := by have := fits.2; omega
  have none' {t : Output lim} (r : t.requests = o.requests) (d : t.deliveries = o.deliveries) :
      load t ≤ 4 * H + 28 := by unfold load at *; rw [r,d]; exact none_
  have args {β : Type} {ts : List ArgType} {k : List Arg → Count β} {good : β → Prop}
      (few : ts.length ≤ 5) (h : ∀ a, Arguments.unpack lim o.registry.endian ⟨f.objectId,f.opcode,ts⟩ f = .ok a → Pays (k a) (2 * c.price + 24 * H + 392 + keysCost lim o.state f payload) good fun _ => 0) :
      Pays (unpackW lim o.registry.endian ⟨f.objectId,f.opcode,ts⟩ f >>= k)
        (argsCost f + 2 * c.price + 24 * H + 400 + keysCost lim o.state f payload) good fun _ => 0 :=
    Pays.within (Pays.seq _ (unpack_pays few) fun a ok _ => h a (by rw [← unpackW_result]; exact ok)) (by omega) fun _ g => g
  unfold keyboardEventW
  dsimp only
  split
  · refine Pays.within (Pays.seq (2 * c.price + 24 * H + 392 + keysCost lim o.state f payload)
      (n := argsCost f + 8) (good := fun _ => True) (Pays.of (keymapHeaderW_cost ..) fun _ _ => trivial) fun _ _ _ => ?_) (by omega) fun _ g => g
    split
    · rename_i b
      refine Pays.ite (fun _ => Pays.fail) fun _ => Pays.ite (fun _ => ?_) fun _ => ?_
      · refine Pays.within (Pays.seq 0 (good := fun _ => True) (Pays.of (XkbKeymap.Work.decodeW_bound lim b)
          fun _ _ => trivial) fun _ _ _ => Pays.pure (none' rfl rfl) (Nat.le_refl _)) ?_ fun _ g => g
        unfold keysCost keymapCost; dsimp only; omega
      · exact Pays.pure (none' rfl rfl) (Nat.zero_le _)
    · exact Pays.throw
  · refine args (by simp) fun _ read => ?_
    split
    · refine Pays.within (Pays.seq (2 * c.price + 24 * H + 160) (keysW_pays (n := keysIn lim f) _ _ fun few => ?_) fun _ _ _ => ?_)
        (by unfold keysCost; omega) fun _ g => g
      · have := snapshot_small read
        unfold keysIn; omega
      refine Pays.within (Pays.seq (24 * H + 160) (target_pays c _ _) fun _ _ _ => ?_) (by omega) fun _ g => g
      split
      · refine Pays.ite (fun _ => Pays.fail) fun _ => ?_
        refine Pays.within (sendW_pays (H := H) (L := 0) ?_ _ (by decide) _) (Nat.le_refl _) fun _ => small
        exact fits
      · exact Pays.pure none_ (Nat.zero_le _)
    · exact Pays.throw
  · refine args (by simp) fun _ read => ?_
    split
    · exact Pays.ite (fun _ => Pays.within (blurW_pays fits) (by omega) fun _ => small)
        fun _ => Pays.pure none_ (Nat.zero_le _)
    · exact Pays.throw
  · refine args (by simp) fun _ read => ?_
    split
    · split
      · have cost : keysCost lim o.state f payload =
            keysIn lim f * (2 * keysIn lim f + 8) + keymapCost lim payload + 2 * o.state.held.size +
              2 * mapSize o.state := rfl
        refine Pays.charge (m := 24 * H + 390 + o.state.held.size + 2 * mapSize o.state) ?_ (by omega)
        refine Pays.ite (fun _ => Pays.pure none_ (Nat.zero_le _)) fun _ => ?_
        have rest (t : Output lim) (same : Fits H 0 t) (raw : XkbKeymap → List RawEvent)
            (few : ∀ map, (raw map).length ≤ 2) (h : Handle "wl_surface") :
            Pays (tick (o.state.held.size + mapSize o.state + 16) >>= fun _ => match o.state.keymap with
              | some map => tick (map.size + 128) >>= fun _ => strikeW t h (raw map)
              | _ => pure t : Count (Output lim)) (24 * H + 380 + o.state.held.size + 2 * mapSize o.state)
              (fun t => load t ≤ 4 * H + 28) fun _ => 0 := by
          refine Pays.charge (m := 24 * H + 364 + mapSize o.state) ?_ (by omega)
          cases has : o.state.keymap with
          | none => exact Pays.pure (by have := same.2; omega) (Nat.zero_le _)
          | some map =>
            have big : mapSize o.state = map.size := by unfold mapSize; rw [has]; rfl
            exact Pays.charge (Pays.within (strikeW_pays same h (few map)) (Nat.le_refl _) fun _ => small) (by omega)
        have events (map : XkbKeymap) (code : UInt32) (down : Bool) := events_short map o.state.modifiers code down false
        refine Pays.ite (fun _ => ?_) fun _ => ?_
        · refine Pays.within (Pays.seq _ (lump_pays (n := 1)) fun _ _ _ =>
            rest _ ?_ (fun map => map.events o.state.modifiers _ _) (fun map => events map _ _) _) (by omega) fun _ g => g
          exact fits
        · refine Pays.within (rest _ ?_ (fun map => map.events o.state.modifiers _ _) (fun map => events map _ _) _)
            (by omega) fun _ g => g
          exact fits
      · exact Pays.pure none_ (Nat.zero_le _)
    · exact Pays.throw
  · refine args (by simp) fun _ read => ?_
    split
    · exact Pays.pure (none' rfl rfl) (Nat.zero_le _)
    · exact Pays.throw
  · refine args (by simp) fun _ read => ?_
    split
    · exact Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure (none' rfl rfl) (Nat.zero_le _)
    · exact Pays.throw
  · exact Pays.pure none_ (Nat.zero_le _)

-- The state in which a frame begins has no more in it.
private theorem begun_less (s : State) (c : Client.State lim) :
    (s.begun c).stream.held.length ≤ s.stream.held.length ∧ (s.begun c).keysDown ≤ s.keysDown ∧
      mapSize (s.begun c) = mapSize s := by
  unfold State.begun
  dsimp only
  split <;> split
  all_goals simp [State.depart,State.blur,State.keysDown,mapSize]

private theorem dispatchW_pays (s : State) (c : Client.State lim) (lookup : Lookup) (f : Frame)
    (payload : Option ByteArray) (now : Nat) : Pays (dispatchW s c lookup f payload now)
      (argsCost f + 6 * c.price + 80 * s.stream.held.length + 1160 + keysCost lim s f payload)
      (fun _ => True) (fun _ => 0) := by
  unfold dispatchW
  generalize big : s.stream.held.length = H
  refine Pays.within (Pays.seq (argsCost f + 6 * c.price + 80 * H + 1150 + keysCost lim s f payload)
    (lump_pays (n := 8)) fun _ _ _ => ?_) (by omega) fun _ g => g
  refine Pays.within (Pays.seq (argsCost f + 3 * c.price + 80 * H + 1130 + keysCost lim s f payload)
    (good := fun o : Output lim => Fits H 0 o ∧ keysCost lim o.state f payload ≤ keysCost lim s f payload)
    (Pays.of (beginStepW_cost s c) fun o ok => ?_) fun o _ begun => ?_) (by omega) fun _ g => g
  · rw [beginStepW_result] at ok
    obtain ⟨_,same,_,q,d⟩ := beginStep_begun ok
    obtain ⟨a,b,m⟩ := begun_less s c
    rw [← same] at a b m
    refine ⟨⟨by omega,by unfold load; rw [q,d]; exact Nat.le_refl 0⟩,?_⟩
    unfold keysCost; omega
  obtain ⟨fits,less⟩ := begun
  refine Pays.charge (m := c.price + (argsCost f + 2 * c.price + 80 * H + 1110 + keysCost lim s f payload)) ?_ (by omega)
  have check {x : Count (Output lim)} {n : Nat} (h : Pays x n (fun t => load t ≤ 4 * H + 28) fun _ => 0)
      (small : n ≤ argsCost f + 2 * c.price + 48 * H + 928 + keysCost lim s f payload) :
      Pays (x >>= fun t => checkW t) (argsCost f + 2 * c.price + 80 * H + 1110 + keysCost lim s f payload)
        (fun _ => True) fun _ => 0 :=
    Pays.within (Pays.seq (16 * H + 120) h fun t _ g => Pays.within lump_pays (by omega) fun _ g => g) (by omega)
      fun _ g => g
  have key := check (keyboardEventW_pays fits c lookup f payload now) (by omega)
  have point := check (pointerEventW_pays fits c lookup f) (by omega)
  dsimp only
  repeat' first
    | exact Pays.fail
    | exact Pays.throw
    | (refine Pays.seq _ (resolve_pays c _ _ (by decide)) fun _ _ _ => ?_)
    | exact key
    | exact point
    | exact Pays.pure trivial (Nat.zero_le _)
    | refine Pays.ite (fun _ => ?_) fun _ => ?_
    | (refine Pays.within (Pays.seq (2 * c.price + 80 * H + 1110) (unpack_pays (by simp)) fun _ _ _ => ?_)
        (by omega) fun _ g => g)
    | (refine Pays.within (Pays.seq (16 * H + 120) (capabilitiesW_pays c fits _) fun t _ g =>
        Pays.within lump_pays (by omega) fun _ g => g) (by omega) fun _ g => g)
    | split

/-- The charge for every frame, whether it is accepted or refused. -/
theorem receiveW_cost (s : State) (c : Client.State lim) (lookup : Lookup) (f : Frame)
    (payload : Option ByteArray) (now : Nat) : (receiveW s c lookup f payload now).cost ≤
      6 * f.body.size + 6 * c.price + 80 * s.stream.held.length + 1500 + keysCost lim s f payload := by
  have cost : argsCost f = 3 * f.body.size + 69 := rfl
  suffices Pays (receiveW s c lookup f payload now) (argsCost f + 6 * c.price + 80 * s.stream.held.length +
      1160 + keysCost lim s f payload + (argsCost f + 8)) (fun _ => True) (fun _ => 0) from
    Nat.le_trans this.1 (by omega)
  unfold receiveW
  exact Pays.seq (argsCost f + 8) (dispatchW_pays s c lookup f payload now) fun _ _ _ =>
    Pays.within (Pays.seq 0 (Pays.of (good := fun _ => True) (stampW_cost ..) fun _ _ => trivial) fun _ _ _ =>
      Pays.pure trivial (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g

/-- A frame with a header that is not allowed is refused at once, whatever its size. -/
theorem receiveW_early {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {payload : Option ByteArray} {now : Nat} (bad : ¬ f.header.Valid lim) :
    (receiveW s c lookup f payload now).cost ≤ 8 := by
  unfold receiveW dispatchW
  cases h : f.header.check lim 0 with
  | ok => exact absurd ((Frame.Header.check_iff ..).mp h) bad
  | error => exact Nat.le_refl _

private theorem keys_size {e : Endian} {bytes : ByteArray} {held : Std.TreeMap UInt32 Unit}
    (ok : keys lim e bytes = .ok held) : held.size ≤ lim.eventQueue :=
  ((keysW_pays e bytes (n := lim.eventQueue) id).2 held (by rw [keysW_result]; exact ok)).1

end Work

/-- What a seat holds is within the limits: no button twice, no more keys than `eventQueue`, and a keymap that
was read. -/
def State.Small (lim : Limits) (s : State) : Prop :=
  s.stream.held.Nodup ∧ s.keysDown ≤ lim.eventQueue ∧
    ∀ map, s.keymap = some map → map.size ≤ 4096 ∧ map.cells ≤ 32768

private theorem send_small {o : Output lim} (h : o.state.Small lim) (w : Handle "wl_surface")
    (raw : List RawEvent) (rep : Bool) : (o.send w raw rep).state.Small lim := by
  have kept := (Validator.run_valid lim o.state.stream raw).unique h.1
  by_cases over : (o.state.hover == some w) = true
  all_goals
    simp only [Output.send,Id.run,pure,over,ite_true,ite_false,Bool.false_eq_true]
    split <;> first | exact h | exact ⟨kept,h.2⟩

private theorem State.Small.blurred {s : State} (h : s.Small lim) : s.blur.Small lim :=
  ⟨h.1,by change (∅ : Std.TreeMap UInt32 Unit).size ≤ _; simp,h.2.2⟩

private theorem State.Small.departed {s : State} (h : s.Small lim) : s.depart.Small lim := ⟨List.nodup_nil,h.2⟩

private theorem blur_small {o : Output lim} (h : o.state.Small lim) : o.blur.state.Small lim := by
  simp only [Output.blur,Id.run,pure]
  split
  · exact (send_small h _ _ _).blurred
  · exact h

private theorem depart_small {o : Output lim} (h : o.state.Small lim) (lost : Bool) :
    (o.depart lost).state.Small lim := by
  simp only [Output.depart,Id.run,pure]
  split
  · split <;> exact (send_small h _ _ _).departed
  · exact h

private theorem begun_small {s : State} (c : Client.State lim) (h : s.Small lim) : (s.begun c).Small lim := by
  unfold State.begun
  dsimp only
  repeat' split
  all_goals first | exact h | exact h.departed | exact h.blurred | exact h.departed.blurred

private theorem capabilities_small {o x : Output lim} {mask : UInt32} (h : o.state.Small lim)
    (ok : capabilities o mask = .ok x) : x.state.Small lim := by
  have off {o : Output lim} (h : o.state.Small lim) :
      (State.mk o.state.blur.global o.state.blur.seat o.state.blur.pointer none o.state.blur.hover o.state.blur.focus
        o.state.blur.stream none o.state.blur.modifiers o.state.blur.serial {} o.state.blur.held).Small lim :=
    ⟨h.blurred.1,h.blurred.2.1,nofun⟩
  simp only [capabilities,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact h
         | exact depart_small h true
         | exact off (blur_small h)
         | exact off (blur_small (o := {o with state := {o.state with pointer := _}, registry := _, requests := _}) h)
         | (refine off (blur_small ?_); first | exact h | exact depart_small h true))

private theorem pointerEvent_small {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    (h : o.state.Small lim) (ok : pointerEvent o c lookup f = .ok x) : x.state.Small lim := by
  simp only [pointerEvent,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | with_reducible exact h
         | with_reducible exact depart_small h false
         | with_reducible exact send_small h _ _ _
         | (refine send_small ?_ _ _ _; exact h))

private theorem keyboardEvent_small {o x : Output lim} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {b : Option ByteArray} {now : Nat} (h : o.state.Small lim) (ok : keyboardEvent o c lookup f b now = .ok x) :
    x.state.Small lim := by
  have down (code : UInt32) (u : Unit) (room : lim.check .eventQueue (o.state.held.size + 1) = .ok u) :
      (o.state.held.insert code ()).size ≤ lim.eventQueue :=
    Nat.le_trans Std.TreeMap.size_insert_le ((Limits.check_eq_ok_iff ..).mp room)
  have up (code : UInt32) : (o.state.held.erase code).size ≤ lim.eventQueue :=
    Nat.le_trans Std.TreeMap.size_erase_le h.2.1
  have read {b : ByteArray} {v : Option XkbKeymap} (got : some <$> XkbKeymap.decode lim b = .ok v) :
      ∀ map, v = some map → map.size ≤ 4096 ∧ map.cells ≤ 32768 := by
    rintro map rfl
    cases made : XkbKeymap.decode lim b with
    | error => rw [made] at got; cases got
    | ok m => rw [made] at got; cases got; exact ⟨XkbKeymap.decode_size made,XkbKeymap.decode_cells made⟩
  simp only [keyboardEvent,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact h
         | exact blur_small h
         | (refine send_small ?_ _ _ _; exact ⟨h.1,Work.keys_size ‹_›,h.2.2⟩)
         | exact ⟨h.1,h.2.1,read ‹_›⟩
         | exact ⟨h.1,h.2.1,nofun⟩
         | exact ⟨h.1,down _ _ ‹_›,h.2.2⟩
         | exact ⟨h.1,up _,h.2.2⟩)
    | (rw [strike_eq ok]; refine send_small ?_ _ _ _
       first
         | exact ⟨h.1,down _ _ ‹_›,h.2.2⟩
         | exact ⟨h.1,up _,h.2.2⟩)

/-- A frame leaves the seat small. -/
theorem State.receive_small {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {now : Nat} {o : Output lim} (h : s.Small lim)
    (ok : s.receive c lookup f keymap now = .ok o) : o.state.Small lim := by
  obtain ⟨x,made,rfl⟩ := receive_dispatch ok
  obtain ⟨_,b,who,began,_,k⟩ := dispatch_handled made
  have small := begun_small c h
  rw [← (beginStep_begun began).2.1] at small
  suffices last : x.state.Small lim from last
  cases k with
  | keyboard _ _ _ _ ok => exact keyboardEvent_small small ok
  | pointer _ _ _ _ ok => exact pointerEvent_small small ok
  | devices _ _ _ ok => exact capabilities_small small ok
  | name _ _ _ same => rw [same]; exact small
  | unknown _ _ same => rw [same]; exact small

/-- So does a repeat. -/
theorem State.again_small {s : State} {c : Client.State lim} {now : Nat} {o : Output lim} (h : s.Small lim)
    (ok : s.again c now = .ok o) : o.state.Small lim := by
  simp only [again,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i b began
  have small := begun_small c h
  rw [← (beginStep_begun began).2.1] at small
  split at ok
  · split at ok <;> try contradiction
    rename_i struck
    rw [check_eq ok,strike_eq struck]
    refine send_small ?_ _ _ _
    exact small
  · cases ok
    exact small

/-- A new seat holds nothing. -/
theorem bindSeat_small {r : Registry.State lim} {o : Output lim} (ok : bindSeat r = .ok o) :
    o.state.Small lim := by
  simp only [bindSeat,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  cases ok
  exact ⟨List.nodup_nil,by change (∅ : Std.TreeMap UInt32 Unit).size ≤ _; simp,nofun⟩

/-- There are at most 256 buttons, so a small seat holds no more of them. -/
theorem State.Small.buttons {s : State} (h : s.Small lim) : s.stream.held.length ≤ 256 := by
  have distinct : (s.stream.held.map UInt8.toNat).Nodup :=
    List.Pairwise.map _ (fun a b ne e => ne (UInt8.toNat_inj.mp e)) h.1
  have := distinct.length_le_of_subset (l₂ := List.range 256) fun n has => by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp has
    exact List.mem_range.mpr b.toNat_lt
  simpa using this

/-- For a small seat the charge of a frame is explicit in the frame, the bytes of a keymap, the limits and the
price of the tables, which the limits bound (`Client.State.price_le`). -/
theorem State.Small.cost {s : State} (h : s.Small lim) (c : Client.State lim) (lookup : Lookup)
    (f : Frame) (payload : Option ByteArray) (now : Nat) :
    (Work.receiveW s c lookup f payload now).cost ≤ 6 * f.body.size + 6 * c.price + 31000 +
      Work.keysIn lim f * (2 * Work.keysIn lim f + 8) + Work.keymapCost lim payload + 2 * lim.eventQueue := by
  have cost := Work.receiveW_cost s c lookup f payload now
  have held := h.buttons
  have map : Work.mapSize s ≤ 4096 := by
    unfold Work.mapSize
    cases has : s.keymap with
    | none => exact Nat.zero_le _
    | some map => exact (h.2.2 map has).1
  have keys := h.2.1
  unfold Work.keysCost at cost
  omega

end LeanGtk.Wayland.Seat
