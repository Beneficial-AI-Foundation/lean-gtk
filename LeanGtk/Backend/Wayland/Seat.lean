import LeanGtk.Backend.Wayland.Client
import LeanGtk.Backend.Wayland.XkbKeymap
import LeanGtk.Event.Validate

/-! # Wayland seat input (Plan.md §3.4, §4.10 B-6)

Core wayland.xml, wl_seat v5. Pointer axis events already carry the
distance. Ignore supplementary discrete ticks to avoid scrolling twice.
Keyboard repeat metadata does not itself cause any input. Peer time is
used only for pointer gesture intervals. The host owns the keymap fd.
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
  {s with focus := none,held := ∅,modifiers := {}}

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
  return {o with state := o.state.depart}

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
      state := {o.state.blur with keyboard := none,keymap := none},
      registry := ← o.registry.retire h,requests := o.requests.push b}
  return o

private def beginStep (s : State) (c : Client.State lim) : Result (Output lim) := do
  if (c.registry.resolve s.seat).isNone then throw (bad "stale seat")
  let mut t := s
  if t.hover.any (fun h => (c.presentable h).isNone) then t := t.depart
  if t.focus.any (fun h => (c.presentable h).isNone) then t := t.blur
  return {state := t,registry := c.registry}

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

private def fixed (x : Int32) : Len := ⟨x.toInt / 4⟩

private def mods (s : State) : Modifiers :=
  let m := s.modifiers.depressed ||| s.modifiers.latched ||| s.modifiers.locked
  {shift := m &&& 1 != 0,capsLock := m &&& 2 != 0,control := m &&& 4 != 0,
   alt := m &&& 8 != 0,numLock := m &&& 16 != 0,«meta» := m &&& 64 != 0}

private def button : UInt32 → Option UInt8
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
    let [.uint _,.object id,.fixed x,.fixed y] ← args [.uint,.object false,.fixed,.fixed]
      | throw (bad "pointer enter")
    let some h := target c lookup id | return o
    if s.hover.isSome then throw (bad "missing pointer leave")
    let t := {o with state := {s with hover := some h}}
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

private def keyboardEvent (o : Output lim) (c : Client.State lim) (lookup : Lookup)
    (f : Frame) (payload : Option ByteArray) : Result (Output lim) := do
  let e := o.registry.endian
  let args := fun ts => Arguments.unpack lim e ⟨f.objectId,f.opcode,ts⟩ f
  let s := o.state
  match f.opcode with
  | 0 =>
    let (format,size) ← keymapHeader lim e f.objectId f
    let some b := payload | throw (bad "missing keymap descriptor")
    if b.size != size then throw (bad "keymap descriptor length")
    let map ← if format == 1 then some <$> XkbKeymap.decode lim b else pure none
    return {o with state := {s with keymap := map}}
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
    let t := {o with state := {s with held}}
    let some map := s.keymap | return t
    let raw := map.events s.modifiers code down
    for ev in raw do
      if let .text (.commit text) := ev then lim.check .paragraphBytes text.utf8ByteSize
    return t.send h raw
  | 4 =>
    let [.uint _,.uint d,.uint l,.uint k,.uint g] ← args [.uint,.uint,.uint,.uint,.uint]
      | throw (bad "modifiers")
    return {o with state := {s with modifiers := ⟨d,l,k,g⟩}}
  | 5 =>
    let [.int rate,.int delay] ← args [.int,.int] | throw (bad "repeat info")
    if rate < 0 || delay < 0 then throw (bad "negative keyboard repeat info")
    return o
  | _ => return o

/-- Handle a live external frame from Client.receive. Unknown opcodes,
unfocused samples and events for closed surfaces deliver nothing. Reject
malformed known messages, unexpected descriptor data and foreign senders.
Provide the complete fd bytes only for wl_keyboard.keymap. -/
def State.receive (s : State) (c : Client.State lim) (lookup : Lookup) (f : Frame)
    (keymap : Option ByteArray := none) : Result (Output lim) := do
  f.header.check lim 0
  let o ← beginStep s c
  let r := c.registry
  if let some h := s.keyboard then
    if f.objectId == h.id then
      if (r.resolve h).isNone then throw (bad "stale keyboard")
      if f.opcode != 0 && keymap.isSome then throw (bad "unexpected descriptor")
      return ← (← keyboardEvent o c lookup f keymap).check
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

end LeanGtk.Wayland.Seat
