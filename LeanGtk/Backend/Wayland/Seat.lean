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
    (s : Validator.State) : Validator.run lim s (map.events now code true true) =
      ⟨s,(map.events now code true true).map (⟨·,false⟩)⟩ := by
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

end LeanGtk.Wayland.Seat
