import LeanGtk.Backend.Wayland.Client
import LeanGtk.Backend.Wayland.Cursor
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
      state := {o.state.blur with keyboard := none,keymap := none},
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
    {lookup : Lookup} {f : Frame} {b : Option ByteArray} (h : Outward s o)
    (ok : keyboardEvent o c lookup f b = .ok t) : Outward s t := by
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

/-- A step follows the pointer. -/
theorem State.receive_followed {s : State} {c : Client.State lim} {lookup : Lookup} {f : Frame}
    {keymap : Option ByteArray} {o : Output lim} (ok : s.receive c lookup f keymap = .ok o) :
    Followed s c.registry f o := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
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

end LeanGtk.Wayland.Seat
