import LeanGtk.App.Clipboard
import LeanGtk.Backend.Wayland.Registry

/-! # The clipboard objects on Wayland (Plan.md §3.4, §4.10 B-4, B-7; docs/wayland-clipboard-plan.md
§5.2, §5.3)

Core `wayland.xml`: `wl_data_device_manager`, `wl_data_device`, `wl_data_source` and `wl_data_offer`,
versions 1 to 3. `State` has no descriptor and does no input or output. Each step gives the new state,
the table of objects, the requests with their bytes, and at most one `Order` for a descriptor.

* **Offers.** The compositor makes them. At most three live: the one it introduced last and has not
  named yet, the selection, and a drag over the window. An offer whose place is taken is destroyed. Of
  its types only three bits are kept, so their number costs nothing.
* **Copy.** `copy` makes a source and asks for the selection. The compositor does not say if it
  refuses. The older source is destroyed. A second copy with the serial of the living source would be
  refused, so that source gets the new text instead and nothing is sent.
* **Send.** Every `wl_data_source.send` brings one descriptor and gives one order for it, also after
  `cancelled` and for a source that is destroyed already. `descriptor` tells the order in advance.
* **Paste.** `read` asks the selection for the best type it has.
* **Drags** from other programs are read and never accepted.

**Late events.** A destroyed source or device stays in the table until `delete_id`. An offer has a
number of the compositor and leaves the table at once, so an event for an unknown number of that range
is consumed. A released device can still introduce an offer. It is entered and destroyed at once,
because the compositor counts its number as used. So `receive` must get these frames too, and not only
those of living objects.
-/

namespace LeanGtk.Wayland.DataDevice
open Wire
open Registry (Handle)

variable {lim : Limits}

private def bad := Error.protocol "Wayland clipboard"

/-- The name of the global. -/
def managerName : String := "wl_data_device_manager"

/-- The newest version that is bound. -/
def maxVersion : UInt32 := 3

/-- The types that a source offers, in this order. Weston keeps only the first one after the program
has ended. -/
def offeredTypes : List String :=
  ["text/plain;charset=utf-8","text/plain","UTF8_STRING","TEXT","STRING"]

/-- The types that are read from an offer, best first. -/
inductive Readable where
  /-- `text/plain;charset=utf-8` -/
  | utf8
  /-- `UTF8_STRING` -/
  | utf8String
  /-- `text/plain` -/
  | plain
  deriving DecidableEq, Repr

/-- The type as the protocol names it. -/
def Readable.name : Readable → String
  | .utf8 => "text/plain;charset=utf-8"
  | .utf8String => "UTF8_STRING"
  | .plain => "text/plain"

/-- What is remembered of an offer: the object and which readable types it has. -/
structure Offer where
  /-- The object. -/
  handle : Handle "wl_data_offer"
  /-- It has `text/plain;charset=utf-8`. -/
  utf8 : Bool := false
  /-- It has `UTF8_STRING`. -/
  utf8String : Bool := false
  /-- It has `text/plain`. -/
  plain : Bool := false
  deriving DecidableEq

/-- The offer has this type. -/
def Offer.has (o : Offer) : Readable → Bool
  | .utf8 => o.utf8
  | .utf8String => o.utf8String
  | .plain => o.plain

/-- The compositor named a type of the offer. -/
def Offer.mark (o : Offer) (type : String) : Offer :=
  {o with
    utf8 := o.utf8 || type == Readable.utf8.name
    utf8String := o.utf8String || type == Readable.utf8String.name
    plain := o.plain || type == Readable.plain.name}

/-- The type to read, or none. -/
def Offer.best (o : Offer) : Option Readable :=
  if o.utf8 then some .utf8 else if o.utf8String then some .utf8String
  else if o.plain then some .plain else none

/-- The bound global. The protocol has no request to give it back. -/
structure Manager where
  /-- The announcement that it was bound from. -/
  global : Registry.Global
  /-- The object. -/
  handle : Handle "wl_data_device_manager"

/-- The version that was agreed. The other objects inherit it. -/
def Manager.version (m : Manager) : UInt32 := min m.global.version maxVersion

/-- The clipboard of one seat. -/
structure Device where
  /-- The seat that it was made for. -/
  seat : Handle "wl_seat"
  /-- The object. -/
  handle : Handle "wl_data_device"
  /-- The version that was agreed. -/
  version : UInt32

/-- The source of the last copy. -/
structure Source (lim : Limits) where
  /-- The object. -/
  handle : Handle "wl_data_source"
  /-- The text that was copied last with this source. -/
  payload : Clipboard.Payload lim
  /-- The serial of its `set_selection`. -/
  serial : UInt32

/-- The clipboard objects of a connection. A new connection has none. -/
structure State (lim : Limits) where
  /-- None unless the compositor offers the global. -/
  manager : Option Manager := none
  /-- None without a manager or without a seat. -/
  device : Option Device := none
  /-- The last offer that no `selection` or `enter` has named yet. -/
  introduced : Option Offer := none
  /-- What a paste reads. -/
  selection : Option Offer := none
  /-- The offer of a drag over the window. -/
  drag : Option Offer := none
  /-- None after `cancelled`. -/
  source : Option (Source lim) := none

/-- The offers that the state remembers. -/
def State.offers (s : State lim) : List Offer :=
  s.introduced.toList ++ s.selection.toList ++ s.drag.toList

/-- One request about a clipboard object. -/
inductive Request where
  /-- `wl_registry.bind` for the manager. -/
  | bind (name version : UInt32) (manager : Handle "wl_data_device_manager")
  /-- `wl_data_device_manager.create_data_source` -/
  | createSource (manager : Handle "wl_data_device_manager") (source : Handle "wl_data_source")
  /-- `wl_data_device_manager.get_data_device` -/
  | getDevice (manager : Handle "wl_data_device_manager") (device : Handle "wl_data_device")
      (seat : Handle "wl_seat")
  /-- `wl_data_source.offer` -/
  | offer (source : Handle "wl_data_source") (type : String)
  /-- `wl_data_source.destroy` -/
  | destroySource (source : Handle "wl_data_source")
  /-- `wl_data_device.set_selection` -/
  | setSelection (device : Handle "wl_data_device") (source : Handle "wl_data_source")
      (serial : UInt32)
  /-- `wl_data_device.release`, from version 2 on. -/
  | releaseDevice (device : Handle "wl_data_device")
  /-- `wl_data_offer.receive`. The write end of a pipe goes with it. -/
  | receive (offer : Handle "wl_data_offer") (type : Readable)
  /-- `wl_data_offer.destroy` -/
  | destroyOffer (offer : Handle "wl_data_offer")
  deriving DecidableEq

/-- The layout of a request. -/
def Request.schema : Request → Schema
  | .bind .. => ⟨Registry.registry.id,0,[.uint,.dynamicId]⟩
  | .createSource m _ => ⟨m.id,0,[.newId]⟩
  | .getDevice m _ _ => ⟨m.id,1,[.newId,.object false]⟩
  | .offer h _ => ⟨h.id,0,[.string false]⟩
  | .destroySource h => ⟨h.id,1,[]⟩
  | .setSelection d _ _ => ⟨d.id,1,[.object true,.uint]⟩
  | .releaseDevice d => ⟨d.id,2,[]⟩
  | .receive h _ => ⟨h.id,1,[.string false,.fd]⟩
  | .destroyOffer h => ⟨h.id,2,[]⟩

/-- The arguments of a request. -/
def Request.args : Request → List Arg
  | .bind name version h => [.uint name,.dynamicId managerName version h.id]
  | .createSource _ h => [.newId h.id]
  | .getDevice _ d seat => [.newId d.id,.object seat.id]
  | .offer _ type => [.string (some type)]
  | .destroySource _ => []
  | .setSelection _ h serial => [.object h.id,.uint serial]
  | .releaseDevice _ => []
  | .receive _ type => [.string (some type.name),.fd 0]
  | .destroyOffer _ => []

/-- One packet for each request, in order. -/
def Request.encodeAll (lim : Limits) (e : Endian) : List Request → Result (List ByteArray)
  | [] => .ok []
  | q :: qs => do
    let b ← Arguments.encode lim e q.schema q.args
    return b :: (← encodeAll lim e qs)

/-- The packets read back as these requests, one for each, in order. -/
def Request.Written (lim : Limits) (e : Endian) : List Request → List ByteArray → Prop
  | [],[] => True
  | q :: qs,b :: bs =>
    Arguments.decode lim e q.schema b q.schema.slots = .ok q.args ∧ Written lim e qs bs
  | _,_ => False

/-- What becomes of one descriptor. -/
inductive Order (lim : Limits) where
  /-- Write the text to the descriptor that came with this frame, then close it. -/
  | sink (payload : Clipboard.Payload lim)
  /-- Close the descriptor that came with this frame. -/
  | discard
  /-- Make a pipe and send its write end with the byte at this offset of the output. -/
  | fetch (offset : Nat)

/-- A step before its requests are bytes. -/
structure Step (lim : Limits) where
  /-- The state after the step. -/
  state : State lim
  /-- The table of objects after the step. -/
  registry : Registry.State lim
  /-- The requests, in order. -/
  requests : List Request := []
  /-- What to do with a descriptor. -/
  order : Option (Order lim) := none

/-- A finished step. Commit all of it or nothing. -/
structure Output (lim : Limits) extends Step lim where
  /-- The bytes of the requests. -/
  packets : Array ByteArray

/-- Write the requests as bytes. -/
def Step.write (o : Step lim) : Result (Output lim) := do
  return {o with packets := (← Request.encodeAll lim o.registry.endian o.requests).toArray}

/-! ## Events -/

/-- Destroy an offer, if there is one. -/
def endOffer (r : Registry.State lim) : Option Offer → Result (Registry.State lim × List Request)
  | none => .ok (r,[])
  | some o => do return (← r.retire o.handle,[.destroyOffer o.handle])

/-- The offer that a `selection` or an `enter` names. Zero stands for none. Any other must be the one
that was introduced, and it is not waiting for a name any more. -/
def State.name (s : State lim) (id : UInt32) : Result (State lim × Option Offer) :=
  if id = 0 then .ok (s,none)
  else match s.introduced with
    | some o =>
      if o.handle.id = id then .ok ({s with introduced := none},some o)
      else .error (bad "offer was not introduced")
    | none => .error (bad "offer was not introduced")

/-- An event of `wl_data_device`. A released device only has its offers destroyed. -/
def State.onDevice (s : State lim) (r : Registry.State lim) (x : Registry.Entry) (f : Wire.Frame) :
    Result (Step lim) := do
  let args := fun types => Arguments.unpack lim r.endian ⟨f.objectId,f.opcode,types⟩ f
  match f.opcode with
  | 0 =>
    let [.newId id] ← args [.newId] | throw (bad "data_offer")
    if x.retired then
      let (r,h) ← r.server id "wl_data_offer" x.version
      let (r,q) ← endOffer r (some {handle := h})
      return {state := s,registry := r,requests := q}
    let (r,q) ← endOffer r s.introduced
    let (r,h) ← r.server id "wl_data_offer" x.version
    return {state := {s with introduced := some {handle := h}},registry := r,requests := q}
  | 1 =>
    let [.uint _,.object _,.fixed _,.fixed _,.object id] ←
      args [.uint,.object false,.fixed,.fixed,.object true] | throw (bad "enter")
    if x.retired then return {state := s,registry := r}
    let (s,o) ← s.name id
    let (r,q) ← endOffer r s.drag
    return {state := {s with drag := o},registry := r,requests := q}
  | 2 | 4 =>
    let [] ← args [] | throw (bad "leave or drop")
    if x.retired then return {state := s,registry := r}
    let (r,q) ← endOffer r s.drag
    return {state := {s with drag := none},registry := r,requests := q}
  | 3 =>
    let [.uint _,.fixed _,.fixed _] ← args [.uint,.fixed,.fixed] | throw (bad "motion")
    return {state := s,registry := r}
  | 5 =>
    let [.object id] ← args [.object true] | throw (bad "selection")
    if x.retired then return {state := s,registry := r}
    let (s,o) ← s.name id
    let (r,q) ← endOffer r s.selection
    return {state := {s with selection := o},registry := r,requests := q}
  | _ => return {state := s,registry := r}

/-- The compositor named a type of the offer with this number. -/
def State.mark (s : State lim) (id : UInt32) (type : String) : State lim :=
  let f := fun (o : Offer) => if o.handle.id = id then o.mark type else o
  {s with introduced := s.introduced.map f,selection := s.selection.map f,drag := s.drag.map f}

/-- An event of `wl_data_offer`. The actions of a drag mean nothing here. -/
def State.onOffer (s : State lim) (r : Registry.State lim) (f : Wire.Frame) : Result (Step lim) := do
  let args := fun types => Arguments.unpack lim r.endian ⟨f.objectId,f.opcode,types⟩ f
  match f.opcode with
  | 0 =>
    let [.string (some type)] ← args [.string false] | throw (bad "offer")
    return {state := s.mark f.objectId type,registry := r}
  | 1 | 2 =>
    let [.uint _] ← args [.uint] | throw (bad "actions")
    return {state := s,registry := r}
  | _ => return {state := s,registry := r}

/-- The living source, if it has this number. -/
def State.owner (s : State lim) (r : Registry.State lim) (id : UInt32) : Option (Source lim) :=
  s.source.filter fun x => x.handle.id == id && (r.resolve x.handle).isSome

/-- What to do with the descriptor of a `send` to the source with this number. -/
def State.answer (s : State lim) (r : Registry.State lim) (id : UInt32) (type : String) : Order lim :=
  match s.owner r id with
  | some x => if type ∈ offeredTypes then .sink x.payload else .discard
  | none => .discard

/-- An event of `wl_data_source`. Only `send` and `cancelled` matter. -/
def State.onSource (s : State lim) (r : Registry.State lim) (f : Wire.Frame) : Result (Step lim) := do
  let args := fun types => Arguments.unpack lim r.endian ⟨f.objectId,f.opcode,types⟩ f
  match f.opcode with
  | 0 =>
    let [.string _] ← args [.string true] | throw (bad "target")
    return {state := s,registry := r}
  | 1 =>
    let [.string (some type),.fd _] ← args [.string false,.fd] | throw (bad "send")
    return {state := s,registry := r,order := some (s.answer r f.objectId type)}
  | 2 =>
    let [] ← args [] | throw (bad "cancelled")
    let some x := s.owner r f.objectId | return {state := s,registry := r}
    return {state := {s with source := none},registry := ← r.retire x.handle,
            requests := [.destroySource x.handle]}
  | 3 | 4 =>
    let [] ← args [] | throw (bad "end of a drag")
    return {state := s,registry := r}
  | 5 =>
    let [.uint _] ← args [.uint] | throw (bad "action")
    return {state := s,registry := r}
  | _ => return {state := s,registry := r}

/-- The frame belongs to this module: its sender is, or was, a clipboard object. Ask this before frames
for destroyed objects are dropped. -/
def handles (r : Registry.State lim) (f : Wire.Frame) : Bool :=
  match r.lookup f.objectId with
  | none => f.objectId ≥ 0xff000000
  | some x => x.iface == "wl_data_device" || x.iface == "wl_data_offer" || x.iface == "wl_data_source"

/-- One event, before the requests are bytes. -/
def State.follow (s : State lim) (r : Registry.State lim) (f : Wire.Frame) : Result (Step lim) :=
  match r.lookup f.objectId with
  | none =>
    -- An event that was on its way when the offer was destroyed.
    if f.objectId ≥ 0xff000000 then .ok {state := s,registry := r}
    else .error (bad "unknown sender")
  | some x =>
    if x.iface = "wl_data_device" then s.onDevice r x f
    else if x.iface = "wl_data_offer" then s.onOffer r f
    else if x.iface = "wl_data_source" then s.onSource r f
    else .error (bad "foreign event")

/-- One frame from the compositor for which `handles` is true. An unknown opcode changes nothing. A
known message that is malformed is an error. -/
def State.receive (s : State lim) (r : Registry.State lim) (f : Wire.Frame) : Result (Output lim) := do
  (← s.follow r f).write

/-- What `receive` will order for the descriptor of this frame, or none if the frame has none. It asks
for no descriptor and changes nothing. -/
def State.descriptor (s : State lim) (r : Registry.State lim) (f : Wire.Frame) :
    Result (Option (Order lim)) :=
  match r.lookup f.objectId with
  | none => .ok none
  | some x =>
    if x.iface = "wl_data_source" ∧ f.opcode = 1 then do return (← s.onSource r f).order
    else .ok none

/-! ## Commands -/

/-- Bind the global if it is offered and not bound yet. -/
def State.bind (s : State lim) (r : Registry.State lim) : Result (Output lim) := do
  match s.manager,r.find? managerName with
  | none,some g =>
    let (r,h,_) ← r.bindGlobal g "wl_data_device_manager" 1 maxVersion
    let m : Manager := ⟨g,h⟩
    Step.write {state := {s with manager := some m},registry := r,
                requests := [.bind g.name m.version h]}
  | _,_ => Step.write {state := s,registry := r}

/-- Make the device for a seat. Without a manager, or with a device, nothing happens. -/
def State.attach (s : State lim) (r : Registry.State lim) (seat : Handle "wl_seat") :
    Result (Output lim) := do
  match s.manager,s.device with
  | some m,none =>
    let (r,h) ← r.child m.handle "wl_data_device" maxVersion
    Step.write {state := {s with device := some ⟨seat,h,m.version⟩},registry := r,
                requests := [.getDevice m.handle h seat]}
  | _,_ => Step.write {state := s,registry := r}

/-- Destroy a source, if there is one. -/
def endSource (r : Registry.State lim) :
    Option (Source lim) → Result (Registry.State lim × List Request)
  | none => .ok (r,[])
  | some x => do return (← r.retire x.handle,[.destroySource x.handle])

/-- The living source, if it asked for the selection with this serial. -/
def State.holder (s : State lim) (r : Registry.State lim) (serial : UInt32) : Option (Source lim) :=
  s.source.filter fun x => x.serial == serial && (r.resolve x.handle).isSome

/-- Offer a text and ask for the selection, with the serial of an input event. The compositor ignores a
serial that is not newer than that of the selection and does not say so. Two copies can come from one
key press. So if the living source has this serial already, it only gets the new text: a new source
would be ignored, and to destroy the old one would leave the clipboard empty. Without a device this is
an error. -/
def State.copy (s : State lim) (r : Registry.State lim) (payload : Clipboard.Payload lim)
    (serial : UInt32) : Result (Output lim) := do
  match s.manager,s.device with
  | some m,some d =>
    if let some x := s.holder r serial then
      return ← Step.write {state := {s with source := some {x with payload}},registry := r}
    let (r,h) ← r.child m.handle "wl_data_source" maxVersion
    let (r,q) ← endSource r s.source
    Step.write {state := {s with source := some ⟨h,payload,serial⟩},registry := r,
                requests := .createSource m.handle h :: offeredTypes.map (.offer h) ++
                  .setSelection d.handle h serial :: q}
  | _,_ => throw (.unsupported "Wayland clipboard without a data device")

/-- Ask for the text of the selection. The order is `fetch start`, where `start` is the size of the
output before this request. No order means that there is nothing to read. -/
def State.read (s : State lim) (r : Registry.State lim) (start : Nat := 0) : Result (Output lim) :=
  match s.selection with
  | none => Step.write {state := s,registry := r}
  | some o => match o.best with
    | none => Step.write {state := s,registry := r}
    | some type => Step.write {state := s,registry := r,requests := [.receive o.handle type],
                               order := some (.fetch start)}

/-- The keyboard left the window: the selection is not ours to read any more. A read that is open goes
on. -/
def State.unfocus (s : State lim) (r : Registry.State lim) : Result (Output lim) := do
  let (r,q) ← endOffer r s.selection
  Step.write {state := {s with selection := none},registry := r,requests := q}

/-- Destroy the device. Version 1 has no request for it. -/
def endDevice (r : Registry.State lim) : Option Device → Result (Registry.State lim × List Request)
  | none => .ok (r,[])
  | some d => do
    return (← r.retire d.handle,if d.version < 2 then [] else [.releaseDevice d.handle])

/-- Destroy every offer, the source and the device, in this order. The manager stays for the next
seat. -/
def State.release (s : State lim) (r : Registry.State lim) : Result (Output lim) := do
  let (r,a) ← endOffer r s.introduced
  let (r,b) ← endOffer r s.selection
  let (r,c) ← endOffer r s.drag
  let (r,d) ← endSource r s.source
  let (r,e) ← endDevice r s.device
  Step.write {state := {manager := s.manager},registry := r,requests := a ++ b ++ c ++ d ++ e}

/-! ## Histories -/

/-- What can happen to the state. -/
inductive Cause (lim : Limits) where
  /-- A frame from the compositor. -/
  | frame (f : Wire.Frame)
  | bind
  | attach (seat : Handle "wl_seat")
  | copy (payload : Clipboard.Payload lim) (serial : UInt32)
  | read (start : Nat)
  | unfocus
  | release

/-- Do it. -/
def State.act (s : State lim) (r : Registry.State lim) : Cause lim → Result (Output lim)
  | .frame f => s.receive r f
  | .bind => s.bind r
  | .attach seat => s.attach r seat
  | .copy p serial => s.copy r p serial
  | .read start => s.read r start
  | .unfocus => s.unfocus r
  | .release => s.release r

/-- What the rest of the connection does to the table of objects. It may do everything but make or
destroy a `wl_data_offer`. -/
inductive Elsewhere : Registry.State lim → Registry.State lim → Prop where
  | allocate {r t : Registry.State lim} {name : String} {version : UInt32}
      {origin : Option Registry.Global} {h : Handle name} (other : name ≠ "wl_data_offer")
      (ok : r.allocate name version origin = .ok (t,h)) : Elsewhere r t
  | server {r t : Registry.State lim} {id : UInt32} {name : String} {version : UInt32}
      {h : Handle name} (other : name ≠ "wl_data_offer")
      (ok : r.server id name version = .ok (t,h)) : Elsewhere r t
  | retire {r t : Registry.State lim} {name : String} {h : Handle name}
      (other : name ≠ "wl_data_offer") (ok : r.retire h = .ok t) : Elsewhere r t
  | delete {r t : Registry.State lim} {id : UInt32} (ok : r.deleteId id = .ok t) : Elsewhere r t
  | announce {r t : Registry.State lim} {name : UInt32} {iface : String} {version : UInt32}
      {g : Registry.Global} (ok : r.announce name iface version = .ok (t,g)) : Elsewhere r t
  | withdraw {r t : Registry.State lim} {name : UInt32} {g : Registry.Global}
      (ok : r.withdraw name = .ok (t,g)) : Elsewhere r t

/-- One step of a history. -/
structure Turn (lim : Limits) where
  /-- The table of objects before the step. -/
  table : Registry.State lim
  /-- What happened. -/
  cause : Cause lim
  /-- What was sent. -/
  requests : List Request

/-- A history, oldest step first, from one state and table to another. -/
inductive Run : State lim → Registry.State lim → List (Turn lim) → State lim → Registry.State lim →
    Prop where
  | refl (s : State lim) (r : Registry.State lim) : Run s r [] s r
  | act {s t : State lim} {r u : Registry.State lim} {xs : List (Turn lim)} (run : Run s r xs t u)
      (c : Cause lim) {out : Output lim} (ok : t.act u c = .ok out) :
      Run s r (xs ++ [⟨u,c,out.requests⟩]) out.state out.registry
  | elsewhere {s t : State lim} {r u v : Registry.State lim} {xs : List (Turn lim)}
      (run : Run s r xs t u) (move : Elsewhere u v) : Run s r xs t v

/-- The requests of a history. -/
def sent (xs : List (Turn lim)) : List Request := xs.flatMap (·.requests)

/-- The frame is the event `wl_data_offer.offer` of this living offer, with this type. -/
def Names (r : Registry.State lim) (f : Wire.Frame) (h : Handle "wl_data_offer") (type : String) : Prop :=
  (r.resolve h).isSome ∧ f.objectId = h.id ∧
    Arguments.unpack lim r.endian ⟨h.id,0,[.string false]⟩ f = .ok [.string (some type)]

/-- The compositor named this type of the offer at some time in the history. -/
def Named (xs : List (Turn lim)) (h : Handle "wl_data_offer") (type : String) : Prop :=
  ∃ x ∈ xs, ∃ f, x.cause = .frame f ∧ Names x.table f h type

/-! ## What the bytes are -/

/-- The packets read back as the requests. -/
theorem Request.encodeAll_written {e : Endian} {qs : List Request} {bs : List ByteArray}
    (ok : encodeAll lim e qs = .ok bs) : Written lim e qs bs := by
  induction qs generalizing bs with
  | nil => cases ok; trivial
  | cons q qs ih =>
    simp only [encodeAll,Bind.bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i b made
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    exact ⟨(Arguments.encoded made).2.2,ih rest⟩

/-- Writing changes nothing but the packets. -/
theorem Step.write_ok {o : Step lim} {out : Output lim} (ok : o.write = .ok out) :
    out.toStep = o ∧ Request.Written lim o.registry.endian o.requests out.packets.toList := by
  simp only [write,Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i made
  cases ok
  exact ⟨rfl,by simpa using Request.encodeAll_written made⟩

/-- Binding uses up no offer of a global. -/
theorem State.bind_offers {s : State lim} {r : Registry.State lim} {out : Output lim}
    (ok : s.bind r = .ok out) (n : UInt32) : out.registry.global? n = r.global? n := by
  simp only [State.bind,Bind.bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (rw [(Step.write_ok ok).1]; done)
    | (rw [(Step.write_ok ok).1]; exact Registry.State.bindGlobal_offers ‹_› n)

/-- Neither does a device. -/
theorem State.attach_offers {s : State lim} {r : Registry.State lim} {seat : Handle "wl_seat"}
    {out : Output lim} (ok : s.attach r seat = .ok out) (n : UInt32) :
    out.registry.global? n = r.global? n := by
  simp only [State.attach,Bind.bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (rw [(Step.write_ok ok).1]; done)
    | (rw [(Step.write_ok ok).1]; exact Registry.State.child_offers ‹_› n)

/-- After a release only the manager is left. -/
theorem State.release_state {s : State lim} {r : Registry.State lim} {out : Output lim}
    (ok : s.release r = .ok out) : out.state = {manager := s.manager} := by
  simp only [release,Bind.bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rw [(Step.write_ok ok).1]

/-! ## Selection frame boundaries -/

/-- The half-open range of a single set_selection in the display batch.
Handles include the generation local to this connection. -/
structure Claim where
  start : Nat
  stop : Nat
  device : Handle "wl_data_device"
  source : Handle "wl_data_source"
  serial : UInt32
  deriving DecidableEq, Repr

/-- Walk the actual encoded packets in parallel with the typed requests.
Only copy calls need this walk. They have at most one source creation,
the fixed offered types, one selection and one destruction. -/
def locate : Nat → List Request → List ByteArray → Option Claim
  | offset, .setSelection d h serial :: _, b :: _ =>
    some ⟨offset,offset+b.size,d,h,serial⟩
  | offset, _ :: qs, b :: bs => locate (offset+b.size) qs bs
  | _,_,_ => none

/-- Exact typed frame surrounded by arbitrary traffic. The start and
stop refer to the same emitted packet, including its eight-byte header. -/
def Claim.In (c : Claim) (lim : Limits) (e : Endian) (display : ByteArray) : Prop :=
  let q := Request.setSelection c.device c.source c.serial
  ∃ pre frame post : ByteArray, display = pre ++ frame ++ post ∧
    c.start = pre.size ∧ c.stop = pre.size + frame.size ∧ 8 ≤ frame.size ∧
    Arguments.decode lim e q.schema frame 0 = .ok q.args

theorem Claim.In.append {c : Claim} {e : Endian} {display : ByteArray}
    (atFrame : c.In lim e display) (more : ByteArray) : c.In lim e (display ++ more) := by
  obtain ⟨pre,b,post,rfl,valid⟩ := atFrame
  exact ⟨pre,b,post ++ more,ByteArray.append_assoc,valid⟩

theorem Claim.In.bounds {c : Claim} {e : Endian} {display : ByteArray}
    (atFrame : c.In lim e display) : c.start < c.stop ∧ c.stop ≤ display.size := by
  obtain ⟨pre,b,post,rfl,start,stop,len,_⟩ := atFrame
  simp only [ByteArray.size_append]
  omega

private theorem suffix (bs : List ByteArray) (b : ByteArray) :
    ∃ post, bs.foldl (· ++ ·) b = b ++ post := by
  induction bs generalizing b with
  | nil => exact ⟨{},by simp⟩
  | cons x xs ih =>
    obtain ⟨post,eq⟩ := ih (b ++ x)
    exact ⟨x ++ post,eq.trans ByteArray.append_assoc⟩

private theorem locate_written {e : Endian} {d : Handle "wl_data_device"}
    {h : Handle "wl_data_source"} {serial : UInt32} {bs : List ByteArray}
    (pre rest : List Request) (display : ByteArray)
    (only : ∀ x ∈ pre, ∀ a b n, x ≠ .setSelection a b n)
    (written : Request.Written lim e (pre ++ .setSelection d h serial :: rest) bs) :
    ∃ c, locate display.size (pre ++ .setSelection d h serial :: rest) bs = some c ∧
      c.device = d ∧ c.source = h ∧ c.serial = serial ∧ display.size ≤ c.start ∧
      c.In lim e (bs.foldl (· ++ ·) display) := by
  induction pre generalizing bs display with
  | nil =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      have ok := written.1
      obtain ⟨_,_,_,frame,_⟩ := Arguments.decode_ok ok
      have len := frame.2.2.2.1
      obtain ⟨post,eq⟩ := suffix bs (display ++ b)
      exact ⟨⟨display.size,display.size+b.size,d,h,serial⟩,rfl,rfl,rfl,rfl,Nat.le_refl _,
        display,b,post,eq,rfl,rfl,len,ok⟩
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨c,found,dev,src,num,bound,inside⟩ :=
        ih (bs := bs) (display ++ b) (fun a m => only a (List.mem_cons_of_mem _ m)) written.2
      rw [ByteArray.size_append] at found bound
      refine ⟨c,?_,dev,src,num,by omega,inside⟩
      cases x <;> first | exact found | exact False.elim (only (.setSelection _ _ _) (.head _) _ _ _ rfl)

/-- An existing source with the same serial gets the replacement payload
without wire traffic. Every fresh claim is located in the actual batch. -/
theorem State.copy_frame {s : State lim} {r : Registry.State lim} {p : Clipboard.Payload lim}
    {serial : UInt32} {out : Output lim} (ok : s.copy r p serial = .ok out) (display : ByteArray) :
    let mark := locate display.size out.requests out.packets.toList
    let bytes := out.packets.foldl (· ++ ·) display
    (∃ x, s.holder r serial = some x ∧ out.state.source = some {x with payload := p} ∧
      out.requests = [] ∧ out.packets = #[] ∧ mark = none ∧ bytes = display) ∨
    (∃ c d m, mark = some c ∧ s.device = some d ∧ s.manager = some m ∧
      c.device = d.handle ∧ c.serial = serial ∧ display.size ≤ c.start ∧
      out.state.source = some ⟨c.source,p,serial⟩ ∧ c.In lim out.registry.endian bytes ∧
      out.requests = .createSource m.handle c.source :: offeredTypes.map (.offer c.source) ++
        .setSelection d.handle c.source serial :: s.source.toList.map (fun a => .destroySource a.handle)) := by
  simp only [State.copy,Bind.bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i m d hm hd
  split at ok
  · rename_i x held
    simp only [Step.write,Request.encodeAll,Bind.bind,Except.bind,pure,Except.pure] at ok
    cases ok
    exact .inl ⟨x,held,rfl,rfl,rfl,rfl,rfl⟩
  split at ok <;> try contradiction
  rename_i h new
  obtain ⟨reg,h⟩ := h
  split at ok <;> try contradiction
  rename_i gone
  obtain ⟨same,written⟩ := Step.write_ok ok
  have quiet : ∀ x ∈ Request.createSource m.handle h :: offeredTypes.map (.offer h),
      ∀ a b n, x ≠ .setSelection a b n := by
    intro x mem a b n eq
    subst x
    simp at mem
  obtain ⟨c,found,dev,src,num,bound,inside⟩ :=
    locate_written (_ :: _) _ display quiet written
  rw [Array.foldl_toList] at inside
  change c.source = h at src
  subst h
  right
  refine ⟨c,d,m,?_,hd,hm,dev,num,bound,?_,?_,?_⟩
  · rw [same]; exact found
  · rw [same]
  · rw [same]; exact inside
  · rw [same]
    cases hs : s.source with
    | none => rw [hs] at gone; cases gone; rfl
    | some old =>
      rw [hs] at gone
      simp only [endSource,Bind.bind,Except.bind,pure,Except.pure] at gone
      split at gone <;> try contradiction
      cases gone
      rfl

end LeanGtk.Wayland.DataDevice
