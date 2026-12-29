import LeanGtk.Backend.Wayland.LoopHistory

/-! # Wayland keymap and seat readers (Plan.md §4.10 B-1, B-6, review/PLAN.md §8b)

The profile is the one of `docs/readers-wayland.md`. What the C code does with the descriptor of a keymap is
an assumption here: `lgtk_wl_take_bytes` returns the first announced bytes of a file in memory, and refuses
a file that has fewer. Its tests are in C. -/

namespace LeanGtk.Spec
open Wayland

/-- PRIMARY SPEC
B-1, B-6. What an accepted keymap is, and what an accepted `wl_keyboard.keymap` event does.

* `XkbKeymap.decode` accepts only bytes within `Limits.displayReply` and 262144 that are one string in UTF-8
  and the one zero that ends it. No key above 4087 repeats or gives a key event. A key event names the key
  that the compositor named and says whether it went down, and only the first group gives any.
* When the seat accepts the event, there are bytes, exactly as many as the event announces. For format 1
  they decode and the seat has this keymap. For any other format it has none. No key repeats, no window gets
  an event and nothing is sent. -/
def wayland_keymap_checked : Prop :=
  (∀ (lim : Limits) (b : ByteArray) (map : XkbKeymap), XkbKeymap.decode lim b = .ok map →
    b.size ≤ lim.displayReply ∧ b.size ≤ 262144 ∧ XkbKeymap.Terminated b ∧
    (∀ code, map.repeats code = true → code.toNat ≤ 4087) ∧
    ∀ state code down again key, map.translate state code down again = some key →
      state.group = 0 ∧ code.toNat ≤ 4087 ∧ key.physical = code ∧ key.down = down) ∧
  ∀ {lim : Limits} (s : Seat.State) (c : Client.State lim) (lookup : Seat.Lookup) (f : Wire.Frame)
    (payload : Option ByteArray) (now : Nat) (o : Seat.Output lim),
    s.receive c lookup f payload now = .ok o → s.sender f = some .keyboard → f.opcode = 0 →
    ∃ format size b, payload = some b ∧
      Wire.Arguments.unpack lim c.registry.endian ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f =
        .ok [.uint format,.fd 0,.uint size] ∧
      b.size = size.toNat ∧ b.size ≤ lim.displayReply ∧ b.size ≤ 262144 ∧
      (if format = 1 then ∃ map, XkbKeymap.decode lim b = .ok map ∧ o.state.keymap = some map
       else o.state.keymap = none) ∧
      o.state.repeats.held = none ∧ o.deliveries = #[] ∧ o.requests = #[]

/-- PRIMARY SPEC
B-1. The seat accepts every `wl_keyboard.keymap` event of its live keyboard that keeps the rules: a valid
header, three arguments that unpack, as many bytes as announced and within both limits, and for format 1
bytes that decode. So `wayland_keymap_checked` is not met by refusing all. -/
def wayland_keymap_accepted : Prop :=
  ∀ {lim : Limits} (s : Seat.State) (c : Client.State lim) (lookup : Seat.Lookup) (f : Wire.Frame)
    (now : Nat) (format size : UInt32) (b : ByteArray),
    f.header.Valid lim → (c.registry.resolve s.seat).isSome → s.sender f = some .keyboard →
    Seat.Sender.keyboard.Live s c.registry → f.opcode = 0 →
    Wire.Arguments.unpack lim c.registry.endian ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f =
      .ok [.uint format,.fd 0,.uint size] →
    b.size = size.toNat → b.size ≤ lim.displayReply → b.size ≤ 262144 →
    (format = 1 → ∃ map, XkbKeymap.decode lim b = .ok map) →
    ∃ o, s.receive c lookup f (some b) now = .ok o

/-- PRIMARY SPEC
B-1, B-6. How the bytes of a keymap come to the seat.

* If the loop plans to take a descriptor while the backend waits for a keymap of `n` bytes, then `n` is at
  most 262144 and the driver is asked for exactly `n` bytes. What it returns goes to `Backend.keymap` of the
  same state and nowhere else. If the backend refuses it, that error is the result of the turn. There is no
  next state.
* `Backend.keymap` accepts bytes only when it waits for a keymap of exactly this size, and only if the
  session accepts the frame with these bytes. That is so before the first configure, too.
* When the session accepts a frame with bytes, the frame is the `keymap` event of a `wl_keyboard`, it
  announces exactly this size and the window gets no event. A live keyboard gives the bytes to the seat,
  with the result of `wayland_keymap_checked`. For one that was destroyed the seat stays as it is.

That the driver returns the bytes of the file is an assumption about the C code. -/
def wayland_keymap_framed : Prop :=
  (∀ {m : Type → Type} [Monad m] {σ μ ε ρ τ δ : Type} {lim : Limits} (ops : Loop.Ops m μ ε ρ τ δ)
    (s : Loop.State σ μ ε ρ τ δ lim), ∃ k, Loop.perform ops s = (ops.now >>= k) ∧
    ∀ now e size resume n, s.plan now = .ok (.take e size resume) →
      s.program.descriptor = some (.keymap n) →
      n ≤ 262144 ∧ size.toNat = n ∧
      k now = (ops.take e size >>= fun b => pure (resume b) >>= fun next => pure (Sum.inr <$> next)) ∧
      ∀ b, (∀ why, Backend.keymap s.program b = .error why → resume b = .error why) ∧
        ∀ t, resume b = .ok t → Backend.keymap s.program b = .ok t.current) ∧
  (∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Backend.State σ μ ε ρ lim) (b : ByteArray)
    (out : Backend.Output μ ε), Backend.keymap s b = .ok (t,out) →
    s.descriptor = some (.keymap b.size) ∧
    ∃ f u, s.session.clear.receive s.cfg.title s.cfg.appId f (some b) = .ok u) ∧
  ∀ {lim : Limits} (s t : Session lim) (title app : String) (f : Wire.Frame) (b : ByteArray),
    s.receive title app f (some b) = .ok t →
    s.keymapSize f = .ok (some b.size) ∧ ∃ x format size,
      s.client.registry.lookup f.objectId = some x ∧ x.iface = "wl_keyboard" ∧ f.opcode = 0 ∧
      Wire.Arguments.unpack lim s.client.registry.endian ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f =
        .ok [.uint format,.fd 0,.uint size] ∧
      size.toNat = b.size ∧ b.size ≤ lim.displayReply ∧ b.size ≤ 262144 ∧ t.events = s.events ∧
      (x.retired = true ∧ t.seat = s.seat ∨ x.retired = false ∧ ∃ seat, t.seat = some seat ∧
        seat.repeats.held = none ∧
        if format = 1 then ∃ map, XkbKeymap.decode lim b = .ok map ∧ seat.keymap = some map
        else seat.keymap = none)

/-- PRIMARY SPEC
B-1, B-6. Everything that the seat checks before a frame has an effect. If `Seat.State.receive` accepts a
frame, then:

* Its header is valid. The seat is in the table of objects. The sender is this seat, its keyboard or its
  pointer, in the present generation and not destroyed.
* There are bytes of a descriptor exactly for a keymap.
* For an event of version 5 of the protocol the arguments unpack with the types of that event and fill the
  frame.
* Every window that gets events is shown, and gets at least one. Each event is within its ranges.
* An event that is not synthetic says what this event of this object means in the state in which the frame
  begins (`Seat.State.Means`): the pointer or the focus is where the compositor put it, a button or key
  changes, and the window is the one named or the one that has the pointer or the focus.
* A synthetic event ends a button or a crossing that is open over the window of the pointer, when the
  pointer, the focus or a device goes. -/
def seat_event_checked : Prop :=
  ∀ {lim : Limits} (s : Seat.State) (c : Client.State lim) (lookup : Seat.Lookup) (f : Wire.Frame)
    (payload : Option ByteArray) (now : Nat) (o : Seat.Output lim),
    s.receive c lookup f payload now = .ok o →
    f.header.Valid lim ∧ (c.registry.resolve s.seat).isSome ∧
    ∃ who args, s.sender f = some who ∧ who.Live s c.registry ∧
      (payload.isSome = true ↔ who = .keyboard ∧ f.opcode = 0) ∧
      (match who.types f.opcode with
        | some ts => Wire.Arguments.unpack lim c.registry.endian ⟨f.objectId,f.opcode,ts⟩ f = .ok args
        | none => args = []) ∧
      ∀ d ∈ o.deliveries, d.events ≠ [] ∧ (c.presentable d.surface).isSome ∧
        ∀ e ∈ d.events, e.raw.InRange lim ∧
          if e.synthetic then (s.begun c).Repair lim who f.opcode d.surface e
          else ∃ raw, (s.begun c).Means lookup who f.opcode args d.surface raw ∧ e.raw = raw.clamp lim

/-- PRIMARY SPEC
B-1, B-6. The seat delivers what `seat_event_checked` permits. Take the seat of a session after any finite
history from its start, and a frame of its live keyboard or pointer with a valid header and arguments that
unpack. If this frame means an event to a window that is shown, there is room for it within the limits
(`Seat.State.Room`) and the stream of the pointer has a place for it (`Seat.State.Fits`: a button that goes
down was up), then the seat accepts the frame and this window gets the event.

This does not speak of `wl_seat.capabilities`, whose acceptance also depends on the numbers of new
objects. -/
def seat_event_delivered : Prop :=
  ∀ {lim : Limits} (e : Wire.Endian) (width height : Nat) (first t : Session lim)
    (xs : List (Session.Turn lim)) (s : Seat.State),
    Session.start lim e width height = .ok first → Session.Run first xs t → t.seat = some s →
    ∀ (c : Client.State lim) (lookup : Seat.Lookup) (f : Wire.Frame) (who : Seat.Sender)
      (args : List Wire.Arg) (h : Registry.Handle "wl_surface") (raw : RawEvent) (now : Nat),
    f.header.Valid lim → (c.registry.resolve s.seat).isSome → s.sender f = some who →
    who.Live s c.registry → who ≠ .seat →
    (match who.types f.opcode with
      | some ts => Wire.Arguments.unpack lim c.registry.endian ⟨f.objectId,f.opcode,ts⟩ f = .ok args
      | none => args = []) →
    (c.presentable h).isSome → (s.begun c).Room lim c.registry.endian who args →
    (s.begun c).Means lookup who f.opcode args h raw → (s.begun c).Fits raw →
    ∃ o, s.receive c lookup f none now = .ok o ∧
      ∃ d ∈ o.deliveries, d.surface = h ∧ ⟨raw.clamp lim,false⟩ ∈ d.events

/-- PRIMARY SPEC
B-1, B-6. Where the devices, the pointer, the focus and the repeats of the seat come from.

* After any finite history from the start of a session, the seat has a pointer exactly if the last mask that
  the compositor sent for it has bit 1, and a keyboard exactly if it has bit 2. Before the first mask it has
  neither. A `capabilities` event is accepted only with a mask.
* A window gets the pointer only from `wl_pointer.enter` and the focus only from `wl_keyboard.enter`. The
  event names this window, and the window is shown. The array of the keyboard has whole words, within the
  limit and each once, and exactly the keys in it are down.
* `wl_keyboard.repeat_info` sets the repeats to its rate and delay, and neither is negative. -/
def seat_state_checked : Prop :=
  (∀ {lim : Limits} (e : Wire.Endian) (width height : Nat) (first t : Session lim)
    (xs : List (Session.Turn lim)) (s : Seat.State),
    Session.start lim e width height = .ok first → Session.Run first xs t → t.seat = some s →
    s.pointer.isSome = (Session.devices xs &&& 1 != 0) ∧
    s.keyboard.isSome = (Session.devices xs &&& 2 != 0)) ∧
  ∀ {lim : Limits} (s : Seat.State) (c : Client.State lim) (lookup : Seat.Lookup) (f : Wire.Frame)
    (payload : Option ByteArray) (now : Nat) (o : Seat.Output lim),
    s.receive c lookup f payload now = .ok o →
    (s.sender f = some .seat → f.opcode = 0 → (s.capability c.registry f).isSome) ∧
    (∀ h, o.state.hover = some h → (s.begun c).hover = some h ∨
      s.sender f = some .pointer ∧ f.opcode = 0 ∧ (c.presentable h).isSome ∧ lookup h.id = some h ∧
      ∃ serial x y, Wire.Arguments.unpack lim c.registry.endian
        ⟨f.objectId,0,[.uint,.object false,.fixed,.fixed]⟩ f =
          .ok [.uint serial,.object h.id,.fixed x,.fixed y]) ∧
    (∀ h, o.state.focus = some h → (s.begun c).focus = some h ∨
      s.sender f = some .keyboard ∧ f.opcode = 1 ∧ (c.presentable h).isSome ∧ lookup h.id = some h ∧
      ∃ serial keys, Wire.Arguments.unpack lim c.registry.endian
        ⟨f.objectId,1,[.uint,.object false,.array]⟩ f = .ok [.uint serial,.object h.id,.array keys] ∧
        Seat.Snapshot lim c.registry.endian keys ∧
        ∀ code, o.state.pressed code = (Seat.announced c.registry.endian keys).contains code) ∧
    (s.sender f = some .keyboard → f.opcode = 5 →
      ∃ rate delay, Wire.Arguments.unpack lim c.registry.endian ⟨f.objectId,5,[.int,.int]⟩ f =
          .ok [.int rate,.int delay] ∧ 0 ≤ rate.toInt ∧ 0 ≤ delay.toInt ∧
        o.state.repeats = (s.begun c).repeats.info rate.toInt.toNat delay.toInt.toNat)

/-- PRIMARY SPEC
B-1, B-6. What the callers of the seat do with a frame.

* The session accepts a frame that is for the seat only if the seat accepts it with the same bytes. Then the
  sender is live, the session has the new seat, and the window gets exactly the events of this step, after
  the earlier ones. If the seat refuses the frame, so does the session, and there is no next state.
* Any other frame leaves the seat as it is, unless there was none or the compositor takes it back. Then the
  session has none or a new one.
* Whatever the loop asks of the backend, if it succeeds then the session took the steps of a history, and
  closed the window after it at most. In this history the seat accepted every frame that was for it.
* If the backend refuses, that error is the result of the callback of the loop. There is no next state.

It does not say which bytes of the stream a turn of the backend reads, because they are private there. -/
def seat_frame_passed : Prop :=
  (∀ {lim : Limits} (s : Session lim) (title app : String) (f : Wire.Frame) (payload : Option ByteArray),
    (∀ t, s.receive title app f payload = .ok t →
      if s.isInput f then s.Passed f payload t
      else t.seat = s.seat ∧ s.vacated f = false ∨ (s.seat = none ∨ s.vacated f = true) ∧ t.Renewed) ∧
    ∀ p seat why, s.isInput f = true → s.presentation = some p → s.seat = some seat →
      seat.receive s.client (fun _ => some p.surface) f payload s.now = .error why →
      ∃ err, s.receive title app f payload = .error err) ∧
  (∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Backend.State σ μ ε ρ lim) (op : Backend.History.Call μ ρ)
    (out : Backend.Output μ ε), op.invoke s = .ok (t,out) →
    ∃ xs u, Session.Run s.session xs u ∧ (t.session = u ∨ u.finish = .ok t.session) ∧
      ∀ x ∈ xs, ∀ title app f payload, x.cause = .frame title app f payload → x.before.isInput f = true →
        ∃ after, x.before.receive title app f payload = .ok after ∧ x.before.Passed f payload after) ∧
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (s : Loop.State σ μ ε ρ τ δ lim) (op : Backend.History.Call μ ρ)
    (outcome : Result (Loop.State σ μ ε ρ τ δ lim)) (why : Error),
    Loop.Callback s op outcome → op.invoke s.program = .error why → outcome = .error why

end LeanGtk.Spec
