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

`seat_stream_read` says which bytes of the stream a step reads. -/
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

/-- PRIMARY SPEC
B-1, B-6. The way from the bytes of the compositor to the session.

* The first bytes of a connection are read from their beginning. Later ones come behind the unread ones, and
  work that is left from earlier frames does not touch the unread bytes.
* If a step reads bytes (`Backend.State.incoming`) and they are no frame, that is its error. If the frame is
  not complete, the bytes stay, and the program gets nothing.
* If a group of pointer samples waits and the frame is not from a live pointer, the samples go to the program
  first. The frame stays unread, and the session takes no frame in this step. A later step reads it.
* Otherwise the session is asked about exactly this frame. If the frame needs a descriptor, it waits, and the
  program gets nothing. If not, the session gets it. An error of the session is the error of the step. If the
  session accepts, only what comes after the frame is unread.

An error has no next state and no output. So a refused frame leaves nothing behind. -/
def seat_stream_read : Prop :=
  (∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim)
    (mode : Runtime.Mode μ) (now : Instant) (asks : ε → Bool) (held : Bool) (s : Backend.State σ μ ε ρ lim) (out : Backend.Output μ ε)
    (b : ByteArray), Backend.start p cfg mode now asks held = .ok (s,out) → b.size ≤ lim.displayReply →
    s.incoming (.display b) = some (b,0)) ∧
  (∀ {σ μ ε ρ : Type} {lim : Limits} (s : Backend.State σ μ ε ρ lim) (b : ByteArray), s.settled = true →
    s.unread.1.size + b.size ≤ lim.displayReply → s.incoming (.display b) = some (s.unread.1 ++ b,s.unread.2)) ∧
  (∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Backend.State σ μ ε ρ lim) (out : Backend.Output μ ε),
    s.unfinished = true → s.incoming .pump = none → Backend.step s .pump = .ok (t,out) →
    t.unread = s.unread ∧ t.unfinished = true) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s : Backend.State σ μ ε ρ lim) (input : HostInput μ ρ) (b : ByteArray)
    (k : Nat), s.incoming input = some (b,k) →
    let c := s.session.clear
    match Wire.Frame.scan lim s.cfg.endian b k with
    | .error why => Backend.step s input = .error why
    | .ok (.need _) => ∀ t out, Backend.step s input = .ok (t,out) →
        t.unread = (b.extract k b.size,0) ∧ t.unfinished = false ∧ out.outputs = #[]
    | .ok (.done f stop) =>
      let rest := if stop < b.size then (b,stop) else ({},0)
      if s.grouped = true ∧ Backend.pointing c f = false then
        ∀ t out, Backend.step s input = .ok (t,out) → t.unread = (b,k) ∧ t.unfinished = true ∧
          t.grouped = false ∧ t.halted = none ∧ Backend.Answered c t out
      else match c.ancillary f with
        | .error why => Backend.step s input = .error why
        | .ok (some what) => ∀ t out, Backend.step s input = .ok (t,out) →
            t.halted = some f ∧ t.descriptor = some what ∧ t.unread = rest ∧ out.outputs = #[] ∧
            t.grouped = s.grouped
        | .ok none => match c.receive s.cfg.title s.cfg.appId f none with
          | .error why => Backend.step s input = .error why
          | .ok u => ∀ t out, Backend.step s input = .ok (t,out) →
              t.unread = rest ∧ t.halted = none ∧ Backend.Answered u t out

/-- PRIMARY SPEC
B-1, B-6. A frame that the seat refuses ends the run with the seat's own error. Take a frame for the seat.

* The step reads it from the bytes of the compositor, no other group of samples has to go first, and it needs
  no descriptor. If `Seat.State.receive` refuses it, `Backend.step` gives the same error, and so does the
  callback of the loop.
* Or it is a keymap that waits for its bytes. If the seat refuses it with these bytes, `Backend.keymap` gives
  the same error, and so does the callback of the loop. A wrong number of bytes is an error, too.

There is no next state then and no output, so no event of the frame reaches the program. -/
def seat_stream_refused : Prop :=
  ∀ {σ μ ε ρ τ δ : Type} {lim : Limits} (l : Loop.State σ μ ε ρ τ δ lim),
    let s := l.program
    let c := s.session.clear
    (∀ (input : HostInput μ ρ) (b : ByteArray) (k stop : Nat) (f : Wire.Frame) (p : Presentation.State lim)
      (seat : Seat.State) (why : Error), s.incoming input = some (b,k) →
      Wire.Frame.scan lim s.cfg.endian b k = .ok (.done f stop) →
      (s.grouped = false ∨ Backend.pointing c f = true) → c.isInput f = true → c.ancillary f = .ok none →
      c.presentation = some p → c.seat = some seat →
      seat.receive c.client (fun _ => some p.surface) f none c.now = .error why →
      Backend.step s input = .error why ∧
        ∀ outcome, Loop.Callback l (.step input) outcome → outcome = .error why) ∧
    ∀ (b : ByteArray) (n : Nat) (f : Wire.Frame), s.halted = some f → s.descriptor = some (.keymap n) →
      (b.size ≠ n → ∃ why, Backend.keymap s b = .error why ∧
        ∀ outcome, Loop.Callback l (.keymap b) outcome → outcome = .error why) ∧
      ∀ (p : Presentation.State lim) (seat : Seat.State) (why : Error), b.size = n → c.isInput f = true →
        c.keymapSize f = .ok (some n) → c.presentation = some p → c.seat = some seat →
        seat.receive c.client (fun _ => some p.surface) f (some b) c.now = .error why →
        Backend.keymap s b = .error why ∧
          ∀ outcome, Loop.Callback l (.keymap b) outcome → outcome = .error why

/-- PRIMARY SPEC
B-1, B-6. The step accepts the frames of the seat that it should. Take a connected window whose program runs.
The step reads a frame for the seat from the bytes, and no other group of samples has to go first.

* The session accepts it, and it is a sample of the pointer that has a place in its group, or it gives the
  window no event while no group waits. What waits to be sent then can be sent. So the step succeeds, and the
  new samples stand behind the earlier ones.
* The frame needs a descriptor, and what waits can be sent. So the step succeeds and the frame waits. When
  the announced number of bytes comes, the session accepts the frame with them and no group waits, then
  `Backend.keymap` succeeds.

For frames that go on to the program in the same step, success also depends on the program's own turn. That
is not said here. -/
def seat_stream_accepted : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (s : Backend.State σ μ ε ρ lim),
    let c := s.session.clear
    s.connected = true →
    (∀ (input : HostInput μ ρ) (b : ByteArray) (k stop : Nat) (f : Wire.Frame),
      s.incoming input = some (b,k) → Wire.Frame.scan lim s.cfg.endian b k = .ok (.done f stop) →
      (s.grouped = false ∨ Backend.pointing c f = true) →
      (∀ u, s.runtime.isSome → c.isInput f = true → c.ancillary f = .ok none →
        c.receive s.cfg.title s.cfg.appId f none = .ok u → Backend.Sendable u →
        (Backend.pointing c f = true ∧ f.opcode ≠ 5 ∧ s.samples.length + u.events.length ≤ lim.eventQueue ∨
          (Backend.pointing c f = false ∨ f.opcode = 5) ∧ s.grouped = false ∧ u.events = []) →
        ∃ t out, Backend.step s input = .ok (t,out) ∧ t.samples = s.samples ++ u.events ∧ t.halted = none) ∧
      ∀ what v, c.ancillary f = .ok (some what) → c.flush = .ok v →
        ∃ t out, Backend.step s input = .ok (t,out) ∧ t.halted = some f ∧ t.descriptor = some what) ∧
    ∀ (b : ByteArray) (f : Wire.Frame) (u : Session lim), s.ended = false → s.runtime.isSome →
      s.halted = some f → s.descriptor = some (.keymap b.size) → s.grouped = false → c.isInput f = true →
      c.receive s.cfg.title s.cfg.appId f (some b) = .ok u → Backend.Sendable u →
      ∃ t out, Backend.keymap s b = .ok (t,out)

/-- PRIMARY SPEC
B-1, S-6. The work of the keymap decoder, for every input: a keymap, an error at any place, a cut one and
one that is too large. `XkbKeymap.Work.decodeW` is the decoder with a count, and gives the same keymap or
the same error as `XkbKeymap.decode`. The count is at most 115,000 for each byte and 16,000 more, and no byte
beyond the limits counts: `displayReply` and 262,144. An input beyond them is refused for at most 9 units,
unread.

One unit is a visit of a character, a token or an entry of a table, or a fixed number of comparisons with
words of the format. The loops over the input are counted round by round, also those before an error. What
the library does with one string or list is charged by its size. A keysym is charged 1,024 for the fixed
tables of names. Each operation on a tree is charged all of its entries, at most 4,096, and this makes the
large factor. The bound assumes that a `push` costs one unit, thus that the array or string is not shared. It
leaves out the allocator, the reading of the descriptor and the elapsed time. -/
def wayland_keymap_work : Prop :=
  ∀ (lim : Limits) (b : ByteArray),
    (XkbKeymap.Work.decodeW lim b).result = XkbKeymap.decode lim b ∧
    (XkbKeymap.Work.decodeW lim b).cost ≤ 115000 * min b.size (min lim.displayReply 262144) + 16000 ∧
    (b.size > min lim.displayReply 262144 → (XkbKeymap.Work.decodeW lim b).cost ≤ 9)

/-- PRIMARY SPEC
B-1, S-6. The work of the reader of arguments, for every schema and every frame. `Arguments.unpackW` is
`Arguments.unpack` with a count and gives the same arguments or the same error. The count is at most 3 for each
byte of the body, 10 for each argument of the schema and 19 more, for success and for failure.

One unit is one byte that is looked at or copied, one step over the list of types or of arguments, or a fixed
number of operations on words. The copy and the search in a string are charged only when its bytes are there, so
a false length costs nothing. The count leaves out the allocator and the elapsed time. -/
def wayland_arguments_work : Prop :=
  ∀ (lim : Limits) (e : Wire.Endian) (s : Wire.Schema) (f : Wire.Frame),
    (Wire.Arguments.unpackW lim e s f).result = Wire.Arguments.unpack lim e s f ∧
    (Wire.Arguments.unpackW lim e s f).cost ≤ 3 * f.body.size + 10 * s.types.length + 19

/-- PRIMARY SPEC
B-1, S-6. The price of one operation on the tables of the Wayland client, for every state of them.

* A table has at most `lim.nodes` objects, retired ones included, and a client at most `lim.eventQueue` windows.
  Both hold for each value of the types, so no history is needed.
* A search for a handle, a new object of the client or of the server, a destroyed one and an acknowledged one
  visit one, three, two, two and two paths of the tree. A path has at most `levels lim.nodes` entries, which is
  three times the number of binary digits. To this come the names of the interfaces.
* Whether a surface can be presented takes one pass over the windows and three searches.

Each counted function gives what the real one gives, also the error. One unit is one visited entry or window, one
character of a name, or a fixed number of operations on words. Opening and closing a window are not counted. -/
def wayland_tables_work : Prop :=
  ∀ {lim : Limits} (r : Registry.State lim) (c : Client.State lim),
    let path := TreeWork.levels lim.nodes
    r.table.size ≤ lim.nodes ∧ c.opened ≤ lim.eventQueue ∧
    (∀ {iface : String} (h : Registry.Handle iface),
      ((r.resolveW h).result = .ok (r.resolve h) ∧ (r.resolveW h).cost ≤ path + iface.utf8ByteSize + 5) ∧
      ((r.retireW h).result = r.retire h ∧ (r.retireW h).cost ≤ 2 * path + iface.utf8ByteSize + 7) ∧
      ∀ (name : String) (version : UInt32), (r.childW h name version).result = r.child h name version ∧
        (r.childW h name version).cost ≤ 3 * path + iface.utf8ByteSize + 2 * name.length + 39) ∧
    (∀ (id : UInt32) (name : String) (version : UInt32),
      (r.serverW id name version).result = r.server id name version ∧
      (r.serverW id name version).cost ≤ 2 * path + 2 * name.length + 32) ∧
    (∀ id : UInt32, (r.deleteIdW id).result = r.deleteId id ∧ (r.deleteIdW id).cost ≤ 2 * path + 4) ∧
    ∀ h : Registry.Handle "wl_surface", (c.presentableW h).result = .ok (c.presentable h) ∧
      (c.presentableW h).cost ≤ c.opened + 3 * path + 100

/-- PRIMARY SPEC
B-1, S-6. The work of the seat for one frame, for every input: a good frame, an error at any place, and a
frame that means nothing here. `Seat.Work.receiveW` is `Seat.State.receive` with a count, and gives the same
output or the same error.

* For any state the count is at most 6 for each byte of the body, 6 `price`, 80 for each button that is held,
  `keysCost` and 1,500 more. `keysCost` is n·(2n + 8) for a snapshot of n keys, where n is at most a quarter of
  the body and at most `eventQueue`, then the count of the keymap decoder for the bytes of the descriptor, and 2
  for each key that is down and each key of the keymap.
* After any history of a session from its start, the state of the seat is itself within the limits. Then the
  bound has only the body, the bytes of the descriptor and the limits in it.
* A frame whose header is not allowed is refused for at most 8 units. An allowed one has at most 65,532 bytes.

`price` is the number of windows, three paths in the table of objects and 100 more: one operation on the tables of
the client costs no more (`wayland_tables_work`). The `lookup` of the caller is any function, and a call of it is
one unit. A session passes a function that is constant. One unit is a visit of a key, a button, an event or an
entry of a tree, or a fixed number of operations on words. The keys of a snapshot, the inputs of the pointer
stream, the arguments of the frame and the searches in the tables are counted step by step. An operation on the
keys that are down is charged all of them. A new request, which has at most one argument, is charged 256. The
count leaves out the allocator, the reading of the descriptor and the elapsed time. -/
def seat_event_work : Prop :=
  (∀ {lim : Limits} (s : Seat.State) (c : Client.State lim) (lookup : Seat.Lookup) (f : Wire.Frame)
    (payload : Option ByteArray) (now : Nat),
    let counted := Seat.Work.receiveW s c lookup f payload now
    let price := c.opened + 3 * TreeWork.levels lim.nodes + 100
    counted.result = s.receive c lookup f payload now ∧
    counted.cost ≤ 6 * f.body.size + 6 * price + 80 * s.stream.held.length + 1500 +
      Seat.Work.keysCost lim s f payload ∧
    (¬ f.header.Valid lim → counted.cost ≤ 8)) ∧
  ∀ {lim : Limits} (e : Wire.Endian) (width height : Nat) (first t : Session lim)
    (xs : List (Session.Turn lim)) (s : Seat.State),
    Session.start lim e width height = .ok first → Session.Run first xs t → t.seat = some s →
    ∀ (c : Client.State lim) (lookup : Seat.Lookup) (f : Wire.Frame) (payload : Option ByteArray)
      (now : Nat), let n := min (f.body.size / 4) lim.eventQueue
      (Seat.Work.receiveW s c lookup f payload now).cost ≤
        6 * f.body.size + 18 * TreeWork.levels lim.nodes + 31600 + n * (2 * n + 8) +
        (match payload with
          | none => 0
          | some b => 115000 * min b.size (min lim.displayReply 262144) + 16000) + 8 * lim.eventQueue

end LeanGtk.Spec
