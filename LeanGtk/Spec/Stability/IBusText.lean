import LeanGtk.Backend.IBus.Work
import LeanGtk.Backend.X11.InputMethod

/-! # IBus readers of text, keys and answers (Plan.md §4.10 B-1, B-6, §4.6 H-10, review/PLAN.md §8c)

The profile is the one of `docs/readers-ibus.md`. A position is a number of characters (Unicode scalars). -/

namespace LeanGtk.Spec
open IBus

/-- PRIMARY SPEC
B-1, B-6. What an accepted `IBusText` is.

* `Text.decode` accepts exactly the values of the form of the protocol (`Text.Written`: text and decorations are those
  of the value, attachments are free) whose text and decorations hold the limits: at most `Limits.paragraphBytes` and
  `Limits.displayReply` bytes, no NUL, at most `Limits.children` decorations, and within `Limits.nodes`.
* Every decoration has a known kind and value, and its range is ordered and ends inside the text.
* Each position that a range or a cursor may have is a boundary: the text splits there, with exactly so many characters
  before it.
* Each text has a written form, so the reader is not met by refusing all. -/
def ibus_text_bounded : Prop :=
  (∀ (lim : Limits) (v : DBus.Wire.Value) (t : Wire.Text), Wire.Text.decode lim v = .ok t ↔
    t.Written v ∧ t.text.utf8ByteSize ≤ lim.paragraphBytes ∧ t.text.utf8ByteSize ≤ lim.displayReply ∧
      '\x00' ∉ t.text.toList ∧ t.attributes.length ≤ lim.children ∧ 10 + 8*t.attributes.length ≤ lim.nodes ∧
      ∀ a ∈ t.attributes, a.start.toNat ≤ a.stop.toNat ∧ a.stop.toNat ≤ t.text.length ∧ a.Known) ∧
  (∀ (s : String) (i : Nat), i ≤ s.length → ∃ before after, s = before ++ after ∧ before.length = i) ∧
  ∀ t : Wire.Text, ∃ v, t.Written v

/-- PRIMARY SPEC
B-1, B-6. What a context takes from a message of the bus.

* A signal is accepted exactly if it comes from the owner of the context, for its path and on the interface of
  contexts, if member, signature and arguments are the written form of this signal, and if it holds the limits:
  a good text, a cursor inside it, a key with known state bits.
* It is passed over in silence exactly if it is for somebody else or its member is not read here. Everything else
  is an error.
* For each signal within the limits there is a message that is read as this signal. -/
def ibus_signal_checked : Prop :=
  ∀ (c : Wire.Context) (lim : Limits),
    (∀ m e, c.signal lim m = .ok (some e) ↔ c.Addressed m ∧ ∃ member, DBus.Export.text m 3 = some member ∧
      e.Written member ((DBus.Export.text m 8).getD "") m.body ∧ e.Fits lim) ∧
    (∀ m, c.signal lim m = .ok none ↔ ¬ c.Addressed m ∨
      ∃ member, DBus.Export.text m 3 = some member ∧ member ∉ Wire.members) ∧
    ∀ e : Wire.Signal, e.Fits lim → ∃ m, c.signal lim m = .ok (some e)

/-- PRIMARY SPEC
B-1. What an answer is. `Answers` says: a method return from the owner, with the serial of the call and the
expected signature.

* The answer to a key is accepted exactly for one boolean, and with this value. An acknowledgment has no argument.
* A new context is accepted exactly for the path of a number from 1 to 2^31 − 1 in its usual form.
* For an owner with a valid name and a call with a serial such answers exist. -/
def ibus_reply_checked : Prop :=
  (∀ (c : Wire.Context) (serial : UInt32) (m : DBus.Wire.Message),
    (∀ b, c.handled serial m = .ok b ↔ Wire.Answers c.owner serial "b" m ∧ m.body = [.atom (.boolean b)]) ∧
    ∀ u, c.acknowledged serial m = .ok u ↔ Wire.Answers c.owner serial "" m ∧ m.body = []) ∧
  (∀ (lim : Limits) (owner : String) (serial : UInt32) (m : DBus.Wire.Message) (c : Wire.Context),
    Wire.created lim owner serial m = .ok c ↔ Wire.Answers owner serial "o" m ∧ c.owner = owner ∧
      c.path.utf8ByteSize ≤ lim.displayReply ∧ m.body = [.atom (.objectPath c.path)] ∧
      ∃ n, 0 < n ∧ n ≤ 0x7fffffff ∧ c.path = Wire.contextPath n) ∧
  ∀ (owner : String) (serial : UInt32) (sig : String) (body : List DBus.Wire.Value),
    DBus.Wire.validUniqueName owner = true → serial ≠ 0 →
    ∃ m, Wire.Answers owner serial sig m ∧ m.body = body

/-- PRIMARY SPEC
B-1, B-6. Where the text and the keys of an engine come from, for each state that a connection reaches from its
start with any bytes and any steps of the application.

* A step brings no text and no key of the engine, or its outputs are exactly those of one signal. This signal is
  the first message in the unread bytes: whole, scanned by D-Bus within the limits, and what follows it stays unread.
  The bus wrote its sender, who is the owner of the context of now, and `Context.signal` accepts it.
* Every such output holds the limits, also when an older composition is shown again. -/
def ibus_signal_origin : Prop :=
  ∀ {lim : Limits} {address : DBus.Address} {client : String} {uid : UInt32} {s : Service.Link lim}
    {i : DBus.Pump.Input Service.Input} {out : DBus.Pump.Output (Service.State lim) Service.Input Service.Output lim},
    DBus.Pump.History.Reachable (Service.config lim address client) uid s → DBus.Pump.step s i = .ok out →
    ((∀ o ∈ out.messages, ¬ o.Says) ∨ Service.Origin s i out) ∧ ∀ o ∈ out.messages, o.Says → o.Bounded lim

/-- PRIMARY SPEC
B-1, B-6. What a signal does to the service. `Hears t c sender` says that the service runs, that the field with
ticket `t` has the focus, and that `c` is the context of now, settled and owned by the sender. A notice of the bus that a
name has a new owner is another matter.

* An accepted signal gives its outputs to this field. Field, context and the number of held keys stay, and nothing is sent.
* A malformed signal gives none. The service is over: it is disabled, without context, composition or held
  key, and the held keys go back to the application. Nothing that arrives later has an effect.
* A signal while no such field, context and sender agree, or one that is not read, leaves the state as it is, and gives
  nothing. -/
def ibus_signal_refused : Prop :=
  ∀ {lim : Limits} (s : Service.State lim) (sender : String) (m : DBus.Wire.Message),
    ¬ Service.OwnerNotice sender m →
    (∀ t c, s.Hears t c sender →
      (∀ e, c.signal lim m = .ok (some e) → ∃ d, s.receive (.signal sender m) = .ok d ∧
        d.messages = s.outputs t e ∧ d.commands = #[] ∧ d.model.Hears t c sender ∧ d.model.held = s.held ∧
        ∀ p, d.model.Shown p ↔ s.composed e = some p) ∧
      (∀ e, c.signal lim m = .error e → ∃ d, s.receive (.signal sender m) = .ok d ∧
        d.messages = s.disconnected ∧ (∀ o ∈ d.messages, ¬ o.Says) ∧ d.model.Over ∧
        ∀ ev, d.model.receive ev = .ok {model := d.model}) ∧
      (c.signal lim m = .ok none → s.receive (.signal sender m) = .ok {model := s})) ∧
    ((∀ t c, ¬ s.Hears t c sender) → s.receive (.signal sender m) = .ok {model := s})

/-- PRIMARY SPEC
B-6, H-10. What the host lets through, checked against the window of now.

* A text is delivered exactly if its ticket is live and it suits the editor: within the limits, without NUL, a
  cursor inside the text, and an edit that the editor accepts. Only line ends are changed (`prepared`). The adapter
  does not change.
* A key of the engine is delivered exactly if its ticket is live and its state bits are known, and it stays marked
  as made by the engine.
* A ticket is live exactly if it is that of now and its field still has the focus. Such a field is in an open
  window, is not secret and has no local composition.
* For a ticket that is not live nothing is delivered and there is no error. The only error is that of a text which
  does not suit the live editor. -/
def ibus_adapter_checked : Prop :=
  ∀ {σ μ : Type} {lim : Limits} (s : Adapter.State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim),
    (∀ t e next d, s.accept owner w (.text t e) = .ok (next,some d) ↔ next = s ∧ s.live owner w t = true ∧
      ∃ editor, w.host.route.editor = some editor ∧ d = .text (Adapter.prepared e) ∧
        Adapter.Suits editor.input e) ∧
    (∀ t k next d, s.accept owner w (.forward t k) = .ok (next,some d) ↔ next = s ∧ s.live owner w t = true ∧
      k.Known ∧ d = .synthetic k) ∧
    (∀ t, s.live owner w t = true ↔ s.ticket = some t ∧
      ∃ f, s.Follows f ∧ Adapter.focused owner w = some f) ∧
    (∀ f, Adapter.focused owner w = some f → w.closed = false ∧ w.closing = false ∧ ∃ editor,
      w.host.route.editor = some editor ∧ editor.input.secret = false ∧ editor.compose = .idle ∧
        f.target.owner = owner ∧ f.lifetime = editor.owner) ∧
    (∀ t, s.live owner w t = false → (∀ e, s.accept owner w (.text t e) = .ok (s,none)) ∧
      (∀ k, s.accept owner w (.forward t k) = .ok (s,none)) ∧
      ∀ id outcome, ∃ next, s.accept owner w (.key t id outcome) = .ok (next,none)) ∧
    ∀ out, (∃ e, s.accept owner w out = .error e) ↔ ∃ t event editor, out = .text t event ∧
      s.live owner w t = true ∧ w.host.route.editor = some editor ∧ ¬ Adapter.Suits editor.input event

/-- PRIMARY SPEC
B-1, B-6, H-10. From the socket to the window, for each state that the X11 host reaches from the start of a
connection, with any bytes, clocks, keys, focus changes and windows.

* A text goes only to the window that has the native focus, is alive and stored, and whose field of now has the
  ticket of the text. It is the character of a held key that was given back, the end of a composition, or it stands
  for an output that one accepted signal of this connection brought, and suits the editor.
* What waits for a ticket that is not current is dropped: an old field, an old context or a closed window gets nothing.
* A waiting text with a current ticket that suits the editor is delivered. -/
def ibus_text_delivery : Prop :=
  ∀ {σ μ ρ : Type} {lim : Limits} (s : X11.InputMethod.State lim) (app : Windows.State σ μ lim),
    (∀ {address : DBus.Address} {client : String} {uid : UInt32} {next : X11.InputMethod.State lim}
      {o : WindowRoster.Owner} {e : TextEvent},
      X11.InputMethod.Reachable (σ := σ) (μ := μ) (ρ := ρ) address client uid s →
      s.drain (ρ := ρ) app = (next,some (.native o (.text e))) →
      ∃ w t, (s.sync app).Current app o w t ∧
        ((∃ c, (s.sync app).Companion t c ∧ e = .commit (String.singleton c)) ∨ e = .cancel ∨
         ∃ out event editor, X11.InputMethod.ticketOf out = t ∧ X11.InputMethod.reads out = some event ∧
          X11.InputMethod.Said (lim := lim) address client uid out ∧ w.host.route.editor = some editor ∧
          e = Adapter.prepared event ∧ Adapter.Suits editor.input event)) ∧
    (∀ out, (s.sync app).Waits out →
      (∀ o w, ¬ (s.sync app).Current app o w (X11.InputMethod.ticketOf out)) →
      (s.drain (ρ := ρ) app).2 = none) ∧
    ∀ o w t e editor, (s.sync app).Current app o w t → (s.sync app).Waits (.text t e) →
      w.host.route.editor = some editor → Adapter.Suits editor.input e →
      (s.drain (ρ := ρ) app).2 = some (.native o (.text (Adapter.prepared e)))

/-- PRIMARY SPEC
B-6. A ticket that was left is never current again, however the host uses the adapter afterwards. This holds also when
the same field gets the focus back: it gets a new ticket. -/
def ibus_ticket_retired : Prop :=
  ∀ {σ μ : Type} {lim : Limits} {s t u : Adapter.State lim} {ticket : Service.Ticket},
    Adapter.Uses (σ := σ) (μ := μ) s t → Adapter.Uses (σ := σ) (μ := μ) t u →
    s.ticket = some ticket → t.ticket ≠ some ticket → u.ticket ≠ some ticket

/-- SECONDARY SPEC
B-6. Work of the readers of messages, for success and for failure. Each counted reader has the result of the real
one. Its charge is linear in the header fields, the names of the context, the decorations and the bytes of the text. A
text above `Limits.paragraphBytes` is refused before a character of it is read, so it counts only up to this limit.
One unit is one byte or list element that is looked at. The work of the D-Bus codec before is not counted. -/
def ibus_reader_work : Prop :=
  ∀ (lim : Limits) (c : Wire.Context),
    (∀ v, (Wire.Text.decodeW lim v).result = Wire.Text.decode lim v ∧ (Wire.Text.decodeW lim v).cost ≤
      36 + 2*min (Wire.bytesOf v) lim.paragraphBytes + 36*Wire.decorationsOf v) ∧
    (∀ m, (c.signalW lim m).result = c.signal lim m ∧ (c.signalW lim m).cost ≤
      68 + 6*m.fields.length + c.owner.utf8ByteSize + c.path.utf8ByteSize +
        (m.body.head?.map fun v => 36 + 3*min (Wire.bytesOf v) lim.paragraphBytes +
          36*Wire.decorationsOf v).getD 0) ∧
    ∀ (owner : String) (serial : UInt32) (m : DBus.Wire.Message),
      (Wire.createdW lim owner serial m).result = Wire.created lim owner serial m ∧
      (c.handledW serial m).result = c.handled serial m ∧
      (c.acknowledgedW serial m).result = c.acknowledged serial m ∧
      (Wire.createdW lim owner serial m).cost ≤ 272 + 4*m.fields.length + 2*owner.utf8ByteSize ∧
      (c.handledW serial m).cost ≤ 18 + 4*m.fields.length + 2*c.owner.utf8ByteSize ∧
      (c.acknowledgedW serial m).cost ≤ 17 + 4*m.fields.length + 2*c.owner.utf8ByteSize

/-- SECONDARY SPEC
B-6. Work of the adapter for one output, for success and for failure. The counted one has the result of the real one, and
passes at most three times over the text, up to `Limits.paragraphBytes`, and once over the held keys. `look` and
`trial` are what looking up the focused field in the window and trying the edit cost. They are work of the tree and
of the editor, and are assumed here, not bounded. -/
def ibus_adapter_work : Prop :=
  ∀ {σ μ : Type} {lim : Limits} (look trial : Nat) (s : Adapter.State lim) (owner : WindowRoster.Owner)
    (w : Runtime.State σ μ lim) (out : Service.Output),
    (s.acceptW look trial owner w out).result = s.accept owner w out ∧
    (s.acceptW look trial owner w out).cost ≤
      8 + look + s.held + 3*min (Adapter.carried out) lim.paragraphBytes + trial

end LeanGtk.Spec
