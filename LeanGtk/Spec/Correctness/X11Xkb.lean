import LeanGtk.Backend.X11.Windows

/-! # The XKB extension on the X11 connection (Plan.md §4.10 B-3, B-6)

`docs/requests-plan-2.md` §4.2, row 24.2. The encoder and the decoders of the messages are in
`Spec/Stability/X11XkbWire.lean`. That a real server answers and reports a change as assumed here
is tested by `scripts/x11-keys.sh`, not proved.
-/

namespace LeanGtk.Spec
open X11 X11.Wire X11.Client

/-- The same connection without any memory of XKB. This is also the state of a client that never
asked, and by `x11_xkb_refused` the state after a negative answer. -/
def withoutXkb {lim : Limits} (s : Client.State lim) : Client.State lim := {s with xkb := {}}

/-- What a client without XKB makes of the same packet: a notice of XKB is an unknown event. -/
def coreMessage : Message → Message
  | .keyboard .. => .ignored
  | msg => msg

/-- PRIMARY SPEC
B-3, B-6. XKB changes nothing else on the connection. Whatever is known about XKB, every request
that is not about XKB gives the same bytes, serial and resources as without it, and every packet
gives the same message and the same state of everything else. The one difference is that a notice
of a new layout, which is ignored without XKB, is reported. -/
def x11_xkb_apart : Prop :=
  (∀ (lim : Limits) (s : Client.State lim) op auth tag w, aboutKeyboard op = false →
    s.issue op auth tag = .ok w →
    (withoutXkb s).issue op auth tag = .ok (w.map fun w => {w with state := withoutXkb w.state})) ∧
  (∀ (lim : Limits) (s t : Client.State lim) r next msg,
    s.receive r = .ok (.ready t msg next) →
    (withoutXkb s).receive r = .ok (.ready (withoutXkb t) (coreMessage msg) next)) ∧
  (∀ (lim : Limits) (s : Client.State lim) r n, s.receive r = .ok (.need n) →
    (withoutXkb s).receive r = .ok (.need n))

/-- PRIMARY SPEC
B-3, B-6. A client that got no answer or a negative one works as before XKB was built in. It reads
every event with the older reading `routeCore`, stays without XKB after every packet, can send no
XKB request except the question whether the extension exists, and reads the key tables without the
layout bits. -/
def x11_xkb_off : Prop :=
  ∀ (lim : Limits) (s : Client.State lim), s.xkb = {} →
    (∀ e, s.route e = s.routeCore e) ∧
    (∀ r t msg next, s.receive r = .ok (.ready t msg next) →
      t.xkb = {} ∧ ∀ n k, msg ≠ .keyboard n k) ∧
    (∀ ext op auth tag w, s.issue (.xkb ext op) auth tag = .ok (some w) → w.retry = true) ∧
    ∀ (m : MultiSession.State lim) keys mods, m.client = s →
      m.table? keys mods = Keymap.ofReplies s.info.minKeycode s.info.maxKeycode keys mods

/-- PRIMARY SPEC
B-3, B-6. The answers that turn XKB off leave nothing behind. If the server does not have the
extension, answers `UseExtension` with no, or refuses it with an error, the state afterwards is
the one of a client that never asked, and the connection stays open. -/
def x11_xkb_refused : Prop :=
  (∀ (lim : Limits) (s t : Client.State lim) r next d,
    s.receive r = .ok (.ready t (.response d) next) →
    s.xkb.version = none → s.xkb.selected = none →
    ((s.xkb.extension? = none ∧ s.xkb.query = some d.state.acknowledged ∧
        ∃ n op event error, d.response = .reply ⟨n,.extension false op event error⟩) ∨
      (∃ n v, d.response = .reply ⟨n,.xkb v⟩ ∧ v.supported = false) ∨
      ∃ err ext, d.response = .error err ∧ s.xkb.extension? = some ext ∧
        d.entry.opcode = ext.opcode) →
    t.xkb = {}) ∧
  ∀ (lim : Limits) (s u : Client.State lim) r next d err ext,
    s.receivePeers r = .ok (.ready u (.response d) next) → d.response = .error err →
    s.xkb.extension? = some ext → d.entry.opcode = ext.opcode →
    ∃ t, s.receiveKeyed r = .ok (.ready t .ignored next) ∧ t.closed = false ∧ t.xkb = u.xkb ∧
      t.ids = u.ids ∧ t.seq = u.seq

/-- PRIMARY SPEC
B-3, B-6. An event is taken for a new layout exactly when XKB is on, the event has the code of the
extension and one of the two kinds that report a change, the server and not another client sent
it, and it is not older than our `SelectEvents`. An event that the older reading knows is never
taken for one. -/
def x11_xkb_notice : Prop :=
  ∀ (lim : Limits) (s : Client.State lim) (e : ServerEvent) (n : Nat) (k : Xkb.Notice),
    s.route e = .keyboard n k ↔
      s.routeCore e = .ignored ∧ eventSerial s.seq e = some n ∧
      (∃ first, s.xkb.selected = some first ∧ first ≤ n) ∧
      ∃ ext, s.xkb.ready? = some ext ∧ ext.valid ∧ e.sent = false ∧ e.code = ext.firstEvent ∧
        detail? e.data = some k.kind

/-- PRIMARY SPEC
B-6. After such a notice no window keeps its old key table and new ones have been asked for. After
a packet that is ignored, as every other event of the extension, all windows keep theirs. -/
def x11_xkb_reload : Prop :=
  ∀ (lim : Limits) (s t : MultiSession.State lim) r msg batches next,
    s.receiveBatches r = .ok (.ready t msg batches next) →
    t.client.closed = false → s.closing = false →
    (∀ n k, msg = .keyboard n k → s.tabled = true →
      t.reloading = true ∧ ∀ w ∈ t.slots, w.translation.keymap = none) ∧
    (msg = .ignored → t.slots = s.slots)

/-- SECONDARY SPEC
B-3. XKB counts as on only after a positive answer, and only once `SelectEvents` has been sent
under the extension that the server named. -/
def x11_xkb_ready : Prop :=
  ∀ (lim : Limits) (s : Client.State lim) op auth tag w,
    s.issue op auth tag = .ok (some w) → s.xkb.ready? = none →
    ∀ ext, w.state.xkb.ready? = some ext →
      ∃ v selection, s.xkb.version = some v ∧ s.xkb.extension? = some ext ∧
        w.out.op = .xkb ext (.selectEvents selection)

end LeanGtk.Spec
