import LeanGtk.Backend.Wayland.DataDevice

/-! # The clipboard objects on Wayland (Plan.md §4.10 B-4, B-7; docs/wayland-clipboard-plan.md §5.3)

The statements speak of a `DataDevice.Run`: any frames from the compositor and any commands, in any
order, each of which succeeded, and between them anything that the rest of the connection does to the
table of objects. A history starts with a new connection. A step that fails ends the connection or
changes nothing, because `Output` is committed as a whole.

What the compositor does with a request is not ours to say. It ignores a `set_selection` with a serial
that is too old, and the program is not told.
-/

namespace LeanGtk.Spec
open Wayland Wayland.DataDevice
open Wayland.Wire (Arguments.unpack)
open Wayland.Registry (Handle)

/-- PRIMARY SPEC
B-4. After any history at most three offers of the compositor live: exactly those that the state
remembers as introduced, as the selection and as a drag, and they are different. No offer is destroyed
twice. An offer that lives at one time is destroyed exactly once by the time that it does not live any
more, and not before. -/
def wayland_offers_bounded : Prop :=
  ∀ (lim : Limits) (e : Wire.Endian) (r₀ : Registry.State lim) (hello : ByteArray),
    Registry.start lim e = .ok (r₀,hello) →
  ∀ (xs : List (Turn lim)) (s : DataDevice.State lim) (r : Registry.State lim), Run {} r₀ xs s r →
    (s.offers.map (·.handle)).length ≤ 3 ∧ (s.offers.map (·.handle)).Nodup ∧
    (∀ h : Handle "wl_data_offer", (r.resolve h).isSome ↔ h ∈ s.offers.map (·.handle)) ∧
    (∀ h, (sent xs).count (.destroyOffer h) ≤ 1) ∧
    ∀ (ys : List (Turn lim)) (t : DataDevice.State lim) (u : Registry.State lim), Run s r ys t u →
      ∀ h ∈ s.offers.map (·.handle),
        (sent ys).count (.destroyOffer h) = if h ∈ t.offers.map (·.handle) then 0 else 1

/-- PRIMARY SPEC
B-4, B-7. What a copy sends, in both of its cases.

If no living source has asked for the selection with the given serial, the copy sends these requests and
no others: one new source, its five types with `text/plain;charset=utf-8` first, one `set_selection`
with this source and the given serial, and then the end of the source before it, if there was one. The
packets read back as exactly these requests. The number of the source was free. The state then has this
source with the text and the serial that were given.

If the living source has asked with the same serial, the copy sends nothing. The same source stays and
has the new text, and nothing else changes. The reason: two copies can come from one key press, and the
compositor ignores the second `set_selection` with one serial without telling the program. A new source
would then never be the selection, and the end of the old one would leave the clipboard empty. -/
def wayland_copy_requests : Prop :=
  ∀ {lim : Limits} (s : DataDevice.State lim) (r : Registry.State lim) (p : Clipboard.Payload lim)
    (serial : UInt32) (out : DataDevice.Output lim), s.copy r p serial = .ok out →
    let same := fun (a : Source lim) =>
      s.source = some a ∧ (r.resolve a.handle).isSome ∧ a.serial = serial
    ((¬ ∃ a, same a) →
      ∃ m d h, s.manager = some m ∧ s.device = some d ∧ r.lookup h.id = none ∧
        out.requests =
          [.createSource m.handle h,.offer h "text/plain;charset=utf-8",.offer h "text/plain",
            .offer h "UTF8_STRING",.offer h "TEXT",.offer h "STRING",
            .setSelection d.handle h serial] ++
          (s.source.map fun old => Request.destroySource old.handle).toList ∧
        Request.Written lim out.registry.endian out.requests out.packets.toList ∧
        out.state = {s with source := some ⟨h,p,serial⟩}) ∧
    ∀ a, same a → out.requests = [] ∧ out.packets = #[] ∧ out.registry = r ∧
      out.state = {s with source := some ⟨a.handle,p,serial⟩}

/-- PRIMARY SPEC
B-7. Every `send` gives one order for the one descriptor that came with it, whatever became of the
source, and changes nothing else. The order carries a text exactly if the sender is the living source of
the last copy and the type is one of the five, and it is the text of that copy. Otherwise the descriptor
is closed. `descriptor` tells the same order before the descriptor is taken. No other frame gives an
order. -/
def wayland_send_answered : Prop :=
  (∀ {lim : Limits} (s : DataDevice.State lim) (r : Registry.State lim) (f : Wire.Frame)
    (x : Registry.Entry) (type : String) (slot : Nat),
    r.lookup f.objectId = some x → x.iface = "wl_data_source" → f.opcode = 1 →
    Arguments.unpack lim r.endian ⟨f.objectId,1,[.string false,.fd]⟩ f =
      .ok [.string (some type),.fd slot] →
    ∃ order, s.receive r f = .ok {state := s,registry := r,order := some order,packets := #[]} ∧
      s.descriptor r f = .ok (some order) ∧
      (∀ p, order = .sink p ↔ ∃ a, s.source = some a ∧ a.handle.id = f.objectId ∧
        (r.resolve a.handle).isSome ∧ type ∈ offeredTypes ∧ a.payload = p) ∧
      ((∀ p, order ≠ .sink p) → order = .discard)) ∧
  ∀ {lim : Limits} (s : DataDevice.State lim) (r : Registry.State lim) (f : Wire.Frame)
    (out : DataDevice.Output lim), s.receive r f = .ok out → out.order.isSome →
    f.opcode = 1 ∧ ∃ x, r.lookup f.objectId = some x ∧ x.iface = "wl_data_source"

/-- PRIMARY SPEC
B-7. After any history a read asks the selection for the first of `text/plain;charset=utf-8`,
`UTF8_STRING` and `text/plain` that the compositor has named for this offer. It sends this one request,
which reads back, and gives one order for its descriptor. If the compositor has named none of the three,
or there is no selection, nothing is sent and there is no order. A read changes no object. -/
def wayland_read_type : Prop :=
  ∀ (lim : Limits) (e : Wire.Endian) (r₀ : Registry.State lim) (hello : ByteArray),
    Registry.start lim e = .ok (r₀,hello) →
  ∀ (xs : List (Turn lim)) (s : DataDevice.State lim) (r : Registry.State lim), Run {} r₀ xs s r →
  ∀ (start : Nat) (out : DataDevice.Output lim), s.read r start = .ok out →
    out.state = s ∧ out.registry = r ∧
    Request.Written lim r.endian out.requests out.packets.toList ∧
    let asks := fun h type => out.requests = [.receive h type] ∧ out.order = some (.fetch start)
    let nothing := out.requests = [] ∧ out.order = none
    match s.selection with
    | none => nothing
    | some o =>
      let named := fun (t : Readable) => Named xs o.handle t.name
      (named .utf8 → asks o.handle .utf8) ∧
      (¬ named .utf8 → named .utf8String → asks o.handle .utf8String) ∧
      (¬ named .utf8 → ¬ named .utf8String → named .plain → asks o.handle .plain) ∧
      (¬ named .utf8 → ¬ named .utf8String → ¬ named .plain → nothing)

end LeanGtk.Spec
