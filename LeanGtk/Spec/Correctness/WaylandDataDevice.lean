import LeanGtk.Backend.Wayland.Session

/-! # The seat, the session and the clipboard on Wayland (Plan.md §4.10 B-4, B-6;
docs/wayland-clipboard-plan.md §5.6)

The statements speak of a `Session.Run`: a new connection, and then any frames from the compositor and
any work of the backend, in any order, each step of which succeeded. `Session.finish` is the orderly
close and comes after such a history. What the clipboard objects themselves do is
`Spec/Correctness/WaylandSelection.lean`. The first part of `wayland_device_order` carries those
statements over to every session.
-/

namespace LeanGtk.Spec
open Wayland
open Wayland.Registry (Handle)

/-- PRIMARY SPEC
B-6. A copy gets the serial of the last key, button or keyboard-enter event that the present seat has
received. Last means the last one to arrive, whatever the numbers are, because serials wrap. If there was
no such event since the seat was bound, or if there is no device for the clipboard, then the copy is
refused with a reason and sends nothing. Such a refusal is a value and not an error of the session. -/
def wayland_serial_last : Prop :=
  ∀ {lim : Limits} (e : Wire.Endian) (width height : Nat) (s t : Session lim)
    (xs : List (Session.Turn lim)), Session.start lim e width height = .ok s → Session.Run s xs t →
    t.seat.bind (·.serial) = Session.lastSerial xs ∧
    ∀ payload : Clipboard.Payload lim,
      (∀ u, t.copy payload = .ok (.done u) → ∃ serial out,
        Session.lastSerial xs = some serial ∧
        t.clipboard.copy t.client.registry payload serial = .ok out ∧
        u.clipboard = out.state ∧ u.client.registry = out.registry ∧
        u.display = out.packets.foldl (· ++ ·) t.display) ∧
      (Session.lastSerial xs = none ∨ t.clipboard.device = none →
        ∃ why, t.copy payload = .ok (.refused why))

/-- PRIMARY SPEC
B-4. The order in which the clipboard objects come and go.

* The clipboard of a session has a history `ys` of its own, of the kind that
  `wayland_offers_bounded`, `wayland_copy_requests`, `wayland_send_answered` and `wayland_read_type`
  speak of. In it a device is asked for only while the manager and the seat live, and it is released
  only while the seat that it was made for still lives.
* At any time a device has a living manager, and its seat is the living seat of the session.
* After the orderly close no clipboard object lives: no device, no source and no offer. The manager is
  not one of them. The protocol has no request to destroy it, so it stays until the connection ends. -/
def wayland_device_order : Prop :=
  ∀ {lim : Limits} (e : Wire.Endian) (width height : Nat) (s t : Session lim)
    (xs : List (Session.Turn lim)), Session.start lim e width height = .ok s → Session.Run s xs t →
    (∃ (r₀ : Registry.State lim) (hello : ByteArray) (ys : List (DataDevice.Turn lim)),
      Registry.start lim e = .ok (r₀,hello) ∧
      DataDevice.Run {} r₀ ys t.clipboard t.client.registry ∧
      ∀ y ∈ ys,
        (∀ m d seat, .getDevice m d seat ∈ y.requests →
          (y.table.resolve m).isSome ∧ (y.table.resolve seat).isSome) ∧
        ∀ d, .releaseDevice d ∈ y.requests → ∃ z ∈ ys, ∃ m seat,
          .getDevice m d seat ∈ z.requests ∧ (y.table.resolve seat).isSome) ∧
    (∀ d, t.clipboard.device = some d →
      (t.client.registry.resolve d.handle).isSome ∧
      (∃ m, t.clipboard.manager = some m ∧ (t.client.registry.resolve m.handle).isSome) ∧
      ∃ seat, t.seat = some seat ∧ seat.seat = d.seat ∧
        (t.client.registry.resolve seat.seat).isSome) ∧
    ∀ u : Session lim, t.finish = .ok u →
      u.clipboard = {manager := t.clipboard.manager} ∧
      (∀ h : Handle "wl_data_device", u.client.registry.resolve h = none) ∧
      (∀ h : Handle "wl_data_source", u.client.registry.resolve h = none) ∧
      ∀ h : Handle "wl_data_offer", u.client.registry.resolve h = none

end LeanGtk.Spec
