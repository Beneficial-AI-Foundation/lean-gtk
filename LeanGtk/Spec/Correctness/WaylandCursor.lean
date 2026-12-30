import LeanGtk.Backend.Wayland.Backend

/-! # The mouse pointer on Wayland (Plan.md §3.4, §4.10 B-4 to B-6; docs/requests-plan.md §5.4)

The statements speak of a `Cursor.Run`, a history of the pointer over the only window of a connection:
the shapes that the runtime reported, the pointer that enters and leaves, the objects of
`cursor-shape-v1.xml` that come and go, and the requests. `wayland_cursor_loop` says that the driver
makes such a history. A new connection starts with `{}`.

* **What is sent.** The shape reported last with the serial of the latest enter event
  (`wayland_cursor_request`), at most once for each of the two (`wayland_cursor_once`), and none is
  forgotten (`wayland_cursor_last`).
* **When nothing is sent.** Without the global (`wayland_cursor_absent`), and while the pointer is
  outside (`wayland_cursor_request`, `wayland_cursor_enter`).
* **The value** is one that the protocol has (`wayland_cursor_value`).
* **The objects** are given back (`wayland_cursor_closed`).

What the compositor then shows is not ours to say. The protocol has no answer to a request.
-/

namespace LeanGtk.Spec
open Wayland Wayland.Cursor
open Wayland.Wire (Arguments.decode)

/-- PRIMARY SPEC
H-1, B-5. Each request has the serial of the latest enter event, and the pointer has not left since. It
has the shape that the runtime reported last, or the arrow if there was no report. The compositor does
not have this shape yet, and the request goes to the living device. -/
def wayland_cursor_request : Prop :=
  ∀ (before after : List Cursor.Event) (t : Cursor.State) (r : Cursor.Request),
    Run {} (before ++ .sent r :: after) t →
    lastEnter before = some r.serial ∧ r.shape = lastReport before ∧
    lastSent before ≠ some r.shape ∧ lastDevice before = some r.device

/-- PRIMARY SPEC
V-9. There are at most as many requests as enter events and reports together. The runtime reports only
changes (`pointer_shape_once`). -/
def wayland_cursor_once : Prop :=
  ∀ (xs : List Cursor.Event) (t : Cursor.State), Run {} xs t →
    (requests xs).length ≤ (enters xs).length + (reports xs).length

/-- PRIMARY SPEC
H-1. If no request is missing while the pointer is inside and there is a device, then the shape sent
since the latest enter event is the one reported last. -/
def wayland_cursor_last : Prop :=
  ∀ (xs : List Cursor.Event) (t : Cursor.State), Run {} xs t → t.next = none →
    (lastEnter xs).isSome → (lastDevice xs).isSome → lastSent xs = some (lastReport xs)

/-- PRIMARY SPEC
V-9, B-4. As long as the global was not bound there is no device and no request. Without the offer
nothing is bound, and each function that sends for the shapes then leaves the session, the table of
objects and the bytes as they are. -/
def wayland_cursor_absent : Prop :=
  (∀ (xs : List Cursor.Event) (t : Cursor.State), Run {} xs t → (∀ m, .bound m ∉ xs) →
    requests xs = [] ∧ t.manager = none ∧ t.device = none) ∧
  ∀ {lim : Limits} (s : Cursor.State) (r : Registry.State lim), s.manager = none → s.device = none →
    (r.find? managerName = none → s.bind r = .ok (s,r,#[])) ∧
    (∀ pointer, s.attach r pointer = .ok (s,r,#[]) ∧ s.detach r pointer = .ok (s,r,#[])) ∧
    s.unbind r = .ok (s,r,#[]) ∧
    ∀ u : Session lim, u.cursor = s → u.showPointer = .ok u

/-- PRIMARY SPEC
B-2. The number of a shape is one of the enumeration in every version of the protocol, so the
compositor never has to refuse it with `invalid_shape`. Different shapes have different numbers. The
bytes of a request read back as `set_shape` with its serial and this number. -/
def wayland_cursor_value : Prop :=
  (∀ (x : PointerShape) (version : UInt32), 1 ≤ code x ∧ code x ≤ lastShape version) ∧
  (∀ x y : PointerShape, code x = code y → x = y) ∧
  ∀ (lim : Limits) (e : Wire.Endian) (r : Cursor.Request) (bytes : ByteArray),
    r.encode lim e = .ok bytes →
      Arguments.decode lim e ⟨r.device.id,1,[.uint,.uint]⟩ bytes = .ok [.uint r.serial,.uint (code r.shape)]

/-- PRIMARY SPEC
B-4, B-6. What a frame of the compositor means for the pointer. It enters only if the frame is an enter
event of the living pointer, and then with the serial of that event. A global is bound only while the
compositor offers it. No frame makes a report or a request by itself. The shapes and the seat always
agree whether the pointer is over the window, and outside no request is missing. -/
def wayland_cursor_enter : Prop :=
  (∀ {lim : Limits} (s t : Session lim) (title app : String) (f : Wire.Frame)
    (keymap : Option ByteArray), s.receive title app f keymap = .ok t →
    (∃ xs, Run s.cursor xs t.cursor ∧ reports xs = [] ∧ requests xs = [] ∧
      (∀ n ∈ enters xs, s.Entered f n) ∧
      ∀ m, .bound m ∈ xs → t.client.registry.global? m.global.name = some m.global) ∧
    (s.Aligned → t.Aligned)) ∧
  ∀ {lim : Limits} (s : Session lim), s.Aligned → s.seat.all (·.hover.isNone) → s.cursor.next = none

/-- PRIMARY SPEC
B-4. The device is destroyed before the manager. After the orderly close of a session, and after the
global was given up, both are gone. -/
def wayland_cursor_closed : Prop :=
  (∀ (before after : List Cursor.Event) (t : Cursor.State),
    Run {} (before ++ .unbound :: after) t → lastDevice before = none) ∧
  (∀ {lim : Limits} (s t : Session lim), s.finish = .ok t →
    t.cursor.manager = none ∧ t.cursor.device = none ∧ t.cursor.inside = none) ∧
  ∀ {lim : Limits} (s : Cursor.State) (r : Registry.State lim) (out : Cursor.Step lim),
    s.unbind r = .ok out → out.1.manager = none ∧ out.1.device = none

/-- PRIMARY SPEC
B-6, V-5. The loop of the driver changes the pointer only by such a history, over any number of turns.
The reports in it are exactly the shapes that the outputs of the runtime name, in their order. A turn
reads at most one frame (`wayland_cursor_enter`) and then sends at most one request, as its last bytes.
When the driver may wait for the compositor, no request is missing. A new loop has a new pointer. -/
def wayland_cursor_loop : Prop :=
  (∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Backend.State σ μ ε ρ lim)
    (outs : List (LeanGtk.Backend.Output μ ε)), Backend.Turns s outs t →
    (∃ xs, Run s.session.cursor xs t.session.cursor ∧ reports xs = outs.flatMap Backend.told) ∧
    (s.session.Aligned → t.session.Aligned)) ∧
  (∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Backend.State σ μ ε ρ lim) (input : HostInput μ ρ)
    (bytes : ByteArray) (result : Result ByteArray) (out : LeanGtk.Backend.Output μ ε),
    Backend.step s input = .ok (t,out) ∨ Backend.keymap s bytes = .ok (t,out) ∨
      Backend.served s = .ok (t,out) ∨ Backend.pasted s result = .ok (t,out) →
      Backend.Turn s t out ∧ (Backend.Rests t out → t.session.cursor.next = none)) ∧
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim)
    (mode : Runtime.Mode μ) (now : Instant) (asks : ε → Bool) (held : Bool) (s : Backend.State σ μ ε ρ lim)
    (out : LeanGtk.Backend.Output μ ε), Backend.start p cfg mode now asks held = .ok (s,out) →
      Backend.told out = [] ∧ (∃ xs, Run {} xs s.session.cursor ∧ reports xs = [] ∧
        enters xs = [] ∧ requests xs = []) ∧ s.session.Aligned

end LeanGtk.Spec
