import LeanGtk.Backend.X11.Multi

/-! # The mouse pointer on X11 (Plan.md §3.4, §4.10 B-3 to B-5; docs/requests-plan.md §5.4)

The statements speak of a `Pointer.Run`, a history of the cursors of one connection: the shapes that
the runtime reported, windows that closed, requests that were queued and requests that were refused.
`x11_cursor_loop` says that the loop of the driver makes such a history, with exactly the shapes that
its outputs report. A new connection starts with `{}`.

* **How many.** One font and one cursor for each shape, for all windows (`x11_cursor_once`).
* **What is shown.** The shape reported last (`x11_cursor_last`), sent only on a change and always the
  newest one (`x11_cursor_change`).
* **Programs without shapes** send nothing (`x11_cursor_silent`).
* **The end.** Every cursor and the font are freed before the connection is closed
  (`x11_cursor_freed`). A lost connection is not closed by us. The server then frees everything.
* **Refusal.** It does not end the run and is not tried again (`x11_cursor_refused`).

That no other code asks for cursors is not a statement. `Backend/X11/Pointer.lean` is the only one of
the running driver.
-/

namespace LeanGtk.Spec
open X11 X11.Pointer
open WindowRoster (Owner)
open Cursor (Shape)

/-- PRIMARY SPEC
B-4. A connection opens the cursor font at most once and makes at most one cursor for each shape,
however many windows and changes there are, and also after a refusal. -/
def x11_cursor_once : Prop :=
  ∀ (xs : List Step) (t : State), Run {} xs t →
    (requests xs).countP (· matches .openFont) ≤ 1 ∧
    ∀ shape, (requests xs).countP (fun | .create x _ => x == shape | _ => false) ≤ 1

/-- PRIMARY SPEC
H-1, B-4. When nothing is left to send, the last cursor attribute of each mapped window is that of the
shape reported last for it. The only exception is a shape that cannot be had, because the server or
the table of resources refused it or the font. A window for which nothing was sent has the arrow. -/
def x11_cursor_last : Prop :=
  ∀ (xs : List Step) (t : State), Run {} xs t →
    ∀ live : Owner → Option Ids.Handle, t.next false live = none →
      ∀ o, (live o).isSome → lastSent o xs = lastReport o xs ∨ t.available (lastReport o xs) = false

/-- PRIMARY SPEC
V-9. A cursor attribute is sent only on a change, and it is always that of the shape reported last.
So shapes that were replaced while the queue was blocked are never sent. It goes to the window of the
owner, with the cursor made for this shape, or None for the arrow. -/
def x11_cursor_change : Prop :=
  ∀ (before after : List Step) (t : State) (o : Owner) (w : Ids.Handle) (shape : Shape)
    (cursor made : Option Ids.Handle),
    Run {} (before ++ .sent (.install o w shape cursor) made :: after) t →
    lastSent o before ≠ shape ∧ lastReport o before = shape ∧
    (cursor = none ↔ shape = .arrow) ∧
    ∀ h, cursor = some h → ∃ font, .sent (.create shape font) (some h) ∈ before

/-- PRIMARY SPEC
V-9. As long as every reported shape is the arrow, no request about cursors is sent, not even at
the end. A program that names no shape reports none (`pointer_shape_plain`). -/
def x11_cursor_silent : Prop :=
  ∀ (xs : List Step) (t : State), Run {} xs t → (∀ r ∈ reports xs, r.2 = .arrow) → requests xs = []

/-- PRIMARY SPEC
B-4, B-5. If nothing is held any more, then every cursor and the font that this connection made were
freed, or the server refused them. The loop closes the connection only in this state. After the exit
there is a next request as long as something is held, and each one frees one resource. -/
def x11_cursor_freed : Prop :=
  (∀ (xs : List Step) (t : State), Run {} xs t → t.held = [] →
    ∀ r h, .sent r (some h) ∈ xs → r.creates = true →
      (∃ r' ∈ requests xs, r'.frees = some h) ∨ ∃ x reason, .refused x reason ∈ xs ∧ x.covers r) ∧
  (∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Multi.State σ μ ε ρ lim), s.finish = .ok t →
    s.pointer.held = []) ∧
  ∀ (s : State) (live : Owner → Option Ids.Handle), s.held ≠ [] → ∃ r h, s.next true live = some r ∧
    r.frees = some h ∧ h ∈ s.held ∧ ∀ made, (s.sent r made).held.length < s.held.length

/-- PRIMARY SPEC
B-3, B-6. An error of the server for a request about cursors, known by the tag of that request, leaves
the connection open. Every other packet is read as before. The shape is then not available, and
without the font none is. What is not available is never asked for again. -/
def x11_cursor_refused : Prop :=
  (∀ {σ μ ε ρ : Type} {lim : Limits} (s : Multi.State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (r : Bytes.Reader) (got : MultiSession.Batched lim × Option Vsync.Notice),
    s.receivePointed wire r = .ok got → s.receive wire r = .ok got ∨
      ∃ u d err x events next answer, s.receive wire r = .ok (.ready u (.response d) events next,answer) ∧
        d.response = .error err ∧ Subject.ofTag d.entry.tag = some x ∧
        got = (.ready (wire.spared u.client) (.response d) [] next,none) ∧
        (wire.spared u.client).client.closed = false) ∧
  (∀ (s : State) (reason : Error) (shape : Shape), shape ≠ .arrow →
    (s.refuse .font reason).available shape = false ∧
    (s.refuse (.cursor shape) reason).available shape = false ∧
    (s.refuse (.window shape) reason).available shape = false) ∧
  ∀ (s t : State) (xs : List Step) (shape : Shape), Run s xs t → s.available shape = false →
    t.available shape = false ∧
    ∀ r ∈ requests xs, r.subject ≠ .cursor shape ∧ r.subject ≠ .window shape

/-- PRIMARY SPEC
B-3, V-5. The loop of the driver, for one window as for several, changes the cursors only by such a
history, over any number of turns. The reports in it are exactly the shapes that the outputs of the
application name, in their order. A new loop has no cursor. A packet that the loop takes from the
history has the bytes of the request, checked by the table of resources. -/
def x11_cursor_loop : Prop :=
  (∀ {σ μ ε ρ : Type} {lim : Limits} (s t : Multi.State σ μ ε ρ lim)
    (outs : List (Windows.Output μ ε)), Multi.Turns s outs t →
    ∃ xs, Run s.pointer xs t.pointer ∧
      reports xs = outs.flatMap fun o => o.pointers.map fun p => (p.1,Shape.ofPointer p.2)) ∧
  (∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim)
    (name data : ByteArray) (mode : Runtime.Mode μ) (now : Instant) (s : Multi.State σ μ ε ρ lim)
    (out : Multi.Output μ ε) (shared vsync latching : Bool),
    Multi.start p cfg name data mode now = .ok (s,out) →
      (((s.share shared).pace vsync).latch latching).pointer = {}) ∧
  ∀ {lim : Limits} (s : State) (client : Client.State lim) (ending : Bool)
    (live : Owner → Option Ids.Handle) (w : Write lim), s.poll client ending live = .ok (some w) →
    ∀ r, w.request = some r → s.next ending live = some r ∧ ∃ x : Client.Write lim,
      client.issue r.operation r.uses r.subject.tag = .ok (some x) ∧ x.retry = false ∧
      w.bytes = x.bytes ∧ w.client = x.state

end LeanGtk.Spec
