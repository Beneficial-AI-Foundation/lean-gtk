import LeanGtk.Backend.X11.Multi

/-! # Closed shared-model display boundary (Plan.md §3.3–§3.4, §4.11 C-0)

The driver handles receipts in order and carries the window generation
through asynchronous callbacks. Explicit constructor applications make a
new outer, publication, frame or receipt field require review. They hold for any value of these
types. `window_runtime_footprint` says what the values are that `Windows.start`, `Windows.step` and
`Windows.resume` return, so where each output comes from.
-/

namespace LeanGtk.Spec

/-- The per-budget channels of the shared-model runtime, including the
declaration deltas and the exact owner-tagged task and effect projections. -/
def WindowFootprint {μ ε : Type} (o : Windows.Output μ ε) : Prop :=
  o = Windows.Output.mk o.processed o.events o.records o.cancelTasks o.removed o.added
    o.frames o.errors o.plan o.exit o.refused o.pointers ∧
  (∀ f ∈ o.frames, f = Windows.Frame.mk f.owner f.title f.options f.present f.focus) ∧
  (∀ r ∈ o.records, r.2 = Commands.Receipt.mk r.2.command r.2.request) ∧
  o.effects = o.records.toList.filterMap (fun r =>
    (Commands.effect? r.2.request).map (fun e => (r.1,e))) ∧
  o.tasks = o.records.toList.filterMap (fun r =>
    (Commands.task? r.2.request).map (fun t => (r.1,t)))

/-- PRIMARY SPEC
C-0. Every batch the multi-window driver can receive has only display bytes,
an optional claim boundary, per-owner upload accounting, ordered window
outputs, polling controls, display memory work, cursor refusals and the number of a
withdrawn claim. The
claim marker on a committed selection ownership request is determined by
the length of the preceding display bytes and the next connection sequence
number. It carries no clipboard text or token. Memory work identifies the
size and place of each block, bytes to copy and blocks to close. Blocks
use the display's own identifiers, never a path or descriptor.
Every task and application effect retains the receipt's owner. With the
empty effect type neither receipts nor their projection can carry app effects. -/
def multi_display_footprint : Prop :=
  (∀ (μ ε : Type) (batch : X11.Multi.Output μ ε),
    batch = X11.Multi.Output.mk batch.display batch.claim batch.uploadedOwners batch.outputs batch.more
      batch.wakeAt batch.readLimit batch.exit batch.attach batch.fills batch.released
      batch.refused batch.withdrawn ∧
    (∀ f ∈ batch.claim, f = X11.Multi.ClaimFrame.mk f.offset f.serial) ∧
    (∀ b ∈ batch.attach, b = X11.Shm.Block.mk b.offset b.segment b.size) ∧
    (∀ f ∈ batch.fills, f = X11.Shm.Fill.mk f.segment f.offset f.bytes) ∧
    batch.uploaded = batch.uploadedOwners.size ∧
    ∀ o ∈ batch.outputs, WindowFootprint o) ∧
  (∀ {σ μ ε ρ : Type} {lim : Limits} (b : X11.Multi.Batch σ μ ε ρ lim)
      (wire : X11.MultiSession.State lim) (write : X11.MultiSession.SelectionWrite wire)
      r t out,
    b.1.writingSelection → b.1.session = some wire → wire.pollSelection = .ok (some write) →
    b.2.1.size + write.sent.bytes.size ≤ lim.displayReply → X11.Multi.iteration b = .ok r →
    X11.SelectionWire.Ownership wire.client write.state.client write.sent →
    X11.Multi.completeBatch r.value = .ok (t,out) →
    out.claim = some ⟨b.2.1.size,wire.client.seq.next⟩ ∧
    out.display.extract 0 b.2.1.size = b.2.1 ∧
    out.display.extract b.2.1.size out.display.size = write.sent.bytes ∧
    b.2.1.size < out.display.size) ∧
  ∀ (μ : Type) (batch : X11.Multi.Output μ Empty) (o : Windows.Output μ Empty),
    o ∈ batch.outputs → o.effects = [] ∧
      ∀ r ∈ o.records, Commands.effect? r.2.request = none

/-- Where the output of one turn from `m` to `next` comes from. `writes` is what the keys for copy and cut
in a text field ask for in this turn, and `pastes` are the pastes into text fields that the host has not
been told before.

* It has no other channel than those of `WindowFootprint`.
* The processed messages, together with the model before, determine all new commands of the program.
  Each receipt is for a command that waited in `m`, or is one of these, or is one of `writes`, or it is
  the request of one of `pastes` with nothing but its ticket.
* Each effect and each task is the payload of a command that waited or is new, never of `writes` or
  `pastes`, sent by the same window. An effect value is the one that the application gave.
* Each frame is one publication of a declared window (`Runtime.publishWindow`), and its pixels are
  those of the frame that this window has now.
* Each refusal is also among the errors. -/
def TurnFootprint {σ μ ε ρ : Type} {lim : Limits} (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m next : Windows.Machine σ μ ε ρ lim) (out : Windows.Output μ ε) (writes : List (Cmd μ ε))
    (pastes : List (WindowRoster.Owner × Nat) := []) : Prop :=
  WindowFootprint out ∧
  (∃ o : WindowRoster.Owner, (∀ x ∈ out.processed, x.1 = o) ∧
    let new := (Windows.folded mode p m.state.model out.processed).commands
    let known := fun (x : WindowRoster.Owner × Cmd μ ε) => x ∈ m.waiting ∨ x.1 = o ∧ x.2 ∈ new
    (∀ x ∈ out.records, known (x.1,x.2.command) ∨ x.1 = o ∧ x.2.command ∈ writes ∨
      ∃ ticket, (x.1,ticket) ∈ pastes ∧ x.2 = .paste ticket) ∧
    (∀ x ∈ out.effects, known (x.1,.app x.2.2)) ∧
    ∀ x ∈ out.tasks, ∃ r ∈ out.records, r.1 = x.1 ∧ known (x.1,r.2.command) ∧
      r.2.request = .task x.2.1 x.2.2) ∧
  (∀ f ∈ out.frames, ∃ spec ∈ next.state.declared.windows, ∃ w subs,
    let post := Runtime.publishWindow mode w spec subs
    post.published = true ∧ f.present = post.ops ∧ f.title = spec.title ∧
    next.state.windows[f.owner]? = some post.state) ∧
  out.refused.toList.Sublist out.errors.toList

/-- PRIMARY SPEC
C-0. Every output of the window runtime, at the start, for a new input and for the rest of an old
one, comes from that call: from the messages it processed, from the commands that waited and from
the windows it drew (`TurnFootprint`), or it is the receipt of a clipboard write that a key press in a
text field asked for in that call, or it is the request of a paste that a text field asked for in that
call or before (`Machine.asking`). At the start the commands that wait are those of `init`, and no key was
pressed. -/
def window_runtime_footprint : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ),
    (∀ (cfg : Runtime.Config μ lim) serialize (next : Windows.Machine σ μ ε ρ lim) out,
      Windows.start p cfg mode serialize = .ok (next,out) →
      ∃ (t : Windows.Machine σ μ ε ρ lim) (first : WindowRoster.Owner), t.state.model = p.init.1 ∧
        t.waiting = p.init.2.map (first,·) ∧ TurnFootprint mode p t next out [] []) ∧
    ∀ m : Windows.Machine σ μ ε ρ lim,
      TurnFootprint mode p m (Windows.resume p m mode).1 (Windows.resume p m mode).2
        (m.fieldWrites p) (m.asking p) ∧
      ∀ input next out, Windows.step p m input mode = .ok (next,out) →
        ∃ t errors, Windows.accept m input = .ok (t,errors) ∧
          TurnFootprint mode p m next out (t.fieldWrites p) (t.asking p)

end LeanGtk.Spec
