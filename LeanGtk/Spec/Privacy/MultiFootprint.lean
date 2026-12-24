import LeanGtk.Backend.X11.Multi

/-! # Closed shared-model display boundary (Plan.md §3.3–§3.4, §4.11 C-0)

The driver handles receipts in order and carries the window generation
through asynchronous callbacks. Explicit constructor applications make a
new outer, publication, frame or receipt field require review.
-/

namespace LeanGtk.Spec

/-- The per-budget channels of the shared-model runtime, including the
declaration deltas and the exact owner-tagged task and effect projections. -/
def WindowFootprint {μ ε : Type} (o : Windows.Output μ ε) : Prop :=
  o = Windows.Output.mk o.processed o.events o.records o.cancelTasks o.removed o.added
    o.frames o.errors o.plan o.exit o.refused ∧
  (∀ f ∈ o.frames, f = Windows.Frame.mk f.owner f.title f.options f.present f.focus) ∧
  (∀ r ∈ o.records, r.2 = Commands.Receipt.mk r.2.command r.2.request) ∧
  o.effects = o.records.toList.filterMap (fun r =>
    (Commands.effect? r.2.request).map (fun e => (r.1,e))) ∧
  o.tasks = o.records.toList.filterMap (fun r =>
    (Commands.task? r.2.request).map (fun t => (r.1,t)))

/-- PRIMARY SPEC
C-0. Every batch the multi-window driver can receive has only display bytes,
per-owner upload accounting, ordered window outputs, polling controls and work on memory
shared with the display server: the size and place of a new block, bytes to copy to a block,
and blocks to close. Blocks are named by the display's own identifiers, never by a path or a
descriptor.
Every task and application effect retains the receipt's owner. With the
empty effect type neither receipts nor their projection can carry app effects. -/
def multi_display_footprint : Prop :=
  (∀ (μ ε : Type) (batch : X11.Multi.Output μ ε),
    batch = X11.Multi.Output.mk batch.display batch.uploadedOwners batch.outputs batch.more
      batch.wakeAt batch.readLimit batch.exit batch.attach batch.fills batch.released ∧
    (∀ b ∈ batch.attach, b = X11.Shm.Block.mk b.offset b.segment b.size) ∧
    (∀ f ∈ batch.fills, f = X11.Shm.Fill.mk f.segment f.offset f.bytes) ∧
    batch.uploaded = batch.uploadedOwners.size ∧
    ∀ o ∈ batch.outputs, WindowFootprint o) ∧
  ∀ (μ : Type) (batch : X11.Multi.Output μ Empty) (o : Windows.Output μ Empty),
    o ∈ batch.outputs → o.effects = [] ∧
      ∀ r ∈ o.records, Commands.effect? r.2.request = none

end LeanGtk.Spec
