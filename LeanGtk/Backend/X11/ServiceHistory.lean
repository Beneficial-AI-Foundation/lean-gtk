import LeanGtk.Backend.X11.History
import LeanGtk.Backend.X11.Portal

/-! # X11 service collection (review/PLAN.md §3c)

A completed ordinary display batch appends the selected records in report
order. Overflow freezes charging while preserving selected records for
failure notices. The portal skips denial records, including the ones
inserted or sanitized by the clipboard adapter.
-/

namespace LeanGtk.Driver.Loop
open WindowRoster (Owner)
open Commands (Receipt)

variable {β σ μ ε ρ : Type} {lim : Limits}

/-- The exact selected subsequence, retaining owner generations and repeated
occurrences. No decision depends on the contents of the current queue. -/
def Hooks.selected (hooks : Hooks β σ μ ε) (reports : List (Windows.Output μ ε)) :=
  (reports.flatMap (·.records.toList)).filter (fun item => (hooks.capture item.2).isSome)

private theorem Service.record_queue (b : Service β σ μ ε) (item : Owner × Receipt μ ε) :
    (b.record item).hooks = b.hooks ∧ (b.record item).pump = b.pump ∧
    (b.record item).queue.toList = b.queue.toList ++
      [item].filter (fun i => (b.hooks.capture i.2).isSome) := by
  unfold record
  cases cap : b.hooks.capture item.2 with
  | none => simp [cap]
  | some n =>
    dsimp only
    split
    · simp [cap]
    split
    · simp [cap]
    split <;> simp [cap]

private theorem Service.fold_queue (b : Service β σ μ ε) (items : List (Owner × Receipt μ ε)) :
    let next := items.foldl Service.record b
    next.hooks = b.hooks ∧ next.pump = b.pump ∧
    next.queue.toList = b.queue.toList ++ items.filter (fun i => (b.hooks.capture i.2).isSome) := by
  induction items generalizing b with
  | nil => simp
  | cons item items ih =>
    obtain ⟨hooks,pump,queue⟩ := b.record_queue item
    obtain ⟨same,kept,appended⟩ := ih (b.record item)
    refine ⟨same.trans hooks,kept.trans pump,appended.trans ?_⟩
    rw [hooks,queue,List.append_assoc,← List.filter_append]
    rfl

/-- Completion preserves the pump and appends exactly the selected sequence
even if a charge failed. The queue alone does not authorize transmission. -/
theorem Service.gather_queue (b : Service β σ μ ε) (out : X11.Multi.Output μ ε) :
    (b.gather out).hooks = b.hooks ∧ (b.gather out).pump = b.pump ∧
    (b.gather out).queue.toList = b.queue.toList ++ b.hooks.selected out.outputs.toList :=
  b.fold_queue _

/-- If a charge has already failed, every suffix keeps the first error
and leaves the cost frozen at the last successfully charged prefix. -/
theorem Service.excess_suffix (b : Service β σ μ ε) (items : List (Owner × Receipt μ ε))
    {err : Error} (failed : b.excess = some err) :
    let next := items.foldl Service.record b
    next.excess = some err ∧ next.cost = b.cost := by
  induction items generalizing b with
  | nil => exact ⟨failed,rfl⟩
  | cons item items ih =>
    have one : (b.record item).excess = some err ∧ (b.record item).cost = b.cost := by
      unfold record
      cases b.hooks.capture item.2 <;> simp [failed]
    exact ⟨(ih _ one.1).1,(ih _ one.1).2.trans one.2⟩

/-- Successful writes expose exactly the prior queue or one ordered append.
No service can appear or disappear in this call. -/
theorem State.sent_queue {s next : State β σ μ ε ρ} {out : X11.Multi.Output μ ε} {n : Nat}
    {stopAfter : Option Duration} {t : Instant} {critical : Bool}
    (ok : s.sent out n stopAfter t critical = .ok next) :
    next.service.map (·.queue.toList) = s.service.map fun b =>
      b.queue.toList ++ if s.off+n < out.display.size ∨ critical then []
        else b.hooks.selected out.outputs.toList := by
  have result := (sent_service ok).2.2
  split at result
  · rename_i short
    simp [result.1,short]
  · rename_i done
    rw [result.1]
    cases s.service with
    | none => rfl
    | some b => simp [done,(b.gather_queue out).2.2]

open X11.Multi

/-- The only extra records the scheduler may insert are refusals. A
service ignoring denials therefore selects the same ordered sequence
from visible and original reports, for either profile. -/
theorem Hooks.selected_aligned (hooks : Hooks β σ μ ε)
    (skip : ∀ cmd err, hooks.capture ⟨cmd,.denied err⟩ = none)
    {profile : Option Windows.Restricted.Profile} {edges : List (Edge σ μ ε ρ lim)}
    {raw seen : List (Windows.Output μ ε)} (aligned : Iteration.Aligned profile edges raw seen) :
    hooks.selected seen = hooks.selected raw := by
  have scrub (xs : List (Owner × Receipt μ ε)) :
      (xs.map SlotTransfer.publicReceipt).filter (fun i => (hooks.capture i.2).isSome) =
      xs.filter (fun i => (hooks.capture i.2).isSome) := by
    induction xs with
    | nil => rfl
    | cons item xs ih =>
      obtain ⟨o,cmd,req⟩ := item
      rw [List.map_cons,List.filter_cons,List.filter_cons,ih]
      cases req <;> first | rfl | simp [SlotTransfer.publicReceipt,Windows.Restricted.denial,skip]
  unfold selected
  induction aligned with
  | empty => rfl
  | more head _ ih =>
    simp only [List.flatMap_append,List.filter_append,ih]
    rcases head.records with eq | ⟨_,_,o,r,_,_,_,_,failure,report,_,rfl,eq⟩
    · rw [eq]
    rw [eq]
    split
    · cases failure <;> simp [skip]
    · rw [List.filter_append,scrub]
      cases failure <;> simp [Windows.Restricted.denial,skip]

/-- The actual portal grant ignores all denials. This applies even to
the additional backend failures from a clipboard completion. -/
theorem portals_selected_aligned (address : DBus.Address)
    (complete : Portal.Dispatch.Completion → Option μ)
    {profile : Option Windows.Restricted.Profile} {edges : List (Edge σ μ ε ρ lim)}
    {raw seen : List (Windows.Output μ ε)} (aligned : Iteration.Aligned profile edges raw seen) :
    let hooks := (portals σ μ ε address complete).hooks
    hooks.selected seen = hooks.selected raw :=
  Hooks.selected_aligned _ (fun _ _ => rfl) aligned

/-- Every new excess has an exact first failing position. Queue capacity
takes precedence over the byte budget. The final charge is the amount
already accumulated at that position, independent of later items. -/
theorem Service.first_excess (b : Service β σ μ ε) (items : List (Owner × Receipt μ ε))
    (clear : b.excess = none) {err : Error}
    (failed : (items.foldl Service.record b).excess = some err) :
    ∃ pre item post n, items = pre ++ item :: post ∧
      let prior := pre.foldl Service.record b
      prior.excess = none ∧ prior.hooks.capture item.2 = some n ∧
      (items.foldl Service.record b).cost = prior.cost ∧
      (Limits.default.check .eventQueue (prior.queue.size+1) = .error err ∨
        (Limits.default.check .eventQueue (prior.queue.size+1) = .ok () ∧
          Limits.default.check .displayReply (prior.cost+n) = .error err)) := by
  induction items generalizing b with
  | nil => simp [clear] at failed
  | cons item items ih =>
    cases one : (b.record item).excess with
    | none =>
      obtain ⟨pre,x,post,n,eq,rest⟩ := ih _ one failed
      exact ⟨item :: pre,x,post,n,by rw [eq]; rfl,rest⟩
    | some e =>
      obtain ⟨first,cost⟩ := (b.record item).excess_suffix items one
      cases Option.some.inj (first.symm.trans failed)
      cases cap : b.hooks.capture item.2 with
      | none => simp [record,cap,clear] at one
      | some n =>
        refine ⟨[],item,items,n,rfl,clear,cap,?_⟩
        dsimp only [List.foldl_cons,List.foldl_nil]
        rw [cost]
        cases queue : Limits.default.check .eventQueue (b.queue.size+1) <;>
          cases bytes : Limits.default.check .displayReply (b.cost+n) <;>
          simp [record,cap,clear,queue,bytes] at one ⊢ <;> exact one

end LeanGtk.Driver.Loop
