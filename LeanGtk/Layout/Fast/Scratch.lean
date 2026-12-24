import LeanGtk.Layout.Fast.Session

/-! # Reused storage for layout passes (Plan.md §4.12 P-1, §8.4 "memory")

Each container collects its measured children in an array that dies when the
parent has placed them. Lend that array from a pool instead, and take it back
empty. The boundary pass borrows its child array in the same way. Its hit
flags are part of the retained result, so they are never lent.

Buffers are cleared by popping, which keeps the storage of an unshared array.
The last buffer returned is the first one lent, so a repeated tree gives each
depth the buffer it had before. A pool keeps at most `Limits.nodes` slots in
total. A buffer that would exceed this is released.
This module is opt-in. Nothing in the default pipeline imports it.
-/

namespace LeanGtk.LayoutScratch

/-- An idle array and the largest size it is known to have reached. The logical
size says nothing about storage, so the peak is what the pool accounts for. -/
structure Buffer (α : Type) where
  items : Array α
  peak : Nat
  fits : items.size ≤ peak
  positive : 0 < peak

/-- Idle buffers with arbitrary contents, most recently used first. -/
structure Pool (α : Type) (lim : Limits) where
  buffers : List (Buffer α) := []
  held : Nat := 0
  held_eq : held = (buffers.map Buffer.peak).sum := by rfl
  bounded : held ≤ lim.nodes := by exact Nat.zero_le _

variable {α : Type} {lim : Limits}

/-- An array lent with its previous peak and the remaining pool. -/
structure Loan (α : Type) (lim : Limits) where
  items : Array α
  peak : Nat
  pool : Pool α lim

/-- Lend an empty array, whatever the idle buffer contained. -/
def Pool.take (p : Pool α lim) : Loan α lim :=
  match p with
  | ⟨[],_,_,_⟩ => ⟨#[],0,{}⟩
  | ⟨b :: rest,held,eq,le⟩ =>
    ⟨b.items.shrink 0,b.peak,⟨rest,held-b.peak,by simp at eq; omega,by omega⟩⟩

/-- Drop all elements and retain the storage if the slot budget allows it.
An array that never held an element has no storage worth keeping. -/
def Pool.give (p : Pool α lim) (items : Array α) (peak : Nat) : Pool α lim :=
  let peak := max peak items.size
  if h : 0 < peak ∧ p.held + peak ≤ lim.nodes then
    ⟨⟨items.shrink 0,peak,by simp,h.1⟩ :: p.buffers,p.held+peak,
      by simp [p.held_eq,Nat.add_comm],h.2⟩
  else p

/-- No idle buffer refers to an element of an earlier pass. -/
def Pool.Clean (p : Pool α lim) : Prop := ∀ b ∈ p.buffers, b.items = #[]

/-- The slots reached by all idle buffers together stay within the limit. This
also bounds the number of buffers and the elements they still hold. -/
theorem Pool.retained (p : Pool α lim) :
    (p.buffers.map Buffer.peak).sum ≤ lim.nodes ∧ p.buffers.length ≤ lim.nodes ∧
      (p.buffers.map (·.items.size)).sum ≤ lim.nodes := by
  have total := p.held_eq ▸ p.bounded
  suffices ∀ bs : List (Buffer α), bs.length ≤ (bs.map Buffer.peak).sum ∧
      (bs.map (·.items.size)).sum ≤ (bs.map Buffer.peak).sum by
    have h := this p.buffers
    exact ⟨total,Nat.le_trans h.1 total,Nat.le_trans h.2 total⟩
  intro bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have := b.fits
    have := b.positive
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- A lent array is empty for every incoming pool. -/
@[simp] theorem Pool.take_items (p : Pool α lim) : p.take.items = #[] := by
  unfold take
  split <;> simp

/-- Lending from a clean pool leaves it clean. -/
theorem Pool.take_clean {p : Pool α lim} (h : p.Clean) : p.take.pool.Clean := by
  unfold take
  split
  · intro b hb; simp at hb
  · exact fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- A returned buffer is empty, even if its last contents were not. -/
theorem Pool.give_clean {p : Pool α lim} (h : p.Clean) (xs : Array α) (n : Nat) :
    (p.give xs n).Clean := by
  unfold give
  dsimp only
  split
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simp
    · exact h b hb
  · exact h

/-- Prepared layout whose run borrows its temporary arrays. -/
structure Prepared (lim : Limits) where
  summary : Intrinsics
  queries : Nat
  run : Constraints → List LayoutOverflow → Pool Box lim → LayoutPass × Pool Box lim

/-- `LayoutBatch` with the pool passed from child to child. -/
structure Batch (lim : Limits) where
  boxes : Array Box
  calls : Nat
  diagnostics : List LayoutOverflow
  pool : Pool Box lim

/-- Run the next child, then store its box in the borrowed array. -/
def Batch.step (cs : Array Constraints) (acc : Batch lim) (child : Prepared lim) : Batch lim :=
  let ⟨boxes,calls,ds,pool⟩ := acc
  let (pass,pool) := child.run (cs[boxes.size]?.getD .unbounded) ds pool
  ⟨boxes.push pass.box,calls + pass.calls,pass.diagnostics,pool⟩

/-- Combine prepared children. A leaf leaves the pool untouched. -/
def prepareRule (rule : LayoutRule) (e : LayoutEnv) (children : List (Prepared lim)) :
    Prepared lim :=
  let xs := (children.map Prepared.summary).toArray
  let queries := children.foldl (fun n child => n + child.queries) 2
  { summary := rule.intrinsic e xs
    queries
    run := fun c ds pool =>
      let plan := rule.plan e xs c
      if children.isEmpty then
        let b := plan.finish #[]
        (⟨b,1,queries,b.recordOverflows ds⟩,pool)
      else
        let ⟨items,peak,pool⟩ := pool.take
        let ⟨boxes,calls,ds,pool⟩ := children.foldl (Batch.step plan.proposals) ⟨items,0,ds,pool⟩
        let b := plan.finish boxes
        (⟨b,calls + 1,queries,b.recordOverflows ds⟩,pool.give boxes peak) }

/-- Bottom-up preparation, as in `LayoutNode.prepare`. -/
def prepare (node : LayoutNode) (e : LayoutEnv) : Prepared lim :=
  match node with
  | .mk rule cs => prepareRule rule e (cs.attach.map fun child => prepare child.val e)
termination_by sizeOf node
decreasing_by have h := List.sizeOf_lt_of_mem child.property; simp; omega

/-- One complete pass that borrows from the pool and returns it. -/
def layoutPass (pool : Pool Box lim) (node : LayoutNode) (e : LayoutEnv) (c : Constraints) :
    LayoutPass × Pool Box lim :=
  (prepare node e).run c [] pool

/-- Same summary and work count, and the same pass for every pool. -/
private def Agrees (p : PreparedLayout) (q : Prepared lim) : Prop :=
  q.summary = p.summary ∧ q.queries = p.queries ∧
    ∀ c ds pool, (q.run c ds pool).1 = p.run c ds ∧
      (pool.Clean → (q.run c ds pool).2.Clean)

private theorem fold_agrees {ι : Type} (cs : Array Constraints) (f : ι → PreparedLayout)
    (g : ι → Prepared lim) (h : ∀ i, Agrees (f i) (g i)) (is : List ι)
    (boxes : Array Box) (calls : Nat) (ds : List LayoutOverflow) (pool : Pool Box lim) :
    let out := (is.map g).foldl (Batch.step cs) ⟨boxes,calls,ds,pool⟩
    (⟨out.boxes,out.calls,out.diagnostics⟩ : LayoutBatch) =
        (is.map f).foldl (LayoutBatch.step cs) ⟨boxes,calls,ds⟩ ∧
      (pool.Clean → out.pool.Clean) := by
  induction is generalizing boxes calls ds pool with
  | nil => exact ⟨rfl,id⟩
  | cons i is ih =>
    obtain ⟨eq,clean⟩ := (h i).2.2 (cs[boxes.size]?.getD .unbounded) ds pool
    simp only [List.map_cons,List.foldl_cons,Batch.step,LayoutBatch.step]
    have next := ih (boxes.push ((g i).run (cs[boxes.size]?.getD .unbounded) ds pool).1.box)
      (calls + ((g i).run (cs[boxes.size]?.getD .unbounded) ds pool).1.calls)
      ((g i).run (cs[boxes.size]?.getD .unbounded) ds pool).1.diagnostics
      ((g i).run (cs[boxes.size]?.getD .unbounded) ds pool).2
    rw [eq] at next
    rw [eq]
    exact ⟨next.1,fun hp => next.2 (clean hp)⟩

private theorem rule_agrees {ι : Type} (rule : LayoutRule) (e : LayoutEnv)
    (f : ι → PreparedLayout) (g : ι → Prepared lim) (h : ∀ i, Agrees (f i) (g i))
    (is : List ι) : Agrees (rule.prepare e (is.map f)) (prepareRule rule e (is.map g)) := by
  have summaries : (is.map g).map Prepared.summary = (is.map f).map PreparedLayout.summary := by
    simp only [List.map_map]
    exact List.map_congr_left fun i _ => (h i).1
  have queries : (is.map g).foldl (fun n p => n + p.queries) 2 =
      (is.map f).foldl (fun n p => n + p.queries) 2 := by
    simp only [List.foldl_map,(h _).2.1]
  refine ⟨by simp only [prepareRule,LayoutRule.prepare,summaries],queries,?_⟩
  intro c ds pool
  simp only [prepareRule,LayoutRule.prepare,summaries,queries]
  split
  · next empty =>
    cases is with
    | nil => exact ⟨rfl,id⟩
    | cons i is => simp at empty
  · have fold := fold_agrees
      (rule.plan e ((is.map f).map PreparedLayout.summary).toArray c).proposals
      f g h is #[] 0 ds pool.take.pool
    simp only [Pool.take_items]
    rw [← fold.1]
    exact ⟨rfl,fun hp => Pool.give_clean (fold.2 (Pool.take_clean hp)) _ _⟩

private theorem prepare_agrees (node : LayoutNode) (e : LayoutEnv) :
    Agrees (node.prepare e) (prepare node e : Prepared lim) := by
  induction node using LayoutNode.prepare.induct with
  | case1 rule cs ih =>
    rw [LayoutNode.prepare,prepare]
    exact rule_agrees rule e _ _ ih cs.attach

/-- The pass equals the reference for every pool, dirty ones included. -/
@[simp] theorem layoutPass_eq (pool : Pool Box lim) (node : LayoutNode) (e : LayoutEnv)
    (c : Constraints) : (layoutPass pool node e c).1 = LeanGtk.layoutPass node e c :=
  ((prepare_agrees node e).2.2 c [] pool).1

/-- A pass over a clean pool retains no box. -/
theorem layoutPass_clean {pool : Pool Box lim} (h : pool.Clean) (node : LayoutNode)
    (e : LayoutEnv) (c : Constraints) : (layoutPass pool node e c).2.Clean :=
  ((prepare_agrees node e).2.2 c [] pool).2 h

/-- One entry in a sequence of unrelated layouts. -/
structure Job where
  node : LayoutNode
  env : LayoutEnv
  constraints : Constraints

/-- Reference pass for one job. -/
def Job.reference (j : Job) : LayoutPass := LeanGtk.layoutPass j.node j.env j.constraints

/-- Run one job and add its pass to the reversed results. -/
def Job.step (acc : List LayoutPass × Pool Box lim) (j : Job) : List LayoutPass × Pool Box lim :=
  let (out,pool) := acc
  let (pass,pool) := layoutPass pool j.node j.env j.constraints
  (pass :: out,pool)

/-- Thread one pool through any sequence of trees, environments and proposals. -/
def layoutAll (pool : Pool Box lim) (jobs : List Job) : List LayoutPass × Pool Box lim :=
  let (out,pool) := jobs.foldl Job.step ([],pool)
  (out.reverse,pool)

/-- Every pass of a sequence is the reference pass, and cleanliness is preserved. -/
theorem layoutAll_eq (pool : Pool Box lim) (jobs : List Job) :
    (layoutAll pool jobs).1 = jobs.map Job.reference ∧
      (pool.Clean → (layoutAll pool jobs).2.Clean) := by
  suffices ∀ out, (jobs.foldl Job.step (out,pool)).1 = (jobs.map Job.reference).reverse ++ out ∧
      (pool.Clean → (jobs.foldl Job.step (out,pool)).2.Clean) by
    have h := this []
    exact ⟨by simp [layoutAll,h.1],h.2⟩
  induction jobs generalizing pool with
  | nil => exact fun _ => ⟨rfl,id⟩
  | cons j js ih =>
    intro out
    have next := ih (layoutPass pool j.node j.env j.constraints).2
      ((layoutPass pool j.node j.env j.constraints).1 :: out)
    simp only [List.foldl_cons,Job.step]
    refine ⟨?_,fun h => next.2 (layoutPass_clean h _ _ _)⟩
    rw [next.1]
    simp [Job.reference]

/-! ## Child boundaries -/

open Relayout

variable {env : LayoutEnv} {capacity : Nat}

/-- Cached access whose miss borrows from the pool. A hit leaves it untouched. -/
def access {node : LayoutNode} (cache : LayoutCache.Bounded node env capacity) (c : Constraints)
    (pool : Pool Box lim) : LayoutCache.Access node env capacity × Pool Box lim :=
  match cache.lookup c with
  | some entry => (⟨entry,true,cache⟩,pool)
  | none =>
    match h : layoutPass pool node env c with
    | (pass,next) =>
      let entry : LayoutCache node env := ⟨c,pass,by rw [← layoutPass_eq pool,h]⟩
      (⟨entry,false,⟨(entry :: cache.entries).take capacity,by
        rw [List.length_take]
        exact Nat.min_le_left ..⟩⟩,next)

/-- Access returns the reference entry, hit flag and history for every pool. -/
theorem access_eq {node : LayoutNode} (cache : LayoutCache.Bounded node env capacity)
    (c : Constraints) (pool : Pool Box lim) :
    (access cache c pool).1 = cache.access c ∧
      (pool.Clean → (access cache c pool).2.Clean) := by
  unfold access LayoutCache.Bounded.access
  cases cache.lookup c with
  | some entry => exact ⟨rfl,id⟩
  | none =>
    have eq := layoutPass_eq pool node env c
    have clean := fun h : pool.Clean => layoutPass_clean h node env c
    exact ⟨by simp only [eq],clean⟩

/-- Pools for a boundary pass. Children are tied to their environment and
capacity, so a new session needs a new child pool but can keep its box pool. -/
structure Scratch (env : LayoutEnv) (capacity : Nat) (lim : Limits) where
  boxes : Pool Box lim := {}
  children : Pool (Child env capacity) lim := {}

/-- Neither pool refers to an earlier pass. -/
def Scratch.Clean (s : Scratch env capacity lim) : Prop := s.boxes.Clean ∧ s.children.Clean

/-- `Relayout.Batch` in borrowed arrays. The hit flags are freshly allocated. -/
structure Boundary (env : LayoutEnv) (capacity : Nat) (lim : Limits) where
  boxes : Array Box
  calls : Nat
  diagnostics : List LayoutOverflow
  children : Array (Child env capacity)
  hits : Array Bool
  pool : Pool Box lim

/-- `Relayout.step` with the pool passed through cache misses. -/
def Boundary.step (cs : Array Constraints) (acc : Boundary env capacity lim)
    (child : Child env capacity) : Boundary env capacity lim :=
  let ⟨boxes,calls,ds,children,hits,pool⟩ := acc
  let (out,pool) := access child.cache (cs[boxes.size]?.getD .unbounded) pool
  let pass := out.entry.pass
  ⟨boxes.push pass.box,calls + pass.calls,pass.diagnostics ++ ds,
    children.push {child with cache := out.cache},hits.push out.hit,pool⟩

/-- `Relayout.run` with both temporary arrays borrowed. -/
def run (s : Scratch env capacity lim) (rule : LayoutRule) (children : List (Child env capacity))
    (c : Constraints) : Relayout.Result env capacity × Scratch env capacity lim :=
  let ⟨boxPool,childPool⟩ := s
  let plan := rule.plan env (children.map Child.summary).toArray c
  let queries := children.foldl (fun n child => n + child.queries) 2
  let ⟨boxes,boxPeak,boxPool⟩ := boxPool.take
  let ⟨kids,kidPeak,childPool⟩ := childPool.take
  let ⟨boxes,calls,ds,kids,hits,boxPool⟩ :=
    children.foldl (Boundary.step plan.proposals) ⟨boxes,0,[],kids,#[],boxPool⟩
  let b := plan.finish boxes
  let next := kids.toList
  (⟨⟨b,calls + 1,queries,b.recordOverflows ds⟩,next,hits⟩,
    ⟨boxPool.give boxes boxPeak,childPool.give kids kidPeak⟩)

private theorem boundary_fold (cs : Array Constraints) (children : List (Child env capacity))
    (acc : Boundary env capacity lim) :
    let out := children.foldl (Boundary.step cs) acc
    (⟨⟨out.boxes,out.calls,out.diagnostics⟩,out.children,out.hits⟩ : Relayout.Batch env capacity) =
        children.foldl (Relayout.step cs)
          ⟨⟨acc.boxes,acc.calls,acc.diagnostics⟩,acc.children,acc.hits⟩ ∧
      (acc.pool.Clean → out.pool.Clean) := by
  induction children generalizing acc with
  | nil => exact ⟨rfl,id⟩
  | cons child rest ih =>
    obtain ⟨eq,clean⟩ := access_eq child.cache (cs[acc.boxes.size]?.getD .unbounded) acc.pool
    have next := ih (Boundary.step cs acc child)
    simp only [List.foldl_cons]
    refine ⟨next.1.trans ?_,fun h => next.2 (clean h)⟩
    simp only [Boundary.step,Relayout.step,eq]

/-- The boundary pass equals the reference for every pair of pools. -/
theorem run_eq (s : Scratch env capacity lim) (rule : LayoutRule)
    (children : List (Child env capacity)) (c : Constraints) :
    (run s rule children c).1 = Relayout.run rule children c ∧
      (s.Clean → (run s rule children c).2.Clean) := by
  have fold := boundary_fold (rule.plan env (children.map Child.summary).toArray c).proposals
    children ⟨#[],0,[],#[],#[],s.boxes.take.pool⟩
  simp only [run,Relayout.run,Pool.take_items]
  rw [← fold.1]
  exact ⟨rfl,fun h => ⟨Pool.give_clean (fold.2 (Pool.take_clean h.1)) _ _,
    Pool.give_clean (Pool.take_clean h.2) _ _⟩⟩

/-- Observable output of one resize: the pass and the hit flags. -/
abbrev Output := LayoutPass × Array Bool

/-- One reference resize, with outputs in reverse order. -/
def resizeStep (acc : LayoutSession.Core env capacity × List Output) (c : Constraints) :
    LayoutSession.Core env capacity × List Output :=
  let (core,out) := acc
  let (core,pass,hits) := core.resize c
  (core,(pass,hits) :: out)

/-- `LayoutSession.Core.resize` with borrowed arrays. -/
def resize (s : Scratch env capacity lim) (core : LayoutSession.Core env capacity)
    (c : Constraints) :
    (LayoutSession.Core env capacity × Output) × Scratch env capacity lim :=
  let ⟨rule,children⟩ := core
  let (next,s) := run s rule children c
  ((⟨rule,next.children⟩,next.pass,next.hits),s)

/-- One resize with borrowed arrays, with outputs in reverse order. -/
def scratchStep
    (acc : (LayoutSession.Core env capacity × List Output) × Scratch env capacity lim)
    (c : Constraints) :
    (LayoutSession.Core env capacity × List Output) × Scratch env capacity lim :=
  let ((core,out),s) := acc
  let ((core,pass),s) := resize s core c
  ((core,pass :: out),s)

/-- One resize equals the reference for every pair of pools. -/
theorem resize_eq (s : Scratch env capacity lim) (core : LayoutSession.Core env capacity)
    (c : Constraints) : (resize s core c).1 = core.resize c ∧
      (s.Clean → (resize s core c).2.Clean) := by
  obtain ⟨eq,clean⟩ := run_eq s core.rule core.children c
  exact ⟨by simp only [resize,LayoutSession.Core.resize,eq],clean⟩

/-- A whole resize sequence agrees in its outputs and in its retained children. -/
theorem resizeAll_eq (s : Scratch env capacity lim) (core : LayoutSession.Core env capacity)
    (out : List Output) (cs : List Constraints) :
    (cs.foldl scratchStep ((core,out),s)).1 = cs.foldl resizeStep (core,out) ∧
      (s.Clean → (cs.foldl scratchStep ((core,out),s)).2.Clean) := by
  induction cs generalizing s core out with
  | nil => exact ⟨rfl,id⟩
  | cons c cs ih =>
    obtain ⟨eq,clean⟩ := resize_eq s core c
    have next := ih (resize s core c).2 (resize s core c).1.1 ((resize s core c).1.2 :: out)
    simp only [List.foldl_cons]
    refine ⟨next.1.trans ?_,fun h => next.2 (clean h)⟩
    rw [eq]
    rfl

end LeanGtk.LayoutScratch
