import LeanGtk.Layout.Fast.Scratch

/-! # Layout in reused storage (Plan.md §4.12 P-1, §4.5 L-5, §8.4 "memory") -/

namespace LeanGtk.Spec
open LayoutScratch

/-- PRIMARY SPEC
A layout pass that borrows its temporary arrays returns exactly the reference
pass, with the same boxes, work counts and diagnostics. This holds for every
incoming pool, whatever boxes its buffers still contain and however many there
are, and for every tree, environment and proposal (P-1). -/
def layoutScratch_pass : Prop :=
  ∀ {lim : Limits} (pool : Pool Box lim) node env c,
    (LayoutScratch.layoutPass pool node env c).1 = LeanGtk.layoutPass node env c

/-- PRIMARY SPEC
One pool threaded through any sequence of unrelated trees, environments and
proposals gives exactly the sequence of reference passes, whatever the pool
contained at the start (P-1). -/
def layoutScratch_sequence : Prop :=
  ∀ {lim : Limits} (pool : Pool Box lim) (jobs : List Job),
    (layoutAll pool jobs).1 = jobs.map fun j => LeanGtk.layoutPass j.node j.env j.constraints

/-- PRIMARY SPEC
The child boundary pass with borrowed arrays returns exactly the reference
pass, retained children and hit flags for every incoming pair of pools (P-1). -/
def layoutScratch_boundary : Prop :=
  ∀ {env : LayoutEnv} {capacity : Nat} {lim : Limits} (s : Scratch env capacity lim)
    rule children c, (LayoutScratch.run s rule children c).1 = Relayout.run rule children c

/-- PRIMARY SPEC
A resize sequence that threads one scratch value produces the reference
outputs in order and the reference child histories, whatever the scratch
contained at the start (P-1, L-5). -/
def layoutScratch_resizes : Prop :=
  ∀ {env : LayoutEnv} {capacity : Nat} {lim : Limits} (s : Scratch env capacity lim)
    (core : LayoutSession.Core env capacity) (cs : List Constraints),
    (cs.foldl scratchStep ((core,[]),s)).1 = cs.foldl resizeStep (core,[])

/-- PRIMARY SPEC
Every pool, including each one returned by a pass, is bounded by the node limit.
The recorded peak sizes of its idle buffers add up to at most `Limits.nodes`,
and so do the number of buffers and the elements left in them. A buffer that
would exceed the limit is released and the pool stays as it was. Peaks count
the array slots used, not bytes of allocated capacity (P-1). -/
def layoutScratch_retained : Prop :=
  ∀ {α : Type} {lim : Limits} (p : Pool α lim),
    ((p.buffers.map Buffer.peak).sum ≤ lim.nodes ∧ p.buffers.length ≤ lim.nodes ∧
      (p.buffers.map (·.items.size)).sum ≤ lim.nodes) ∧
    ∀ xs n, lim.nodes < p.held + max n xs.size → p.give xs n = p

/-- PRIMARY SPEC
Scratch storage keeps no old layout alive. A new pool is clean, meaning that
all its idle buffers are empty, and layout sequences, boundary passes and
resize sequences all return clean storage when given clean storage (P-1). -/
def layoutScratch_clean : Prop :=
  ∀ {env : LayoutEnv} {capacity : Nat} {lim : Limits},
    ({} : Scratch env capacity lim).Clean ∧
    (∀ (pool : Pool Box lim) jobs, pool.Clean → (layoutAll pool jobs).2.Clean) ∧
    (∀ (s : Scratch env capacity lim) rule children c,
      s.Clean → (LayoutScratch.run s rule children c).2.Clean) ∧
    ∀ (s : Scratch env capacity lim) (core : LayoutSession.Core env capacity)
        (cs : List Constraints),
      s.Clean → (cs.foldl scratchStep ((core,[]),s)).2.Clean

end LeanGtk.Spec
