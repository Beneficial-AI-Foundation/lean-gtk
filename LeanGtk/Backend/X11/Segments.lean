import LeanGtk.Backend.X11.RandRCaller

/-! # The segments of shared memory that the host has to keep (Plan.md §4.1 S-7, review/PLAN.md §7b)

An output names the segments that the host makes for it, and those that it may close once the output was
sent. Here a list is kept as the host keeps it, over any run of the loop. Each segment on the list belongs
to a window that is open, whether the server has answered or not.
-/

namespace LeanGtk.X11.Multi.Segments
open MultiSession Admission

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim} {held : List UInt32}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- What the host has after an output was sent: what it had and the new segments, without those that the
output gives back. -/
def after (held : List UInt32) (out : Output μ ε) : List UInt32 :=
  (held ++ out.attach.map (·.segment)).filter fun id => !out.released.contains id

/-- A finite run of successful steps with the segments that the host has at its end. -/
inductive Holding (s : State σ μ ε ρ lim) : List UInt32 → State σ μ ε ρ lim → Prop where
  | start : Holding s [] s
  | step {held t u} {input : Input μ ρ} {out : Output μ ε} (run : Holding s held t)
      (ok : Multi.step t input = .ok (u,out)) : Holding s (after held out) u

-- Neither pacing nor the refusal of a cursor drops a segment from the account.
private theorem pointed_owes {old wire : MultiSession.State lim} {r next : Bytes.Reader}
    {msg events answer} (path : PacketReachable old)
    (ok : s.receivePointed old r = .ok (.ready wire msg events next,answer))
    (live : wire.client.closed = false) {id} (owed : old.Owes id) : wire.Owes id := by
  have source {t msg events answer}
      (ok : s.receive old r = .ok (.ready t msg events next,answer))
      (live : t.client.closed = false) : t.Owes id := by
    unfold State.receive at ok
    split at ok
    · exact path.paced_owes ok live owed
    cases batch : old.receiveBatches r with
    | error => rw [batch] at ok; contradiction
    | ok got => rw [batch] at ok; cases ok; exact path.batch_owes batch live owed
  cases read : s.receive old r with
  | error => simp [State.receivePointed,read,bind,Except.bind] at ok
  | ok pair =>
    obtain ⟨got,notice⟩ := pair
    cases got with
    | need => simp [State.receivePointed,read,bind,Except.bind,pure,Except.pure] at ok
    | ready =>
      simp only [State.receivePointed,read,bind,Except.bind,pure,Except.pure] at ok
      split at ok
      · cases ok; exact owed
      · cases ok; exact source read live

private theorem receive {stopped : Bool} (h : s.Guided (.account lim held) false)
    (path : Read s t stopped) : t.Guided (.account lim held) false := by
  intro live
  cases path.link with
  | more wait =>
    have old := h (wait.halted.symm.trans live)
    rw [wait.session]
    exact old
  | connected absent ok kept =>
    have none : held = [] := (h (kept.halted.symm.trans live)).2.1 absent
    refine ⟨rfl,fun _ => none,fun wire found => ?_⟩
    obtain rfl := Option.some.inj (found.symm.trans kept.session)
    obtain ⟨_,good,reachable,_⟩ := RandR.Link.linked s ok
    exact ⟨⟨reachable,good.1.2.1⟩,by rw [none]; exact fun _ mem => (nomatch mem)⟩
  | events prior read alive kept =>
    have old := (h (kept.halted.symm.trans live)).2.2 _ prior
    refine ⟨rfl,fun none => (nomatch none.symm.trans kept.session),fun wire found => ?_⟩
    obtain rfl := Option.some.inj (found.symm.trans kept.session)
    exact ⟨⟨.step old.1.1 (RandR.Link.pointed_step read),alive⟩,
      fun id mem => pointed_owes old.1.1 read alive (old.2 id mem)⟩
  | terminal _ _ _ _ stop => rw [stop.halted] at live; contradiction

-- The host is asked for new segments in one branch only.
private theorem handed (ok : iteration b = .ok r) :
    r.value.2.2.2.2.1 = b.2.2.2.2.1 ∨ ∃ wire o, b.1.session = some wire ∧ wire.attachable? = some o ∧
      r.value.1.session = some (wire.attach o).state ∧ r.value.2.2.2.2.1 = (wire.attach o).blocks ∧
      r.value.1.halted = b.1.halted := by
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact .inl rfl)
      | (cases ok; exact .inr ⟨_,_,by assumption,by assumption,rfl,rfl,rfl⟩)

private def Accounted (held : List UInt32) (b : Batch σ μ ε ρ lim) : Prop :=
  b.1.Guided (.account lim (held ++ b.2.2.2.2.1.map (·.segment))) false

private theorem iteration_accounted (h : Accounted held b) (ok : iteration b = .ok r) :
    Accounted held r.value := by
  have next : r.value.1.Guided (.account lim (held ++ b.2.2.2.2.1.map (·.segment))) false :=
    State.Guided.advance h (receive h) ok
  unfold Accounted
  rcases handed ok with same | ⟨wire,o,session,ready,new,blocks,same⟩
  · rw [same]; exact next
  intro live
  have n := next live
  refine ⟨rfl,fun none => (nomatch none.symm.trans new),fun w found => ⟨(n.2.2 w found).1,?_⟩⟩
  have path : PacketReachable wire := ((h (same.symm.trans live)).2.2 wire session).1.1
  obtain rfl := Option.some.inj (found.symm.trans new)
  intro id mem
  rcases List.mem_append.mp mem with old | fresh
  · exact (n.2.2 _ found).2 id (List.mem_append_left _ old)
  · rw [blocks] at fresh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp fresh
    exact .inl (path.attached ready hx)

private theorem relinked (s : State σ μ ε ρ lim) :
    s.relink.session = s.session ∧ s.relink.halted = s.halted := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

private theorem completed {out : Output μ ε} (h : Accounted held b) (ok : completeBatch b = .ok (t,out)) :
    t.Guided (.account lim (after held out)) false ∧
    (t.halted = false → ∀ wire, t.session = some wire → ∀ id ∈ after held out, id ∈ wire.segments) := by
  have segments : t.halted = false → (t.session = none → after held out = []) ∧
      ∀ wire, t.session = some wire → wire.LivePacket ∧ ∀ id ∈ after held out, id ∈ wire.segments := by
    have given : out.attach = b.2.2.2.2.1 ∧ out.released = (b.1.session.map (·.released)).getD [] ∧
        t.halted = b.1.halted ∧
        (t.session = b.1.session.map fun wire => {wire with released := []}) := by
      simp only [completeBatch,pure,Except.pure] at ok
      split at ok <;> cases ok
      · exact ⟨rfl,rfl,(relinked _).2,(relinked _).1⟩
      · rename_i none
        refine ⟨rfl,rfl,(relinked _).2,(relinked _).1.trans ?_⟩
        cases session : b.1.session with
        | none => rfl
        | some wire =>
          have empty : wire.released = [] := by simpa [session] using none
          show some wire = some {wire with released := []}
          rw [← empty]
    intro live
    obtain ⟨attach,released,halted,session⟩ := given
    have old := h (halted.symm.trans live)
    refine ⟨fun none => ?_,fun w found => ?_⟩
    · have blank : held ++ b.2.2.2.2.1.map (·.segment) = [] :=
        old.2.1 (Option.map_eq_none_iff.mp (session.symm.trans none))
      rw [after,attach,blank]
      rfl
    · obtain ⟨wire,here,rfl⟩ := Option.map_eq_some_iff.mp (session.symm.trans found)
      refine ⟨(old.2.2 wire here).1.release,fun id mem => ?_⟩
      obtain ⟨mem,kept⟩ := List.mem_filter.mp mem
      rw [attach] at mem
      rcases (old.2.2 wire here).2 id mem with own | gone
      · exact own
      · rw [released,here] at kept
        simp [gone] at kept
  exact ⟨fun live => ⟨rfl,(segments live).1,fun w found =>
    ⟨((segments live).2 w found).1,fun id mem => .inl (((segments live).2 w found).2 id mem)⟩⟩,
    fun live w found => ((segments live).2 w found).2⟩

/-- The account of the host over one step. -/
theorem step_accounted {i : Input μ ρ} {out : Output μ ε} (h : s.Guided (.account lim held) false)
    (ok : Multi.step s i = .ok (t,out)) : t.Guided (.account lim (after held out)) false ∧
    (t.halted = false → ∀ wire, t.session = some wire → ∀ id ∈ after held out, id ∈ wire.segments) := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have first : Accounted held (a,ByteArray.empty,#[],#[],[],#[]) := by
    unfold Accounted
    rw [List.map_nil,List.append_nil]
    exact h.admitted got
  refine completed ?_ done
  revert loop first
  generalize (a,ByteArray.empty,#[],#[],[],#[]) = b
  generalize List.range' _ _ _ = xs
  intro loop first
  induction xs generalizing b with
  | nil => cases loop; exact first
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind,pure,Except.pure] at loop
    split at loop <;> try contradiction
    rename_i r e
    have k := iteration_accounted first e
    cases r with
    | done b => cases loop; exact k
    | yield b => exact ih _ loop k

/-- The whole run from every start. While the connection lives, what the host has belongs to its
windows. -/
theorem holding (opened : Kept.Opened s) (run : Holding s held t) :
    t.Guided (.account lim held) false ∧
    (t.halted = false → ∀ wire, t.session = some wire → ∀ id ∈ held, id ∈ wire.segments) := by
  have start : s.Guided (.account lim []) false := by
    intro _
    refine ⟨rfl,fun _ => rfl,fun wire found => ?_⟩
    rw [(Staging.blank opened).2] at found
    contradiction
  induction run with
  | start => exact ⟨start,fun _ _ _ _ mem => (nomatch mem)⟩
  | step _ ok ih => exact step_accounted ih.1 ok

end LeanGtk.X11.Multi.Segments
