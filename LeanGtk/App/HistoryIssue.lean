import LeanGtk.App.HistoryAdmission

/-! # Authorization at command issue (Plan.md §4.11 C-1, review/PLAN.md §3b)

The judgment uses the stored route at the start of the drain. It excludes
earlier records and an already occupied clipboard slot. Publication can
retire the issuing owner before the host receives these records.
-/

namespace LeanGtk.Windows.History
open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Expand the runtime path selected by the history into staging and the
actual output path, including any second flush on the last close. -/
theorem proceed_eq (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    proceed profile p m mode = afterStage profile mode p (staged profile mode p m) := by
  cases profile <;> rfl

/-- Only staging, command issue and publication need to be considered for
the ledger. Scheduling and field paste selection leave it unchanged. -/
theorem proceed_state (profile : Option Restricted.Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ) :
    Scheduled (beforeOutput profile mode p (staged profile mode p m)) (proceed profile p m mode) := by
  rw [proceed_eq]
  exact output_history ..

variable {profile : Option Restricted.Profile} {m next : Machine σ μ ε ρ lim}
  {before after : Output μ ε}

/-- Preserve even the absence of a stored route for a stale generation. -/
theorem Issued.ledgers (h : Issued profile m next before after) (o : Owner) :
    ledger? next o = ledger? m o := by
  have eq := congrArg (Option.map fun (r : Route.State μ lim SecureAction.State) => r.activation)
    (h.routes o)
  simpa only [ledger?, Option.map_map, Function.comp_def] using eq

/-- A privileged receipt used the live generation's actual activation,
the queued token and operation, and any required profile grant. -/
def Checked (profile : Option Restricted.Profile) (m : Machine σ μ ε ρ lim)
    (x : Owner × Commands.Receipt μ ε) : Prop :=
  ∀ token op, x.2.request = .privileged token op →
    x.2.command = Cmd.guarded token op ∧
    (x.1,x.2.command) ∈ m.waiting ∧
    (∀ cfg, profile = some cfg → Capability.command x.2.command ∈ cfg.policy.grants) ∧
    m.state.roster.live x.1 = true ∧
    ∃ w, m.state.windows[x.1]? = some w ∧ w.host.route.activation.accepts lim token = true

/-- Account for both outgoing channels without attributing an older receipt
to this drain. A blocked suffix contributes no decision. -/
theorem Issued.authority (h : Issued profile m next before after) :
    (∃ rs, after.records.toList = before.records.toList ++ rs ∧ ∀ x ∈ rs, Checked profile m x) ∧
    (m.clipboard = none → ∀ x ∈ next.clipboard.toList, Checked profile m x) := by
  obtain ⟨trace,rs,order,records,delivered,decisions⟩ := h.decisions
  have all : ∀ x ∈ trace.map (fun y => (y.1,y.2.2)), Checked profile m x := by
    intro x hx
    obtain ⟨⟨o,c,r⟩,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨policy,auth⟩ := decisions _ mem
    intro token op guarded
    change r.request = .privileged token op at guarded
    have grant : r.command = c ∧
        (∀ cfg, profile = some cfg → Capability.command c ∈ cfg.policy.grants) := by
      cases profile with
      | none => exact ⟨policy,by simp⟩
      | some cfg =>
        simp only [classified,Restricted.Classified] at policy
        split at policy
        · rename_i yes
          exact ⟨policy,by simpa using yes⟩
        · rw [policy] at guarded
          contradiction
    rcases auth with ⟨route,judge,u,v,ran⟩ | ⟨_,_,_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩
    · dsimp only at ran judge ⊢
      rw [guarded] at ran
      have valid := Cmd.execute_checked _ _ _ _ _ (Commands.issued_guard _ _ _ u v _ token op ran)
      refine ⟨valid.1,?_,by rw [grant.1]; exact grant.2,?_⟩
      · rw [grant.1,← order]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
      unfold State.liveRoute at judge
      split at judge
      · rename_i live
        obtain ⟨w,found,rfl⟩ := Option.map_eq_some_iff.mp judge
        exact ⟨live,w,found,valid.2⟩
      · contradiction
    all_goals
      dsimp only at eq
      rw [guarded] at eq
      contradiction
  refine ⟨⟨rs,records,?_⟩,?_⟩
  · rcases delivered with ⟨eq,_⟩ | ⟨_,pre,r,post,issued,eq,_,_⟩
    · rw [eq]; exact all
    · rw [eq]
      intro x hx
      apply all
      rw [issued]
      simp only [List.mem_append,List.mem_cons] at hx ⊢
      exact hx.imp id .inr
  · intro free
    rcases delivered with ⟨_,same⟩ | ⟨_,pre,r,post,issued,_,taken,_⟩
    · simp [same,free]
    · rw [taken]
      intro x hx
      cases List.mem_singleton.mp hx
      apply all
      simp [issued]

/-- The final drain cannot append a new privileged request to either
channel. The prefix may legitimately contain one from before retirement. -/
theorem PublicationOutput.no_privileged {result : Machine σ μ ε ρ lim × Output μ ε}
    (h : PublicationOutput profile m before result) :
    (∃ rs, result.2.records.toList = before.records.toList ++ rs ∧
      ∀ x ∈ rs, ∀ token op, x.2.request ≠ .privileged token op) ∧
    (∀ x, result.1.clipboard = some x → ∀ token op, x.2.request = .privileged token op →
      m.clipboard = some x) := by
  rcases h.drain with ⟨same,slot,_⟩ | ⟨n,b,records,slot,_,dead,rfl⟩
  · exact ⟨⟨[],by simp [same]⟩,fun _ hit _ _ _ => slot.symm.trans hit⟩
  have ran := issue_history profile n b
  obtain ⟨⟨rs,order,auth⟩,transfers⟩ := ran.authority
  refine ⟨⟨rs,by rw [order,records],?_⟩,?_⟩
  · intro x hx token op guarded
    have live := (auth x hx token op guarded).2.2.2.1
    rw [dead] at live
    contradiction
  · intro x hit token op guarded
    obtain ⟨_,_,_,_,delivered,_⟩ := ran.decisions
    rcases delivered with ⟨_,same⟩ | ⟨free,_⟩
    · exact slot.symm.trans (same.symm.trans hit)
    · have live := (transfers free x (by rw [hit]; simp) token op guarded).2.2.2.1
      rw [dead] at live
      contradiction

/-! ## Exact privileged decisions at the public boundary -/

/-- Filtering a report retains precisely the accepted privileged requests. -/
theorem isPrivileged_iff (x : Owner × Commands.Receipt μ ε) :
    isPrivileged x = true ↔ ∃ token op, x.2.request = .privileged token op := by
  unfold isPrivileged
  cases x.2.request <;> simp

private theorem delivered_filter {a b : Option (Owner × Commands.Receipt μ ε)} {xs rs}
    (h : Delivered a xs rs b) :
    Delivered (a.filter isPrivileged) (xs.filter isPrivileged)
      (rs.filter isPrivileged) (b.filter isPrivileged) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,pre,x,post,rfl,rfl,rfl,accepted⟩
  · exact .inl ⟨rfl,rfl⟩
  cases p : isPrivileged x
  · left
    simp [p,Option.filter]
  · right
    exact ⟨rfl,pre.filter isPrivileged,x,post.filter isPrivileged,
      by simp [p],List.filter_append _ _,by simp [Option.filter,p],accepted⟩

private theorem Issued.retained {x : Owner × Commands.Receipt μ ε}
    (h : Issued profile m next before after) (held : m.clipboard = some x) :
    next.clipboard = some x := by
  obtain ⟨_,_,_,_,delivered,_⟩ := h.decisions
  rcases delivered with ⟨_,same⟩ | ⟨free,_⟩
  · exact same.trans held
  · rw [held] at free; contradiction

private theorem PublicationOutput.retained {result : Machine σ μ ε ρ lim × Output μ ε}
    {x : Owner × Commands.Receipt μ ε} (h : PublicationOutput profile m before result)
    (held : m.clipboard = some x) : result.1.clipboard = some x := by
  rcases h.drain with ⟨_,slot,_⟩ | ⟨n,b,_,slot,_,_,rfl⟩
  · exact slot.trans held
  · exact (issue_history profile n b).retained (slot.trans held)

/-- A last-close drain can add nonprivileged receipts. It keeps the entire
ordered privileged subsequence and any existing privileged transfer. -/
theorem PublicationOutput.privileged {result : Machine σ μ ε ρ lim × Output μ ε}
    (h : PublicationOutput profile m before result) :
    privilegedRecords result.2 = privilegedRecords before ∧
    result.1.clipboard.filter isPrivileged = m.clipboard.filter isPrivileged := by
  obtain ⟨⟨rs,eq,quiet⟩,back⟩ := h.no_privileged
  have empty : rs.filter isPrivileged = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x mem hit
    obtain ⟨token,op,guarded⟩ := (isPrivileged_iff x).mp hit
    exact quiet x mem token op guarded
  refine ⟨by simp [privilegedRecords,eq,empty],?_⟩
  cases held : m.clipboard with
  | some x => rw [h.retained held]
  | none =>
    cases taken : result.1.clipboard with
    | none => rfl
    | some x =>
      have no : isPrivileged x = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        obtain ⟨token,op,guarded⟩ := (isPrivileged_iff x).mp hit
        rw [back x taken token op guarded] at held
        contradiction
      simp [Option.filter,no]

private theorem Scheduled.retained {a b : Machine σ μ ε ρ lim × Output μ ε}
    {x : Owner × Commands.Receipt μ ε} (h : Scheduled a b) (held : a.1.clipboard = some x) :
    b.1.clipboard = some x := by
  rcases h.clipboard with same | ⟨free,_⟩
  · exact same.trans held
  · rw [held] at free; contradiction

/-- The command decisions observable at release are exactly the privileged
part of the first drain. The trace still carries its source commands,
including denials, with the original queue suffix. Delivery accounts for
the possible omission of one clipboard request at its exact position.
An occupied slot survives unchanged and is never counted as new. -/
structure Released (profile : Option Restricted.Profile)
    (source final : Machine σ μ ε ρ lim) (out : Output μ ε) : Prop where
  records : ∀ x ∈ privilegedRecords out, Checked profile source x
  slot : source.clipboard = none → ∀ x ∈ final.clipboard.toList, Checked profile source x
  retained : ∀ x, source.clipboard = some x → final.clipboard = some x
  ordered : ∃ trace : List (Restricted.Decision μ ε), ∃ rest,
    trace.map (fun x => (x.1,x.2.1)) ++ rest = source.waiting ∧
    (∀ x ∈ trace, classified profile x ∧ Authentic source.state.liveRoute (x.1,x.2.2)) ∧
    Delivered (source.clipboard.filter isPrivileged)
      ((trace.map fun x => (x.1,x.2.2)).filter isPrivileged)
      (privilegedRecords out) (final.clipboard.filter isPrivileged)

private theorem release_from {result : Machine σ μ ε ρ lim × Output μ ε}
    {a b : Machine σ μ ε ρ lim × Output μ ε}
    (initial : before.records = #[]) (issued : Issued profile m a.1 before a.2)
    (published : PublicationOutput profile a.1 a.2 b)
    (done : Scheduled b result) : Released profile m result.1 result.2 := by
  have records := done.privileged.trans published.privileged.1
  have slot := done.privileged_slot.trans published.privileged.2
  obtain ⟨⟨rs,more,auth⟩,accepted⟩ := issued.authority
  refine ⟨?_,?_,fun _ held => done.retained (published.retained (issued.retained held)),?_⟩
  · rw [records]
    simp only [privilegedRecords,more,initial,Array.toList_empty,List.nil_append]
    exact fun x mem => auth x (List.mem_filter.mp mem).1
  · intro free x mem token op guard
    have taken : result.1.clipboard = some x := by simpa using mem
    have privileged := (isPrivileged_iff x).mpr ⟨token,op,guard⟩
    have found : a.1.clipboard = some x := by
      cases actual : a.1.clipboard with
      | none => simp [taken,actual,Option.filter,privileged] at slot
      | some y =>
        rw [actual,taken] at slot
        simp only [Option.filter,privileged,↓reduceIte] at slot
        split at slot <;> first | contradiction | exact slot.symm
    exact accepted free x (by simp [found]) token op guard
  · obtain ⟨trace,released,order,all,delivered,checked⟩ := issued.decisions
    refine ⟨trace,_,order,checked,?_⟩
    rw [records,slot]
    simp only [privilegedRecords,all,initial,Array.toList_empty,List.nil_append]
    exact delivered_filter delivered

variable {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}

/-- Input processing stages commands but cannot hand out a receipt or
replace an occupied transfer before the command drain. -/
theorem stage_channels (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    let part := staged profile mode p m
    part.2.records = #[] ∧ part.1.clipboard = m.clipboard := by
  simp only [staged,serve,Restricted.stage]
  cases m.todo with
  | nil => cases profile <;> exact ⟨rfl,rfl⟩
  | cons pair rest =>
    obtain ⟨o,i⟩ := pair
    cases profile <;> simp only <;> split <;> exact ⟨rfl,rfl⟩

/-- The exact first drain determines both privileged channels. A busy
input skips it and contributes nothing. In particular, a later close
cannot drop a privileged decision that preceded retirement. -/
theorem proceed_channels (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    let part := staged profile mode p m
    let issued := if part.1.busy then part else flushCommands profile part.1 part.2
    let result := proceed profile p m mode
    privilegedRecords result.2 = privilegedRecords issued.2 ∧
    result.1.clipboard.filter isPrivileged = issued.1.clipboard.filter isPrivileged := by
  have done := proceed_state profile p m mode
  intro part issued result
  have records := done.privileged
  have slot := done.privileged_slot
  simp only [beforeOutput] at records slot
  unfold issued part result
  split
  · rename_i busy
    simp only [busy,↓reduceIte] at records slot
    exact ⟨records,slot⟩
  · rename_i idle
    simp only [idle] at records slot
    let b := flushCommands profile part.1 part.2
    have pub := (publication_map profile mode p b.1 b.2).1.privileged
    exact ⟨records.trans pub.1,slot.trans pub.2⟩

/-- The released output and transfer belong to this exact stage, without
a supplied list of accepted commands, assumptions on prior activity or
a premise about a reconstructed activation ledger. -/
theorem proceed_release (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    Released profile (staged profile mode p m).1
      (proceed profile p m mode).1 (proceed profile p m mode).2 := by
  let part := staged profile mode p m
  have initial : part.2.records = #[] := (stage_channels profile mode p m).1
  have done := proceed_state profile p m mode
  change Scheduled (beforeOutput profile mode p part) _ at done
  unfold beforeOutput at done
  split at done
  · have empty : privilegedRecords (proceed profile p m mode).2 = [] := by
      rw [done.privileged]
      simp [privilegedRecords,initial]
    refine ⟨by simp [empty],?_,fun _ held => done.retained held,?_⟩
    · intro free x mem token op guard
      have taken : (proceed profile p m mode).1.clipboard = some x := by simpa using mem
      have slot := done.privileged_slot
      have privileged := (isPrivileged_iff x).mpr ⟨token,op,guard⟩
      change part.1.clipboard = none at free
      simp [taken,free,Option.filter,privileged] at slot
    · exact ⟨[],part.1.waiting,rfl,by simp,.inl ⟨empty,done.privileged_slot⟩⟩
  · let b := flushCommands profile part.1 part.2
    exact release_from initial (issue_history profile part.1 part.2)
      (publication_map profile mode p b.1 b.2).1 done

/-- Admission prepends diagnostics only. It cannot reorder the decisions
of the immediate budget or add an unrelated transfer. -/
theorem advance_release {i : Input μ ρ}
    (ok : advance profile p m i mode = .ok (next,after)) :
    ∃ middle errors, accept m i = .ok (middle,errors) ∧
      (staged profile mode p middle).1.clipboard = m.clipboard ∧
      Released profile (staged profile mode p middle).1 next after := by
  obtain ⟨_,middle,errors,report,accepted,turn,rfl⟩ := advance_accepted ok
  have released := proceed_release profile mode p middle
  rw [turn] at released
  exact ⟨middle,errors,accepted,
    (stage_channels profile mode p middle).2.trans (accept_admitted accepted).clipboard,
    released.records,released.slot,released.retained,released.ordered⟩

/-- The launch report is the release of the checked seed's first budget.
No previously held slot exists at this boundary. -/
theorem launch_release {cfg : Runtime.Config μ lim} {serialize : Bool}
    (ok : launch profile p cfg mode serialize = .ok (next,after)) :
    ∃ initial, seed p cfg serialize = .ok initial ∧
      (staged profile mode p initial).1.clipboard = none ∧
      Released profile (staged profile mode p initial).1 next after := by
  rw [launch_seed] at ok
  cases start : seed p cfg serialize with
  | error e => rw [start] at ok; contradiction
  | ok initial =>
    rw [start] at ok
    have turn : proceed profile p initial mode = (next,after) := Except.ok.inj ok
    have released := proceed_release profile mode p initial
    rw [turn] at released
    exact ⟨initial,rfl,(stage_channels profile mode p initial).2.trans
      (seed_commands start).2.2.1,released⟩

variable {cfg : Runtime.Config μ lim} {serialize : Bool}
  {entries : List (Entry σ μ ε ρ lim)}

/-- Reconstruct the argument of the budget that produced a report. A
failed call or a host mutation has no such budget. The reconstruction
uses only the original arguments and the prior machine. -/
def Entry.budget? (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (serialize : Bool)
    (entry : Entry σ μ ε ρ lim) : Option (Machine σ μ ε ρ lim) :=
  match entry.prior,entry.stage with
  | none,.start _ => (seed p cfg serialize).toOption
  | some m,.step i _ => (accept m i).toOption.map Prod.fst
  | some m,.resume _ => some m
  | _,_ => none

private theorem Between.empty_slot {change : Change μ lim}
    (h : Between m change next) (free : m.clipboard = none) : next.clipboard = none := by
  cases h with
  | clipboard ok => exact (completeClipboard_ok ok).2.2.2
  | paste ok => exact (completePaste_ok ok).2.2.2.2.1
  | drop ok =>
    simp only [Machine.fileDrop,bind,Option.bind,pure] at ok
    repeat' split at ok <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    all_goals cases ok; exact free
  | discard => rfl
  | drive | interrupt => exact free

/-- Every initialized call supplies either an actual budget and its exact
release, or neither a report nor a newly occupied slot. A stored receipt
from an earlier budget is not a second issuance. -/
theorem Run.release (run : Run profile p cfg mode serialize m entries)
    (entry : Entry σ μ ε ρ lim) (mem : entry ∈ entries) :
    (entry.report? = none ∧ entry.slots = []) ∨
    ∃ input out, entry.budget? p cfg serialize = some input ∧ entry.report? = some out ∧
      (staged profile mode p input).1.clipboard = entry.prior.bind (·.clipboard) ∧
      Released profile (staged profile mode p input).1 entry.result out := by
  induction run with
  | start ok =>
    cases List.mem_singleton.mp mem
    obtain ⟨initial,start,empty,released⟩ := launch_release ok
    exact .inr ⟨initial,_,by simp [Entry.budget?,start,Except.toOption],rfl,empty,released⟩
  | step _ ok ih =>
    rcases List.mem_append.mp mem with prev | last
    · exact ih prev
    cases List.mem_singleton.mp last
    obtain ⟨input,_,accepted,slot,released⟩ := advance_release ok
    exact .inr ⟨input,_,by simp [Entry.budget?,accepted,Except.toOption],rfl,slot,released⟩
  | @resume prior _ _ _ _ ok ih =>
    rcases List.mem_append.mp mem with prev | last
    · exact ih prev
    cases List.mem_singleton.mp last
    have h := proceed_release profile mode p prior
    rw [ok] at h
    exact .inr ⟨prior,_,rfl,rfl,(stage_channels profile mode p prior).2,h⟩
  | @host prior _ _ _ _ ok ih =>
    rcases List.mem_append.mp mem with prev | last
    · exact ih prev
    cases List.mem_singleton.mp last
    refine .inl ⟨rfl,?_⟩
    cases free : prior.clipboard with
    | none => simp [Entry.slots,free,ok.empty_slot free]
    | some x => simp [Entry.slots,free]
  | @rejected prior _ _ _ _ ih =>
    rcases List.mem_append.mp mem with prev | last
    · exact ih prev
    cases List.mem_singleton.mp last
    refine .inl ⟨rfl,?_⟩
    cases free : prior.clipboard <;> simp [Entry.slots,free]

/-- An observed privileged receipt in a real report or new transfer
recovers the actual issuing stage, queued command, profile decision
and checked ledger. A privileged transfer must be a clipboard write. -/
theorem Run.release_checked (run : Run profile p cfg mode serialize m entries)
    {entry : Entry σ μ ε ρ lim} (mem : entry ∈ entries)
    {x : Owner × Commands.Receipt μ ε} {token op}
    (seen : (∃ out, entry.report? = some out ∧ x ∈ out.records.toList) ∨ x ∈ entry.slots)
    (guarded : x.2.request = .privileged token op) :
    ∃ input out, entry.budget? p cfg serialize = some input ∧ entry.report? = some out ∧
      Released profile (staged profile mode p input).1 entry.result out ∧
      Checked profile (staged profile mode p input).1 x ∧
      (x ∈ entry.slots → ∃ text, op = .clipboardWrite text) := by
  rcases run.release entry mem with ⟨quiet,none⟩ | ⟨input,out,source,report,slot,released⟩
  · simp [quiet,none] at seen
  have active := (isPrivileged_iff x).mpr ⟨token,op,guarded⟩
  have took (hit : x ∈ entry.slots) :
      (staged profile mode p input).1.clipboard = none ∧ entry.result.clipboard = some x := by
    simp only [Entry.slots,← slot] at hit
    split at hit
    · rename_i empty
      exact ⟨Option.isNone_iff_eq_none.mp empty,by simpa using hit⟩
    · contradiction
  refine ⟨input,out,source,report,released,?_,?_⟩
  · rcases seen with ⟨other,someReport,there⟩ | hit
    · rw [report] at someReport
      cases someReport
      exact released.records x (List.mem_filter.mpr ⟨there,active⟩)
    · obtain ⟨free,held⟩ := took hit
      exact released.slot free x (by simp [held])
  · intro hit
    obtain ⟨free,held⟩ := took hit
    obtain ⟨_,_,_,_,delivery⟩ := released.ordered
    rw [free,held] at delivery
    simp only [Option.filter,active,↓reduceIte] at delivery
    rcases delivery with ⟨_,same⟩ | ⟨_,_,_,_,_,_,same,accepted⟩
    · contradiction
    cases same
    rw [guarded] at accepted
    cases op <;> first | contradiction | exact ⟨_,rfl⟩

/-- In every run each window has at most one paste into a text field that the host does not know yet. After
a finished turn all of them belong to open windows, also while a command waits. -/
theorem Run.pastes {profile : Option Restricted.Profile} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim}
    {mode : Runtime.Mode μ} {serialize : Bool} {m : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)}
    (run : Run profile p cfg mode serialize m entries) :
    (m.pastes.map (·.1)).Nodup ∧ (m.busy = false → ∀ x ∈ m.pastes, m.state.roster.live x.1 = true) := by
  have budget (m : Machine σ μ ε ρ lim) (h : (m.pastes.map (·.1)).Nodup) :
      ((proceed profile p m mode).1.pastes.map (·.1)).Nodup ∧ ((proceed profile p m mode).1.busy = false →
        ∀ x ∈ (proceed profile p m mode).1.pastes, (proceed profile p m mode).1.state.roster.live x.1 = true) := by
    rw [proceed_eq]
    cases profile <;> exact budget_pastes _ p mode m h
  induction run with
  | start ok =>
    rw [launch_seed] at ok
    cases first : seed p cfg serialize with
    | error => rw [first] at ok; contradiction
    | ok u =>
      rw [first] at ok
      have none : u.pastes = [] := by
        simp only [seed,bind,Except.bind,pure,Except.pure] at first
        repeat' split at first
        all_goals first | contradiction | (cases first; rfl)
      have h := budget u (by simp [none])
      have same := Except.ok.inj ok
      dsimp only at same
      rw [same] at h
      exact h
  | step _ ok ih =>
    obtain ⟨_,u,_,report,accepted,done,_⟩ := advance_accepted ok
    have h := budget u (by rw [(accept_admitted accepted).pastes]; exact ih.1)
    rw [done] at h
    exact h
  | @resume m _ _ _ _ done ih =>
    have h := budget m ih.1
    rw [done] at h
    exact h
  | @host m _ change next _ between ih =>
    have same : next.pastes = m.pastes ∧ next.state.roster = m.state.roster ∧
        (next.busy = false → m.busy = false) := by
      refine ⟨?_,between.keeps.2.2.1,?_⟩
      · cases between with
        | clipboard ok => exact completeClipboard_pastes ok
        | paste ok => exact (completePaste_ok ok).2.2.2.1
        | drop ok =>
          simp only [Machine.fileDrop,bind,Option.bind_eq_some_iff,pure] at ok
          obtain ⟨_,_,_,_,eq⟩ := ok
          cases eq
          rfl
        | drive | interrupt | discard => rfl
      · intro idle
        cases between with
        | clipboard ok => exact (completeClipboard_ok ok).1
        | paste ok => exact (completePaste_ok ok).1
        | drop ok =>
          obtain ⟨_,_,_,_,_,todo⟩ := Machine.fileDrop_queued _ _ _ _ ok
          simp [Machine.busy,todo] at idle
        | drive | interrupt | discard => exact idle
    rw [same.1,same.2.1]
    exact ⟨ih.1,fun idle => ih.2 (same.2.2 idle)⟩
  | rejected _ _ ih => exact ih

/-- A change of the host between turns leaves at most one turn and touches no other list. -/
theorem Between.listed {m next : Machine σ μ ε ρ lim} {change : Change μ lim} (b : Between m change next)
    (h : m.Listed) : next.Listed := by
  have put (o : Owner) (e : HostInput μ ρ) (n : Machine σ μ ε ρ lim) (hn : n.Listed) :
      ({n with todo := [(o,e)]} : Machine σ μ ε ρ lim).Listed :=
    ⟨hn.declared,hn.roster,hn.windows,by simp,hn.added,hn.reopen,hn.pointed⟩
  have freed : ({m with clipboard := none} : Machine σ μ ε ρ lim).Listed :=
    ⟨h.declared,h.roster,h.windows,h.todo,h.added,h.reopen,h.pointed⟩
  cases b with
  | clipboard ok => exact completeClipboard_listed ok h
  | paste ok => exact completePaste_listed ok h
  | drop ok =>
    simp only [Machine.fileDrop,bind,Option.bind_eq_some_iff,pure] at ok
    obtain ⟨_,_,_,_,eq⟩ := ok
    cases eq
    exact put _ _ m h
  | drive => exact ⟨h.declared,h.roster,h.windows,h.todo,h.added,h.reopen,h.pointed⟩
  | interrupt => exact ⟨h.declared,h.roster,(by simpa using h.windows),h.todo,h.added,h.reopen,h.pointed⟩
  | discard => exact freed

/-- In every run the declaration bounds the windows and the lists that have an entry for each of them. -/
theorem Run.listed {profile : Option Restricted.Profile} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim}
    {mode : Runtime.Mode μ} {serialize : Bool} {m : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)}
    (run : Run profile p cfg mode serialize m entries) : m.Listed := by
  have budget (m : Machine σ μ ε ρ lim) (h : m.Listed) : (proceed profile p m mode).1.Listed := by
    rw [proceed_eq]
    cases profile <;> exact budget_listed _ p mode m h
  induction run with
  | start ok =>
    rw [launch_seed] at ok
    cases first : seed p cfg serialize with
    | error => rw [first] at ok; contradiction
    | ok u =>
      rw [first] at ok
      have h := budget u (seed_listed first)
      have same := Except.ok.inj ok
      dsimp only at same
      rw [same] at h
      exact h
  | step _ ok ih =>
    obtain ⟨_,u,_,report,accepted,done,_⟩ := advance_accepted ok
    have h := budget u (accept_listed accepted ih)
    rw [done] at h
    exact h
  | @resume m _ _ _ _ done ih =>
    have h := budget m ih
    rw [done] at h
    exact h
  | @host m _ change next _ between ih => exact between.listed ih
  | rejected _ _ ih => exact ih

end LeanGtk.Windows.History
