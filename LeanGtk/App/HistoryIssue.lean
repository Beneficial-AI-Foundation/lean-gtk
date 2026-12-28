import LeanGtk.App.HistoryInput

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
  rcases h.drain with ⟨same,slot⟩ | ⟨n,b,records,slot,_,dead,rfl⟩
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

end LeanGtk.Windows.History
