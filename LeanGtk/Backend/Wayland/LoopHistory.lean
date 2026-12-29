import LeanGtk.Backend.Wayland.Loop

/-! # Wayland loop installation history (Plan.md §4.11 C-1, §4.10 B-7, review/PLAN.md §3c)

Keep the exact backend result alongside its initialized calls. The loop can
fail while preparing an otherwise successful result. In that case no new
loop state is available to transport the result. Descriptor identities here
are logical keys. The native endpoint owns the underlying file descriptors.
-/

namespace LeanGtk.Wayland.Loop
open LeanGtk.Backend
open Backend.History (Call Execution Recorded Gesture)

variable {σ μ ε ρ τ δ : Type} {lim : Limits}
  {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
  {s t : State σ μ ε ρ τ δ lim} {op : Call μ ρ} {calls : List (Call μ ρ)}

/-- Byte positions of the session's requests for incoming clipboard pipes. -/
def receiveOffset : Operation → Option Nat
  | .receive offset => some offset
  | _ => none

/-- New clipboard pipes in mutation order, excluding pool operations. -/
def pipeKey : Mutation → Option UInt64
  | .pipe key => some key
  | _ => none

/-- Installation preserves all existing sink transfers. It either leaves
the read alone or creates exactly one pipe for exactly one receive, with
the same key in the native work, attachment and resulting read state. -/
theorem Assembly.pipes {base next : Transfers lim} {ops work marks}
    (made : Assembly base ops work marks next) :
    (ops.filterMap receiveOffset = [] ∧ work.filterMap pipeKey = [] ∧ next = base) ∨
    (∃ offset, ops.filterMap receiveOffset = [offset] ∧
      work.filterMap pipeKey = [base.lastPipe + 1] ∧ (offset,base.lastPipe + 1) ∈ marks ∧
      base.reading = .idle ∧ (base.lastPipe + 1).toNat = base.lastPipe.toNat + 1 ∧
      next = {base with reading := .asked (base.lastPipe+1),lastPipe := base.lastPipe+1}) := by
  induction made with
  | nil => exact .inl ⟨rfl,rfl,rfl⟩
  | write _ _ _ _ _ _ _ ih | dispose _ _ _ _ _ ih => exact ih
  | allocate _ _ _ _ _ _ _ ih =>
    rcases ih with unchanged | ⟨offset,ops,work,marked,more⟩
    · exact .inl unchanged
    exact .inr ⟨offset,ops,work,List.mem_cons_of_mem _ marked,more⟩
  | @receive base ops work marks next offset idle room _ ih =>
    rcases ih with ⟨noMore,noKeys,rfl⟩ | ⟨_,_,_,_,bad,_⟩
    · refine .inr ⟨offset,?_,?_,List.mem_cons_self,idle,?_,rfl⟩
      · exact congrArg (List.cons offset) noMore
      · exact congrArg (List.cons (base.lastPipe+1)) noKeys
      · have lt := base.lastPipe.toNat_lt
        have ne : base.lastPipe.toNat ≠ 18446744073709551615 :=
          fun e => room (UInt64.toNat_inj.mp e)
        rw [UInt64.toNat_add]
        simp
        omega
    · contradiction

/-- Exact current pair and original backend configuration, including the
clipboard switch selected by this driver. No ledger premise is needed. -/
def Linked (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (calls : List (Call μ ρ)) (s : State σ μ ε ρ τ δ lim) : Prop :=
  Execution p {cfg.backend with clipboard := true} mode 0 calls (.ok s.current)

/-- The successful loop start comes from the backend's real discovery
step with no runtime or visible application budget yet. -/
theorem loop_start_history (ok : start p cfg mode = .ok s) :
    Linked p cfg mode [] s ∧ s.program.runtime = none ∧ s.current.2.outputs = #[] ∧
    s.Prepared {} ∧ s.queued = 0 ∧ s.linked = false ∧ s.time = 0 := by
  obtain ⟨boot,prepared,depth,endpoint,time,_⟩ := start_exact ok
  obtain ⟨waiting,empty⟩ := Backend.History.waiting_start boot
  exact ⟨.start boot,waiting.absent,empty,prepared,depth,endpoint,time⟩

/-- Backend execution extends by exactly the observed operation. This is
also the local rule for a clock or job callback after loop-only staging. -/
theorem Linked.callback (prior : Linked p cfg mode calls s) (actual : Callback s op (.ok t)) :
    Linked p cfg mode (calls ++ [op]) t ∧
    ∃ u, s.Staged op t.current u ∧ u.install t.current = .ok t ∧ u.Installed t.current t := by
  obtain ⟨call,installed,_⟩ := actual.success
  exact ⟨Execution.next prior call,installed⟩

/-- Project one turn without discarding callbacks that produced no
application report. A pure transport turn contributes no backend call. -/
theorem Linked.advance {tag : Option (Call μ ρ)} (prior : Linked p cfg mode calls s)
    (turn : Advance s tag t) : Linked p cfg mode (calls ++ tag.toList) t := by
  cases turn with
  | keep same =>
    simp only [Linked,same,Option.toList_none,List.append_nil]
    exact prior
  | @invoke u _ _ same actual =>
    have ready : Linked p cfg mode calls u := by unfold Linked; rw [same]; exact prior
    exact (ready.callback actual).1

/-- Separate a failed backend call from failure after the backend returns.
In the latter case the execution includes the actual result, but there is
no installed successor. -/
theorem Linked.failed {why : Error} (prior : Linked p cfg mode calls s)
    (actual : Callback s op (.error why)) :
    (op.invoke s.program = .error why ∧
      Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op]) (.error why)) ∨
    (∃ result u, op.invoke s.program = .ok result ∧ s.Staged op result u ∧
      u.install result = .error why ∧
      Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op]) (.ok result)) := by
  rcases actual.factor with ⟨err,call,failed⟩ | ⟨result,u,call,staged,failed⟩
  · cases failed
    exact .inl ⟨call,.next prior call⟩
  exact .inr ⟨result,u,call,staged,failed,.next prior call⟩

/-- The descriptor, report, and ledger all come from the same final
backend state. Later transport delays require their own native check. -/
theorem Linked.handoff {report : HostOutput μ ε} {receipt : Commands.Receipt μ ε}
    {token : UserActivation} {request : Privileged} (prior : Linked p cfg mode calls s)
    (visible : report ∈ s.current.2.outputs) (mem : receipt ∈ report.records)
    (req : receipt.request = .privileged token request) :
    receipt.command = Cmd.guarded token request ∧ receipt.command.check = .ok () ∧
    ∃ epoch rt last entries ledger time,
      Recorded p {cfg.backend with clipboard := true} mode 0 calls s.current epoch rt last entries ∧
      s.program.ledger = some ledger ∧ ledger.accepts lim token = true ∧
      Gesture p entries token time ∧ time ≤ ledger.now ∧ ledger.now ≤ time + lim.activationWindow ∧
      ∀ sample, (ledger.tick lim (sample - epoch)).accepts lim token = true ↔
        sample ≤ epoch + (time + lim.activationWindow) :=
  Execution.handoff prior visible mem req

end LeanGtk.Wayland.Loop
