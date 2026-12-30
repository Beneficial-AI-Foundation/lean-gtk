import LeanGtk.App.Windows

/-! # Restricted command queues (Plan.md §4.7 V-9, §4.11 C-0 and C-5, review/PLAN.md §1b)

The trace records a logical witness for each consumed command. It is never
sent to the backend. These statements concern staging, dispatch and the
automatic paste path before any backend-specific transport.
-/

namespace LeanGtk.Spec
open Windows Windows.Restricted WindowRoster

/-- PRIMARY SPEC
C-0. At either restricted flush the window runtime takes an exact prefix of
the queue, preserving owner and order. Each omitted permission causes one
payload-free denial in place of the command. Each permitted command receives
an ordinary runtime decision. Only an accepted clipboard operation can go
into a free slot instead of the output. A remaining suffix starts with a
permitted command blocked by the runtime. -/
def restricted_queue_order : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (policy : Capability.Policy)
    (m : Machine σ μ ε ρ lim) (out : Windows.Output μ ε),
    let result := checkedFlush policy m out
    ∃ trace : List (Decision μ ε), ∃ rs,
      trace.map (fun x => (x.1,x.2.1)) ++ result.1.waiting = m.waiting ∧
      (∀ x ∈ trace, Classified policy x) ∧
      result.2.records.toList = out.records.toList ++ rs ∧
      Delivered m.clipboard (trace.map (fun x => (x.1,x.2.2))) rs result.1.clipboard ∧
      (∀ x ∈ trace, Authentic (fun o => (m.state.windows[o]?).map (·.host.route)) (x.1,x.2.2)) ∧
      ∀ x, result.1.waiting.head? = some x → Blocked policy result.1 result.2 x

/-- PRIMARY SPEC
C-5. With field paste denied, the automatic paste stage leaves the clipboard
slot alone. While the window runtime is busy, it does nothing. While commands wait, it
only drops the tickets of closed windows. Otherwise it clears the tickets and adds one refusal for each
live owner in order. -/
def restricted_paste_denied : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (policy : Capability.Policy)
    (m : Machine σ μ ε ρ lim) (out : Windows.Output μ ε),
    Capability.fieldPaste ∉ policy.grants →
    let result := checkedAsk policy m out
    result.1.clipboard = m.clipboard ∧
    if m.busy then result = (m,out) else
    if !m.waiting.isEmpty then
      result = ({m with pastes := m.pastes.filter (m.state.roster.live ·.1)},out) else
      result.1 = {m with pastes := []} ∧
      result.2.records.toList = out.records.toList ++
        (m.pastes.filter (m.state.roster.live ·.1)).map
          (fun x => (x.1,denial (reason .fieldPaste)))

/-- SECONDARY SPEC
V-9. Every budget stages field writes and commands from processed messages,
including delayed messages and replies, behind all earlier commands. It
issues no receipts and keeps the transfer slot. A restricted turn that is
still busy carries this exact machine to the next budget. -/
def restricted_stage_order : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (s : Session cfg σ μ ε ρ lim),
    let m := s.machine
    let a := Restricted.stage cfg mode p m
    a.2.records = #[] ∧ a.1.clipboard = m.clipboard ∧ a.1.pastes = m.asking p ∧
    (∃ o, (∀ x ∈ a.2.processed, x.1 = o) ∧ (∀ z, m.turn? = some z → z.1 = o) ∧
      a.1.waiting = m.waiting ++
        (m.fieldWrites p ++ (folded mode p m.state.model a.2.processed).commands).map (o,·)) ∧
    (a.1.busy = true →
      (Restricted.resume p s mode).1.machine = a.1 ∧ (Restricted.resume p s mode).2.records = #[])

end LeanGtk.Spec
