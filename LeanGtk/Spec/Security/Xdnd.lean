import LeanGtk.Backend.X11.Xdnd

/-! # Explicit file-drop completion (Plan.md §4.11 C-4) -/

namespace LeanGtk.Spec
open X11.Xdnd

/-- PRIMARY SPEC
Every received list consumes a matching conversion from a prior explicit
drop. The original owner accepted files at that point at both release and
completion. The complete source bytes fit the clipboard limit and decode
to precisely the delivered payload (C-4). -/
def xdnd_completed : Prop :=
  ∀ (μ : Type) (lim : Limits) (past : List (Context μ lim × State × Input))
    (s : State) (c : Context μ lim) (e : Input) (d : FileDrop.Drop lim),
    Trace μ lim past s → (step c s e).delivery = some d →
    ∃ r prior before event, Delivered c s e d r ∧ (prior,before,event) ∈ past ∧
      Started prior before event r ∧ (step prior before event).reply = .convert r

/-- PRIMARY SPEC
A stale window or node, rejected target or expired ticket is cancelled on
the next transition, including an otherwise complete selection (C-4). -/
def xdnd_stale : Prop :=
  ∀ (μ : Type) (lim : Limits) (c : Context μ lim) (s : State) (r : Request) (e : Input),
    s.phase = .waiting r → c.valid r = false →
    (step c s e).state.phase = .tracking none ∧ (step c s e).delivery = none

/-- SECONDARY SPEC
Every file delivery consists of a positive bounded number of validated
local paths originating in file URIs, within the decoded byte limit (C-4). -/
def xdnd_files : Prop :=
  ∀ (lim : Limits) (p : FileDrop.Payload lim), 0 < p.files.size ∧
    p.files.size ≤ lim.children ∧
    (p.files.toList.map (fun f => f.path.utf8ByteSize)).sum ≤ lim.clipboard ∧
    ∀ f ∈ p.files, FileDrop.validPath f.path = true ∧ ∃ uri, FileDrop.path? uri = some f.path

end LeanGtk.Spec
