import LeanGtk.App.Authentication

/-! # What a session of trusted authentication guarantees (Plan.md §4.11 C-1, C-5, review/PLAN.md §5)

These are extensions of C-1 and C-5: Plan.md does not have authentication. They hold for every finite run from
the start, with any inputs and any readings of the host. They are about the pure protocol. That a real
service isolates its prompt, and that a driver passes on what it receives, is not part of them: see
`docs/authentication.md`. -/

namespace LeanGtk.Spec
open Authentication

/-- PRIMARY SPEC
Each request for authentication gives the application at most one outcome. A request that no longer waits has
had exactly one, and nothing follows: not after a success, nor after a cancellation, an expiry or a lost
service. Every outcome goes to the window and the effect that asked, under the number that the request got. If
the window is closed by then, the outcome can only say that the request was cancelled, or that nothing could be
asked. There is a session in which a request succeeds (C-5, extension). -/
def auth_reply_once : Prop :=
  (∀ (lim : Limits) (cfg : Config) (log : List (Turn lim)) (s : State lim), Run cfg log s →
    ((told log).map (·.number)).Nodup ∧
    (∀ n, n ∈ (told log).map (·.number) ↔ n < s.next ∧ ¬ s.Waits n) ∧
    ∀ pre (turn : Turn lim) post, log = pre ++ turn :: post → ∀ x ∈ turn.output.told,
      (∀ later ∈ post, ∀ y ∈ later.output.told, y.number ≠ x.number) ∧
      (∃ asked ∈ pre ++ [turn], ∃ a, asked.input = .effect x.owner x.effect (.ask a) ∧
        x.number = asked.before.next) ∧
      (turn.env.roster.live x.owner = false → x.outcome = .cancelled ∨ x.outcome = .unavailable)) ∧
  ∃ (cfg : Config) (log : List (Turn .default)) (s : State .default), Run cfg log s ∧
    ∃ x ∈ told log, x.outcome = .success

/-- PRIMARY SPEC
Success is told only when a reply is accepted. An accepted reply belongs to the request that waits: the window
of the request is live, the service, the application and the address of the sender are those that the host had
when it sent the request and still has, the purpose and the number are the same, and the deadline has not
passed. That request was sent earlier in the session, for a purpose that the host listed, after a press of
the user in that window that still counted, and with the deadline that the host allows (C-1, C-5, extension). -/
def auth_owner_live : Prop :=
  ∀ (lim : Limits) (cfg : Config) (log : List (Turn lim)) (s : State lim), Run cfg log s →
    ∀ pre (turn : Turn lim) post, log = pre ++ turn :: post →
      ((∃ x ∈ turn.output.told, x.outcome = .success) → turn.output.decision = .accepted) ∧
      (turn.output.decision = .accepted → ∃ r reply o,
        turn.before.phase = .outstanding r ∧ turn.input = .reply reply ∧
        turn.env.roster.live r.owner = true ∧
        reply.channel = r.channel ∧ turn.env.channel = some r.channel ∧
        reply.purpose = r.purpose ∧ reply.number = r.number ∧
        turn.before.now ≤ r.deadline ∧ turn.env.now ≤ r.deadline ∧
        reply.answer.outcome? = some o ∧ turn.output.told = [⟨r.number,r.owner,r.effect,o⟩] ∧
        ∃ asked ∈ pre, asked.output.send = some r ∧ ∃ a ledger,
          asked.input = .effect r.owner r.effect (.ask a) ∧ a.purpose = r.purpose ∧
          r.purpose ∈ cfg.purposes ∧ asked.env.channel = some r.channel ∧
          asked.env.roster.live r.owner = true ∧ asked.env.ledger r.owner = some ledger ∧
          (ledger.tick lim (max asked.before.now asked.env.now)).accepts lim a.press = true ∧
          r.deadline = max asked.before.now asked.env.now + cfg.patience)

/-- SECONDARY SPEC
One press of the user opens at most one prompt, and prompts are opened only for purposes that the host listed.
A host that lists none never opens one (C-1, extension). -/
def auth_press_once : Prop :=
  ∀ (lim : Limits) (cfg : Config) (log : List (Turn lim)) (s : State lim), Run cfg log s →
    ∀ pre (turn : Turn lim) post (r : Request lim), log = pre ++ turn :: post → turn.output.send = some r →
      r.purpose ∈ cfg.purposes ∧ ∃ owner id a, turn.input = .effect owner id (.ask a) ∧
        ∀ earlier ∈ pre, ∀ q, earlier.output.send = some q → ∀ owner' id' b,
          earlier.input = .effect owner' id' (.ask b) → b.press.serial < a.press.serial

/-- SECONDARY SPEC
An ordinary request is served. In every reachable session without an open request, a live window with a new
press that still counts, a listed purpose and a supported service gets its prompt. If the window and the
connection are still there and the deadline has not passed, the fitting approval gives it success (C-1,
extension). -/
def auth_request_served : Prop :=
  ∀ (lim : Limits) (cfg : Config) (log : List (Turn lim)) (s : State lim), Run cfg log s →
    s.phase.busy = false → ∀ (env : Reading) owner id (a : Ask) channel ledger,
      env.roster.live owner = true → a.purpose ∈ cfg.purposes → env.channel = some channel →
      env.ledger owner = some ledger →
      (ledger.tick lim (max s.now env.now)).accepts lim a.press = true → s.spent ≤ a.press.serial →
      a.purpose.name.utf8ByteSize + channel.service.utf8ByteSize + channel.origin.utf8ByteSize +
        channel.application.utf8ByteSize ≤ lim.commandBytes →
      let asked := step cfg env s (.effect owner id (.ask a))
      ∃ r, asked.2.send = some r ∧ r.owner = owner ∧ r.effect = id ∧ r.purpose = a.purpose ∧
        r.channel = channel ∧ ∀ (later : Reading), later.roster.live owner = true →
          later.channel = some channel → max (max s.now env.now) later.now ≤ r.deadline →
          (step cfg later asked.1 (.reply ⟨channel,a.purpose,r.number,.approved⟩)).2.told =
            [⟨r.number,owner,id,.success⟩]

end LeanGtk.Spec
