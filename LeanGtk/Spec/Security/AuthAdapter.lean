import LeanGtk.Backend.Authentication.Compositor
import LeanGtk.Backend.Authentication.Desk

/-! # What the adapter for polkit guarantees (Plan.md §4.11 C-1, C-5, review/PLAN.md §5)

These are extensions of C-1 and C-5: Plan.md does not have authentication. They hold for every finite session from
the start, whatever arrives from the bus and whenever. They are about the pure adapter and the pure part of the
driver. That the bus writes the true address of a sender, that polkit asks the user, and that the prompt is
isolated, is not part of them: see `docs/authentication.md`. What the two questions say to polkit (`Polkit.question`: the
flag for a prompt, this process as the subject, no details) is tested against a mock of polkit, and no statement fixes it. -/

namespace LeanGtk.Spec
open Authentication DBus DBus.Wire

/-- PRIMARY SPEC
The application is told of a success only for a good answer from the service. At that step a message arrived with
these properties. It is a well-formed answer to `CheckAuthorization` that says "authorized". Its serial is the one
that was given to the question that is open, and that question was the second one, which permits a prompt. The first
one, which permits none, was answered before by the same address with "not authorized, but the user can be asked".
The sender of the message is the address that was asked, and it owns the name of polkit when the message arrives. The
message is addressed to this program. The question was for the purpose and the number of the open request,
whose window is still open and whose time has not passed. There is a session in which a request succeeds (C-1, C-5,
extension). -/
def auth_adapter_evidence : Prop :=
  (∀ (lim : Limits) (cfg : Config) (log : List (Polkit.Moment lim)) (s : Polkit.State lim), Polkit.Run cfg log s →
    ∀ pre (x : Polkit.Moment lim) post, log = pre ++ x :: post → ∀ n ∈ x.output.told, n.outcome = .success →
      ∃ (j : Polkit.Job) (k : UInt32) (m : Message) (v : Polkit.Verdict) (me : String) (r : Request lim),
        x.input = .event (.returned k m) ∧ Polkit.read m = some v ∧ v.authorized = true ∧
        x.before.job = some j ∧ j.stage = .second ∧ j.serial = some k ∧
        (∃ y ∈ pre, y.before.job = some {j with serial := none} ∧ y.input = .issued j.stage.tag k) ∧
        (∃ y ∈ pre, ∃ k' m' v', y.before.job = some {j with stage := .first,serial := some k'} ∧
          y.input = .event (.returned k' m') ∧ Export.text m' 7 = some j.owner ∧
          Polkit.read m' = some v' ∧ v'.authorized = false ∧ v'.challenge = true) ∧
        Export.text m 7 = some j.owner ∧ Export.text m 6 = some me ∧
        x.before.channel = some ⟨Polkit.service,j.owner,me⟩ ∧
        x.before.auth.phase = .outstanding r ∧ r.number = j.number ∧ r.purpose = j.purpose ∧
        x.place.roster.live r.owner = true ∧ x.place.now ≤ r.deadline ∧
        n = ⟨r.number,r.owner,r.effect,.success⟩) ∧
  ∃ (cfg : Config) (log : List (Polkit.Moment .default)) (s : Polkit.State .default), Polkit.Run cfg log s ∧
    ∃ x ∈ log, ∃ n ∈ x.output.told, n.outcome = .success

/-- PRIMARY SPEC
A driver that uses `Desk` tells the application nothing but outcomes of the protocol. Whatever the driver
reports, with any bytes from the bus, what it fetched is the beginning of the outcomes of one session of the adapter, in
the same order and for the same effects. That session is also a session of `Authentication.step`. So
`auth_reply_once`, `auth_owner_live` and `auth_press_once` hold for it, and `auth_adapter_evidence` too (C-1, C-5,
extension). -/
def auth_adapter_protocol : Prop :=
  ∀ (lim : Limits) (cfg : Config) (fetched : List Told) (d : Desk lim), Desk.Run cfg fetched d →
    ∃ (log : List (Polkit.Moment lim)) (rest : List (EffectId × Outcome)),
      Polkit.Run cfg log d.link.adapter ∧
      Authentication.Run cfg (Polkit.turns log) d.link.adapter.auth ∧
      Authentication.told (Polkit.turns log) = Link.told log ∧
      (Link.told log).map (fun n => (n.effect,n.outcome)) = fetched.map (fun t => (t.effect,t.outcome)) ++ rest

/-- SECONDARY SPEC
What waits to be sent as a question is the question of the open job, with its purpose, its number and the address
that was asked. A question that permits a prompt waits only after the service answered the first one with "not
authorized, but the user can be asked" (C-1, extension). -/
def auth_adapter_question : Prop :=
  ∀ (lim : Limits) (cfg : Config) (log : List (Polkit.Moment lim)) (s : Polkit.State lim), Polkit.Run cfg log s →
    ∀ c ∈ s.queue, Polkit.asks c = true → ∃ (j : Polkit.Job) (me : String), s.job = some j ∧
      c = .send j.stage.tag (.call (Polkit.question j.stage j.owner me j.purpose j.number)) ∧
      (j.stage = .second → ∃ y ∈ log, ∃ k m v,
        y.before.job = some {j with stage := .first,serial := some k} ∧
        y.input = .event (.returned k m) ∧ Export.text m 7 = some j.owner ∧
        Polkit.read m = some v ∧ v.authorized = false ∧ v.challenge = true)

/-- SECONDARY SPEC
Without a compositor that was found to be GNOME Shell nothing is asked: no question is open and none waits to be
sent. A request then gets `unavailable`, for the effect that asked and at once. A driver without a
service gives the same answer, and does not run the effect in another way (C-1, extension). -/
def auth_adapter_elsewhere : Prop :=
  (∀ (lim : Limits) (cfg : Config) (log : List (Polkit.Moment lim)) (s : Polkit.State lim), Polkit.Run cfg log s →
    (∀ x ∈ log, x.input ≠ .seat true) →
      s.job = none ∧ (∀ c ∈ s.queue, Polkit.asks c = false) ∧
      ∀ (p : Polkit.Place) owner id a, ∃ n ∈ (s.step cfg p (.effect owner id (.ask a))).2.told,
        n.owner = owner ∧ n.effect = id ∧ n.outcome = .unavailable) ∧
  ∀ (ε ρ : Type) (m : Type → Type) [Pure m] (door : Door ε ρ) (effect : ε → m (Option ρ)) (e : ε) (a : Ask),
    door.effect e = some (.ask a) → door.elsewhere effect e = pure (some (door.outcome .unavailable))

/-- SECONDARY SPEC
The host learns why a request is unavailable, and the program does not. When a driver fetches an outcome from `Desk`,
there is a reason for the host exactly if the outcome is `unavailable`. What the program gets for an outcome depends on
the outcome alone, so two reasons never make a difference to it. A name of an error in a reason, the only text of
another process there, has the form of such a name and at most 255 bytes (C-1, C-5, extension). -/
def auth_adapter_reason : Prop :=
  (∀ (lim : Limits) (cfg : Config) (fetched : List Told) (d d' : Desk lim) (t : Told), Desk.Run cfg fetched d →
    d.next = some (t,d') → (d.why.isSome = true ↔ t.outcome = .unavailable)) ∧
  (∀ (ε ρ : Type) (door : Door ε ρ) (t t' : Told), t.outcome = t'.outcome → door.reply t = door.reply t') ∧
  ∀ name : ErrorName, Wire.validErrorName name.text = true ∧ name.text.utf8ByteSize ≤ 255

/-- SECONDARY SPEC
The check of the compositor says yes only if the process that listens on the Wayland connection of the window has
the number that the bus gave for the owner of the shell's name. It is a process of the same user, it has a number that
is not zero, it is not this program, and the bus gave the right number for this program itself (C-1, extension). -/
def auth_compositor_same : Prop :=
  ∀ (f : Compositor.Facts) (shell own : UInt32), Compositor.accepts f shell own = true →
    shell = f.peer ∧ own = f.own ∧ f.peerUser = f.user ∧ f.peer ≠ 0 ∧ f.peer ≠ f.own

end LeanGtk.Spec
