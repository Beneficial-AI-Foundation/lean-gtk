import LeanGtk.App.Windows

/-! # Trusted authentication, the protocol (Plan.md §4.11 C-1 and C-5, review/PLAN.md §5)

An application asks a service of the operating system to authenticate the user and gets one `Outcome`.
The service draws the prompt and reads the credential. Nothing here has a place for one: the application
sees `Outcome`, five constructors without data, and the host sees `Decision`, which has no data of the
service either. `docs/authentication.md` names the service, the assumptions and what this does not prevent: a
malicious application can draw an imitation of the prompt.

This module is pure. `Driver.Wayland.run` uses it with `authentication`, through the adapter in
`Backend/Authentication`. Every other driver has no service: there the host
wraps its handler with `Door.elsewhere`, which answers `unavailable`. Without that a request goes to the host's own handler. At most one request is open in an application. The host

1. gives every input to `step` together with the `Reading` that it has read at that moment,
2. starts the prompt for `Output.send` and stops the one that `Output.abort` names,
3. gives each `Notice` of `Output.told` to `Program.onEffect`, as the reply to that effect.

**Who can ask.** There is no new command. An `Effect` reaches the host only as an application effect
(`Cmd.app`) of a program whose effect type has a place for it, and only purposes that the host listed in
`Config.purposes` are ever sent. The list is empty by default.

**Why a press is needed.** A prompt takes the keyboard from all windows. A program that could show one at any
moment could wear the user down until the password is typed. So each prompt needs a live `UserActivation` of
the asking window, and one press gives one prompt.

**Time and life.** Each step first settles the open request against the `Reading`: a closed window, a passed
deadline or another connection ends it before the input is looked at. The host should call `step` with
`Input.poll` when one of these changes, so that the prompt goes away. If it does not, a late reply is
refused all the same.
-/

namespace LeanGtk.Authentication
open WindowRoster (Owner)

/-- What the application learns. No constructor carries data. -/
inductive Outcome where
  /-- The service approved the purpose. It says that and no more: not who the user is. -/
  | success
  /-- The service answered no, for example after a wrong password. -/
  | refused
  /-- The user dismissed the prompt, the application withdrew the request, or its window is gone. -/
  | cancelled
  /-- Nothing could be asked, or the service was lost. The host knows more; the application does not. -/
  | unavailable
  /-- No answer came before the deadline. -/
  | expired
  deriving DecidableEq, Repr

/-- What the user is asked to approve. For polkit it is the identifier of an installed action, whose text the
service shows. The application cannot supply a text. -/
structure Purpose where
  name : String
  deriving DecidableEq, Repr

/-- One authenticated connection to the service. The message bus writes the two addresses, not the peer. -/
structure Channel where
  /-- The service that was asked for, by its well-known name. -/
  service : String
  /-- The address of the process that owned this name when the host resolved it. -/
  origin : String
  /-- The address of this application on the same connection. -/
  application : String
  deriving DecidableEq, Repr

/-- A request as the application writes it. -/
structure Ask where
  purpose : Purpose
  press : UserActivation
  deriving DecidableEq, Repr

/-- What a program may put into its own effect type. -/
inductive Effect where
  | ask (request : Ask)
  /-- Take back the open request of this window. -/
  | withdraw
  deriving DecidableEq, Repr

/-- What the host allows. Without purposes no request is ever sent. -/
structure Config where
  /-- How long a prompt may stay open, in nanoseconds. -/
  patience : Duration
  purposes : List Purpose := []

/-- The request that waits for its answer. Its texts together have at most `Limits.commandBytes` bytes. -/
structure Request (lim : Limits) where
  /-- Never used again in this session. -/
  number : Nat
  owner : Owner
  effect : EffectId
  purpose : Purpose
  channel : Channel
  /-- The last moment at which an answer counts. -/
  deadline : Instant
  fits : purpose.name.utf8ByteSize + channel.service.utf8ByteSize + channel.origin.utf8ByteSize +
    channel.application.utf8ByteSize ≤ lim.commandBytes

/-- What the adapter read from a reply. Text of the service stays in the adapter. -/
inductive Answer where
  | approved
  | refused
  /-- The user closed the prompt. -/
  | dismissed
  /-- The service could not ask, for example because no agent is there. -/
  | unavailable
  /-- The bytes were not a reply of the known form. -/
  | malformed
  deriving DecidableEq, Repr

/-- The outcome that an answer stands for. A malformed one is no answer. -/
def Answer.outcome? : Answer → Option Outcome
  | .approved => some .success
  | .refused => some .refused
  | .dismissed => some .cancelled
  | .unavailable => some .unavailable
  | .malformed => none

/-- A reply with the scope for which it was given. The channel is the one on which it arrived. -/
structure Reply where
  channel : Channel
  purpose : Purpose
  number : Nat
  answer : Answer
  deriving DecidableEq, Repr

/-- Why a reply had no effect or no success. For the host only. -/
inductive Rejection where
  /-- No request with this number was ever sent. -/
  | unsolicited
  /-- Another process than the one that was asked. -/
  | origin
  | service
  | application
  | purpose
  /-- The number of an earlier request, while another one is open or was the last. -/
  | replay
  /-- The last request has its answer already. -/
  | duplicate
  /-- The window that asked is closed. -/
  | ownerGone
  /-- The last request had expired, was withdrawn or had lost its connection. -/
  | late
  /-- The right reply in a form that cannot be read. It ends the request as unavailable. -/
  | malformed
  deriving DecidableEq, Repr

/-- Why a request was not sent. For the host only: the application gets `Outcome.unavailable`. -/
inductive Refusal where
  | ownerGone
  /-- Another request is open. -/
  | busy
  /-- The host did not list this purpose. -/
  | purpose
  /-- There is no supported service here. -/
  | noService
  /-- No recent press of the user in this window. -/
  | noPress
  /-- This press, or a later one, has already opened a prompt. -/
  | pressSpent
  /-- The names are longer than `Limits.commandBytes`. -/
  | tooLarge
  deriving DecidableEq, Repr

/-- The five states. A finished one keeps only the number, to name a reply that comes too late. -/
inductive Phase (lim : Limits) where
  | idle
  | outstanding (request : Request lim)
  /-- Ended by the service: `answered`, or lost. -/
  | completed (number : Nat) (answered : Bool)
  /-- Ended by this side: the owner is `gone`, or it withdrew the request. -/
  | cancelled (number : Nat) (gone : Bool)
  | expired (number : Nat)

/-- The whole memory of the protocol: at most one request, and numbers. -/
structure State (lim : Limits) where
  private mk ::
  phase : Phase lim
  /-- The next number. It only grows. -/
  next : Nat
  /-- The first press that has not opened a prompt. -/
  spent : Nat
  /-- The latest time that the host has given. -/
  now : Instant

/-- Nothing was asked yet. -/
def State.initial {lim : Limits} : State lim := ⟨.idle,0,0,0⟩

/-- What the host reads at the moment of a step. -/
structure Reading where
  roster : WindowRoster.State
  /-- The record of the presses of a window. -/
  ledger : Owner → Option Activation.State
  now : Instant
  /-- The connection to a supported service, `none` on every other system. -/
  channel : Option Channel

/-- The windows and presses of a running application. -/
def Reading.windows {σ μ : Type} {lim : Limits} (s : Windows.State σ μ lim) (now : Instant)
    (channel : Option Channel) : Reading :=
  ⟨s.roster,fun o => (s.windows[o]?).map (·.host.route.activation),now,channel⟩

/-- What can happen. -/
inductive Input where
  /-- Time passed, a window closed or the connection changed. -/
  | poll
  /-- An application effect of this window, with the number of the effect. -/
  | effect (owner : Owner) (id : EffectId) (request : Effect)
  | reply (reply : Reply)

/-- One outcome with its address: the window and the effect that asked. -/
structure Notice where
  number : Nat
  owner : Owner
  effect : EffectId
  outcome : Outcome
  deriving DecidableEq, Repr

/-- What a step decided about its input. For the host only. -/
inductive Decision where
  | nothing
  | sent
  | refused (why : Refusal)
  | withdrawn
  | accepted
  | rejected (why : Rejection)
  deriving DecidableEq, Repr

/-- What the host has to do. -/
structure Output (lim : Limits) where
  /-- For the application, the oldest first. At most two: an ended request and a refused new one. -/
  told : List Notice := []
  /-- Show the prompt of the service for this request. -/
  send : Option (Request lim) := none
  /-- Ask the service to take away the prompt with this number. -/
  abort : Option Nat := none
  decision : Decision := .nothing

variable {lim : Limits}

/-- An outcome for the one who asked. -/
def Request.notice (r : Request lim) (o : Outcome) : Notice := ⟨r.number,r.owner,r.effect,o⟩

/-- End the open request if its window, its time or its connection is gone. -/
def settle (env : Reading) (s : State lim) : State lim × Output lim :=
  let s := {s with now := max s.now env.now}
  match s.phase with
  | .outstanding r =>
    if env.roster.live r.owner = false then
      ({s with phase := .cancelled r.number true},{told := [r.notice .cancelled],abort := some r.number})
    else if r.deadline < s.now then
      ({s with phase := .expired r.number},{told := [r.notice .expired],abort := some r.number})
    else if env.channel ≠ some r.channel then
      ({s with phase := .completed r.number false},{told := [r.notice .unavailable],abort := some r.number})
    else (s,{})
  | _ => (s,{})

/-- Whether a request is open. -/
def Phase.busy : Phase lim → Bool
  | .outstanding _ => true
  | _ => false

/-- Decide about a request. The time is that of the settled state. -/
def permit (cfg : Config) (env : Reading) (s : State lim) (owner : Owner) (id : EffectId) (a : Ask) :
    Except Refusal (Request lim) :=
  if env.roster.live owner = false then .error .ownerGone
  else if s.phase.busy then .error .busy
  else if a.purpose ∉ cfg.purposes then .error .purpose
  else match env.channel with
  | none => .error .noService
  | some channel =>
    if (env.ledger owner).any (fun l => (l.tick lim s.now).accepts lim a.press) = false then .error .noPress
    else if a.press.serial < s.spent then .error .pressSpent
    else if fits : a.purpose.name.utf8ByteSize + channel.service.utf8ByteSize +
        channel.origin.utf8ByteSize + channel.application.utf8ByteSize ≤ lim.commandBytes then
      .ok ⟨s.next,owner,id,a.purpose,channel,s.now + cfg.patience,fits⟩
    else .error .tooLarge

/-- Send a request, or tell the application at once that it cannot be done. Both use up a number. -/
def ask (cfg : Config) (env : Reading) (s : State lim) (owner : Owner) (id : EffectId) (a : Ask) :
    State lim × Output lim :=
  match permit cfg env s owner id a with
  | .ok r => ({s with phase := .outstanding r,next := s.next+1,spent := a.press.serial+1},
      {send := some r,decision := .sent})
  | .error why => ({s with next := s.next+1},
      {told := [⟨s.next,owner,id,.unavailable⟩],decision := .refused why})

/-- Take back the request of this window. A window cannot touch the request of another one. -/
def withdraw (s : State lim) (owner : Owner) : State lim × Output lim :=
  match s.phase with
  | .outstanding r =>
    if r.owner = owner then
      ({s with phase := .cancelled r.number false},
        {told := [r.notice .cancelled],abort := some r.number,decision := .withdrawn})
    else (s,{})
  | _ => (s,{})

/-- What does not fit between a reply and the open request, the sender first. -/
def mismatch (q : Request lim) (r : Reply) : Option Rejection :=
  if r.channel.origin ≠ q.channel.origin then some .origin
  else if r.channel.service ≠ q.channel.service then some .service
  else if r.channel.application ≠ q.channel.application then some .application
  else if r.number < q.number then some .replay
  else if r.number ≠ q.number then some .unsolicited
  else if r.purpose ≠ q.purpose then some .purpose
  else none

/-- Name a reply for which no request is open. -/
def Phase.stale (n : Nat) : Phase lim → Rejection
  | .idle | .outstanding _ => .unsolicited
  | .completed last answered =>
    if n < last then .replay else if n ≠ last then .unsolicited else if answered then .duplicate else .late
  | .cancelled last gone =>
    if n < last then .replay else if n ≠ last then .unsolicited else if gone then .ownerGone else .late
  | .expired last => if n < last then .replay else if n ≠ last then .unsolicited else .late

/-- Use a reply. Only one that fits in everything changes the state. -/
def answer (s : State lim) (r : Reply) : State lim × Output lim :=
  match s.phase with
  | .outstanding q =>
    match mismatch q r with
    | some why => (s,{decision := .rejected why})
    | none =>
      let s := {s with phase := .completed q.number true}
      match r.answer.outcome? with
      | some o => (s,{told := [q.notice o],decision := .accepted})
      | none => (s,{told := [q.notice .unavailable],abort := some q.number,decision := .rejected .malformed})
  | p => (s,{decision := .rejected (p.stale r.number)})

/-- The part of a step that looks at the input, on a settled state. -/
def act (cfg : Config) (env : Reading) (s : State lim) : Input → State lim × Output lim
  | .poll => (s,{})
  | .effect owner id (.ask a) => ask cfg env s owner id a
  | .effect owner _ .withdraw => withdraw s owner
  | .reply r => answer s r

/-- One step: settle first, then look at the input. -/
def step (cfg : Config) (env : Reading) (s : State lim) (input : Input) : State lim × Output lim :=
  let (s,ended) := settle env s
  let (s,out) := act cfg env s input
  (s,{out with told := ended.told ++ out.told,abort := ended.abort.or out.abort})

/-- What the application receives: the outcome, for the effect that asked. The number stays with the host. -/
def Notice.message {μ : Type} (onEffect : EffectId → Outcome → Option μ) (n : Notice) : Option μ :=
  onEffect n.effect n.outcome

/-! ## Histories -/

/-- One step as it happened. -/
structure Turn (lim : Limits) where
  before : State lim
  env : Reading
  input : Input
  output : Output lim

/-- A session from its start, with any inputs and any readings of the host. The oldest turn comes first. -/
inductive Run (cfg : Config) : List (Turn lim) → State lim → Prop where
  | start : Run cfg [] .initial
  | turn {log s} (before : Run cfg log s) (env : Reading) (input : Input) :
      Run cfg (log ++ [⟨s,env,input,(step cfg env s input).2⟩]) (step cfg env s input).1

/-- The request with this number waits for its answer. -/
def State.Waits (s : State lim) (n : Nat) : Prop := ∃ r, s.phase = .outstanding r ∧ r.number = n

/-- All that the application was told, the oldest first. -/
noncomputable def told (log : List (Turn lim)) : List Notice := log.flatMap (·.output.told)

/-! ## What a step can do -/

/-- A reply that fits the open request in everything. -/
structure Matches (env : Reading) (s : State lim) (r : Request lim) (x : Reply) : Prop where
  live : env.roster.live r.owner = true
  channel : x.channel = r.channel
  connected : env.channel = some r.channel
  purpose : x.purpose = r.purpose
  number : x.number = r.number
  time : max s.now env.now ≤ r.deadline

/-- A request that was permitted. -/
structure Permitted (cfg : Config) (env : Reading) (s : State lim) (a : Ask) (r : Request lim) : Prop where
  number : r.number = s.next
  live : env.roster.live r.owner = true
  purpose : r.purpose = a.purpose
  listed : a.purpose ∈ cfg.purposes
  connected : env.channel = some r.channel
  deadline : r.deadline = max s.now env.now + cfg.patience
  /-- The press is on the record of that window and still counts. -/
  pressed : ∃ ledger, env.ledger r.owner = some ledger ∧
    (ledger.tick lim (max s.now env.now)).accepts lim a.press = true
  fresh : s.spent ≤ a.press.serial

/-- The cases of the settling. -/
theorem settle_cases (env : Reading) (s : State lim) :
    (∃ r p o, s.phase = .outstanding r ∧ p.busy = false ∧ o ≠ .success ∧
      (env.roster.live r.owner = false → o = .cancelled) ∧
      (settle env s).1 = {s with now := max s.now env.now,phase := p} ∧
      (settle env s).2 = {told := [r.notice o],abort := some r.number}) ∨
    (settle env s).1 = {s with now := max s.now env.now} ∧ (settle env s).2 = {} ∧
      ∀ r, s.phase = .outstanding r → env.roster.live r.owner = true ∧
        max s.now env.now ≤ r.deadline ∧ env.channel = some r.channel := by
  cases eq : s.phase with
  | outstanding r =>
    simp only [settle,eq]
    split
    · exact .inl ⟨r,_,.cancelled,rfl,rfl,by simp,fun _ => rfl,rfl,rfl⟩
    next live =>
      split
      · exact .inl ⟨r,_,.expired,rfl,rfl,by simp,fun no => absurd no live,rfl,rfl⟩
      next time =>
        split
        · exact .inl ⟨r,_,.unavailable,rfl,rfl,by simp,fun no => absurd no live,rfl,rfl⟩
        next same =>
          refine .inr ⟨by simp,rfl,fun q h => ?_⟩
          cases h
          exact ⟨by simpa using live,Nat.le_of_not_lt time,by simpa using same⟩
  | _ => exact .inr ⟨by simp [settle,eq],by simp [settle,eq],by simp⟩

/-- The cases of the rest of a step, seen from the settled state `s`. -/
inductive Acted (cfg : Config) (env : Reading) (s : State lim) : Input → State lim × Output lim → Prop where
  /-- Nothing changes and nobody is told anything. -/
  | quiet {input d} (idle : d ≠ .accepted) : Acted cfg env s input (s,{decision := d})
  /-- A prompt is opened. -/
  | opened {owner id a r} (free : s.phase.busy = false) (permitted : permit cfg env s owner id a = .ok r) :
      Acted cfg env s (.effect owner id (.ask a))
        ({s with phase := .outstanding r,next := s.next+1,spent := a.press.serial+1},
          {send := some r,decision := .sent})
  /-- A request is refused before it is sent. -/
  | denied {owner id a why} : Acted cfg env s (.effect owner id (.ask a))
      ({s with next := s.next+1},{told := [⟨s.next,owner,id,.unavailable⟩],decision := .refused why})
  /-- The open request ends without an answer that counts. -/
  | stopped {input r p o d} (waits : s.phase = .outstanding r) (ended : p.busy = false)
      (kind : o = .cancelled ∨ o = .unavailable) (idle : d ≠ .accepted) : Acted cfg env s input
        ({s with phase := p},{told := [r.notice o],abort := some r.number,decision := d})
  /-- The open request has its answer. -/
  | answered {r x o} (waits : s.phase = .outstanding r) (fits : mismatch r x = none)
      (means : x.answer.outcome? = some o) : Acted cfg env s (.reply x)
        ({s with phase := .completed r.number true},{told := [r.notice o],decision := .accepted})

/-- Every input has one of these effects. -/
theorem act_cases (cfg : Config) (env : Reading) (s : State lim) (input : Input) :
    Acted cfg env s input (act cfg env s input) := by
  cases input with
  | poll => exact .quiet (by simp)
  | effect owner id e =>
    cases e with
    | ask a =>
      simp only [act,ask]
      split
      next r ok =>
        refine .opened ?_ ok
        cases free : s.phase.busy with
        | false => rfl
        | true =>
          unfold permit at ok
          rw [free] at ok
          split at ok <;> simp at ok
      · exact .denied
    | withdraw =>
      cases eq : s.phase with
      | outstanding r =>
        simp only [act,withdraw,eq]
        split
        · exact .stopped eq rfl (.inl rfl) (by simp)
        · exact .quiet (by simp)
      | _ => simp only [act,withdraw,eq]; exact .quiet (by simp)
  | reply x =>
    cases eq : s.phase with
    | outstanding r =>
      simp only [act,answer,eq]
      split
      · exact .quiet (by simp)
      next fits =>
        split
        next o means => exact .answered eq fits means
        · exact .stopped eq rfl (.inr rfl) (by simp)
    | _ => simp only [act,answer,eq]; exact .quiet (by simp)

/-- What a permitted request is. -/
theorem permit_ok {cfg : Config} {env : Reading} {s : State lim} {owner : Owner} {id : EffectId} {a : Ask}
    {r : Request lim} (ok : permit cfg env s owner id a = .ok r) :
    r.owner = owner ∧ r.effect = id ∧ r.number = s.next ∧ env.roster.live owner = true ∧
      r.purpose = a.purpose ∧ a.purpose ∈ cfg.purposes ∧ env.channel = some r.channel ∧
      r.deadline = s.now + cfg.patience ∧
      (∃ ledger, env.ledger owner = some ledger ∧ (ledger.tick lim s.now).accepts lim a.press = true) ∧
      s.spent ≤ a.press.serial := by
  unfold permit at ok
  split at ok
  · contradiction
  next live =>
  split at ok
  · contradiction
  split at ok
  · contradiction
  next listed =>
  split at ok
  · contradiction
  next channel connected =>
  split at ok
  · contradiction
  next pressed =>
  split at ok
  · contradiction
  next fresh =>
  split at ok
  · cases ok
    refine ⟨rfl,rfl,rfl,by simpa using live,rfl,Classical.not_not.mp listed,connected,rfl,?_,by omega⟩
    simpa [Option.any_eq_true] using pressed
  · contradiction

/-- A reply without a mismatch fits in everything. -/
theorem mismatch_none {r : Request lim} {x : Reply} :
    mismatch r x = none ↔ x.channel = r.channel ∧ x.purpose = r.purpose ∧ x.number = r.number := by
  obtain ⟨⟨s,o,a⟩,p,n,v⟩ := x
  obtain ⟨m,w,e,q,⟨s',o',a'⟩,d,f⟩ := r
  simp only [mismatch,Channel.mk.injEq]
  repeat' split
  all_goals simp_all
  all_goals omega

/-! ## Numbers -/

/-- What a step does to the numbers: it tells each number that stops waiting, and every new number that does
not start to wait. -/
structure Counted (s : State lim) (out : State lim × Output lim) : Prop where
  next : s.next ≤ out.1.next
  told : ∀ n, n ∈ out.2.told.map (·.number) ↔ (s.Waits n ∨ s.next ≤ n ∧ n < out.1.next) ∧ ¬ out.1.Waits n
  waits : ∀ n, out.1.Waits n → s.Waits n ∨ s.next ≤ n ∧ n < out.1.next
  once : (out.2.told.map (·.number)).Nodup

private theorem free_waits {s : State lim} (free : s.phase.busy = false) (n : Nat) : ¬ s.Waits n := by
  rintro ⟨r,eq,_⟩
  simp [eq,Phase.busy] at free

private theorem open_waits {s : State lim} {r : Request lim} (eq : s.phase = .outstanding r) (n : Nat) :
    s.Waits n ↔ n = r.number := by
  simp [State.Waits,eq,eq_comm]

/-- Settling tells at most the number that stops waiting. -/
theorem settle_counted (env : Reading) (s : State lim) : Counted s (settle env s) := by
  rcases settle_cases env s with ⟨r,p,o,eq,free,_,_,h,k⟩ | ⟨h,k,_⟩
  · have no := free_waits (s := (settle env s).1) (by rw [h]; exact free)
    have num : (settle env s).1.next = s.next := by rw [h]
    have told : (settle env s).2.told.map (·.number) = [r.number] := by rw [k]; rfl
    have old := open_waits eq
    constructor <;> grind
  · have same : ∀ n, (settle env s).1.Waits n ↔ s.Waits n := by simp [h,State.Waits]
    have num : (settle env s).1.next = s.next := by rw [h]
    have told : (settle env s).2.told.map (·.number) = [] := by rw [k]; rfl
    constructor <;> grind

/-- So does the rest of a step. -/
theorem act_counted (cfg : Config) (env : Reading) (s : State lim) (input : Input)
    (below : ∀ n, s.Waits n → n < s.next) : Counted s (act cfg env s input) := by
  have h := act_cases cfg env s input
  generalize act cfg env s input = out at h
  suffices ∀ (t : State lim) (o : Output lim), out = (t,o) →
      (t.next = s.next ∧ (∀ n, t.Waits n ↔ s.Waits n) ∧ o.told.map (·.number) = []) ∨
      (t.next = s.next+1 ∧ (∀ n, ¬ s.Waits n) ∧ (∀ n, t.Waits n ↔ n = s.next) ∧
        o.told.map (·.number) = []) ∨
      (t.next = s.next+1 ∧ (∀ n, t.Waits n ↔ s.Waits n) ∧ o.told.map (·.number) = [s.next]) ∨
      (∃ k, t.next = s.next ∧ (∀ n, s.Waits n ↔ n = k) ∧ (∀ n, ¬ t.Waits n) ∧
        o.told.map (·.number) = [k]) by
    have := this out.1 out.2 rfl
    constructor <;> grind
  intro t o eq
  cases h with
  | quiet => cases eq; exact .inl ⟨rfl,fun _ => Iff.rfl,rfl⟩
  | @opened _ _ _ r free ok =>
    cases eq
    refine .inr (.inl ⟨rfl,free_waits free,fun n => ?_,rfl⟩)
    rw [open_waits (r := r) rfl,(permit_ok ok).2.2.1]
  | denied => cases eq; exact .inr (.inr (.inl ⟨rfl,fun _ => Iff.rfl,rfl⟩))
  | @stopped _ r _ _ _ waits ended =>
    cases eq
    exact .inr (.inr (.inr ⟨r.number,rfl,open_waits waits,free_waits ended,rfl⟩))
  | @answered r _ _ waits =>
    cases eq
    exact .inr (.inr (.inr ⟨r.number,rfl,open_waits waits,free_waits rfl,rfl⟩))

/-- Two parts of a step, one after the other. -/
private theorem Counted.append {s : State lim} {a b : State lim × Output lim} (x : Counted s a)
    (y : Counted a.1 b) (below : ∀ n, s.Waits n → n < s.next) {out : Output lim}
    (told : out.told = a.2.told ++ b.2.told) : Counted s (b.1,out) := by
  obtain ⟨x1,x2,x3,x4⟩ := x
  obtain ⟨y1,y2,y3,y4⟩ := y
  constructor
  · exact Nat.le_trans x1 y1
  · intro n
    rw [told,List.map_append,List.mem_append,x2,y2]
    have := x3 n
    have := y3 n
    have := below n
    grind
  · intro n w
    have := x3 n
    have := y3 n w
    grind
  · rw [told,List.map_append,List.nodup_append]
    refine ⟨x4,y4,fun n m k l e => ?_⟩
    subst e
    have p := (x2 n).mp m
    have q := (y2 n).mp l
    have := below n
    grind

/-- So does a whole step. -/
theorem step_counted (cfg : Config) (env : Reading) (s : State lim) (input : Input)
    (below : ∀ n, s.Waits n → n < s.next) : Counted s (step cfg env s input) := by
  have x := settle_counted env s
  refine x.append (act_counted cfg env (settle env s).1 input ?_) below rfl
  intro n w
  rcases x.waits n w with h | h
  · exact Nat.lt_of_lt_of_le (below n h) x.next
  · exact h.2

/-! ## What a history shows -/

/-- An accepted reply fits the open request in everything, and it is the only thing told in that step. -/
theorem step_accepted (cfg : Config) (env : Reading) (s : State lim) (input : Input)
    (ok : (step cfg env s input).2.decision = .accepted) :
    ∃ r x o, s.phase = .outstanding r ∧ input = .reply x ∧ Matches env s r x ∧
      x.answer.outcome? = some o ∧ (step cfg env s input).2.told = [r.notice o] := by
  have h := act_cases cfg env (settle env s).1 input
  change (act cfg env (settle env s).1 input).2.decision = .accepted at ok
  have told : (step cfg env s input).2.told =
    (settle env s).2.told ++ (act cfg env (settle env s).1 input).2.told := rfl
  rw [told]
  generalize act cfg env (settle env s).1 input = out at h ok
  cases h with
  | quiet idle => exact absurd ok idle
  | opened => cases ok
  | denied => cases ok
  | stopped _ _ _ idle => exact absurd ok idle
  | @answered r x o waits fits means =>
    rcases settle_cases env s with ⟨_,p,_,_,free,_,_,h,_⟩ | ⟨h,k,all⟩
    · rw [h] at waits
      simp only at waits
      simp [waits,Phase.busy] at free
    · rw [h] at waits
      obtain ⟨live,time,connected⟩ := all r waits
      obtain ⟨c,p,n⟩ := mismatch_none.mp fits
      exact ⟨r,x,o,waits,rfl,⟨live,c,connected,p,n,time⟩,means,by rw [k]; rfl⟩

/-- Success is told only for an accepted reply. -/
theorem step_success (cfg : Config) (env : Reading) (s : State lim) (input : Input) (x : Notice)
    (mem : x ∈ (step cfg env s input).2.told) (good : x.outcome = .success) :
    (step cfg env s input).2.decision = .accepted := by
  have h := act_cases cfg env (settle env s).1 input
  change x ∈ (settle env s).2.told ++ (act cfg env (settle env s).1 input).2.told at mem
  change (act cfg env (settle env s).1 input).2.decision = .accepted
  rcases List.mem_append.mp mem with mem | mem
  · rcases settle_cases env s with ⟨r,_,o,_,_,no,_,_,k⟩ | ⟨_,k,_⟩
    · rw [k] at mem
      simp only [List.mem_singleton] at mem
      subst mem
      exact absurd good no
    · simp [k] at mem
  · generalize act cfg env (settle env s).1 input = out at h mem ⊢
    cases h with
    | quiet => simp at mem
    | opened => simp at mem
    | denied => simp at mem; subst mem; cases good
    | stopped _ _ kind _ =>
      simp only [List.mem_singleton] at mem
      subst mem
      simp only [Request.notice] at good
      rcases kind with k | k <;> rw [k] at good <;> cases good
    | answered => rfl

/-- A sent request was permitted at that moment. -/
theorem step_sent (cfg : Config) (env : Reading) (s : State lim) (input : Input) (r : Request lim)
    (sent : (step cfg env s input).2.send = some r) :
    ∃ a, input = .effect r.owner r.effect (.ask a) ∧ Permitted cfg env s a r ∧
      (step cfg env s input).1.spent = a.press.serial+1 := by
  have h := act_cases cfg env (settle env s).1 input
  change (act cfg env (settle env s).1 input).2.send = some r at sent
  have after : (step cfg env s input).1 = (act cfg env (settle env s).1 input).1 := rfl
  rw [after]
  have ⟨num,spent,now⟩ : (settle env s).1.next = s.next ∧ (settle env s).1.spent = s.spent ∧
      (settle env s).1.now = max s.now env.now := by
    rcases settle_cases env s with ⟨_,_,_,_,_,_,_,h,_⟩ | ⟨h,_,_⟩ <;> rw [h] <;> exact ⟨rfl,rfl,rfl⟩
  generalize act cfg env (settle env s).1 input = out at h sent
  cases h with
  | @opened owner id a q free ok =>
    cases sent
    obtain ⟨rfl,rfl,n,live,p,listed,c,d,pressed,fresh⟩ := permit_ok ok
    exact ⟨a,rfl,⟨n.trans num,live,p,listed,c,by rw [d,now],by rw [← now]; exact pressed,
      by rw [← spent]; exact fresh⟩,rfl⟩
  | _ => cases sent

/-- A step without a sent request leaves the presses and at most the same request. -/
theorem step_unsent (cfg : Config) (env : Reading) (s : State lim) (input : Input)
    (unsent : (step cfg env s input).2.send = none) :
    (step cfg env s input).1.spent = s.spent ∧
      ∀ r, (step cfg env s input).1.phase = .outstanding r → s.phase = .outstanding r := by
  have h := act_cases cfg env (settle env s).1 input
  change (act cfg env (settle env s).1 input).2.send = none at unsent
  have after : (step cfg env s input).1 = (act cfg env (settle env s).1 input).1 := rfl
  rw [after]
  have ⟨spent,old⟩ : (settle env s).1.spent = s.spent ∧
      ∀ r, (settle env s).1.phase = .outstanding r → s.phase = .outstanding r := by
    rcases settle_cases env s with ⟨_,p,_,_,free,_,_,h,_⟩ | ⟨h,_,_⟩ <;> rw [h]
    · exact ⟨rfl,fun r eq => by simp only at eq; simp [eq,Phase.busy] at free⟩
    · exact ⟨rfl,fun _ eq => eq⟩
  generalize act cfg env (settle env s).1 input = out at h unsent
  cases h with
  | quiet => exact ⟨spent,old⟩
  | opened => cases unsent
  | denied => exact ⟨spent,old⟩
  | stopped _ ended => exact ⟨spent,fun r eq => by simp only at eq; simp [eq,Phase.busy] at ended⟩
  | answered => exact ⟨spent,fun r eq => by cases eq⟩

/-- After a sent request exactly that request is open. -/
theorem step_opens (cfg : Config) (env : Reading) (s : State lim) (input : Input) (r : Request lim)
    (sent : (step cfg env s input).2.send = some r) :
    (step cfg env s input).1.phase = .outstanding r := by
  have h := act_cases cfg env (settle env s).1 input
  change (act cfg env (settle env s).1 input).2.send = some r at sent
  change (act cfg env (settle env s).1 input).1.phase = _
  generalize act cfg env (settle env s).1 input = out at h sent ⊢
  cases h with
  | opened => cases sent; rfl
  | _ => cases sent

/-- Whoever is told something while its window is closed is told that the request was cancelled, or that
nothing could be asked. Every notice belongs to the open request or to the request of this very step. -/
theorem step_told (cfg : Config) (env : Reading) (s : State lim) (input : Input) (x : Notice)
    (mem : x ∈ (step cfg env s input).2.told) :
    (env.roster.live x.owner = false → x.outcome = .cancelled ∨ x.outcome = .unavailable) ∧
      ((∃ r, s.phase = .outstanding r ∧ x.number = r.number ∧ x.owner = r.owner ∧ x.effect = r.effect) ∨
        ∃ a, input = .effect x.owner x.effect (.ask a) ∧ x.number = s.next) := by
  have h := act_cases cfg env (settle env s).1 input
  change x ∈ (settle env s).2.told ++ (act cfg env (settle env s).1 input).2.told at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases settle_cases env s with ⟨r,_,o,eq,_,_,gone,_,k⟩ | ⟨_,k,_⟩
    · rw [k] at mem
      simp only [List.mem_singleton] at mem
      subst mem
      exact ⟨fun no => .inl (gone no),.inl ⟨r,eq,rfl,rfl,rfl⟩⟩
    · simp [k] at mem
  · have ⟨num,old⟩ : (settle env s).1.next = s.next ∧
        ∀ r, (settle env s).1.phase = .outstanding r → s.phase = .outstanding r ∧
          env.roster.live r.owner = true := by
      rcases settle_cases env s with ⟨_,p,_,_,free,_,_,h,_⟩ | ⟨h,_,all⟩ <;> rw [h]
      · exact ⟨rfl,fun r eq => by simp only at eq; simp [eq,Phase.busy] at free⟩
      · exact ⟨rfl,fun r eq => ⟨eq,(all r eq).1⟩⟩
    generalize act cfg env (settle env s).1 input = out at h mem
    cases h with
    | quiet => simp at mem
    | opened => simp at mem
    | @denied _ _ a =>
      simp only [List.mem_singleton] at mem
      subst mem
      exact ⟨fun _ => .inr rfl,.inr ⟨a,rfl,num⟩⟩
    | @stopped _ r _ _ _ waits _ kind =>
      simp only [List.mem_singleton] at mem
      subst mem
      exact ⟨fun _ => kind,.inl ⟨r,(old r waits).1,rfl,rfl,rfl⟩⟩
    | @answered r _ _ waits =>
      simp only [List.mem_singleton] at mem
      subst mem
      exact ⟨fun no => absurd ((old r waits).2.symm.trans no) (by simp),.inl ⟨r,(old r waits).1,rfl,rfl,rfl⟩⟩

/-- The numbers of a history: each has at most one outcome, and all but the open one have it. -/
theorem Run.counted {cfg : Config} {log : List (Turn lim)} {s : State lim} (run : Run cfg log s) :
    (∀ n, s.Waits n → n < s.next) ∧ ((Authentication.told log).map (·.number)).Nodup ∧
      ∀ n, n ∈ (Authentication.told log).map (·.number) ↔ n < s.next ∧ ¬ s.Waits n := by
  induction run with
  | start => simp [State.Waits,State.initial,Authentication.told]
  | @turn log s before env input ih =>
    obtain ⟨below,once,all⟩ := ih
    obtain ⟨x1,x2,x3,x4⟩ := step_counted cfg env s input below
    have more : (Authentication.told (log ++ [⟨s,env,input,(step cfg env s input).2⟩])).map (·.number) =
        (Authentication.told log).map (·.number) ++ (step cfg env s input).2.told.map (·.number) := by
      simp [Authentication.told]
    rw [more]
    refine ⟨fun n w => ?_,?_,fun n => ?_⟩
    · have := below n
      have := x3 n w
      grind
    · rw [List.nodup_append]
      refine ⟨once,x4,fun n m k l e => ?_⟩
      subst e
      have p := (all n).mp m
      have q := (x2 n).mp l
      grind
    · rw [List.mem_append,all,x2]
      have := below n
      have := x3 n
      grind

/-- The part of a history before any turn is a history, and the turn is a step from its end. -/
theorem Run.prior {cfg : Config} {log : List (Turn lim)} {s : State lim} (run : Run cfg log s)
    {pre post : List (Turn lim)} {turn : Turn lim} (eq : log = pre ++ turn :: post) :
    Run cfg pre turn.before ∧ turn.output = (step cfg turn.env turn.before turn.input).2 := by
  induction run generalizing post with
  | start => simp at eq
  | @turn log s before env input ih =>
    rcases List.eq_nil_or_concat post with rfl | ⟨rest,last,rfl⟩
    · obtain ⟨rfl,same⟩ := List.append_inj' eq rfl
      cases same
      exact ⟨before,rfl⟩
    · have : log = pre ++ turn :: rest := by
        have h : log ++ [(⟨s,env,input,(step cfg env s input).2⟩ : Turn lim)] = (pre ++ turn :: rest) ++ [last] := by simpa using eq
        exact (List.append_inj' h rfl).1
      exact ih this

/-- Every open request was sent in an earlier turn. -/
theorem Run.asked {cfg : Config} {log : List (Turn lim)} {s : State lim} (run : Run cfg log s)
    {r : Request lim} (waits : s.phase = .outstanding r) :
    ∃ turn ∈ log, turn.output.send = some r ∧ ∃ a, turn.input = .effect r.owner r.effect (.ask a) ∧
      Permitted cfg turn.env turn.before a r := by
  induction run with
  | start => cases waits
  | @turn log s before env input ih =>
    cases sent : (step cfg env s input).2.send with
    | none =>
      obtain ⟨turn,mem,h⟩ := ih ((step_unsent cfg env s input sent).2 r waits)
      exact ⟨turn,List.mem_append_left _ mem,h⟩
    | some q =>
      have := (step_opens cfg env s input q sent).symm.trans waits
      cases this
      obtain ⟨a,i,p,_⟩ := step_sent cfg env s input r sent
      exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),sent,a,i,p⟩

/-- Every press that opened a prompt is spent. -/
theorem Run.spent {cfg : Config} {log : List (Turn lim)} {s : State lim} (run : Run cfg log s) :
    ∀ turn ∈ log, ∀ r, turn.output.send = some r → ∀ owner id a,
      turn.input = .effect owner id (.ask a) → a.press.serial < s.spent := by
  induction run with
  | start => simp
  | @turn log s before env input ih =>
    intro turn mem r sent owner id a is
    rcases List.mem_append.mp mem with mem | mem
    · have old := ih turn mem r sent owner id a is
      cases now : (step cfg env s input).2.send with
      | none => rw [(step_unsent cfg env s input now).1]; exact old
      | some q =>
        obtain ⟨b,_,p,after⟩ := step_sent cfg env s input q now
        have := p.fresh
        omega
    · cases List.mem_singleton.mp mem
      obtain ⟨b,i,_,after⟩ := step_sent cfg env s input r sent
      cases i.symm.trans is
      omega

/-- A free session with a fitting ask gets its prompt, and the fitting approval in time gives success. -/
theorem step_serves (cfg : Config) (s : State lim) (free : s.phase.busy = false) (env : Reading) (owner : Owner)
    (id : EffectId) (a : Ask) (channel : Channel) (ledger : Activation.State)
    (live : env.roster.live owner = true) (listed : a.purpose ∈ cfg.purposes)
    (connected : env.channel = some channel) (record : env.ledger owner = some ledger)
    (pressed : (ledger.tick lim (max s.now env.now)).accepts lim a.press = true)
    (fresh : s.spent ≤ a.press.serial)
    (fits : a.purpose.name.utf8ByteSize + channel.service.utf8ByteSize + channel.origin.utf8ByteSize +
      channel.application.utf8ByteSize ≤ lim.commandBytes) :
    let asked := step cfg env s (.effect owner id (.ask a))
    ∃ r, asked.2.send = some r ∧ r.owner = owner ∧ r.effect = id ∧ r.purpose = a.purpose ∧
      r.channel = channel ∧ ∀ (later : Reading), later.roster.live owner = true →
        later.channel = some channel → max (max s.now env.now) later.now ≤ r.deadline →
        (step cfg later asked.1 (.reply ⟨channel,a.purpose,r.number,.approved⟩)).2.told =
          [⟨r.number,owner,id,.success⟩] := by
  have settled : settle env s = ({s with now := max s.now env.now},{}) := by
    cases eq : s.phase <;> simp_all [settle,Phase.busy]
  have ok : permit cfg env {s with now := max s.now env.now} owner id a =
      .ok ⟨s.next,owner,id,a.purpose,channel,max s.now env.now + cfg.patience,fits⟩ := by
    simp [permit,live,free,listed,connected,record,pressed,fits,Nat.not_lt.mpr fresh]
  have asked : step cfg env s (.effect owner id (.ask a)) =
      (⟨.outstanding ⟨s.next,owner,id,a.purpose,channel,max s.now env.now + cfg.patience,fits⟩,
        s.next+1,a.press.serial+1,max s.now env.now⟩,
        {send := some ⟨s.next,owner,id,a.purpose,channel,max s.now env.now + cfg.patience,fits⟩,
          decision := .sent}) := by
    simp [step,settled,act,ask,ok]
  simp only [asked]
  refine ⟨_,rfl,rfl,rfl,rfl,rfl,fun later here same time => ?_⟩
  simp only [Nat.max_assoc] at time
  simp [step,settle,here,same,Nat.max_assoc,Nat.not_lt.mpr time,act,answer,mismatch,Answer.outcome?,Request.notice]

/-- Every declared window of a new application is live. So there are windows that can ask. -/
theorem first_live {μ : Type} (ws : WindowSet μ) (w : WindowSpec μ) (mem : w ∈ ws.windows) :
    (WindowRoster.advance WindowRoster.empty ws).live ⟨w.key,1⟩ = true := by
  have none : WindowRoster.empty.owner? w.key = none := by
    simp [WindowRoster.State.owner?,WindowRoster.empty]
  have order : w.key ∈ (WindowRoster.advance WindowRoster.empty ws).order :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem mem,by simp [WindowRoster.empty]⟩
  rw [WindowRoster.State.live,WindowRoster.advance_owner,ite_eq_left order,none]
  simp [WindowRoster.empty]

end LeanGtk.Authentication
