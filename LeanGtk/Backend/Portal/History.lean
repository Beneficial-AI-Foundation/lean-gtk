import LeanGtk.App.ActivationReplay
import LeanGtk.App.HistoryLedger
import LeanGtk.Backend.Portal.Dispatch

/-! # Portal replay of window inputs (Plan.md §4.11 C-1, review/PLAN.md §3b)

The application trace and portal history describe the same sequence of ledger
operations. This bridge preserves every position, including reservations
between gestures. It concerns validated input in one lifetime. A platform
menu uses a separate channel. For an initialized window run, the portal
lookup selects the exact owner history. The pure byte-zero gate uses the
current snapshots. Driver scheduling and physical writes are separate.
-/

namespace LeanGtk.Portal.Dispatch.History
open Activation

/-- Translate without dropping reservations, synthetic events or clock rollback. -/
def translate : Trace.Action → Dispatch.Action
  | .reserve n => .reserve n
  | .clock t => .clock t
  | .input e => .input e

/-- Recover the window operation at each portal position. -/
def recover : Dispatch.Action → Trace.Action
  | .reserve n => .reserve n
  | .clock t => .clock t
  | .input e => .input e

/-- Neither direction loses any part of a history. -/
theorem round_trip (xs : List Trace.Action) (ys : List Dispatch.Action) :
    (xs.map translate).map recover = xs ∧ (ys.map recover).map translate = ys := by
  have left : recover ∘ translate = id := by funext x; cases x <;> rfl
  have right : translate ∘ recover = id := by funext x; cases x <;> rfl
  simp only [List.map_map,left,right,List.map_id,and_self]

/-- Both histories use the same operation on any incoming ledger. -/
theorem advance_translate (lim : Limits) (s : Activation.State) (a : Trace.Action) :
    Dispatch.advance lim s (translate a) = Trace.advance lim s a := by
  cases a <;> rfl

/-- A budget can begin with any prefix, including a gap in its serials. -/
theorem fold_translate (lim : Limits) (s : Activation.State) (xs : List Trace.Action) :
    (xs.map translate).foldl (Dispatch.advance lim) s = xs.foldl (Trace.advance lim) s := by
  rw [List.foldl_map]
  exact congrArg (fun step => xs.foldl step s) (funext fun a => funext (advance_translate lim a))

/-- From initialization the portal has exactly the window's replayed ledger. -/
theorem replay_translate (lim : Limits) (xs : List Trace.Action) :
    Dispatch.replay lim (xs.map translate) = Trace.replay lim xs :=
  fold_translate lim _ xs

/-- Recover the same ledger from an arbitrary portal history. -/
theorem replay_recover (lim : Limits) (ys : List Dispatch.Action) :
    Trace.replay lim (ys.map recover) = Dispatch.replay lim ys := by
  rw [← replay_translate,(round_trip [] ys).2]

/-- The original event, prefix, token and timestamp witness precisely the
same issuance in either representation, even after expiration. -/
theorem mint_iff (lim : Limits) (xs : List Trace.Action) (token : UserActivation) (t : Instant) :
    Dispatch.Mint lim (xs.map translate) token t ↔ Trace.Mint lim xs token t := by
  constructor
  · rintro ⟨pre,e,post,eq,genuine,hit,stamp⟩
    refine ⟨pre.map recover,e,post.map recover,?_,genuine,?_,?_⟩
    · rw [← (round_trip xs []).1,eq,List.map_append,List.map_cons]
      rfl
    · rwa [replay_recover]
    · rwa [replay_recover]
  · rintro ⟨pre,e,post,rfl,genuine,hit,stamp⟩
    refine ⟨pre.map translate,e,post.map translate,?_,genuine,?_,?_⟩
    · rw [List.map_append,List.map_cons]
      rfl
    · rwa [replay_translate]
    · rwa [replay_translate]

/-- Acceptance in any portal history is equivalent to a genuine local
issuance within its inclusive lifetime. No external ledger is assumed. -/
theorem accepts_iff_mint (lim : Limits) (ys : List Dispatch.Action) (token : UserActivation) :
    (Dispatch.replay lim ys).accepts lim token = true ↔ ∃ t, Dispatch.Mint lim ys token t ∧
      t ≤ (Dispatch.replay lim ys).now ∧
      (Dispatch.replay lim ys).now ≤ t + lim.activationWindow := by
  have h := Trace.accepts_iff_mint lim (ys.map recover) token
  rw [replay_recover] at h
  simp only [← mint_iff,(round_trip [] ys).2] at h
  exact h

/-- Rechecking at the portal's latest host and global clock samples accepts
exactly the still-valid window issuances. Earlier samples cannot revive a token. -/
theorem recheck_iff_mint (lim : Limits) (xs : List Trace.Action) (token : UserActivation)
    (now global : Instant) :
    let state := (Dispatch.replay lim (xs.map translate)).tick lim (max now global)
    state.accepts lim token = true ↔ ∃ t, Trace.Mint lim xs token t ∧
      t ≤ state.now ∧ state.now ≤ t + lim.activationWindow := by
  rw [replay_translate]
  intro state
  rw [Activation.State.accepts_iff]
  constructor
  · rintro ⟨t,stored,lo,hi⟩
    exact ⟨t,Trace.recorded (Activation.State.tick_recorded _ lim _ stored),lo,hi⟩
  · rintro ⟨t,mint,lo,hi⟩
    have prior := mint.accepts_iff.mpr (Nat.le_trans (Nat.le_max_left _ _) hi)
    obtain ⟨u,stored,_⟩ := (Activation.State.accepts_iff _ _ _).mp prior
    cases mint.same_time (Trace.recorded stored)
    exact ⟨t,List.mem_filter.mpr ⟨stored,decide_eq_true hi⟩,lo,hi⟩

/-- A reservation alone never adds authority. The next genuine event can
use the first serial after a gap and remains usable through the deadline,
including when the host clock moves backward. -/
theorem gap (lim : Limits) (n : Nat) (time : Instant) (e : Event) (g : genuine e = true) :
    let pre : List Trace.Action := [.clock time,.reserve n]
    let xs := pre ++ [.input e]
    (∀ token, (Dispatch.replay lim (pre.map translate)).accepts lim token = false) ∧
    ∃ token, token.serial = n ∧ Dispatch.Mint lim (xs.map translate) token time ∧
      ∀ now global, ((Dispatch.replay lim (xs.map translate)).tick lim (max now global)).accepts lim token = true ↔
        max now global ≤ time + lim.activationWindow := by
  intro pre xs
  obtain ⟨_,stamp,serial,empty⟩ := Trace.fresh lim time
  obtain ⟨counter,clock,_,same⟩ := Trace.reserve lim [.clock time] n
  have atTime : (Trace.replay lim pre).now = time := clock.trans stamp
  constructor
  · intro token
    rw [replay_translate]
    change (Trace.replay lim ([.clock time] ++ [.reserve n])).accepts lim token = false
    rw [same]
    cases ok : (Trace.replay lim [.clock time]).accepts lim token with
    | false => rfl
    | true =>
      obtain ⟨t,stored,_⟩ := (Activation.State.accepts_iff _ _ _).mp ok
      exact absurd stored (empty token t)
  obtain ⟨_,token,hit,id,_⟩ := (Trace.replay lim pre).minted lim e g
  have issue : Trace.Mint lim xs token time := ⟨pre,e,[],rfl,g,hit,atTime⟩
  refine ⟨token,id.trans (counter.trans ?_),(mint_iff ..).mpr issue,?_⟩
  · rw [serial,Nat.zero_max]
  intro now global
  have check := recheck_iff_mint lim xs token now global
  dsimp only at check
  rw [check]
  constructor
  · rintro ⟨t,mint,_,bound⟩
    rw [← issue.same_time mint] at bound
    exact Nat.le_trans (Nat.le_max_right _ _) bound
  · intro within
    have sameTime : (Dispatch.replay lim (xs.map translate)).now = time := by
      rw [replay_translate,show xs = pre ++ [.input e] from rfl,Trace.snoc,Trace.advance,Activation.State.observe,ite_eq_left g]
      exact atTime
    refine ⟨time,issue,?_,?_⟩
    · exact Nat.le_trans (Nat.le_of_eq sameTime.symm) (Nat.le_max_left _ _)
    · exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_eq sameTime) (Nat.le_add_right _ _),within⟩

open Windows Windows.History
open WindowRoster (Owner)

variable {σ μ ε ρ : Type} {lim : Limits}
  {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)} {o : Owner} {w : WindowState μ lim}

/-- A successful portal lookup names a stored and live full generation. -/
theorem live_stored {windows : Windows.State σ μ lim} (found : live windows o = some w) :
    windows.windows[o]? = some w ∧ windows.roster.live o = true ∧
    windows.stopping = false ∧ w.closing = false ∧ w.closed = false := by
  cases stored : windows.windows[o]? with
  | none => simp [live,guard,stored] at found
  | some v =>
    simp [live,guard,stored] at found
    split at found <;> try contradiction
    rename_i first
    split at found <;> try contradiction
    rename_i last
    cases found
    exact ⟨rfl,first.2,first.1,last⟩

/-- The portal replay equality follows from the initialized run and the
actual lookup. Its underlying ledger accepts precisely the unexpired
validated mints of this lifetime. -/
theorem live_replay (run : Run profile p cfg mode serialize m entries)
    (found : live m.state o = some w) :
    w.host.route.activation = Dispatch.replay lim
      ((traceActions profile mode p cfg serialize entries o).map translate) ∧
    ∀ token, w.host.route.activation.accepts lim token = true ↔
      ∃ t, ValidatedMint profile mode p cfg serialize entries o token t ∧
        t ≤ w.host.route.activation.now ∧
        w.host.route.activation.now ≤ t + lim.activationWindow := by
  have stored : ledger? m o = some w.host.route.activation := by
    rw [ledger?,(live_stored found).1]
    rfl
  rw [replay_translate]
  exact ⟨run.ledger_eq stored,run.accepts_iff_validated stored⟩

/-- The actual portal ledger at a fresh sample accepts exactly the validated
mints still in time on all three clocks. Reservations in siblings cannot
create local authority or mask a late check. -/
theorem live_recheck (run : Run profile p cfg mode serialize m entries)
    (found : live m.state o = some w) (token : UserActivation) (now : Instant) :
    (ledger m.state now w).accepts lim token = true ↔
      ∃ t, ValidatedMint profile mode p cfg serialize entries o token t ∧
        Dispatch.Mint lim ((traceActions profile mode p cfg serialize entries o).map translate)
          token t ∧ t ≤ (ledger m.state now w).now ∧
        (ledger m.state now w).now ≤ t + lim.activationWindow := by
  have check := recheck_iff_mint lim (traceActions profile mode p cfg serialize entries o)
    token now m.state.global.clock.now
  dsimp only at check
  rw [← (live_replay run found).1] at check
  unfold ledger
  rw [check]
  constructor
  · rintro ⟨t,mint,bounds⟩
    exact ⟨t,run.mint_validated mint,(mint_iff ..).mpr mint,bounds⟩
  · rintro ⟨t,valid,_,bounds⟩
    exact ⟨t,valid.mint,bounds⟩

/-- A successful pure byte-zero check, including a retry, identifies the
retained job and matching operation, payload and validated gesture on this
initialized snapshot. This theorem does not assert when a driver samples
the clock or whether it subsequently writes any bytes. -/
theorem first_byte_validated (run : Run profile p cfg mode serialize m entries)
    (s : Dispatch.State μ ε lim) (now : Instant) (ok : s.firstByte m.state now = true) :
    ∃ j w r t, s.job = some j ∧ live m.state j.owner = some w ∧
      Commands.prepare lim (ledger m.state now w) j.peer j.receipt = .ok r ∧
      j.receipt.command = Cmd.guarded r.token r.operation ∧
      j.receipt.request = .privileged r.token r.operation ∧
      r.Matches lim j.peer ∧ s.active = ruleFor r.payload ∧
      ValidatedMint profile mode p cfg serialize entries j.owner r.token t ∧
      Dispatch.Mint lim ((traceActions profile mode p cfg serialize entries j.owner).map translate)
        r.token t ∧ t ≤ (ledger m.state now w).now ∧
      (ledger m.state now w).now ≤ t + lim.activationWindow ∧ now ≤ t + lim.activationWindow := by
  obtain ⟨j,w,r,job,found,prepared,rule⟩ := s.rechecked m.state now ok
  obtain ⟨request,checked,payload⟩ := Commands.prepare_ok _ _ _ _ _ prepared
  obtain ⟨cmd,accepted⟩ := Cmd.execute_checked _ _ _ _ _ checked
  obtain ⟨t,valid,mint,lo,hi⟩ := (live_recheck run found r.token now).mp accepted
  exact ⟨j,w,r,t,job,found,prepared,cmd,request,payload,rule,valid,mint,lo,hi,
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hi⟩

/-- A retry of this retained request past its deadline cannot pass at
offset zero, even if another gesture has since occurred. -/
theorem expired_first_byte (run : Run profile p cfg mode serialize m entries)
    {s : Dispatch.State μ ε lim} {j : Job μ ε} (job : s.job = some j)
    {token : UserActivation} {op : Privileged} (request : j.receipt.request = .privileged token op)
    {t now : Instant} (valid : ValidatedMint profile mode p cfg serialize entries j.owner token t)
    (late : t + lim.activationWindow < now) :
    s.firstByte m.state now = false := by
  cases ok : s.firstByte m.state now with
  | false => rfl
  | true =>
    obtain ⟨other,_,_,u,found,_,_,_,req,_,_,issue,_,_,_,deadline⟩ :=
      first_byte_validated run s now ok
    cases Option.some.inj (found.symm.trans job)
    rw [request] at req
    cases req
    rw [valid.mint.same_time issue.mint] at late
    exact absurd deadline (Nat.not_le.mpr late)

/-! ## One authenticated connection

These histories concern the actual dispatch callbacks. Pump framing,
transport locks and the origin of snapshots supplied by a particular
driver need their own correspondence proofs. A new connection starts a
new history. Only submission can install a job on that connection.
-/

/-- An application callback in the current connection epoch. -/
structure Callback (σ μ ε : Type) (lim : Limits) where
  before : Dispatch.State μ ε lim
  input : Dispatch.Input σ μ ε lim
  result : Decision μ ε lim

/-- All model transitions after startup. An error returns no new model.
Disconnection returns messages only and ends this connection. -/
inductive Connection (address : DBus.Address) (caller : String) :
    Dispatch.State μ ε lim → List (Callback σ μ ε lim) → Prop where
  | startup {d} :
      (config σ μ ε lim address).startup (config σ μ ε lim address).initial caller = .ok d →
      Connection address caller d.model []
  | issued {s calls} (prior : Connection address caller s calls) (tag serial : UInt32) :
      Connection address caller (s.issued tag serial) calls
  | application {s calls input d} (prior : Connection address caller s calls)
      (ok : s.application input = .ok d) :
      Connection address caller d.model (calls ++ [⟨s,input,d⟩])
  | receive {s calls event d} (prior : Connection address caller s calls)
      (ok : s.receive event = .ok d) : Connection address caller d.model calls

/-- Exact submission of the retained owner, receipt, handle and parent.
Resolution may subsequently fill the peer owner and version. -/
def Origin (calls : List (Callback σ μ ε lim)) (j : Job μ ε) : Prop :=
  ∃ prior windows now d w token op,
    let input := Dispatch.Input.submit windows now (j.owner,j.receipt) j.peer.handleToken j.peer.parent
    ⟨prior,input,d⟩ ∈ calls ∧ prior.application input = .ok d ∧
    prior.job = none ∧ d.model.job = some ⟨j.owner,j.receipt,⟨"",j.peer.caller,
      j.peer.handleToken,j.peer.parent,0⟩⟩ ∧
    live windows j.owner = some w ∧ j.receipt.request = .privileged token op ∧
    j.receipt.command = Cmd.guarded token op ∧ (ledger windows now w).accepts lim token = true

/-- Both the foreground job and any already displayed dialog have an
exact source on this connection. -/
structure Origins (s : Dispatch.State μ ε lim) (calls : List (Callback σ μ ε lim)) : Prop where
  job : ∀ j, s.job = some j → Origin calls j
  shown : ∀ w, s.shown = some w → Origin calls w.job

variable {s next : Dispatch.State μ ε lim} {calls : List (Callback σ μ ε lim)}
  {d : Decision μ ε lim} {address : DBus.Address} {caller : String}

private theorem Origin.push {j : Job μ ε} (h : Origin calls j) (call : Callback σ μ ε lim) :
    Origin (calls ++ [call]) j := by
  obtain ⟨prior,windows,now,d,w,token,op,mem,rest⟩ := h
  exact ⟨prior,windows,now,d,w,token,op,List.mem_append_left _ mem,rest⟩

private theorem Origins.keep (old : Origins s calls)
    (job : next.job = none ∨ next.job = s.job)
    (shown : next.shown = none ∨ next.shown = s.shown) : Origins next calls := by
  constructor
  · intro j hit
    rcases job with off | same
    · simp [off] at hit
    exact old.job j (same.symm.trans hit)
  · intro w hit
    rcases shown with off | same
    · simp [off] at hit
    exact old.shown w (same.symm.trans hit)

/-- The only creation case is the accepted submission. A refused receipt
never becomes a new origin. -/
theorem Origins.application (old : Origins s calls) {input : Dispatch.Input σ μ ε lim}
    (ok : s.application input = .ok d) : Origins d.model (calls ++ [⟨s,input,d⟩]) := by
  have prior : Origins s (calls ++ [⟨s,input,d⟩]) :=
    ⟨fun j hit => (old.job j hit).push _,fun w hit => (old.shown w hit).push _⟩
  rcases s.application_jobs input d ok with quiet | ⟨windows,now,source,token,parent,caller,rfl,
    empty,installed,shown,_⟩ | ⟨_,_,_,j,_,_,_,job,_,_,_,keep,shown,_⟩
  · exact prior.keep quiet.job quiet.shown
  · refine ⟨?_,fun w hit => prior.shown w (shown.symm.trans hit)⟩
    intro j hit
    cases Option.some.inj (installed.symm.trans hit)
    obtain ⟨_,_,_,_,refused | accepted⟩ := s.submitted _ _ _ _ _ _ ok
    · simp [installed] at refused
    obtain ⟨w,t,op,found,req,cmd,valid,_⟩ := accepted
    exact ⟨s,windows,now,d,w,t,op,List.mem_append_right _ (by exact List.mem_singleton_self _),
      ok,empty,installed,found,req,cmd,valid⟩
  · exact prior.keep (.inr (keep.trans job.symm)) (.inr shown)

/-- Name resolution, version replies and dialog confirmation preserve
the original caller and receipt. -/
theorem Origins.receive (old : Origins s calls) {event : DBus.Session.Event}
    (ok : s.receive event = .ok d) : Origins d.model calls := by
  cases s.receive_jobs event d ok with
  | quiet quiet => exact old.keep quiet.job quiet.shown
  | confirmed w job off _ shown _ =>
    refine ⟨fun j hit => by simp [off] at hit,?_⟩
    intro other hit
    cases Option.some.inj (shown.symm.trans hit)
    exact old.job _ job
  | resolved j _ _ _ _ job new shown _ | version j _ _ _ job new shown _ =>
    refine ⟨?_,fun w hit => old.shown w (shown.symm.trans hit)⟩
    intro other hit
    cases Option.some.inj (new.symm.trans hit)
    exact old.job j job

/-- Initialization and preservation for every prefix of one connection. -/
theorem Connection.origins (run : Connection address caller s calls) : Origins s calls := by
  induction run with
  | startup ok =>
    obtain ⟨job,shown,_⟩ := startup_jobs _ _ _ ok
    exact ⟨fun _ hit => by simp [job] at hit,fun _ hit => by simp [shown] at hit⟩
  | @issued before _ _ tag serial ih =>
    obtain ⟨job,shown,_⟩ := before.issued_pending (σ := σ) tag serial
    exact ih.keep (.inr job) (.inr shown)
  | application _ ok ih => exact ih.application ok
  | receive _ ok ih => exact ih.receive ok

/-- A pending protected batch is the exact last application check.
Recording the assigned serial does not change the payload or receipt. -/
theorem Connection.pending_call (run : Connection address caller s calls)
    (pending : s.callPending = true) :
    ∃ pre prior windows now result j w req tag,
      calls = pre ++ [⟨prior,.check windows now,result⟩] ∧
      prior.application (.check windows now) = .ok result ∧
      prior.job = some j ∧ live windows j.owner = some w ∧
      Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok req ∧
      result.commands = #[.send tag (.call (method req.payload))] ∧
      s.job = some j ∧ s.pending? = some req.payload := by
  induction run with
  | startup ok =>
    obtain ⟨_,_,off⟩ := startup_jobs _ _ _ ok
    rw [← Dispatch.State.pending_eq,off] at pending
    contradiction
  | @issued before _ _ tag serial ih =>
    obtain ⟨job,_,payload,_⟩ := before.issued_pending (σ := σ) tag serial
    rw [← Dispatch.State.pending_eq,payload,Dispatch.State.pending_eq] at pending
    rw [job,payload]
    exact ih pending
  | @application prior pre input result _ ok _ =>
    obtain ⟨windows,now,rfl,j,w,req,tag,source,found,prepared,batch,job,_,_,payload,_⟩ :=
      prior.application_pending input result ok pending
    exact ⟨pre,prior,windows,now,result,j,w,req,tag,rfl,ok,source,found,prepared,batch,job,payload⟩
  | @receive prior _ event result _ ok _ =>
    rw [prior.receive_pending event result ok] at pending
    contradiction

/-- On a fresh successful byte-zero check, the same prepared request
links the retained job, the exact method batch and the validated mint.
The two checks can use different ledgers and time samples. -/
theorem Connection.first_byte (connection : Connection address caller s calls)
    (run : Run profile p cfg mode serialize m entries)
    (now : Instant) (ok : s.firstByte m.state now = true) :
    ∃ j w req issued pre prior windows earlier result initial tag,
      Origin calls j ∧ s.job = some j ∧ s.pending? = some req.payload ∧
      calls = pre ++ [⟨prior,.check windows earlier,result⟩] ∧
      prior.application (.check windows earlier) = .ok result ∧ prior.job = some j ∧
      live windows j.owner = some initial ∧
      Commands.prepare lim (ledger windows earlier initial) j.peer j.receipt = .ok req ∧
      result.commands = #[.send tag (.call (method req.payload))] ∧
      live m.state j.owner = some w ∧
      Commands.prepare lim (ledger m.state now w) j.peer j.receipt = .ok req ∧
      j.receipt.command = Cmd.guarded req.token req.operation ∧
      j.receipt.request = .privileged req.token req.operation ∧
      req.Matches lim j.peer ∧ s.active = ruleFor req.payload ∧
      ValidatedMint profile mode p cfg serialize entries j.owner req.token issued ∧
      issued ≤ (ledger m.state now w).now ∧
      (ledger m.state now w).now ≤ issued + lim.activationWindow ∧ now ≤ issued + lim.activationWindow := by
  obtain ⟨j,w,req,issued,job,found,prepared,cmd,request,matchesReq,active,valid,_,bounds⟩ :=
    first_byte_validated run s now ok
  obtain ⟨pre,prior,windows,earlier,result,other,initial,first,tag,atEnd,applied,source,
    wasLive,preparedBefore,batch,same,payload⟩ :=
    connection.pending_call (Bool.and_eq_true _ _ |>.mp ok).1
  cases Option.some.inj (same.symm.trans job)
  cases prepare_unique preparedBefore prepared
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,connection.origins.job _ job,job,payload,atEnd,applied,source,
    wasLive,preparedBefore,batch,found,prepared,cmd,request,matchesReq,active,valid,bounds⟩

/-- Every disconnection answer belongs to an actual submission in the
discarded connection. A later startup has neither the job nor the dialog. -/
theorem Connection.disconnect (run : Connection address caller s calls) (answer : Completion)
    (mem : answer ∈ s.disconnected) :
    ∃ j, Origin calls j ∧
      let reason := Error.protocol "D-Bus" "the connection to the portal was lost"
      ((s.job = some j ∧ answer = ended j.owner j.receipt (some reason)) ∨
       ∃ w, s.shown = some w ∧ w.job = j ∧
        answer = .dialog j.owner (.failed w.pending.dialog reason)) := by
  have listed : answer ∈ s.disconnected.toList := by simpa using mem
  rw [s.disconnected_exact] at listed
  rcases List.mem_append.mp listed with front | back
  · obtain ⟨j,hit,rfl⟩ := List.mem_map.mp front
    have job := Option.mem_toList.mp hit
    exact ⟨j,run.origins.job j job,.inl ⟨job,rfl⟩⟩
  · obtain ⟨w,hit,rfl⟩ := List.mem_map.mp back
    have shown := Option.mem_toList.mp hit
    exact ⟨w.job,run.origins.shown w shown,.inr ⟨w,shown,rfl,rfl⟩⟩

/-! ## Observed methods in an initialized connection -/

/-- Recover the exact prefix before any recorded application callback.
The split uses its position even when callbacks repeat. -/
theorem Connection.before {pre post : List (Callback σ μ ε lim)} {call : Callback σ μ ε lim}
    (run : Connection address caller s calls) (split : calls = pre ++ call :: post) :
    Connection address caller call.before pre ∧ call.before.application call.input = .ok call.result := by
  induction run generalizing post with
  | startup => simp at split
  | issued _ _ _ ih | receive _ _ ih => exact ih split
  | application prior ok ih =>
    rw [← List.reverse_reverse post] at split
    cases rev : post.reverse with
    | nil =>
      rw [rev,List.reverse_nil,List.append_singleton_inj] at split
      obtain ⟨rfl,rfl⟩ := split
      exact ⟨prior,ok⟩
    | cons last rest =>
      rw [rev,List.reverse_cons,← List.cons_append,← List.append_assoc,List.append_singleton_inj] at split
      exact ih split.1

/-- Every application decision outside a protected write is exclusively
control traffic. Receives, startup and farewell have separate unconditional
allowlist proofs and disconnection only returns completions. -/
theorem Connection.controls (run : Connection address caller s calls)
    (call : Callback σ μ ε lim) (mem : call ∈ calls) :
    Controls call.result.commands ↔ call.result.model.callPending = false := by
  obtain ⟨_,_,split⟩ := List.append_of_mem mem
  exact call.before.application_controls _ _ (run.before split).2

/-- Start from a privileged method in any actual application batch. The
exact job was already accepted in this connection before the check. The
checked receipt, command, payload and batch agree at that position. -/
theorem Connection.observed_method {pre post : List (Callback σ μ ε lim)}
    {call : Callback σ μ ε lim} (run : Connection address caller s calls)
    (split : calls = pre ++ call :: post) {tag : UInt32} {methodCall : DBus.Client.Call}
    (sent : DBus.Pump.Command.send tag (.call methodCall) ∈ call.result.commands)
    (privileged : PrivilegedMethod methodCall) :
    ∃ windows now j w req, Origin pre j ∧ call.input = .check windows now ∧
      call.before.job = some j ∧ live windows j.owner = some w ∧
      Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok req ∧
      j.receipt.command = Cmd.guarded req.token req.operation ∧
      j.receipt.request = .privileged req.token req.operation ∧
      (ledger windows now w).accepts lim req.token = true ∧ req.Matches lim j.peer ∧
      methodCall = method req.payload ∧
      call.result.commands = #[.send tag (.call methodCall)] ∧
      call.result.model.job = some j ∧ call.result.model.pending? = some req.payload ∧
      call.result.model.firstByte windows now = true := by
  obtain ⟨prior,ok⟩ := run.before split
  obtain ⟨windows,now,j,w,req,checked,job,found,prepared,batch,methodEq,next,payload,first⟩ :=
    call.before.application_method _ _ ok _ _ sent privileged
  obtain ⟨request,executed,matched⟩ := Commands.prepare_ok _ _ _ _ _ prepared
  obtain ⟨cmd,accepted⟩ := Cmd.execute_checked _ _ _ _ _ executed
  exact ⟨windows,now,j,w,req,prior.origins.job j job,checked,job,found,prepared,cmd,request,
    accepted,matched,methodEq,batch,next,payload,first⟩

end LeanGtk.Portal.Dispatch.History
