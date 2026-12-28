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

end LeanGtk.Portal.Dispatch.History
