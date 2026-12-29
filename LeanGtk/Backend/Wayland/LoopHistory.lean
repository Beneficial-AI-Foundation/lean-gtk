import LeanGtk.Backend.Wayland.Loop
import LeanGtk.Backend.Wayland.TransferHistory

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

/-- An acknowledgement advances just the chosen payload, never past the
offered chunk. Finishing takes the last byte. Silence at the deadline
wins even over an otherwise valid reply. -/
theorem write_range (o : Transfer.Outgoing lim) (now : Instant) (answer : Except UInt32 UInt32) :
    match o.step now (Transfers.writeEvent answer) with
    | .more next => ∃ count, answer = .ok count ∧ now < o.latest ∧
        count.toNat ≤ min 65536 o.remaining ∧ next.payload = o.payload ∧
        next.grant = o.grant ∧ next.latest = o.latest ∧ next.offset = o.offset + count.toNat ∧
        (count = 0 → next = o)
    | .done _ => ∃ count, answer = .ok count ∧ now < o.latest ∧
        count.toNat ≤ min 65536 o.remaining ∧ o.offset + count.toNat = o.payload.bytes.size
    | .refused why => o.latest ≤ now → why = Transfer.late := by
  by_cases late : o.latest ≤ now
  · simp [Transfer.Outgoing.step,late]
  cases answer with
  | error => simp [Transfer.Outgoing.step,late,Transfers.writeEvent]
  | ok count =>
    by_cases over : count.toNat > 65536
    · simp [Transfer.Outgoing.step,Transfers.writeEvent,over,late]
    by_cases fits : o.offset + count.toNat ≤ o.payload.bytes.size
    · by_cases done : o.offset + count.toNat = o.payload.bytes.size
      · simp [Transfer.Outgoing.step,Transfers.writeEvent,late,over,done,Transfer.Outgoing.remaining]
        exact ⟨Nat.lt_of_not_ge late,by omega⟩
      simp [Transfer.Outgoing.step,Transfers.writeEvent,late,over,fits,done,Transfer.Outgoing.remaining]
      exact ⟨Nat.lt_of_not_ge late,by omega,fun h => by subst count; rfl⟩
    simp [Transfer.Outgoing.step,Transfers.writeEvent,late,over,fits]

/-- At the actual scheduled write, neither another sink nor the active
read is consumed. Completed and refused writes remove this key and
queue exactly its closure. An incomplete one retains the same data
and transfer deadline, including after zero progress. -/
theorem plan_write {sample : Instant} {e : δ} {key data offset length resume}
    (ok : s.plan sample = .ok (.sinkWrite e key data offset length resume))
    (answer : Except UInt32 UInt32) (clock : Instant) :
    ∃ o t, s.transfers.writes.find key = some o ∧ data = o.payload.bytes ∧
      offset.toNat = o.offset ∧ length.toNat = min 65536 o.remaining ∧ 0 < o.remaining ∧
      (∃ g, o.grant = some g ∧ (o.offset = 0 → max s.time sample ≤ g.deadline)) ∧
      resume answer clock = .ok t ∧ Advance s none t ∧ t.pending = s.pending ∧
      sample ≤ t.time ∧ clock ≤ t.time ∧ t.transfers.reading = s.transfers.reading ∧
      (∀ other, other ≠ key → t.transfers.writes.find other = s.transfers.writes.find other) ∧
      ((∃ next count, t.transfers.writes.find key = some next ∧
        t.transfers.closing = s.transfers.closing ∧ answer = .ok count ∧
        t.time < o.latest ∧ count.toNat ≤ length.toNat ∧ next.payload = o.payload ∧
        next.grant = o.grant ∧ next.latest = o.latest ∧ next.offset = o.offset + count.toNat ∧ (count = 0 → next = o)) ∨
      (t.transfers.writes.find key = none ∧ t.transfers.closing = s.transfers.closing ++ [.sink key] ∧
        ((∃ count, answer = .ok count ∧ t.time < o.latest ∧ count.toNat ≤ length.toNat ∧
            o.offset + count.toNat = o.payload.bytes.size) ∨
          ∃ why, t.calm = s.calm.counted t.time [why] ∧ (o.latest ≤ t.time → why = Transfer.late)))) := by
  rw [← s.plan_max sample] at ok
  obtain ⟨o,found,bytes,off,len,pos,grant,all⟩ := plan_bears ok
  obtain ⟨u,time,run,first,second,read,other,own⟩ := all answer clock
  have bounds := write_range o time answer
  refine ⟨o,u,found,bytes,off,len,pos,grant,run,?_⟩
  rw [len]
  split at own <;> rename_i step <;> rw [step] at bounds
  all_goals
    obtain ⟨calm,lookup,close⟩ := own
    obtain ⟨adv,pend,stamp⟩ := Advance.counted calm
    refine ⟨adv,pend,?_⟩
    rw [stamp]
    refine ⟨Nat.le_trans (Nat.le_max_right ..) first,second,read,other,?_⟩
  · obtain ⟨n,eq,rest⟩ := bounds
    exact .inl ⟨_,n,lookup,close,eq,rest⟩
  · exact .inr ⟨lookup,close,.inl bounds⟩
  · exact .inr ⟨lookup,close,.inr ⟨_,calm,bounds⟩⟩

/-- No reply to a scheduled read touches another sink. The key stays
attached while receiving and is queued for closure on every terminal
answer, including invalid data, EOF and timeouts. -/
theorem plan_read {sample : Instant} {e : δ} {key cap resume}
    (ok : s.plan sample = .ok (.pipeRead e key cap resume))
    (answer : Result (Option ByteArray)) (clock : Instant) :
    ∃ data t, s.transfers.reading = .flowing key data ∧ resume answer clock = .ok t ∧
      Advance s none t ∧ t.pending = s.pending ∧ sample ≤ t.time ∧ clock ≤ t.time ∧
      t.transfers.writes = s.transfers.writes ∧
      match data.step t.time (Transfers.event answer) with
      | .more next => t.transfers.reading = .flowing key next ∧ t.transfers.closing = s.transfers.closing
      | .done text => t.transfers.reading = .ended (.ok text) ∧ t.transfers.closing = s.transfers.closing ++ [.pipe key]
      | .refused why => t.transfers.reading = .ended (.error why) ∧ t.transfers.closing = s.transfers.closing ++ [.pipe key] := by
  obtain ⟨data,read,all⟩ := plan_bears ok
  obtain ⟨u,time,run,first,second,calm,writes,own⟩ := all answer clock
  obtain ⟨adv,pend,stamp⟩ := Advance.counted calm
  exact ⟨data,u,read,run,adv,pend,by rw [stamp]; exact ⟨first,second,writes,own⟩⟩

/-- Expiration retains every live payload and its cursor, queuing
closures in order, first the read if due and then the late sinks. -/
theorem expire_keys (x : Transfers lim) (now : Instant) :
    let pipes := match x.reading with
      | .flowing key data => if data.expired now then [Place.pipe key] else []
      | _ => []
    let sinks := (x.writes.entries.filter (·.2.expired now)).map (·.1)
    (x.expire now).1.writes.entries = x.writes.entries.filter (!·.2.expired now) ∧
    (x.expire now).1.closing = x.closing ++ pipes ++ sinks.map Place.sink ∧
    (x.expire now).1.slots = x.slots.filter (!sinks.contains ·.1) := by
  cases read : x.reading <;> simp [Transfers.expire,Transfer.Sinks.expire,read]
  split <;> simp [*]

/-- Every successful callback installs a valid cursor. Even a backend
change or abandonment of the read preserves all in-flight sink records.
A new receive gives exactly one fresh pipe, in session operation order. -/
theorem Linked.callback_transport (prior : Linked p cfg mode calls s)
    (actual : Callback s op (.ok t)) :
    Linked p cfg mode (calls ++ [op]) t ∧ t.pending.Valid ∧
    t.transfers.writes = s.transfers.writes ∧ t.transfers.slots = s.transfers.slots ∧
    ((t.program.session.operations.toList.filterMap receiveOffset = [] ∧
        t.transfers.lastPipe = s.transfers.lastPipe) ∨
      (∃ offset, t.program.session.operations.toList.filterMap receiveOffset = [offset] ∧
        t.transfers.lastPipe.toNat = s.transfers.lastPipe.toNat + 1 ∧
        t.transfers.reading = .asked t.transfers.lastPipe)) := by
  obtain ⟨linked,u,staged,_,installed⟩ := prior.callback actual
  have same : u.transfers.writes = s.transfers.writes ∧ u.transfers.slots = s.transfers.slots ∧
      u.transfers.lastPipe = s.transfers.lastPipe := by
    unfold State.Staged at staged
    subst u
    cases op <;> exact ⟨rfl,rfl,rfl⟩
  let base := if t.current.1.reader.isNone then u.transfers.abandon else u.transfers
  have kept : base.writes = s.transfers.writes ∧ base.slots = s.transfers.slots ∧
      base.lastPipe = s.transfers.lastPipe := by
    unfold base Transfers.abandon
    split <;> try exact same
    split <;> exact same
  have prep : t.Prepared base := installed.prepared
  refine ⟨linked,prep.2.2.1,?_⟩
  rcases Assembly.pipes prep.2.2.2 with ⟨ops,_,eq⟩ | ⟨offset,ops,_,_,_,fresh,eq⟩
  · rw [eq]
    exact ⟨kept.1,kept.2.1,.inl ⟨ops,kept.2.2⟩⟩
  · rw [eq,← kept.2.2]
    exact ⟨kept.1,kept.2.1,.inr ⟨offset,ops,fresh,rfl⟩⟩


variable {d desk : Desk} {a : Planned σ μ ε ρ τ δ lim} {sample : Instant}

/-- All ways the set of outgoing clipboard transfers can change. The
write case retains the submitted arguments and pre-response sample.
Opening a descriptor uses the grant selected by this backend. -/
inductive SinkDelta (s : State σ μ ε ρ τ δ lim) (sample : Instant) :
    Option (Call μ ρ) → Planned σ μ ε ρ τ δ lim → State σ μ ε ρ τ δ lim → Prop where
  | retained {tag} {a : Planned σ μ ε ρ τ δ lim} {t : State σ μ ε ρ τ δ lim} :
      List.Sublist t.transfers.writes.entries s.transfers.writes.entries → SinkDelta s sample tag a t
  | opened {e key resume slot now payload} {t : State σ μ ε ρ τ δ lim} :
      resume (.ok slot) now = .ok t →
      s.program.descriptor = some (.sink payload) → key = s.transfers.lastSink + 1 →
      t.transfers.writes.entries = s.transfers.writes.entries ++
        [(key,{Transfer.Outgoing.start payload t.time with grant := s.program.sinkGrant})] →
      SinkDelta s sample none (.sink e key resume) t
  | write {t : State σ μ ε ρ τ δ lim} {e key bytes} {off len : UInt32} {resume answer clock o grant} :
      resume answer clock = .ok t → s.transfers.writes.find key = some o →
      o.grant = some grant → (o.offset = 0 → max s.time sample ≤ grant.deadline) →
      bytes = o.payload.bytes → off.toNat = o.offset → len.toNat = min 65536 o.remaining →
      (∀ other, other ≠ key → t.transfers.writes.find other = s.transfers.writes.find other) →
      (t.transfers.writes.find key = none ∨
        ∃ next count, answer = .ok count ∧ t.transfers.writes.find key = some next ∧
          count.toNat ≤ len.toNat ∧ next.payload = o.payload ∧ next.grant = o.grant ∧
          next.latest = o.latest ∧ next.offset = o.offset + count.toNat ∧ (count = 0 → next = o)) →
      SinkDelta s sample none (.sinkWrite e key bytes off len resume) t

/-- Read-side evidence for a successful scheduled action. Keep the
actual pipe answer and socket count, including backpressure. A callback
has the reader that existed at dispatch and can consume only its result. -/
inductive ReadDelta (s : State σ μ ε ρ τ δ lim) :
    Option (Call μ ρ) → Planned σ μ ε ρ τ δ lim → State σ μ ε ρ τ δ lim → Prop where
  | retained {a : Planned σ μ ε ρ τ δ lim} {t : State σ μ ε ρ τ δ lim} (batch : t.pending = s.pending)
      (view : t.readerView = s.readerView) : ReadDelta s none a t
  | expire {t : State σ μ ε ρ τ δ lim} (batch : t.pending = s.pending)
      (view : t.readerView = (s.transfers.lastPipe,s.transfers.reading.expire t.time)) :
      ReadDelta s none (.advance (.ok t)) t
  | read {e key cap resume answer clock} {t : State σ μ ε ρ τ δ lim}
      (ok : resume answer clock = .ok t) : ReadDelta s none (.pipeRead e key cap resume) t
  | sent {e seg resume n clock} {t : State σ μ ε ρ τ δ lim}
      (ok : resume n clock = .ok t) (accepted : s.pending.Accepted t.pending seg n)
      (view : t.readerView = (s.transfers.lastPipe,s.transfers.reading.sent seg.key n t.time)) :
      ReadDelta s none (.send e seg resume) t
  | invoke {a : Planned σ μ ε ρ τ δ lim} {op : Call μ ρ} {u t : State σ μ ε ρ τ δ lim}
      (pair : u.current = s.current) (view : u.readerView = s.readerView)
      (closing : u.transfers.closing = s.transfers.closing)
      (source : ReadSource s.transfers.reading op) (actual : Callback u op (.ok t)) :
      ReadDelta s (some op) a t

private theorem write_view {e : δ} {key data off len resume answer clock}
    (ok : s.plan sample = .ok (.sinkWrite e key data off len resume))
    (reply : resume answer clock = .ok t) : t.readerView = s.readerView := by
  obtain ⟨_,_,_,_,_,_,_,all⟩ := plan_bears ok
  obtain ⟨u,_,eq,_,_,read,_,result⟩ := all answer clock
  cases Except.ok.inj (eq.symm.trans reply)
  split at result
  all_goals
    have last := congrArg (fun x => x.transfers.lastPipe) result.1
    exact Prod.ext last read

/-- One successful answer on a linked prefix. Installation contributes
exactly one call. Transport and task bookkeeping preserve the installed
pair, and leave the remaining bytes valid for the next action. -/
theorem Linked.follow (prior : Linked p cfg mode calls s) (valid : s.pending.Valid)
    (ok : s.plan sample = .ok a) (answer : d.Gives a (.ok t) desk) :
    ∃ tag, Advance s tag t ∧ t.pending.Valid ∧ SinkDelta s sample tag a t ∧ ReadDelta s tag a t := by
  have project := plan_projection ok answer
  cases project with
  | quiet pair batch kept view =>
    exact ⟨none,.keep pair,batch.symm ▸ valid,.retained kept,.retained batch view⟩
  | expired pair batch kept view =>
    exact ⟨none,.keep pair,batch.symm ▸ valid,.retained kept,.expire batch view⟩
  | @read _ _ _ _ _ reply clock sent =>
    obtain ⟨_,_,_,run,adv,batch,_,_,writes,_⟩ := plan_read ok reply clock
    cases Except.ok.inj (run.symm.trans sent)
    exact ⟨none,adv,batch.symm ▸ valid,.retained (by rw [writes]; exact .refl _),.read sent⟩
  | sent sent pair same range =>
    exact ⟨none,.keep pair,(range valid).1.valid,.retained (by rw [same]; exact .refl _),
      .sent sent (range valid).1 (range valid).2⟩
  | opened sent pair batch view selected key added =>
    exact ⟨none,.keep pair,batch.symm ▸ valid,.opened sent selected key added,.retained batch view⟩
  | @wrote _ _ _ _ _ _ _ reply clock sent =>
    obtain ⟨o,u,found,data,offset,len,_,⟨grant,has,live⟩,run,adv,batch,_,_,_,others,changed⟩ :=
      plan_write ok reply clock
    cases Except.ok.inj (run.symm.trans sent)
    refine ⟨none,adv,batch.symm ▸ valid,.write sent found has live data offset len others ?_,.retained batch (write_view ok sent)⟩
    rcases changed with ⟨next,count,kept,_,ack,_,rest⟩ | ⟨gone,_⟩
    · exact .inr ⟨next,count,ack,kept,rest⟩
    · exact .inl gone
  | @invoke _ tag _ u same writes view closing source actual =>
    have staged : Linked p cfg mode calls u := by unfold Linked; rw [same]; exact prior
    obtain ⟨_,fresh,kept,_⟩ := staged.callback_transport actual
    exact ⟨some tag,(actual.advance rfl).before same,fresh,
      .retained (by rw [kept,writes]; exact .refl _),.invoke same view closing source actual⟩



/-- A chronological projection of a finite loop history. Keep the actual
plan and desk response at each step so the sink proof can distinguish
descriptor conversion, partial progress, closure and later replacement. -/
inductive Follow (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ) :
    List (Call μ ρ) → State σ μ ε ρ τ δ lim → Desk → Prop where
  | start {s : State σ μ ε ρ τ δ lim} :
      start p cfg mode = .ok s → Follow p cfg mode [] s {}
  | step {calls : List (Call μ ρ)} {s t : State σ μ ε ρ τ δ lim} {d desk : Desk}
      {a : Planned σ μ ε ρ τ δ lim} {tag : Option (Call μ ρ)}
      (prior : Follow p cfg mode calls s d) (sample : Instant)
      (ok : s.plan sample = .ok a) (answer : d.Gives a (.ok t) desk)
      (advance : Advance s tag t) (valid : t.pending.Valid) (delta : SinkDelta s sample tag a t)
      (read : ReadDelta s tag a t) :
      Follow p cfg mode (calls ++ tag.toList) t desk

/-- Every projected prefix is an actual run from loop startup and has a
backend execution on this connection with the same current output. -/
theorem Follow.sound (run : Follow p cfg mode calls s d) :
    History p cfg mode s d ∧ Linked p cfg mode calls s ∧ s.pending.Valid := by
  induction run with
  | start ok =>
    obtain ⟨launch,_,_,prepared,_⟩ := loop_start_history ok
    exact ⟨.start ok,launch,prepared.2.2.1⟩
  | step _ sample ok answer advance valid _ _ ih =>
    exact ⟨.step ih.1 sample ok answer,ih.2.1.advance advance,valid⟩

/-- Both descriptor histories record the same call, for every admitted
answer. In particular an input only contributes a paste when the
outstanding reader actually produced that result. -/
theorem Follow.transport (run : Follow p cfg mode calls s d)
    (ok : s.plan sample = .ok a) (answer : d.Gives a (.ok t) desk) :
    ∃ tag, Advance s tag t ∧ SinkDelta s sample tag a t ∧ ReadDelta s tag a t ∧
      Follow p cfg mode (calls ++ tag.toList) t desk := by
  obtain ⟨_,prior,valid⟩ := run.sound
  obtain ⟨tag,advance,fresh,delta,read⟩ := prior.follow valid ok answer
  exact ⟨tag,advance,delta,read,.step run sample ok answer advance fresh delta read⟩

/-- Extension works for every next successful answer, including a reply
that immediately exposes another task or another pending descriptor. -/
theorem Follow.extend (run : Follow p cfg mode calls s d)
    (ok : s.plan sample = .ok a) (answer : d.Gives a (.ok t) desk) :
    ∃ tag, Advance s tag t ∧ SinkDelta s sample tag a t ∧
      Follow p cfg mode (calls ++ tag.toList) t desk := by
  obtain ⟨tag,advance,delta,_,next⟩ := run.transport ok answer
  exact ⟨tag,advance,delta,next⟩

/-- Coverage starts with real initialization. No caller-supplied callback
history, reachability invariant or valid cursor is required. -/
theorem History.follow (run : History p cfg mode s d) :
    ∃ calls, Follow p cfg mode calls s d := by
  induction run with
  | start ok => exact ⟨[],.start ok⟩
  | step _ _ ok answer ih =>
    obtain ⟨_,prior⟩ := ih
    obtain ⟨_,_,_,next⟩ := prior.extend ok answer
    exact ⟨_,next⟩

/-- On failure a callback sees the same active pipe as the installed
prefix. A failed paste attempt also requires the exact ended result.
The failing callback need not have installed a successor. -/
theorem Follow.read_failure {why : Error} (run : Follow p cfg mode calls s d)
    (ok : s.plan sample = .ok a) (answer : d.Gives a (.error why) desk) :
    ResponseFault why ∨
    ∃ (u : State σ μ ε ρ τ δ lim) (op : Call μ ρ), u.current = s.current ∧
      u.transfers.writes = s.transfers.writes ∧ u.readerView = s.readerView ∧ u.transfers.closing = s.transfers.closing ∧
      ReadSource s.transfers.reading op ∧ Callback u op (.error why) ∧
      ((op.invoke s.program = .error why ∧
        Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op]) (.error why)) ∨
      ∃ result staged, op.invoke s.program = .ok result ∧ u.Staged op result staged ∧
        staged.install result = .error why ∧
        Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op]) (.ok result)) := by
  cases plan_projection ok answer with
  | rejected reason => exact .inl reason
  | @invoke _ op _ u same kept view closing source actual =>
    have prior : Linked p cfg mode calls u := by unfold Linked; rw [same]; exact run.sound.2.1
    have program : u.program = s.program := congrArg Prod.fst same
    refine .inr ⟨u,op,same,kept,view,closing,source,actual,?_⟩
    rw [← program]
    exact prior.failed actual


/-- The turn failed after an action was selected. A backend call may
itself fail, or return an output that fails installation. In the latter
case the backend execution still includes that exact output. -/
theorem Follow.failed {why : Error} (run : Follow p cfg mode calls s d)
    (ok : s.plan sample = .ok a) (answer : d.Gives a (.error why) desk) :
    ResponseFault why ∨
    ∃ (u : State σ μ ε ρ τ δ lim) (op : Call μ ρ), u.current = s.current ∧ u.transfers.writes = s.transfers.writes ∧
      Callback u op (.error why) ∧
      ((op.invoke s.program = .error why ∧
        Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op]) (.error why)) ∨
      ∃ result staged, op.invoke s.program = .ok result ∧ u.Staged op result staged ∧
        staged.install result = .error why ∧
        Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op]) (.ok result)) := by
  rcases run.read_failure ok answer with localFault | ⟨u,op,pair,writes,_,_,_,actual,outcome⟩
  · exact .inl localFault
  · exact .inr ⟨u,op,pair,writes,actual,outcome⟩

/-- Before selection, at a terminal plan or on an external abort that
returns no answer, the last installed prefix is still initialized. The
logical endpoint's cleanup accounts once for every descriptor it made.
This does not identify native I/O semantics with the desk model. -/
theorem History.cleanup_prefix (run : History p cfg mode s d) :
    (∃ calls, Linked p cfg mode calls s) ∧ d.finish.held = [] ∧
      d.finish.closed.Perm d.made ∧ d.finish.closed.Nodup := by
  obtain ⟨calls,projected⟩ := run.follow
  obtain ⟨_,once,all,_⟩ := run.sound
  exact ⟨⟨calls,projected.sound.2.1⟩,rfl,all,all.nodup_iff.mpr once⟩

/-! ## First-byte authority through deferred writes (review/PLAN.md §3c) -/

open Backend.History (GrantOrigin Authorized)

variable {key : UInt64} {g : Transfer.Grant} {o : Transfer.Outgoing lim}

private theorem find_iff {writes : Transfer.Sinks lim} :
    writes.find key = some o ↔ (key,o) ∈ writes.entries := by
  have distinct := writes.distinct
  unfold Transfer.Sinks.find
  generalize writes.entries = xs at distinct ⊢
  induction xs with
  | nil => simp
  | cons entry xs ih =>
    obtain ⟨k,v⟩ := entry
    simp only [List.map_cons,List.nodup_cons] at distinct
    by_cases same : key = k
    · subst k
      have absent : (key,o) ∉ xs := fun h => distinct.1 (List.mem_map_of_mem h)
      simp [absent,eq_comm]
    simp [List.lookup_cons,same,beq_eq_false_iff_ne.mpr same,ih distinct.2]

private theorem no_writes (ok : start p cfg mode = .ok s) : s.transfers.writes.entries = [] := by
  obtain ⟨_,_,_,prepared,_⟩ := loop_start_history ok
  rcases Assembly.pipes prepared.2.2.2 with ⟨_,_,eq⟩ | ⟨_,_,_,_,_,_,eq⟩ <;> rw [eq] <;> rfl

/-- The history of one sink, from its own descriptor up to the current
cursor. A retained step can include an unrelated clipboard replacement.
Every change of offset has an actual write and its acknowledgement.
Zero progress consumes neither the offset nor the first-byte check. -/
inductive WritePath (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (key : UInt64) (g : Transfer.Grant) :
    List (Call μ ρ) → State σ μ ε ρ τ δ lim → Desk → Transfer.Outgoing lim → ByteArray → Prop where
  | opened {calls : List (Call μ ρ)} {s t : State σ μ ε ρ τ δ lim} {d desk : Desk}
      {sample : Instant} {e resume slot now payload} :
      Follow p cfg mode calls s d →
      s.plan sample = .ok (.sink e key resume) → d.Gives (.sink e key resume : Planned σ μ ε ρ τ δ lim) (.ok t) desk →
      resume (.ok slot) now = .ok t → key = s.transfers.lastSink + 1 →
      s.program.descriptor = some (.sink payload) → s.program.sinkGrant = some g →
      t.transfers.writes.find key = some {Transfer.Outgoing.start payload t.time with grant := some g} →
      WritePath p cfg mode key g calls t desk {Transfer.Outgoing.start payload t.time with grant := some g} .empty
  | kept {calls : List (Call μ ρ)} {s t : State σ μ ε ρ τ δ lim} {d desk : Desk}
      {sample : Instant} {a : Planned σ μ ε ρ τ δ lim} {tag : Option (Call μ ρ)} {o : Transfer.Outgoing lim} {acc : ByteArray} :
      WritePath p cfg mode key g calls s d o acc →
      s.plan sample = .ok a → d.Gives a (.ok t) desk → Advance s tag t →
      t.transfers.writes.find key = some o →
      WritePath p cfg mode key g (calls ++ tag.toList) t desk o acc
  | ack {calls : List (Call μ ρ)} {s t : State σ μ ε ρ τ δ lim} {d desk : Desk}
      {sample : Instant} {e resume clock} {o next : Transfer.Outgoing lim} {off len count : UInt32} {acc : ByteArray} :
      WritePath p cfg mode key g calls s d o acc → Follow p cfg mode calls s d →
      s.plan sample = .ok (.sinkWrite e key o.payload.bytes off len resume) →
      d.Gives (.sinkWrite e key o.payload.bytes off len resume : Planned σ μ ε ρ τ δ lim) (.ok t) desk →
      resume (.ok count) clock = .ok t →
      (o.offset = 0 → max s.time sample ≤ g.deadline) →
      off.toNat = o.offset → len.toNat = min 65536 o.remaining →
      t.transfers.writes.find key = some next → count.toNat ≤ len.toNat →
      next.payload = o.payload → next.grant = o.grant → next.latest = o.latest →
      next.offset = o.offset + count.toNat → (count = 0 → next = o) →
      WritePath p cfg mode key g calls t desk next
        (acc ++ o.payload.bytes.extract off.toNat (off.toNat + count.toNat))

/-- Every live sink with an approval can be followed to the exact
descriptor that introduced this key. Neither source cancellation nor
an identical replacement can attach a newer grant to that transfer. -/
theorem Follow.write_path (run : Follow p cfg mode calls s d)
    (found : s.transfers.writes.find key = some o) (has : o.grant = some g) :
    ∃ acc, WritePath p cfg mode key g calls s d o acc := by
  induction run generalizing key o g with
  | start ok =>
    have h := find_iff.mp found
    rw [no_writes ok] at h
    cases h
  | @step calls s t d desk a tag prior sample ok answer advance valid delta _ ih =>
    have keep (prev : s.transfers.writes.find key = some o) :
        ∃ acc, WritePath p cfg mode key g (calls ++ tag.toList) t desk o acc := by
      obtain ⟨bytes,path⟩ := ih prev has
      exact ⟨bytes,.kept path ok answer advance found⟩
    cases delta with
    | retained sub =>
      exact keep (find_iff.mpr (sub.subset (find_iff.mp found)))
    | opened sent selected fresh added =>
      have mem := find_iff.mp found
      rw [added] at mem
      rcases List.mem_append.mp mem with prev | new
      · exact keep (find_iff.mpr prev)
      cases List.mem_singleton.mp new
      rw [Option.toList_none,List.append_nil]
      change s.program.sinkGrant = some g at has
      rw [has] at found ⊢
      exact ⟨_,.opened prior ok answer sent fresh selected has found⟩
    | @write _ e own bytes off len resume reply clock old grant sent prev stored live data offset length others changed =>
      by_cases same : key = own
      · subst own
        rcases changed with gone | ⟨next,n,ack,after,bound,payload,auth,latest,cursor,zero⟩
        · rw [gone] at found; contradiction
        cases Option.some.inj (after.symm.trans found)
        cases Option.some.inj (stored.symm.trans (auth.symm.trans has))
        subst bytes reply
        rw [Option.toList_none,List.append_nil]
        obtain ⟨bytes,path⟩ := ih prev stored
        exact ⟨_,.ack path prior ok answer sent live offset length after bound
          payload auth latest cursor zero⟩
      · exact keep ((others _ same).symm.trans found)

/-- The exact payload and grant still refer to a strict earlier prefix
of the current initialized execution, even after clock and source changes. -/
theorem WritePath.origin {acc : ByteArray} (path : WritePath p cfg mode key g calls s d o acc) :
    GrantOrigin p {cfg.backend with clipboard := true} mode 0 calls o.payload g := by
  induction path with
  | opened prior _ _ _ _ selected has _ =>
    exact Execution.sink_grant prior.sound.2.1 selected has
  | kept _ _ _ _ _ ih => exact ih.extend (List.prefix_append ..)
  | ack _ _ _ _ _ _ _ _ _ _ payload _ _ _ _ ih => rw [payload]; exact ih

/-- The live transfer still has the original key and approval. -/
theorem WritePath.current {acc : ByteArray} (path : WritePath p cfg mode key g calls s d o acc) :
    s.transfers.writes.find key = some o ∧ o.grant = some g := by
  induction path with
  | opened _ _ _ _ _ _ _ found => exact ⟨found,rfl⟩
  | kept _ _ _ _ found ih => exact ⟨found,ih.2⟩
  | ack _ _ _ _ _ _ _ _ found _ _ auth _ _ _ ih => exact ⟨found,auth.trans ih.2⟩

/-- A first positive acknowledgement on this key. Preserve the actual
pre-state, planned bytes and range, desk response and next cursor.
The receipt's deadline concerns the sample before submission. -/
def StartedWrite (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (τ δ : Type) (calls : List (Call μ ρ)) (key : UInt64) (g : Transfer.Grant)
    (o : Transfer.Outgoing lim) : Prop :=
  ∃ before, ∃ u v : State σ μ ε ρ τ δ lim, ∃ old next d desk sample e off len resume count clock,
    before <+: calls ∧ (∃ bytes, WritePath p cfg mode key g before u d old bytes) ∧ Follow p cfg mode before u d ∧
    old.payload = o.payload ∧ old.latest = o.latest ∧ old.offset = 0 ∧
    u.plan sample = .ok (.sinkWrite e key o.payload.bytes off len resume) ∧
    d.Gives (.sinkWrite e key o.payload.bytes off len resume : Planned σ μ ε ρ τ δ lim) (.ok v) desk ∧
    max u.time sample ≤ g.deadline ∧ off.toNat = 0 ∧ len.toNat = min 65536 o.payload.bytes.size ∧
    resume (.ok count) clock = .ok v ∧ 0 < count.toNat ∧ count.toNat ≤ len.toNat ∧
    v.transfers.writes.find key = some next ∧ next.offset = count.toNat ∧
    count.toNat ≤ o.offset

private theorem StartedWrite.later {later : List (Call μ ρ)} {next : Transfer.Outgoing lim}
    (first : StartedWrite p cfg mode τ δ calls key g o) (sub : calls <+: later)
    (payload : next.payload = o.payload) (deadline : next.latest = o.latest)
    (progress : o.offset ≤ next.offset) : StartedWrite p cfg mode τ δ later key g next := by
  obtain ⟨before,u,v,old,w,d,desk,sample,e,off,len,resume,count,clock,history,path,run,
    same,timeout,zero,plan,answer,live,atZero,chunk,reply,pos,bounded,found,advanced,le⟩ := first
  refine ⟨before,u,v,old,w,d,desk,sample,e,off,len,resume,count,clock,history.trans sub,path,run,?_⟩
  rw [payload,deadline]
  exact ⟨same,timeout,zero,plan,answer,live,atZero,chunk,reply,pos,bounded,found,advanced,
    Nat.le_trans le progress⟩

/-- No positive cursor appears without a checked first write. A run
of zero acknowledgements cannot put a sink on the continuation path. -/
theorem WritePath.started {acc : ByteArray} (path : WritePath p cfg mode key g calls s d o acc) (pos : 0 < o.offset) :
    StartedWrite p cfg mode τ δ calls key g o := by
  induction path with
  | opened => exact absurd pos (Nat.lt_irrefl _)
  | kept _ _ _ _ _ ih =>
    exact (ih pos).later (List.prefix_append ..) rfl rfl (Nat.le_refl _)
  | @ack before u v d desk sample e resume clock old next off len count acc prev run plan answer
      reply live start length found bound payload auth latest cursor zero ih =>
    by_cases first : old.offset = 0
    · rw [first,Nat.zero_add] at cursor
      refine ⟨before,u,v,old,next,d,desk,sample,e,off,len,resume,count,clock,
        List.prefix_refl _,⟨acc,prev⟩,run,?_⟩
      rw [payload,latest]
      refine ⟨rfl,rfl,first,plan,answer,live first,start.trans first,?_,reply,
        by omega,bound,found,cursor,by omega⟩
      simpa [Transfer.Outgoing.remaining,first] using length
    exact (ih (Nat.pos_of_ne_zero first)).later (List.prefix_refl _) payload latest (by omega)

/-- Concatenating the slices acknowledged by this key yields precisely
the prefix preceding its cursor. This includes zero and short replies. -/
theorem WritePath.bytes {acc : ByteArray} (path : WritePath p cfg mode key g calls s d o acc) :
    acc = o.payload.bytes.extract 0 o.offset ∧ acc.size = o.offset := by
  have exactBytes : acc = o.payload.bytes.extract 0 o.offset := by
    induction path with
    | opened => exact ByteArray.extract_same.symm
    | kept _ _ _ _ _ ih => exact ih
    | ack _ _ _ _ _ _ off _ _ _ payload _ _ cursor _ ih =>
      rw [ih,off,ByteArray.extract_append_extract,payload,cursor,Nat.zero_min,
        Nat.max_eq_right (Nat.le_add_right ..)]
  exact ⟨exactBytes,by rw [exactBytes,ByteArray.size_extract,Nat.min_eq_left o.inside,Nat.sub_zero]⟩

/-- A write scheduled from a real initialized prefix carries an earlier
successful copy receipt for these exact bytes. Each offset-zero attempt
is live at the scheduler's monotone sample. A nonzero offset continues a
positively acknowledged write with the same key, grant and payload. The
model ends at scheduling and the supplied response. It does not assert
when a native write runs or what another process receives. -/
theorem History.write_authorized {e : δ} {data off len resume}
    (run : History p cfg mode s d)
    (ok : s.plan sample = .ok (.sinkWrite e key data off len resume)) :
    ∃ calls o g acc issued state out host pre r post epoch rt last entries ledger time,
      Follow p cfg mode calls s d ∧ WritePath p cfg mode key g calls s d o acc ∧
      s.transfers.writes.find key = some o ∧ o.grant = some g ∧
      data = o.payload.bytes ∧ Utf8.encode o.payload.text = data ∧
      off.toNat = o.offset ∧ len.toNat = min 65536 o.remaining ∧
      0 < len.toNat ∧ off.toNat + len.toNat ≤ data.size ∧
      acc = data.extract 0 off.toNat ∧ acc.size = off.toNat ∧
      acc ++ data.extract off.toNat (off.toNat + len.toNat) =
        o.payload.bytes.extract 0 (o.offset + len.toNat) ∧
      issued <+: calls ∧ issued.length < calls.length ∧
      Execution p {cfg.backend with clipboard := true} mode 0 issued (.ok (state,out)) ∧
      out.outputs = #[host] ∧ host.records = pre ++ r :: post ∧
      Authorized p {cfg.backend with clipboard := true} mode 0 issued state out r o.payload ∧
      r.request = .privileged g.token (.clipboardWrite o.payload.text) ∧
      Recorded p {cfg.backend with clipboard := true} mode 0 issued (state,out) epoch rt last entries ∧
      Gesture p entries g.token time ∧ state.ledger = some ledger ∧
      state.sinkGrant = some g ∧ g.deadline = epoch + (time + lim.activationWindow) ∧
      (∀ now, (ledger.tick lim (now - epoch)).accepts lim g.token = true ↔ now ≤ g.deadline) ∧
      ((off.toNat = 0 ∧ max s.time sample ≤ g.deadline ∧
        (ledger.tick lim (max s.time sample - epoch)).accepts lim g.token = true) ∨
       (0 < off.toNat ∧ StartedWrite p cfg mode τ δ calls key g o)) := by
  obtain ⟨calls,prior⟩ := run.follow
  obtain ⟨o,found,dataEq,offset,lenEq,pos,⟨g,has,live⟩,_⟩ :=
    plan_bears ((s.plan_max sample).trans ok)
  obtain ⟨acc,path⟩ := prior.write_path found has
  obtain ⟨issued,state,out,host,pre,r,post,epoch,rt,last,entries,ledger,time,
    before,earlier,exec,output,slot,auth,req,record,gesture,current,stored,deadline,recheck⟩ :=
    path.origin.receipt
  have bounds := run.sound.1 sample _ ok
  obtain ⟨_,positive,_,inside⟩ := bounds
  refine ⟨calls,o,g,acc,issued,state,out,host,pre,r,post,epoch,rt,last,entries,ledger,time,
    prior,path,found,has,dataEq,o.payload.exact.trans dataEq.symm,offset,lenEq,positive,inside,
    by rw [dataEq,offset,path.bytes.1],path.bytes.2.trans offset.symm,?_,
    before,earlier,exec,output,slot,auth,req,record,gesture,current,stored,deadline,recheck,?_⟩
  · rw [dataEq,offset,path.bytes.1,ByteArray.extract_append_extract,
      Nat.zero_min,Nat.max_eq_right (Nat.le_add_right ..)]
  · rw [offset]
    by_cases first : o.offset = 0
    · exact .inl ⟨first,live first,(recheck _).mpr (live first)⟩
    exact .inr ⟨Nat.pos_of_ne_zero first,path.started (Nat.pos_of_ne_zero first)⟩

/-- Extend the history with the actual pipe response. On progress, only
the accepted range joins the accumulated prefix. A successful terminal
write reconstructs the whole approved text. A refusal or timeout removes
the key without supplying a continuation, even for a late count. -/
theorem History.write_response {e : δ} {data off len resume}
    (run : History p cfg mode s d)
    (ok : s.plan sample = .ok (.sinkWrite e key data off len resume))
    (answer : Except UInt32 UInt32) (clock : Instant) :
    ∃ calls o g acc t,
      WritePath p cfg mode key g calls s d o acc ∧
      GrantOrigin p {cfg.backend with clipboard := true} mode 0 calls o.payload g ∧
      data = o.payload.bytes ∧ off.toNat = o.offset ∧
      (off.toNat = 0 → max s.time sample ≤ g.deadline) ∧
      resume answer clock = .ok t ∧ Follow p cfg mode calls t d ∧
      ((∃ next : Transfer.Outgoing lim, ∃ count, answer = .ok count ∧ count.toNat ≤ len.toNat ∧
        next.offset = o.offset + count.toNat ∧ next.payload = o.payload ∧ next.grant = some g ∧
        (count = 0 → next = o) ∧
        WritePath p cfg mode key g calls t d next
          (acc ++ data.extract off.toNat (off.toNat + count.toNat))) ∨
        (t.transfers.writes.find key = none ∧
          t.transfers.closing = s.transfers.closing ++ [.sink key] ∧
          ((∃ count, answer = .ok count ∧ count.toNat ≤ len.toNat ∧
            o.offset + count.toNat = data.size ∧
            acc ++ data.extract off.toNat (off.toNat + count.toNat) = o.payload.bytes) ∨
            ∃ why, t.calm = s.calm.counted t.time [why] ∧
              (o.latest ≤ t.time → why = Transfer.late)))) := by
  obtain ⟨calls,prior⟩ := run.follow
  obtain ⟨o,t,found,bytes,offset,chunk,_,⟨g,stored,early⟩,reply,advance,batch,_,_,_,others,result⟩ :=
    plan_write ok answer clock
  obtain ⟨acc,path⟩ := prior.write_path found stored
  have gave : d.Gives (.sinkWrite e key data off len resume : Planned σ μ ε ρ τ δ lim) (.ok t) d := by
    rw [← reply]
    exact .sinkWrite ..
  have nextRun : Follow p cfg mode calls t d := by
    have delta : SinkDelta s sample none (.sinkWrite e key data off len resume) t := by
      refine .write reply found stored early bytes offset chunk others ?_
      rcases result with ⟨next,count,kept,_,ack,_,rest⟩ | ⟨gone,_⟩
      · exact .inr ⟨next,count,ack,kept,rest⟩
      · exact .inl gone
    have fresh : t.pending.Valid := batch.symm ▸ prior.sound.2.2
    simpa using Follow.step prior sample ok gave advance fresh delta (.retained batch (write_view ok reply))
  refine ⟨calls,o,g,acc,t,path,path.origin,bytes,offset,by rw [offset]; exact early,reply,nextRun,?_⟩
  subst data
  rcases result with ⟨next,n,after,_,ack,_,bound,payload,grant,latest,cursor,zero⟩ |
    ⟨gone,closed,finished⟩
  · subst answer
    exact .inl ⟨next,n,rfl,bound,cursor,payload,grant.trans stored,zero,
      .ack path prior ok gave reply early offset chunk after bound payload grant latest cursor zero⟩
  · refine .inr ⟨gone,closed,?_⟩
    rcases finished with ⟨n,ack,_,bound,complete⟩ | refused
    · refine .inl ⟨n,ack,bound,complete,?_⟩
      rw [path.bytes.1,offset,ByteArray.extract_append_extract,Nat.zero_min,
        Nat.max_eq_right (Nat.le_add_right ..),complete,ByteArray.extract_zero_size]
    · exact .inr refused


/-! ## Completed reads at the front of the loop -/

/-- The selected paste contributes exactly one operation. It cannot
change any outstanding sink even when it starts the next reader. -/
theorem Follow.paste {result : Result ByteArray} (prior : Follow p cfg mode calls s d)
    (ready : s.PasteReady sample result) (ok : (s.sampled sample).paste result = .ok t) :
    s.plan sample = .ok (.advance (.ok t)) ∧
    Backend.pasted s.program result = .ok t.current ∧
    t.transfers.writes = s.transfers.writes ∧ Follow p cfg mode (calls ++ [.pasted result]) t d := by
  have actual : Callback (s.sampled sample) (.pasted result) (.ok t) := ok ▸ Callback.paste result
  have origin : Linked p cfg mode calls (s.sampled sample) := prior.sound.2.1
  obtain ⟨_,valid,kept,_⟩ := origin.callback_transport actual
  have advance := (actual.advance rfl).before (s := s) rfl
  have plan := ready.plan
  rw [ok] at plan
  refine ⟨plan,actual.success.1,kept,.step prior sample plan (.advance _) advance valid (.retained ?_) (.invoke (u := s.sampled sample) rfl rfl rfl ?_ actual)⟩
  · rw [kept]
    exact .refl _
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ended⟩ := ready
    exact ended

/-- On a real initialized loop the exact completed text or pipe error
is submitted to the backend. A successful call may still fail during
installation. Only an installed result advances the loop. -/
theorem History.paste_completion {result : Result ByteArray} (run : History p cfg mode s d)
    (ready : s.PasteReady sample result) :
    ∃ calls, Follow p cfg mode calls s d ∧ s.transfers.reading = .ended result ∧
      s.plan sample = .ok (.advance ((s.sampled sample).paste result)) ∧
      match (s.sampled sample).paste result with
      | .ok t =>
        Backend.pasted s.program result = .ok t.current ∧
        t.transfers.writes = s.transfers.writes ∧
        Follow p cfg mode (calls ++ [.pasted result]) t d ∧
        ((s.program.reader = none ∧ t.program.reader = none ∧ t.program.waiting.readers = [] ∧
          t.current.2.outputs = #[] ∧ t.program.runtime = s.program.runtime ∧ t.program.refused = []) ∨
        ∃ reader rt, s.program.reader = some reader ∧
          Backend.History.Tracked p {cfg.backend with clipboard := true} mode 0 reader calls s.current [] ∧
          s.program.runtime = some rt ∧
          ((∃ why, Backend.History.BadReply lim result why ∧
            let c := Backend.History.service (Backend.History.released s.program) rt s.program.session.clear []
            t.program.reader = c.reader ∧ t.program.waiting = c.waiting ∧
            t.program.refused = why :: c.refused ∧ t.current.2.outputs = #[] ∧
            t.program.runtime = s.program.runtime) ∨
          ∃ bytes payload u, result = .ok bytes ∧ Clipboard.decode lim bytes = .ok payload ∧
            bytes.size ≤ lim.clipboard ∧ Utf8.validate bytes = true ∧ Utf8.encode payload.text = bytes ∧
            let pair := s.program.turn rt (Backend.reply reader payload)
            Backend.History.Served (Backend.History.released s.program) pair.1 pair.2 u t.program t.current.2))
      | .error why =>
        (Backend.pasted s.program result = .error why ∧
          Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [.pasted result]) (.error why)) ∨
        ∃ pair staged, Backend.pasted s.program result = .ok pair ∧
          (s.sampled sample).Staged (.pasted result) pair staged ∧ staged.install pair = .error why ∧
          Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [.pasted result]) (.ok pair) := by
  obtain ⟨calls,prior⟩ := run.follow
  refine ⟨calls,prior,?_,ready.plan,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ended⟩ := ready
    exact ended
  cases eq : (s.sampled sample).paste result with
  | ok t =>
    obtain ⟨_,call,kept,next⟩ := prior.paste ready eq
    refine ⟨call,kept,next,?_⟩
    have exec : Execution p {cfg.backend with clipboard := true} mode 0 calls
        (.ok (s.program,s.current.2)) := prior.sound.2.1
    exact (exec.paste_handoff (t := t.program) (out := t.current.2) call).2
  | error why =>
    have actual : Callback (s.sampled sample) (.pasted result) (.error why) :=
      eq ▸ Callback.paste result
    have exec : Linked p cfg mode calls (s.sampled sample) := prior.sound.2.1
    exact exec.failed actual



variable {m : Type → Type} [Monad m]

/-- In the actual interpreter an observed write calls the sink with
the exact authorized bytes and range. Every call at offset zero, even
a retry, checks the current plan sample. A later offset requires an
earlier positive acknowledgement of a write scheduled within the
deadline. The equation stops at the driver. -/
theorem History.perform_write (ops : Ops m μ ε ρ τ δ) (run : History p cfg mode s d) :
    ∃ k, perform ops s = (ops.now >>= k) ∧ ∀ now e key data off len resume,
      s.plan now = .ok (.sinkWrite e key data off len resume) →
      k now = (ops.sinkWrite e key data off len >>= fun x => ops.now >>= fun clock =>
        pure (resume x clock) >>= fun next => pure (Sum.inr <$> next)) ∧
      ∃ calls o g acc, Follow p cfg mode calls s d ∧ WritePath p cfg mode key g calls s d o acc ∧
        key ∈ d.sinks.map (·.1) ∧ s.transfers.writes.find key = some o ∧ o.grant = some g ∧
        data = o.payload.bytes ∧ off.toNat = o.offset ∧ len.toNat = min 65536 o.remaining ∧
        acc = data.extract 0 off.toNat ∧
        ((off.toNat = 0 ∧ max s.time now ≤ g.deadline) ∨
          (0 < off.toNat ∧ StartedWrite p cfg mode τ δ calls key g o)) := by
  obtain ⟨k,eq,actions⟩ := perform_dispatch ops s
  refine ⟨k,eq,?_⟩
  intro now e key data off len resume ok
  have action := actions now
  rw [ok] at action
  obtain ⟨openKey,_⟩ := run.sound.1 now _ ok
  obtain ⟨calls,o,g,acc,_,_,_,_,_,_,_,_,_,_,_,_,_,
    prior,path,found,has,bytes,_,offset,length,_,_,pre,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live⟩ :=
    run.write_authorized ok
  refine ⟨action,calls,o,g,acc,prior,path,openKey,found,has,bytes,offset,length,pre,?_⟩
  rcases live with ⟨first,time,_⟩ | later
  · exact .inl ⟨first,time⟩
  · exact .inr later



/-- Every read dispatch names the open reader after handoff of the
writer. The backend log records the precise FIFO position of any
current request, including repeated equal requests. -/
theorem History.perform_read (ops : Ops m μ ε ρ τ δ) (run : History p cfg mode s d) :
    ∃ k, perform ops s = (ops.now >>= k) ∧ ∀ now e key cap resume,
      s.plan now = .ok (.pipeRead e key cap resume) →
      k now = (ops.pipeRead e key cap >>= fun x => ops.now >>= fun clock =>
        pure (resume x clock) >>= fun next => pure (Sum.inr <$> next)) ∧
      d.pipe = some (key,false) ∧ 0 < cap.toNat ∧ cap.toNat ≤ 65536 ∧
      ∃ calls data, Follow p cfg mode calls s d ∧ s.transfers.reading = .flowing key data ∧
        (s.program.reader = none ∨ ∃ reader, s.program.reader = some reader ∧
          Backend.History.Tracked p {cfg.backend with clipboard := true} mode 0 reader calls s.current []) := by
  obtain ⟨k,eq,actions⟩ := perform_dispatch ops s
  refine ⟨k,eq,?_⟩
  intro now e key cap resume ok
  have action := actions now
  rw [ok] at action
  obtain ⟨_,pos,small⟩ := run.sound.1 now _ ok
  obtain ⟨calls,prior⟩ := run.follow
  obtain ⟨data,read,_⟩ := plan_bears ok
  refine ⟨action,run.pipe_reader ok,pos,small,calls,data,prior,read,?_⟩
  cases active : s.program.reader with
  | none => exact .inl rfl
  | some reader =>
    have exec : Execution p {cfg.backend with clipboard := true} mode 0 calls
        (.ok (s.program,s.current.2)) := prior.sound.2.1
    have head : Backend.History.pendingReaders s.program = [] ++ reader :: s.program.waiting.readers :=
      by simp [Backend.History.pendingReaders,active]
    exact .inr ⟨reader,rfl,exec.reader_position head⟩

/-- No answer, even an error returned by the driver, changes the
backend log. Only a continuing transfer keeps the pipe flowing. A final
answer queues closure of that exact key ahead of the paste callback. -/
theorem History.read_response {e : δ} {cap resume}
    (run : History p cfg mode s d)
    (ok : s.plan sample = .ok (.pipeRead e key cap resume))
    (answer : Result (Option ByteArray)) (clock : Instant) :
    ∃ calls data t, Follow p cfg mode calls s d ∧ d.pipe = some (key,false) ∧
      s.transfers.reading = .flowing key data ∧ resume answer clock = .ok t ∧
      Follow p cfg mode calls t d ∧ t.pending = s.pending ∧ sample ≤ t.time ∧ clock ≤ t.time ∧
      t.transfers.writes = s.transfers.writes ∧
      match data.step t.time (Transfers.event answer) with
      | .more next => t.transfers.reading = .flowing key next ∧ t.transfers.closing = s.transfers.closing
      | .done text => t.transfers.reading = .ended (.ok text) ∧ t.transfers.closing = s.transfers.closing ++ [.pipe key]
      | .refused why => t.transfers.reading = .ended (.error why) ∧ t.transfers.closing = s.transfers.closing ++ [.pipe key] := by
  obtain ⟨calls,prior⟩ := run.follow
  obtain ⟨data,t,read,reply,advance,batch,first,second,writes,result⟩ := plan_read ok answer clock
  have gave : d.Gives (.pipeRead e key cap resume : Planned σ μ ε ρ τ δ lim) (.ok t) d := by
    rw [← reply]
    exact .pipeRead ..
  have fresh : t.pending.Valid := batch.symm ▸ prior.sound.2.2
  refine ⟨calls,data,t,prior,run.pipe_reader ok,read,reply,?_,batch,first,second,writes,result⟩
  have delta : SinkDelta s sample none (.pipeRead e key cap resume) t := by
    apply SinkDelta.retained
    rw [writes]
    exact .refl _
  simpa using Follow.step prior sample ok gave advance fresh delta (.read reply)



/-- Expiration removes exactly late entries, scheduling the pipe first
if it too expired. No callback intervenes and the pending batch is intact. -/
theorem History.expiration (run : History p cfg mode s d) (ready : s.ExpirationReady sample) :
    ∃ calls t, Follow p cfg mode calls s d ∧ s.plan sample = .ok (.advance (.ok t)) ∧
      Follow p cfg mode calls t d ∧ t.pending = s.pending ∧ t.time = max s.time sample ∧
      t.transfers = (s.transfers.expire t.time).1 ∧
      (∀ first, t.transfers.latest = some first → t.time < first) ∧
      (∀ key data, s.transfers.reading = .flowing key data → data.expired t.time →
        t.transfers.reading = .ended (.error Transfer.late)) ∧
      let pipes := match s.transfers.reading with
        | .flowing key data => if data.expired t.time then [Place.pipe key] else []
        | _ => []
      let sinks := (s.transfers.writes.entries.filter (·.2.expired t.time)).map (·.1)
      t.transfers.writes.entries = s.transfers.writes.entries.filter (!·.2.expired t.time) ∧
      t.transfers.closing = pipes ++ sinks.map Place.sink ∧
      t.transfers.slots = s.transfers.slots.filter (!sinks.contains ·.1) := by
  obtain ⟨calls,prior⟩ := run.follow
  obtain ⟨live,clean,empty,late⟩ := ready
  obtain ⟨t,plan,exactEq,advance,batch,time⟩ := live.expire clean empty late
  have fresh : t.pending.Valid := batch.symm ▸ prior.sound.2.2
  rw [← time] at exactEq
  obtain ⟨next,due,_⟩ := expire_late s.transfers t.time
  have exactKeys := expire_keys s.transfers t.time
  simp only [clean,List.nil_append] at exactKeys
  refine ⟨calls,t,prior,plan,?_,batch,time,exactEq,?_⟩
  · have delta : SinkDelta s sample none (.advance (.ok t)) t := by
      apply SinkDelta.retained
      rw [exactEq,exactKeys.1]
      exact List.filter_sublist
    have view : t.readerView = (s.transfers.lastPipe,s.transfers.reading.expire t.time) := by
      simp only [State.readerView,exactEq,Transfers.expire,Reading.expire]
      repeat' split
      all_goals rfl
    simpa using Follow.step prior sample plan (.advance _) advance fresh delta (.expire batch view)
  · rw [exactEq]
    exact ⟨next,due,exactKeys⟩

/-- The queue head is open. Successful disposal consumes that one
entry and preserves the call log. The remaining logical descriptors
still admit complete cleanup without duplicates, including on abort. -/
theorem History.disposal {place rest} (run : History p cfg mode s d)
    (ready : s.Connected sample) (head : s.transfers.closing = place :: rest) :
    ∃ calls e t, Follow p cfg mode calls s d ∧ s.plan sample = .ok (.close e place (.ok t)) ∧
      d.Has place ∧ t.transfers = {s.transfers with closing := rest} ∧
      Follow p cfg mode calls t (d.close place) ∧ t.pending = s.pending ∧
      (d.close place).finish.held = [] ∧
      (d.close place).finish.closed.Perm (d.close place).made ∧
      (d.close place).finish.closed.Nodup := by
  obtain ⟨calls,prior⟩ := run.follow
  obtain ⟨e,t,_,plan,transfers,advance,batch,_⟩ := ready.close head
  have fresh : t.pending.Valid := batch.symm ▸ prior.sound.2.2
  have delta : SinkDelta s sample none (.close e place (.ok t)) t := by
    apply SinkDelta.retained
    rw [transfers]
    exact .refl _
  have next : Follow p cfg mode calls t (d.close place) := by
    have view : t.readerView = s.readerView := by rw [State.readerView,transfers]; rfl
    simpa using Follow.step prior sample plan (.close ..) advance fresh delta (.retained batch view)
  exact ⟨calls,e,t,prior,plan,run.sound.1 sample _ plan,transfers,next,batch,
    next.sound.1.cleanup_prefix.2⟩



/-! ## Projecting a callback onto the incoming pipe -/

/-- Only submitting a completed paste consumes its result. -/
def Reading.afterCall (r : Reading lim) : Call μ ρ → Reading lim
  | .pasted _ => .idle
  | _ => r

/-- When a backend drops its reader, only a pending request or a
flowing transfer still owns a pipe requiring disposal. -/
def Reading.abandoned (r : Reading lim) (closing : List Place) : List Place :=
  match r with
  | .asked key | .flowing key _ => closing ++ [.pipe key]
  | .idle | .ended _ => closing

/-- The installed read before any new request in this callback. -/
def Reading.installed (r : Reading lim) (op : Call μ ρ) (absent : Bool) : Reading lim :=
  if absent then .idle else r.afterCall op

private theorem staged_reader {u v : State σ μ ε ρ τ δ lim}
    (view : u.readerView = s.readerView)
    (closed : u.transfers.closing = s.transfers.closing)
    (stage : u.Staged op t.current v) :
    v.transfers.lastPipe = s.transfers.lastPipe ∧
    v.transfers.reading = s.transfers.reading.afterCall op ∧
    v.transfers.closing = s.transfers.closing := by
  obtain ⟨last,read⟩ := Prod.mk.inj view
  unfold State.Staged at stage
  subst v
  cases op <;> first | exact ⟨last,read,closed⟩ | exact ⟨last,rfl,closed⟩

private theorem abandon_reader (x : Transfers lim) (absent : Bool) :
    let y := if absent then x.abandon else x
    y.lastPipe = x.lastPipe ∧ y.reading = (if absent then .idle else x.reading) ∧
    y.closing = (if absent then x.reading.abandoned x.closing else x.closing) := by
  cases absent
  · exact ⟨rfl,rfl,rfl⟩
  cases read : x.reading <;> simp [Transfers.abandon,Reading.abandoned,read]

/-- Exact reader effects of the call recorded on a loop edge. A
replacement has a strictly fresh key and the corresponding request
offset in the new batch. Losing a pending reader schedules its closure.
A completed reader has already relinquished that pipe. -/
theorem ReadDelta.installed (change : ReadDelta s (some op) a t) :
    ReadSource s.transfers.reading op ∧
    op.invoke s.program = .ok t.current ∧
    let r := s.transfers.reading
    let absent := t.program.reader.isNone
    t.transfers.closing = (if absent then (r.afterCall op).abandoned s.transfers.closing
      else s.transfers.closing) ∧
    ((t.program.session.operations.toList.filterMap receiveOffset = [] ∧
      t.transfers.lastPipe = s.transfers.lastPipe ∧
      t.transfers.reading = r.installed op absent) ∨
    (∃ offset, t.program.session.operations.toList.filterMap receiveOffset = [offset] ∧
      (offset,s.transfers.lastPipe+1) ∈ t.pending.marks ∧
      r.installed op absent = .idle ∧
      t.transfers.lastPipe = s.transfers.lastPipe + 1 ∧
      t.transfers.lastPipe.toNat = s.transfers.lastPipe.toNat + 1 ∧
      t.transfers.reading = .asked t.transfers.lastPipe)) := by
  cases change with
  | @invoke _ _ u _ pair view closed source actual =>
    obtain ⟨call,⟨v,stage,_,post⟩,_⟩ := actual.success
    have program : u.program = s.program := congrArg Prod.fst pair
    rw [program] at call
    refine ⟨source,call,?_⟩
    obtain ⟨last,read,closing⟩ := staged_reader view closed stage
    let base := if t.program.reader.isNone then v.transfers.abandon else v.transfers
    have prep : t.Prepared base := post.prepared
    have same : base.lastPipe = s.transfers.lastPipe ∧
        base.reading = s.transfers.reading.installed op t.program.reader.isNone ∧
        base.closing = (if t.program.reader.isNone then
          (s.transfers.reading.afterCall op).abandoned s.transfers.closing else s.transfers.closing) := by
      obtain ⟨key,r,c⟩ := abandon_reader v.transfers t.program.reader.isNone
      exact ⟨key.trans last,by rw [read] at r; exact r,by rw [read,closing] at c; exact c⟩
    rcases Assembly.pipes prep.2.2.2 with ⟨ops,_,eq⟩ | ⟨offset,ops,_,mark,idle,fresh,eq⟩
    · rw [eq]
      exact ⟨same.2.2,.inl ⟨ops,same.1,same.2.1⟩⟩
    · rw [eq,← same.1]
      exact ⟨same.2.2,.inr ⟨offset,ops,mark,same.2.1.symm.trans idle,rfl,fresh,rfl⟩⟩



/-- Resolve the reply retained in a read edge, including partial reads,
no progress, EOF, rejection and expiration. The key counter survives
even if the pipe itself must be closed. -/
theorem ReadDelta.reply {e : δ} {cap resume answer clock}
    (ok : s.plan sample = .ok (.pipeRead e key cap resume))
    (reply : resume answer clock = .ok t) :
    ∃ data, s.transfers.reading = .flowing key data ∧
      t.transfers.lastPipe = s.transfers.lastPipe ∧ t.pending = s.pending ∧
      max s.time sample ≤ t.time ∧ clock ≤ t.time ∧
      match data.step t.time (Transfers.event answer) with
      | .more next => t.transfers.reading = .flowing key next ∧ t.transfers.closing = s.transfers.closing
      | .done text => t.transfers.reading = .ended (.ok text) ∧ t.transfers.closing = s.transfers.closing ++ [.pipe key]
      | .refused why => t.transfers.reading = .ended (.error why) ∧ t.transfers.closing = s.transfers.closing ++ [.pipe key] := by
  obtain ⟨data,read,all⟩ := plan_bears ((s.plan_max sample).trans ok)
  obtain ⟨u,time,run,first,second,calm,_,own⟩ := all answer clock
  cases Except.ok.inj (run.symm.trans reply)
  obtain ⟨_,pend,stamp⟩ := Advance.counted calm
  have last := congrArg (fun x => x.transfers.lastPipe) calm
  exact ⟨data,read,last,pend,by rw [stamp]; exact ⟨first,second,own⟩⟩

end LeanGtk.Wayland.Loop
