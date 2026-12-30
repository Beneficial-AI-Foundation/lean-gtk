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
theorem loop_start_history {asks : ε → Bool} {held : Bool} (ok : start p cfg mode asks held = .ok s) :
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
    rw [staged.transfers]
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
  /-- A selection request is left out of the batch. The read, if there is one, keeps its place. -/
  | cut {t : State σ μ ε ρ τ δ lim} {c : Backend.SelectionClaim} (seen : c ∈ s.program.claims)
      (batch : s.pending.cut c.frame.start c.frame.stop = .ok t.pending) (view : t.readerView = s.readerView) :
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
  | cut seen pair batch kept view =>
    exact ⟨none,.keep pair,(Batch.cut_exact batch).2.2.2.2.2.2.2.2 valid,
      .retained (by rw [kept]; exact .refl _),.cut seen batch view⟩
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
  | start {s : State σ μ ε ρ τ δ lim} {asks : ε → Bool} {held : Bool} :
      start p cfg mode asks held = .ok s → Follow p cfg mode [] s {}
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

private theorem no_writes {asks : ε → Bool} {held : Bool} (ok : start p cfg mode asks held = .ok s) : s.transfers.writes.entries = [] := by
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
            t.program.refused = reader.told why :: c.refused ∧ t.current.2.outputs = #[] ∧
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
  rw [stage.transfers]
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


/-! ## The active FIFO head from installation to completion -/

open Backend.History (Tracked pendingReaders)

variable {reader : Transfer.Reader μ lim} {tag : Option (Call μ ρ)}

/-- The last allocated key remains the identity of an ended read, even
after closing its descriptor and clearing the driver's read buffer. -/
def Reading.owns (key : UInt64) : Reading lim → Prop
  | .idle => False
  | .asked k | .flowing k _ => k = key
  | .ended _ => True

/-- At one installed prefix, the pipe and the exact FIFO head agree. -/
def State.ReadingFor (s : State σ μ ε ρ τ δ lim) (key : UInt64)
    (reader : Transfer.Reader μ lim) : Prop :=
  s.program.reader = some reader ∧ s.transfers.lastPipe = key ∧ s.transfers.reading.owns key

/-- A connected path starts on the fresh descriptor operation, with
receipt provenance at that exact call. Each subsequent edge preserves
the same head without consuming it, even when another equal request
is waiting. All edges retain the concrete action and response. -/
inductive ReadPath (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (key : UInt64) (reader : Transfer.Reader μ lim) :
    List (Call μ ρ) → State σ μ ε ρ τ δ lim → Desk → Prop where
  | opened {calls : List (Call μ ρ)} {s t : State σ μ ε ρ τ δ lim} {d desk : Desk}
      {sample : Instant} {a : Planned σ μ ε ρ τ δ lim} {op : Call μ ρ} {offset : Nat}
      (prior : Follow p cfg mode calls s d) (ok : s.plan sample = .ok a)
      (answer : d.Gives a (.ok t) desk) (change : ReadDelta s (some op) a t)
      (empty : op.priorReader s.program = none)
      (one : t.program.session.receives = [offset]) (mark : (offset,key) ∈ t.pending.marks)
      (fresh : key.toNat = s.transfers.lastPipe.toNat + 1)
      (asked : t.transfers.reading = .asked key)
      (active : t.ReadingFor key reader)
      (origin : Tracked p {cfg.backend with clipboard := true} mode 0 reader (calls ++ [op]) t.current []) :
      ReadPath p cfg mode key reader (calls ++ [op]) t desk
  | kept {calls : List (Call μ ρ)} {s t : State σ μ ε ρ τ δ lim} {d desk : Desk}
      {sample : Instant} {a : Planned σ μ ε ρ τ δ lim} {tag : Option (Call μ ρ)}
      (prior : ReadPath p cfg mode key reader calls s d) (ok : s.plan sample = .ok a)
      (answer : d.Gives a (.ok t) desk) (advance : Advance s tag t) (change : ReadDelta s tag a t)
      (same : ∀ op, tag = some op → op.priorReader s.program = some reader)
      (active : t.ReadingFor key reader) :
      ReadPath p cfg mode key reader (calls ++ tag.toList) t desk

/-- A path fixes the present reader and last allocated key. -/
theorem ReadPath.current (path : ReadPath p cfg mode key reader calls s d) :
    s.ReadingFor key reader := by
  cases path <;> assumption

private theorem at_head (run : Follow p cfg mode calls s d) (live : s.program.reader = some reader) :
    Tracked p {cfg.backend with clipboard := true} mode 0 reader calls s.current [] := by
  have exec : Execution p {cfg.backend with clipboard := true} mode 0 calls
      (.ok (s.program,s.current.2)) := run.sound.2.1
  have head : pendingReaders s.program = [] ++ reader :: s.program.waiting.readers :=
    by simp [pendingReaders,live]
  exact exec.reader_position head

private theorem read_start {asks : ε → Bool} {held : Bool} (ok : start p cfg mode asks held = .ok s) :
    s.program.reader = none ∧ s.transfers.reading = .idle := by
  obtain ⟨boot,prepared,_⟩ := start_exact ok
  have none_ : s.program.session.receives = [] :=
    Backend.History.start_receives (s := s.program) (out := s.current.2) boot
  constructor
  · cases active : s.program.reader with
    | none => rfl
    | some reader =>
      obtain ⟨_,_,_,_,_,_,_,_,_,impossible,_⟩ := (at_head (.start ok) active).request
      simp at impossible
  · rcases Assembly.pipes prepared.2.2.2 with ⟨_,_,same⟩ | ⟨offset,one,_⟩
    · rw [same]
    · have eq : s.program.session.receives = [offset] := one
      rw [none_] at eq
      contradiction



private theorem moving (ok : s.plan sample = .ok a) (change : ReadDelta s none a t) :
    t.transfers.lastPipe = s.transfers.lastPipe ∧
    (s.transfers.reading = .idle → t.transfers.reading = .idle) ∧
    ∀ k, s.transfers.reading.owns k → t.transfers.reading.owns k := by
  cases change with
  | retained _ view =>
    obtain ⟨last,read⟩ := Prod.mk.inj view
    rw [read]
    exact ⟨last,id,fun _ => id⟩
  | cut _ _ view =>
    obtain ⟨last,read⟩ := Prod.mk.inj view
    rw [read]
    exact ⟨last,id,fun _ => id⟩
  | expire _ view =>
    obtain ⟨last,read⟩ := Prod.mk.inj view
    rw [read]
    refine ⟨last,by intro idle; rw [idle]; rfl,?_⟩
    intro k
    cases s.transfers.reading with
    | flowing _ data => cases late : data.expired t.time <;> simp [Reading.expire,late,Reading.owns]
    | _ => exact id
  | @sent _ seg _ _ _ _ _ _ view =>
    obtain ⟨last,read⟩ := Prod.mk.inj view
    rw [read]
    refine ⟨last,?_,?_⟩
    · intro idle
      rw [idle]
      simp [Reading.sent]
    · intro k
      unfold Reading.sent
      split
      · exact id
      cases s.transfers.reading with
      | asked own =>
        by_cases equal : seg.key = own <;> simp [equal,Reading.owns]
      | _ => exact id
  | read reply =>
    obtain ⟨data,flow,last,_,_,_,result⟩ := ReadDelta.reply ok reply
    refine ⟨last,by rw [flow]; nofun,?_⟩
    intro k
    rw [flow]
    split at result <;> rw [result.1] <;> simp [Reading.owns]

/-- Both sides are idle, or the active pipe has an initialized path from
its receive operation with the same reader. -/
def AlignedRead (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (calls : List (Call μ ρ)) (s : State σ μ ε ρ τ δ lim) (d : Desk) : Prop :=
  (s.program.reader = none ∧ s.transfers.reading = .idle) ∨
  ∃ key reader, ReadPath p cfg mode key reader calls s d

private theorem kept_read (prior : AlignedRead p cfg mode calls s d)
    (ok : s.plan sample = .ok a) (answer : d.Gives a (.ok t) desk)
    (advance : Advance s none t) (change : ReadDelta s none a t) :
    AlignedRead p cfg mode calls t desk := by
  obtain ⟨last,idle,move⟩ := moving ok change
  have same : t.program = s.program := by
    cases advance with
    | keep eq => exact congrArg Prod.fst eq
  rcases prior with ⟨empty,quiet⟩ | ⟨k,r,path⟩
  · exact .inl ⟨same ▸ empty,idle quiet⟩
  obtain ⟨held,key,own⟩ := path.current
  have active : t.ReadingFor k r := ⟨same ▸ held,last.trans key,move k own⟩
  exact .inr ⟨k,r,by simpa using ReadPath.kept path ok answer advance change (by simp) active⟩

private theorem active_read (prior : AlignedRead p cfg mode calls s d)
    (held : s.program.reader = some reader) :
    ∃ k, ReadPath p cfg mode k reader calls s d := by
  rcases prior with ⟨none_,_⟩ | ⟨k,r,path⟩
  · rw [none_] at held; contradiction
  cases Option.some.inj (path.current.1.symm.trans held)
  exact ⟨k,path⟩



private theorem prior_head (live : op.priorReader s.program = some reader) :
    s.program.reader = some reader ∧
    s.transfers.reading.afterCall op = s.transfers.reading := by
  cases op <;> first | exact ⟨live,rfl⟩ | contradiction

private theorem callback_read (prior : AlignedRead p cfg mode calls s d)
    (prev : Follow p cfg mode calls s d) (next : Follow p cfg mode (calls ++ [op]) t desk)
    (ok : s.plan sample = .ok a) (answer : d.Gives a (.ok t) desk)
    (advance : Advance s (some op) t) (change : ReadDelta s (some op) a t) :
    AlignedRead p cfg mode (calls ++ [op]) t desk := by
  obtain ⟨_,call,_,outcome⟩ := change.installed
  rcases outcome with ⟨empty,last,read⟩ | ⟨offset,one,mark,_,key,fresh,asked⟩
  · have no : t.program.session.receives = [] := empty
    cases active : t.program.reader with
    | none =>
      refine .inl ⟨active,?_⟩
      simp [read,active,Reading.installed]
    | some r =>
      cases before : op.priorReader s.program with
      | none =>
        obtain ⟨offset,built⟩ := Call.opened (t := t.program) (out := t.current.2) call before active
        rw [no] at built
        contradiction
      | some old =>
        obtain ⟨held,unchanged⟩ := prior_head before
        obtain ⟨k,path⟩ := active_read prior held
        rcases (Call.preserved (t := t.program) (out := t.current.2) call before).2 with same | ⟨bad,_⟩
        · have view : t.transfers.reading = s.transfers.reading := by
            simp [read,Reading.installed,active,unchanged]
          have tracked : t.ReadingFor k old :=
            ⟨same,last.trans path.current.2.1,by rw [view]; exact path.current.2.2⟩
          exact .inr ⟨k,old,.kept path ok answer advance change (by intro op eq; cases eq; exact before) tracked⟩
        · rw [active] at bad
          contradiction
  · have received : t.program.session.receives = [offset] := one
    have mem : offset ∈ t.program.session.receives := by simp [received]
    obtain ⟨empty,_,r,active,_⟩ := Call.fresh (t := t.program) (out := t.current.2) call mem
    have exec : Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op])
        (.ok (t.program,t.current.2)) := next.sound.2.1
    obtain ⟨_,_,_,actual,_,_,_,_,_,same,tracked⟩ := exec.receive_head mem
    cases Option.some.inj (same.symm.trans active)
    rw [← key] at mark
    exact .inr ⟨_,_,.opened prev ok answer change empty received mark fresh asked
      ⟨same,rfl,by rw [asked]; exact rfl⟩ tracked⟩

private theorem Follow.aligned_read (run : Follow p cfg mode calls s d) :
    AlignedRead p cfg mode calls s d := by
  induction run with
  | start ok => exact .inl (read_start ok)
  | @step calls s t d desk a tag prior sample ok answer advance valid delta read ih =>
    cases tag with
    | none => simpa using kept_read ih ok answer advance read
    | some op =>
      exact callback_read ih prior (.step prior sample ok answer advance valid delta read)
        ok answer advance read



/-- Every non-idle phase has one actual active reader and the
installation path for this pipe. FIFO position zero is tracked through
the current callback, including during backpressure and after EOF. -/
theorem Follow.read_path (run : Follow p cfg mode calls s d)
    (busy : s.transfers.reading ≠ .idle) :
    ∃ reader, s.program.reader = some reader ∧
      ReadPath p cfg mode s.transfers.lastPipe reader calls s d ∧
      Tracked p {cfg.backend with clipboard := true} mode 0 reader calls s.current [] := by
  rcases run.aligned_read with ⟨_,idle⟩ | ⟨k,r,path⟩
  · contradiction
  exact ⟨r,path.current.1,by rw [path.current.2.1]; exact path,at_head run path.current.1⟩

/-- Conversely every installed head is attached to a real read. -/
theorem Follow.reader_path (run : Follow p cfg mode calls s d)
    (active : s.program.reader = some reader) :
    ReadPath p cfg mode s.transfers.lastPipe reader calls s d ∧ s.transfers.reading ≠ .idle := by
  obtain ⟨k,path⟩ := active_read run.aligned_read active
  obtain ⟨_,last,own⟩ := path.current
  rw [last]
  exact ⟨path,by intro idle; rw [idle] at own; exact own⟩

/-- The head at acquisition is the original tracked request. The
intervening calls do not contain a paste, so even equal consecutive
tickets cannot replace the original before its completion. -/
theorem ReadPath.origin (path : ReadPath p cfg mode key reader calls s d) :
    ∃ earlier op later, ∃ u v : State σ μ ε ρ τ δ lim, ∃ desk dest sample a offset,
      calls = earlier ++ [op] ++ later ∧
      (∀ result, Call.pasted result ∉ later) ∧ Follow p cfg mode earlier u desk ∧
      u.plan sample = .ok a ∧ desk.Gives a (.ok v) dest ∧ ReadDelta u (some op) a v ∧
      op.priorReader u.program = none ∧ v.program.session.receives = [offset] ∧
      (offset,key) ∈ v.pending.marks ∧ key.toNat = u.transfers.lastPipe.toNat + 1 ∧
      v.transfers.reading = .asked key ∧ v.program.reader = some reader ∧
      Tracked p {cfg.backend with clipboard := true} mode 0 reader (earlier ++ [op]) v.current [] := by
  induction path with
  | opened prior ok answer change empty one mark fresh asked active origin =>
    exact ⟨_,_,[],_,_,_,_,_,_,_,by simp,by simp,prior,ok,answer,change,empty,one,mark,fresh,asked,
      active.1,origin⟩
  | @kept priorCalls u v before after now action tag path ok answer advance change same active ih =>
    obtain ⟨earlier,op,later,x,y,desk,dest,sample,a,offset,eq,clean,rest⟩ := ih
    refine ⟨earlier,op,later ++ tag.toList,x,y,desk,dest,sample,a,offset,by rw [eq,List.append_assoc],?_,rest⟩
    intro result h
    rcases List.mem_append.mp h with mem | mem
    · exact clean result mem
    · have bad := same (.pasted result) (by simpa using mem)
      contradiction

/-- The successful send that transferred the writer for this pipe.
The response must acknowledge a positive, bounded range. -/
def PipeStart (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (τ δ : Type) (key : UInt64) (reader : Transfer.Reader μ lim) (calls : List (Call μ ρ)) : Prop :=
  ∃ earlier, ∃ u v : State σ μ ε ρ τ δ lim, ∃ d desk sample e seg resume n clock,
    earlier <+: calls ∧ ReadPath p cfg mode key reader earlier u d ∧
    u.transfers.reading = .asked key ∧ u.plan sample = .ok (.send e seg resume) ∧
    d.Gives (.send e seg resume : Planned σ μ ε ρ τ δ lim) (.ok v) desk ∧ resume n clock = .ok v ∧
    seg.key = key ∧ n ≠ 0 ∧ u.pending.Accepted v.pending seg n ∧
    v.transfers.reading = .flowing key (.start lim v.time)



private theorem callback_still (change : ReadDelta s (some op) a t)
    (prior : op.priorReader s.program = some reader) (active : t.program.reader = some reader) :
    t.transfers.reading = s.transfers.reading := by
  obtain ⟨_,call,_,outcome⟩ := change.installed
  have empty := (Call.preserved (t := t.program) (out := t.current.2) call prior).1
  rcases outcome with ⟨_,_,view⟩ | ⟨offset,one,_⟩
  · simp [view,Reading.installed,active,(prior_head prior).2]
  · have eq : t.program.session.receives = [offset] := one
    rw [empty] at eq
    contradiction

/-- A flowing or ended transfer always has an earlier successful writer
handoff on its own path. An unrelated send or a blocked socket cannot
manufacture that transition. -/
theorem ReadPath.started (path : ReadPath p cfg mode key reader calls s d)
    (sent : s.transfers.reading ≠ .asked key) :
    PipeStart p cfg mode τ δ key reader calls := by
  induction path with
  | opened _ _ _ _ _ _ _ _ asked _ _ => contradiction
  | @kept calls u v before after now action tag path ok answer advance change same active ih =>
    by_cases asked : u.transfers.reading = .asked key
    · cases tag with
      | some op =>
        rw [callback_still change (same op rfl) active.1,asked] at sent
        contradiction
      | none =>
        cases change with
        | retained _ view =>
          exact absurd ((Prod.mk.inj view).2.trans asked) sent
        | cut _ _ view =>
          exact absurd ((Prod.mk.inj view).2.trans asked) sent
        | expire _ view =>
          exact absurd (by rw [(Prod.mk.inj view).2,asked]; rfl) sent
        | read reply =>
          obtain ⟨_,flow,_⟩ := ReadDelta.reply ok reply
          rw [asked] at flow
          contradiction
        | @sent e seg resume n clock _ reply accepted view =>
          have moved := (Prod.mk.inj view).2
          rw [asked] at moved
          by_cases zero : n = 0
          · simp [Reading.sent,zero] at moved
            contradiction
          by_cases matchKey : seg.key = key
          · simp [Reading.sent,zero,matchKey] at moved
            exact ⟨calls,u,v,before,after,now,e,seg,resume,n,clock,List.prefix_append ..,
              path,asked,ok,answer,reply,matchKey,zero,accepted,moved⟩
          · simp [Reading.sent,zero,matchKey] at moved
            contradiction
    · obtain ⟨earlier,x,y,b,c,m,e,seg,resume,n,clock,sub,rest⟩ := ih asked
      exact ⟨earlier,x,y,b,c,m,e,seg,resume,n,clock,sub.trans (List.prefix_append ..),rest⟩



/-- An actual scheduled read belongs to the acquired key and the
same tracked head through a positive socket handoff. -/
theorem History.read_owner {e : δ} {cap resume} (run : History p cfg mode s d)
    (ok : s.plan sample = .ok (.pipeRead e key cap resume)) :
    ∃ calls reader data, Follow p cfg mode calls s d ∧
      d.pipe = some (key,false) ∧ s.transfers.reading = .flowing key data ∧
      s.program.reader = some reader ∧ ReadPath p cfg mode key reader calls s d ∧
      PipeStart p cfg mode τ δ key reader calls ∧
      Tracked p {cfg.backend with clipboard := true} mode 0 reader calls s.current [] := by
  obtain ⟨calls,prior⟩ := run.follow
  obtain ⟨data,flow,_⟩ := plan_bears ok
  obtain ⟨r,active,path,tracked⟩ := prior.read_path (by rw [flow]; nofun)
  have own := path.current.2.2
  rw [flow] at own
  have keyEq : key = s.transfers.lastPipe := own
  rw [← keyEq] at path
  exact ⟨calls,r,data,prior,run.pipe_reader ok,flow,active,path,path.started (by rw [flow]; nofun),tracked⟩

/-- When there was a reader before the call, either this is exactly
its completion, the active occurrence survives, or service has become
unavailable. Only completion can immediately replace a reader. -/
theorem ReadDelta.retirement (change : ReadDelta s (some op) a t)
    (active : s.program.reader = some reader) :
    (∃ result, op = .pasted result ∧ s.transfers.reading = .ended result ∧
      ((t.program.reader = none ∧ t.transfers.reading = .idle ∧
        t.transfers.lastPipe = s.transfers.lastPipe) ∨
       ∃ next offset, t.program.reader = some next ∧ t.program.session.receives = [offset] ∧
         (offset,t.transfers.lastPipe) ∈ t.pending.marks ∧
         t.transfers.lastPipe.toNat = s.transfers.lastPipe.toNat + 1 ∧
         t.transfers.reading = .asked t.transfers.lastPipe)) ∨
    (op.priorReader s.program = some reader ∧ t.program.session.receives = [] ∧
      t.transfers.lastPipe = s.transfers.lastPipe ∧
      ((t.program.reader = some reader ∧ t.transfers.reading = s.transfers.reading) ∨
       (t.program.reader = none ∧ t.transfers.reading = .idle ∧
         t.transfers.closing = s.transfers.reading.abandoned s.transfers.closing ∧
         ∃ staged rt host u, staged.reader = some reader ∧
           Backend.History.Served staged rt host u t.program t.current.2 ∧
           ¬Backend.History.Available staged rt))) := by
  obtain ⟨source,call,closing,outcome⟩ := change.installed
  by_cases prior : op.priorReader s.program = some reader
  · obtain ⟨empty,stay⟩ := Call.preserved (t := t.program) (out := t.current.2) call prior
    rcases outcome with ⟨_,last,read⟩ | ⟨offset,one,_⟩
    · refine .inr ⟨prior,empty,last,?_⟩
      rcases stay with same | ⟨gone,why⟩
      · exact .inl ⟨same,callback_still change prior same⟩
      · refine .inr ⟨gone,by simp [read,Reading.installed,gone],?_,why⟩
        simpa [gone,(prior_head prior).2] using closing
    · have impossible : t.program.session.receives = [offset] := one
      rw [empty] at impossible
      contradiction
  have pasted : ∃ result, op = .pasted result := by
    cases op <;> first | exact ⟨_,rfl⟩ | exact absurd active prior
  obtain ⟨result,rfl⟩ := pasted
  refine .inl ⟨result,rfl,source,?_⟩
  rcases outcome with ⟨empty,last,read⟩ | ⟨offset,one,mark,_,key,fresh,asked⟩
  · cases live : t.program.reader with
    | none => exact .inl ⟨rfl,by simp [read,Reading.installed,live],last⟩
    | some next =>
      obtain ⟨offset,eq⟩ := Call.opened (t := t.program) (out := t.current.2) call rfl live
      have bad : t.program.session.receives = [] := empty
      rw [bad] at eq
      contradiction
  · have received : t.program.session.receives = [offset] := one
    obtain ⟨_,_,next,live,_⟩ := Call.fresh (t := t.program) (out := t.current.2) call
      (offset := offset) (by simp [received])
    rw [← key] at mark
    exact .inr ⟨next,offset,live,received,mark,fresh,asked⟩



/-- A finished transfer has exactly the active reader at its origin,
including on decode or installation failure. The successful callback
retires that occurrence. Use `ReadDelta.retirement` on its recorded
edge to recover the next fresh key, if any. -/
theorem History.paste_path {result : Result ByteArray} (run : History p cfg mode s d)
    (ready : s.PasteReady sample result) :
    ∃ calls reader, Follow p cfg mode calls s d ∧ s.transfers.reading = .ended result ∧
      s.program.reader = some reader ∧ ReadPath p cfg mode s.transfers.lastPipe reader calls s d ∧
      PipeStart p cfg mode τ δ s.transfers.lastPipe reader calls ∧
      Tracked p {cfg.backend with clipboard := true} mode 0 reader calls s.current [] ∧
      s.plan sample = .ok (.advance ((s.sampled sample).paste result)) ∧
      match (s.sampled sample).paste result with
      | .ok t =>
        ReadDelta s (some (.pasted result)) (.advance (.ok t)) t ∧
        Backend.pasted s.program result = .ok t.current ∧
        t.transfers.writes = s.transfers.writes ∧
        Follow p cfg mode (calls ++ [.pasted result]) t d ∧
        ∃ rt, s.program.runtime = some rt ∧
          ((∃ why, Backend.History.BadReply lim result why ∧
            let c := Backend.History.service (Backend.History.released s.program) rt s.program.session.clear []
            t.program.reader = c.reader ∧ t.program.waiting = c.waiting ∧
            t.program.refused = reader.told why :: c.refused ∧ t.current.2.outputs = #[] ∧
            t.program.runtime = s.program.runtime) ∨
          ∃ bytes payload u, result = .ok bytes ∧ Clipboard.decode lim bytes = .ok payload ∧
            bytes.size ≤ lim.clipboard ∧ Utf8.validate bytes = true ∧ Utf8.encode payload.text = bytes ∧
            let pair := s.program.turn rt (Backend.reply reader payload)
            Backend.History.Served (Backend.History.released s.program) pair.1 pair.2 u t.program t.current.2)
      | .error why =>
        (Backend.pasted s.program result = .error why ∧
          Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [.pasted result]) (.error why)) ∨
        ∃ pair staged, Backend.pasted s.program result = .ok pair ∧
          (s.sampled sample).Staged (.pasted result) pair staged ∧ staged.install pair = .error why ∧
          Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [.pasted result]) (.ok pair) := by
  obtain ⟨calls,prior,ended,plan,outcome⟩ := run.paste_completion ready
  obtain ⟨reader,active,path,tracked⟩ := prior.read_path (by rw [ended]; nofun)
  refine ⟨calls,reader,prior,ended,active,path,path.started (by rw [ended]; nofun),tracked,plan,?_⟩
  cases eq : (s.sampled sample).paste result with
  | error => rw [eq] at outcome; exact outcome
  | ok t =>
    rw [eq] at outcome
    obtain ⟨call,kept,next,answer⟩ := outcome
    have actual : Callback (s.sampled sample) (.pasted result) (.ok t) := eq ▸ Callback.paste result
    refine ⟨.invoke (u := s.sampled sample) rfl rfl rfl ended actual,call,kept,next,?_⟩
    rcases answer with ⟨empty,_⟩ | ⟨r,rt,head,_,runtime,reply⟩
    · rw [active] at empty; contradiction
    cases Option.some.inj (head.symm.trans active)
    exact ⟨rt,runtime,reply⟩



/-- Both endpoints of every installed scheduler edge have a consistent
reader. The operation and the read delta come from the actual response.
For callback edges `ReadDelta.retirement` distinguishes retention,
replacement and abandonment. Even when installation fails the attempted
operation and result belong to this exact prefix. -/
theorem History.read_step {result : Result (State σ μ ε ρ τ δ lim)}
    (run : History p cfg mode s d) (ok : s.plan sample = .ok a)
    (answer : d.Gives a result desk) :
    ∃ calls, Follow p cfg mode calls s d ∧ AlignedRead p cfg mode calls s d ∧
    match result with
    | .ok t => ∃ tag, Advance s tag t ∧ ReadDelta s tag a t ∧
        Follow p cfg mode (calls ++ tag.toList) t desk ∧
        AlignedRead p cfg mode (calls ++ tag.toList) t desk
    | .error why =>
      ResponseFault why ∨
      ∃ (u : State σ μ ε ρ τ δ lim) (op : Call μ ρ), u.current = s.current ∧
        u.readerView = s.readerView ∧ ReadSource s.transfers.reading op ∧ Callback u op (.error why) ∧
        ((op.invoke s.program = .error why ∧
          Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op]) (.error why)) ∨
        ∃ pair staged, op.invoke s.program = .ok pair ∧ u.Staged op pair staged ∧
          staged.install pair = .error why ∧
          Execution p {cfg.backend with clipboard := true} mode 0 (calls ++ [op]) (.ok pair)) := by
  obtain ⟨calls,prior⟩ := run.follow
  refine ⟨calls,prior,prior.aligned_read,?_⟩
  cases result with
  | ok t =>
    obtain ⟨tag,advance,_,delta,next⟩ := prior.transport ok answer
    exact ⟨tag,advance,delta,next,next.aligned_read⟩
  | error why =>
    rcases prior.read_failure ok answer with localFault | ⟨u,op,pair,_,same,_,source,actual,outcome⟩
    · exact .inl localFault
    · exact .inr ⟨u,op,pair,same,source,actual,outcome⟩

/-! ## The first byte of a selection request (review/PLAN.md §3c) -/

/-- The bytes of the batch are the display output of the last turn of the backend. If a range was left out,
it is the frame of a claim of that turn, and nothing else is missing. -/
def State.Laid (s : State σ μ ε ρ τ δ lim) : Prop :=
  match s.pending.omitted with
  | none => s.pending.data = s.current.2.display
  | some (start,stop) => ∃ c ∈ s.program.claims, start = c.frame.start ∧ stop = c.frame.stop ∧
      s.pending.data = DataDevice.without start stop s.current.2.display

private theorem kept_program (same : t.current = s.current) : t.program = s.program :=
  congrArg Prod.fst same

private theorem State.Laid.keep (h : s.Laid) (same : t.current = s.current)
    (whole : t.pending.omitted = s.pending.omitted) (bytes : t.pending.data = s.pending.data) : t.Laid := by
  unfold State.Laid at h ⊢
  rw [whole,bytes,same,kept_program same]
  exact h

private theorem Advance.current (h : Advance s none t) : t.current = s.current := by
  cases h with
  | keep eq => exact eq

private theorem invoked_whole {u : State σ μ ε ρ τ δ lim} (actual : Callback u op (.ok t)) :
    t.pending.omitted = none ∧ t.pending.data = t.current.2.display ∧ t.pending.cursor = 0 := by
  obtain ⟨_,⟨_,_,done,_⟩,_⟩ := actual.success
  exact State.install_whole done

/-- Every prefix of a run has its batch from the output that the backend has made last. -/
theorem Follow.laid (run : Follow p cfg mode calls s d) : s.Laid := by
  induction run with
  | start ok =>
    obtain ⟨whole,bytes,_⟩ := start_whole ok
    unfold State.Laid; rw [whole]; exact bytes
  | step _ sample ok _ advance _ _ read ih =>
    cases read with
    | retained batch _ => exact ih.keep advance.current (by rw [batch]) (by rw [batch])
    | expire batch _ => exact ih.keep advance.current (by rw [batch]) (by rw [batch])
    | sent _ accepted _ => exact ih.keep advance.current accepted.gap accepted.same
    | @read _ _ _ _ answer clock _ reply =>
      obtain ⟨_,_,_,again,_,batch,_⟩ := plan_read ok answer clock
      cases Except.ok.inj (again.symm.trans reply)
      exact ih.keep advance.current (by rw [batch]) (by rw [batch])
    | @cut _ c seen batch _ =>
      obtain ⟨before,after,_,_,_,bytes,_⟩ := Batch.cut_exact batch
      unfold State.Laid at ih ⊢
      rw [before] at ih
      have ih : _ = _ := ih
      rw [after]
      exact ⟨c,by rw [kept_program advance.current]; exact seen,rfl,rfl,by rw [bytes,ih,advance.current]⟩
    | invoke _ _ _ _ actual =>
      obtain ⟨whole,bytes,_⟩ := invoked_whole actual
      unfold State.Laid; rw [whole]; exact bytes

/-- The send that gave the compositor the first byte of the selection request of this claim. It was planned
in this run while the same output was being sent, at a time at which the approval of the copy still held, and
at least the first byte was taken. -/
def StartedRequest (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (calls : List (Call μ ρ)) (s : State σ μ ε ρ τ δ lim) (c : Backend.SelectionClaim) : Prop :=
  ∃ earlier, ∃ u v : State σ μ ε ρ τ δ lim, ∃ d desk sample e seg resume n clock,
    earlier <+: calls ∧ Follow p cfg mode earlier u d ∧ u.current = s.current ∧
    u.plan sample = .ok (.send e seg resume) ∧
    d.Gives (.send e seg resume : Planned σ μ ε ρ τ δ lim) (.ok v) desk ∧ resume n clock = .ok v ∧
    u.pending.Accepted v.pending seg n ∧ u.Opens seg c ∧ u.Approves c (max u.time sample) ∧
    c.frame.start < v.pending.cursor

private theorem StartedRequest.later {c : Backend.SelectionClaim} {more : List (Call μ ρ)}
    (h : StartedRequest p cfg mode calls s c) (same : t.current = s.current) :
    StartedRequest p cfg mode (calls ++ more) t c := by
  obtain ⟨earlier,u,v,d,desk,sample,e,seg,resume,n,clock,sub,run,eq,rest⟩ := h
  exact ⟨earlier,u,v,d,desk,sample,e,seg,resume,n,clock,sub.trans (List.prefix_append ..),run,
    eq.trans same.symm,rest⟩

/-- If a byte of the request has been sent, its first byte was sent with the approval. So the rest of the
frame, which goes out without another check, only completes a request that was allowed. -/
theorem Follow.request_started (run : Follow p cfg mode calls s d) {c : Backend.SelectionClaim}
    (seen : c ∈ s.program.claims) (whole : s.pending.omitted = none)
    (begun : c.frame.start < s.pending.cursor) : StartedRequest p cfg mode calls s c := by
  induction run with
  | start ok =>
    obtain ⟨_,_,zero⟩ := start_whole ok
    rw [zero] at begun; exact absurd begun (Nat.not_lt_zero _)
  | @step calls s t d desk a tag prior sample ok answer advance _ _ read ih =>
    have carried (same : t.current = s.current) (batch : t.pending = s.pending) :
        StartedRequest p cfg mode (calls ++ tag.toList) t c :=
      (ih (kept_program same ▸ seen) (batch ▸ whole) (batch ▸ begun)).later same
    cases read with
    | retained batch _ => exact carried advance.current batch
    | expire batch _ => exact carried advance.current batch
    | @read _ _ _ _ reply clock _ got =>
      obtain ⟨_,_,_,again,_,batch,_⟩ := plan_read ok reply clock
      cases Except.ok.inj (again.symm.trans got)
      exact carried advance.current batch
    | cut _ batch _ =>
      rw [(Batch.cut_exact batch).2.1] at whole
      cases whole
    | invoke _ _ _ _ actual =>
      rw [(invoked_whole actual).2.2] at begun
      exact absurd begun (Nat.not_lt_zero _)
    | @sent e seg resume n clock _ reply accepted _ =>
      have same := advance.current
      have mem : c ∈ s.program.claims := kept_program same ▸ seen
      have before : s.pending.omitted = none := accepted.gap.symm.trans whole
      by_cases already : c.frame.start < s.pending.cursor
      · exact (ih mem before already).later same
      have cursor : t.pending.cursor = s.pending.cursor + n.toNat := accepted.cursor
      have opens : s.Opens seg c :=
        ⟨before,mem,Nat.le_of_not_lt already,by have := accepted.bound; omega⟩
      exact ⟨calls,s,t,d,desk,sample,e,seg,resume,n,clock,List.prefix_append ..,prior,same.symm,ok,answer,
        reply,accepted,opens,(State.plan_send ok).2.2 c opens,begun⟩

/-- A send of an initialized run that contains the first byte of the request of a claim is planned only
while the approval of the original copy holds, at a time sampled for this attempt. If no byte is taken, the
batch is the same as before, so the next attempt is checked again. -/
theorem Follow.request_approved (run : Follow p cfg mode calls s d) {e : δ} {seg resume}
    (ok : s.plan sample = .ok (.send e seg resume)) {c : Backend.SelectionClaim} (opens : s.Opens seg c) :
    ∃ token epoch time, s.program.claimGrant c = some ⟨token,epoch + (time + lim.activationWindow)⟩ ∧
      max s.time sample ≤ epoch + (time + lim.activationWindow) ∧
      Backend.History.ClaimOrigin p {cfg.backend with clipboard := true} mode 0 calls s.program
        s.current.2 c := by
  have origin := Execution.selection_claim (t := s.program) (out := s.current.2) run.sound.2.1 opens.2.1
  obtain ⟨g,has,early⟩ := (State.plan_send ok).2.2 c opens
  have copy := origin
  obtain ⟨_,_,_,_,_,_,_,_,_,token,epoch,_,_,_,_,time,_,_,_,_,_,_,_,_,_,grant,_⟩ := origin
  rw [grant] at has
  cases has
  exact ⟨token,epoch,time,grant,early,copy⟩

/-- When an approval has ended, the request can be left out as long as no descriptor goes with a byte of
its frame. Then the run goes on with a valid batch of all the other frames. -/
theorem Follow.request_denied (run : Follow p cfg mode calls s d) {seg : Segment}
    (ready : s.SendReady sample seg) {c : Backend.SelectionClaim} (opens : s.Opens seg c)
    (no : ¬ s.Approves c (max s.time sample)) :
    ∃ next, s.plan sample = .ok (.advance next) ∧
      ((∃ t, next = .ok t ∧ s.Denied c t ∧ Follow p cfg mode calls t d ∧
          t.pending.omitted = some (c.frame.start,c.frame.stop) ∧ t.pending.cursor = s.pending.cursor ∧
          t.pending.data = DataDevice.without c.frame.start c.frame.stop s.current.2.display) ∨
        next = .error (.protocol "Wayland transport" "misplaced selection request") ∧
          ∃ m ∈ s.pending.marks, c.frame.start ≤ m.1 ∧ m.1 < c.frame.stop) := by
  obtain ⟨one,inside⟩ := Execution.claims_display (t := s.program) (out := s.current.2) run.sound.2.1
  obtain ⟨b,next,here,_,plan,outcome⟩ := ready.deny opens no
  have same : b = c := by
    have x := here.2.1
    have y := opens.2.1
    generalize s.program.claims = claims at one x y
    match claims,one with
    | [],_ => cases x
    | [z],_ => rw [List.mem_singleton.mp x,List.mem_singleton.mp y]
    | _ :: _ :: _,one => simp at one
  subst same
  have laid := run.laid
  unfold State.Laid at laid
  rw [opens.1] at laid
  have laid : s.pending.data = s.current.2.display := laid
  refine ⟨next,plan,?_⟩
  rcases outcome with ⟨t,rfl,denied⟩ | ⟨rfl,never⟩
  · obtain ⟨_,after,_,_,_,bytes,cursor,_⟩ := Batch.cut_exact denied.batch
    have view : t.readerView = s.readerView := by unfold State.readerView; rw [denied.transfers]
    have follow := Follow.step run sample plan (.advance _) (.keep denied.current)
      ((Batch.cut_exact denied.batch).2.2.2.2.2.2.2.2 run.sound.2.2)
      (.retained (by rw [denied.transfers]; exact .refl _)) (.cut opens.2.1 denied.batch view)
    exact .inl ⟨t,rfl,denied,by simpa using follow,after,cursor,by rw [bytes,laid]⟩
  · refine .inr ⟨rfl,?_⟩
    apply Classical.byContradiction
    intro free
    obtain ⟨_,_,_,_,_,_,_,_,_,here,_⟩ := inside b opens.2.1
    have bounds := here.bounds
    obtain ⟨x,made⟩ := Batch.cut_ok opens.1 opens.2.2.1 bounds.1 (laid ▸ bounds.2)
      fun m mem both => free ⟨m,mem,both⟩
    exact never x made

/-- The answer to a planned send only moves the cursor of the batch by the count. -/
theorem State.plan_resume {e : δ} {seg : Segment} {resume : UInt32 → Instant → Result (State σ μ ε ρ τ δ lim)}
    (ok : s.plan sample = .ok (.send e seg resume)) {n : UInt32} {clock : Instant}
    (reply : resume n clock = .ok t) (valid : s.pending.Valid) :
    t.current = s.current ∧ s.pending.Accepted t.pending seg n := by
  rw [(State.plan_send ok).2.1] at reply
  obtain ⟨moved,accepted,_⟩ := State.sent_exact (s := s.sampled sample) valid (State.plan_send ok).1 reply
  exact ⟨moved.current,accepted⟩

end LeanGtk.Wayland.Loop
