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

/-- One successful answer on a linked prefix. Installation contributes
exactly one call. Transport and task bookkeeping preserve the installed
pair, and leave the remaining bytes valid for the next action. -/
theorem Linked.follow (prior : Linked p cfg mode calls s) (valid : s.pending.Valid)
    (ok : s.plan sample = .ok a) (answer : d.Gives a (.ok t) desk) :
    ∃ tag, Advance s tag t ∧ t.pending.Valid ∧ SinkDelta s sample tag a t := by
  have project := plan_projection ok answer
  cases project with
  | quiet pair batch kept =>
    exact ⟨none,.keep pair,batch.symm ▸ valid,.retained kept⟩
  | sent _ pair same range =>
    exact ⟨none,.keep pair,(range valid).valid,.retained (by rw [same]; exact .refl _)⟩
  | opened sent pair batch selected key added =>
    exact ⟨none,.keep pair,batch.symm ▸ valid,.opened sent selected key added⟩
  | @wrote _ _ _ _ _ _ _ reply clock sent =>
    obtain ⟨o,u,found,data,offset,len,_,⟨grant,has,live⟩,run,adv,batch,_,_,_,others,changed⟩ :=
      plan_write ok reply clock
    cases Except.ok.inj (run.symm.trans sent)
    refine ⟨none,adv,batch.symm ▸ valid,.write sent found has live data offset len others ?_⟩
    rcases changed with ⟨next,count,kept,_,ack,_,rest⟩ | ⟨gone,_⟩
    · exact .inr ⟨next,count,ack,kept,rest⟩
    · exact .inl gone
  | @invoke _ tag _ u same writes actual =>
    have staged : Linked p cfg mode calls u := by unfold Linked; rw [same]; exact prior
    obtain ⟨_,fresh,kept,_⟩ := staged.callback_transport actual
    exact ⟨some tag,(actual.advance rfl).before same,fresh,
      .retained (by rw [kept,writes]; exact .refl _)⟩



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
      (advance : Advance s tag t) (valid : t.pending.Valid) (delta : SinkDelta s sample tag a t) :
      Follow p cfg mode (calls ++ tag.toList) t desk

/-- Every projected prefix is an actual run from loop startup and has a
backend execution on this connection with the same current output. -/
theorem Follow.sound (run : Follow p cfg mode calls s d) :
    History p cfg mode s d ∧ Linked p cfg mode calls s ∧ s.pending.Valid := by
  induction run with
  | start ok =>
    obtain ⟨launch,_,_,prepared,_⟩ := loop_start_history ok
    exact ⟨.start ok,launch,prepared.2.2.1⟩
  | step _ sample ok answer advance valid _ ih =>
    exact ⟨.step ih.1 sample ok answer,ih.2.1.advance advance,valid⟩

/-- Extension works for every next successful answer, including a reply
that immediately exposes another task or another pending descriptor. -/
theorem Follow.extend (run : Follow p cfg mode calls s d)
    (ok : s.plan sample = .ok a) (answer : d.Gives a (.ok t) desk) :
    ∃ tag, Advance s tag t ∧ SinkDelta s sample tag a t ∧
      Follow p cfg mode (calls ++ tag.toList) t desk := by
  obtain ⟨_,prior,valid⟩ := run.sound
  obtain ⟨tag,advance,fresh,delta⟩ := prior.follow valid ok answer
  exact ⟨tag,advance,delta,.step run sample ok answer advance fresh delta⟩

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
  cases plan_projection ok answer with
  | rejected reason => exact .inl reason
  | @invoke _ op _ u same kept actual =>
    have prior : Linked p cfg mode calls u := by unfold Linked; rw [same]; exact run.sound.2.1
    have program : u.program = s.program := congrArg Prod.fst same
    refine .inr ⟨u,op,same,kept,actual,?_⟩
    rw [← program]
    exact prior.failed actual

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


end LeanGtk.Wayland.Loop
