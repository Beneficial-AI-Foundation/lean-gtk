import LeanGtk.Backend.X11.SourceHistory

/-! # Origin of pending X11 service bytes (review/PLAN.md §3c)

Find the installation point in the connection's ordered pump inputs.
The write cursor counts acknowledgments for the entire batch, including
any leading protocol bytes. Reads can be staged during a partial write.
The observations here are pump buffers and inputs, before native IO.
-/

namespace LeanGtk.Driver.XHost.Source

open DBus
open Pump.History (Reachable Feeding)

variable {β σ μ ε ρ : Type} {policy : Loop.Hooks β σ μ ε}
  {initial current prior generated : Endpoint β σ μ ε}
  {past pre post : List (Call σ μ ε)}
  {cfg : Pump.Config β (Loop.Update σ μ ε) (Notice μ)} {uid : UInt32}
  {i : Call σ μ ε} {result : Pump.Output β (Loop.Update σ μ ε) (Notice μ) .default}
  {bytes : ByteArray} {offset : Nat}

/-- The pump endpoint is determined by the ordered inputs, independently
of which host schedule witnessed the calls. -/
theorem Calls.unique (trace : Calls ρ policy initial past current)
    (other : Calls ρ policy initial past prior) : current = prior := by
  induction trace generalizing prior with
  | start =>
    generalize eq : ([] : List (Call σ μ ε)) = xs at other
    cases other with
    | start => rfl
    | more => simp at eq
  | @more past old next x out r t j host _ link _ _ live ih =>
    obtain ⟨_,before,after,_,_,_,_,prefixCalls,found,_,_,kept,suffix⟩ :=
      other.position (left := past) (right := []) (i := j) rfl
    obtain ⟨a,step,_,installed,_⟩ := Loop.State.serviceStep_live link live
    obtain ⟨b,second,_,finished,_⟩ := Loop.State.serviceStep_live found kept
    rw [ih prefixCalls] at step
    cases Except.ok.inj (step.symm.trans second)
    have same : after.pump = prior := by
      generalize eq : ([] : List (Call σ μ ε)) = xs at suffix
      cases suffix with
      | start => rfl
      | more => simp at eq
    exact installed.pump.trans (finished.pump.symm.trans same)

/-- The exact byte sources for a write installed on a previously idle
pump. A received event can also generate a protocol reply prefix. -/
inductive Generated (cfg : Pump.Config β (Loop.Update σ μ ε) (Notice μ))
    (s : Endpoint β σ μ ε) (i : Call σ μ ε)
    (o : Pump.Output β (Loop.Update σ μ ε) (Notice μ) .default) (bytes : ByteArray) : Prop where
  | application {u d wire frames final : _}
      (input : i = .application u) (callback : cfg.application s.model u = .ok d)
      (batch : Pump.Batch s d .empty (.ok o)) (commit : Pump.Committed cfg s d .empty o)
      (session : s.SessionIs wire)
      (serialized : Pump.Serialized wire .empty d.commands.toList frames final)
      (installed : Pump.Installed s d .empty frames final o)
      (data : bytes = Pump.frameBytes .empty frames)
      (model : o.state.model = Pump.frameModel cfg d.model frames)
  | feed {chunk wire reply base : _}
      (selected : Feeding s i chunk) (session : s.SessionIs wire)
      (fed : wire.feed chunk = .ok reply) (prepared : Pump.Prepared s chunk reply base)
      (source :
        ((reply.event = .ignored ∨ ∃ guid, reply.event = .authenticated guid) ∧
          bytes = reply.send ∧ o.state.model = s.model ∧ o.messages = #[]) ∨
        ∃ d frames final, Pump.Committed cfg base d reply.send o ∧
          Pump.Serialized reply.state reply.send d.commands.toList frames final ∧
          bytes = Pump.frameBytes reply.send frames ∧ o.state.model = Pump.frameModel cfg d.model frames ∧
          ((∃ name, reply.event = .registered name ∧ reply.send = .empty ∧ s.model = cfg.initial ∧
            cfg.startup cfg.initial name = .ok d) ∨
            (Pump.ServiceEvent reply.event ∧ cfg.receive s.model reply.event = .ok d)))

theorem generated_bytes (run : Reachable cfg uid prior) (free : prior.write? = none)
    (step : Pump.step prior i = .ok result) (pending : result.state.write? = some (bytes,offset)) :
    offset = 0 ∧ Pump.History.Transition cfg prior i result ∧ Generated cfg prior i result bytes := by
  obtain ⟨zero,source⟩ := run.fresh_write free step pending
  refine ⟨zero,run.transition step,?_⟩
  rcases source with ⟨u,d,rfl,callback,batch⟩ | ⟨chunk,_,kind⟩
  · have live := Pump.History.step_open step
    have ready := (run.application step).2.1
    simp [Pump.State.canSubmit,Pump.State.more,free,live] at ready
    have empty : prior.Staged .empty :=
      ByteArray.size_eq_zero_iff.mp (eq_of_beq ready.1.2.1.2)
    obtain ⟨wire,frames,final,session,order,installed,model,_,storage⟩ :=
      (batch.committed run.configured live empty).issued
    refine .application rfl callback batch (batch.committed run.configured live empty)
      session order installed ?_ model
    rw [storage.write] at pending
    split at pending <;> cases pending
    rfl
  · have selected : Feeding prior i chunk := by
      refine ⟨Pump.History.step_open step,free,?_⟩
      rcases kind with rfl | ⟨rfl,staged⟩
      · obtain ⟨_,data,bound,_⟩ := (Pump.read_iff chunk).mp step
        exact .inl ⟨rfl,data,bound⟩
      exact .inr ⟨rfl,(Pump.pump_iff.mp step).2.1,staged⟩
    obtain ⟨_,_,_,_,session,fed,prepared,event⟩ := selected.bytes run step pending
    exact .feed selected session fed prepared event

/-- Establish a byte-zero write either at pump initialization or at
the specific idle-to-pending step. -/
inductive Formation (ρ : Type) (policy : Loop.Hooks β σ μ ε)
    (cfg : Pump.Config β (Loop.Update σ μ ε) (Notice μ)) (uid : UInt32)
    (initial : Endpoint β σ μ ε) (bytes : ByteArray) :
    List (Call σ μ ε) → Endpoint β σ μ ε → Prop where
  | start {wire : _} (launch : Pump.start .default cfg uid = .ok initial)
      (session : Session.start .default cfg.address uid = .ok (wire,bytes))
      (storage : initial.Storage bytes 0 .empty false) :
      Formation ρ policy cfg uid initial bytes [] initial
  | installed {past old next x out r t i o : _} (host : Loop.State β σ μ ε ρ)
      (before : Calls ρ policy initial past old.pump) (link : host.service = some old)
      (hooks : old.hooks = policy) (scheduled : host.Scheduled x out r t i)
      (live : (host.serviceStep i t).service = some next)
      (free : old.pump.write? = none) (ok : Pump.step old.pump i = .ok o)
      (state : o.state = next.pump) (event : Pump.History.Transition cfg old.pump i o)
      (source : Generated cfg old.pump i o bytes)
      (launch : Pump.start .default cfg uid = .ok initial) :
      Formation ρ policy cfg uid initial bytes (past ++ [i]) next.pump

theorem Formation.calls (h : Formation ρ policy cfg uid initial bytes pre generated) :
    Calls ρ policy initial pre generated := by
  cases h with
  | start => exact .start
  | installed host before link hooks work live => exact .more host before link hooks work live

/-- Only actual write acknowledgments count, including repeated zeroes. -/
def acknowledged : Call σ μ ε → Nat
  | .written n => n
  | _ => 0

/-- From one installation until the current observation the full batch
remains pending. Transport-only changes can stage data or mark EOF. -/
inductive Holding (ρ : Type) (policy : Loop.Hooks β σ μ ε)
    (generated : Endpoint β σ μ ε) (bytes : ByteArray) :
    List (Call σ μ ε) → Endpoint β σ μ ε → Nat → Prop where
  | start (pending : generated.write? = some (bytes,0)) :
      Holding ρ policy generated bytes [] generated 0
  | more {past old next x out r t i o off : _} (host : Loop.State β σ μ ε ρ)
      (before : Holding ρ policy generated bytes past old.pump off)
      (link : host.service = some old) (hooks : old.hooks = policy)
      (scheduled : host.Scheduled x out r t i) (live : (host.serviceStep i t).service = some next)
      (ok : Pump.step old.pump i = .ok o) (state : o.state = next.pump)
      (silent : Pump.Quiet old.pump o)
      (transport : (∃ n, i = .written n ∧ off + n < bytes.size) ∨
        (∃ chunk, i = .read chunk ∧ Pump.Stage old.pump chunk o) ∨
        (i = .eof ∧ Pump.EndRead old.pump o))
      (pending : next.pump.write? = some (bytes,off + acknowledged i)) :
      Holding ρ policy generated bytes (past ++ [i]) next.pump (off + acknowledged i)

/-- A retained buffer starts with the same bytes and no acknowledgment. -/
theorem Holding.initial_write (h : Holding ρ policy generated bytes post current offset) :
    generated.write? = some (bytes,0) := by
  induction h with
  | start pending => exact pending
  | more => assumption

theorem Holding.pending (h : Holding ρ policy generated bytes post current offset) :
    current.write? = some (bytes,offset) := by
  cases h with
  | start pending => exact pending
  | more => assumption

theorem Holding.calls (h : Holding ρ policy generated bytes post current offset) :
    Calls ρ policy generated post current := by
  induction h with
  | start => exact .start
  | more host _ link hooks work live _ _ _ _ _ ih => exact .more host ih link hooks work live

theorem Holding.preserves (h : Holding ρ policy generated bytes post current offset) :
    current.model = generated.model ∧ current.uniqueName = generated.uniqueName ∧
      current.closed = generated.closed ∧ offset = (post.map acknowledged).sum ∧
      offset < bytes.size ∧ post.filterMap Loop.supplied = [] := by
  have lt := (Pump.State.pending h.pending).1
  induction h with
  | start => exact ⟨rfl,rfl,rfl,rfl,lt,rfl⟩
  | more host old _ _ _ _ _ state quiet transport _ ih =>
    obtain ⟨model,name,live,sum,_,empty⟩ := ih (Pump.State.pending old.pending).1
    obtain ⟨same,open_,caller,_⟩ := quiet.keeps
    rw [state] at same open_ caller
    refine ⟨same.trans model,caller.trans name,open_.trans live,?_,lt,?_⟩
    · simp [sum,List.sum_append]
    · rw [List.filterMap_append,empty]
      rcases transport with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨rfl,_⟩ <;> rfl

/-- Even the prefix ending immediately before an arbitrary later input
has the original bytes pending at its own exact offset. -/
theorem Holding.take (h : Holding ρ policy generated bytes post current offset)
    {left right : List (Call σ μ ε)} (eq : post = left ++ right) :
    ∃ s n, Holding ρ policy generated bytes left s n := by
  induction h generalizing right with
  | start =>
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨_,_,.start (by assumption)⟩
  | @more past old next x out r t i o off host before link hooks work live ok state silent transport pending ih =>
    rcases List.eq_nil_or_concat right with rfl | ⟨rest,k,rfl⟩
    · rw [List.append_nil] at eq
      subst left
      exact ⟨_,_,.more host before link hooks work live ok state silent transport pending⟩
    rw [List.concat_eq_append,← List.append_assoc] at eq
    exact ih (List.append_inj_left eq (by simpa only [List.length_append,
      List.length_cons,List.length_nil,Nat.add_right_cancel_iff] using congrArg List.length eq))

/-- One cut of the ordered call list. All steps after the cut preserve
the same pending batch. -/
structure FrameAt (ρ : Type) (policy : Loop.Hooks β σ μ ε)
    (cfg : Pump.Config β (Loop.Update σ μ ε) (Notice μ)) (uid : UInt32)
    (initial : Endpoint β σ μ ε) (past : List (Call σ μ ε))
    (current : Endpoint β σ μ ε) (bytes : ByteArray) (offset : Nat)
    (pre post : List (Call σ μ ε)) (generated : Endpoint β σ μ ε) : Prop where
  split : past = pre ++ post
  formation : Formation ρ policy cfg uid initial bytes pre generated
  held : Holding ρ policy generated bytes post current offset

theorem Calls.append (before : Calls ρ policy initial pre generated)
    (after : Calls ρ policy generated post current) :
    Calls ρ policy initial (pre ++ post) current := by
  induction after with
  | start => rwa [List.append_nil]
  | more host _ link hooks work live ih =>
    rw [← List.append_assoc]
    exact .more host ih link hooks work live

/-- No later occurrence can install a different batch, or reinstall the
same bytes, before this batch finishes. -/
theorem FrameAt.latest (h : FrameAt ρ policy cfg uid initial past current bytes offset pre post generated)
    {other : Endpoint β σ μ ε} {data : ByteArray} {left right : List (Call σ μ ε)}
    (candidate : Formation ρ policy cfg uid initial data left other)
    (split : past = left ++ right) : left.length ≤ pre.length := by
  cases candidate with
  | start => exact Nat.zero_le _
  | @installed earlier old next x out r t i o host prior link hooks scheduled live free =>
    rw [List.length_append,List.length_singleton]
    by_cases le : pre.length ≤ earlier.length
    · have eq := h.split.symm.trans split
      rw [List.append_assoc] at eq
      obtain ⟨middle,ext,tail⟩ :
          ∃ middle, earlier = pre ++ middle ∧ post = middle ++ ([i] ++ right) := by
        rcases List.append_eq_append_iff.mp eq with found | ⟨middle,longer,tail⟩
        · exact found
        · rw [longer,List.length_append] at le
          have empty : middle = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst middle
          exact ⟨[],by simp [longer],by simpa using tail.symm⟩
      obtain ⟨s,n,held⟩ := h.held.take tail
      rw [ext] at prior
      have same := prior.unique (h.formation.calls.append held.calls)
      rw [same,held.pending] at free
      contradiction
    omega

theorem FrameAt.unique (h : FrameAt ρ policy cfg uid initial past current bytes offset pre post generated)
    {other : Endpoint β σ μ ε} {left right : List (Call σ μ ε)}
    (k : FrameAt ρ policy cfg uid initial past current bytes offset left right other) :
    pre = left ∧ post = right ∧ generated = other := by
  have len := Nat.le_antisymm (k.latest h.formation h.split) (h.latest k.formation k.split)
  obtain ⟨rfl,rfl⟩ := List.append_inj (h.split.symm.trans k.split) len
  exact ⟨rfl,rfl,h.formation.calls.unique k.formation.calls⟩

/-- Invert a pending observation on the actual successful call history,
without assuming any matching source value or earlier cursor. -/
theorem Calls.frame (trace : Calls ρ policy initial past current)
    (launch : Pump.start .default cfg uid = .ok initial)
    (pending : current.write? = some (bytes,offset)) :
    ∃ pre post created, FrameAt ρ policy cfg uid initial past current bytes offset pre post created := by
  induction trace generalizing bytes offset with
  | start =>
    obtain ⟨_,_,_,wire,data,session,storage⟩ := Pump.start_ok launch
    have observed := pending
    rw [storage.write] at observed
    split at observed <;> try contradiction
    cases observed
    exact ⟨[],[],_,rfl,.start launch session storage,.start pending⟩
  | @more past old next x out r t i host prior link hooks work live ih =>
    obtain ⟨o,step,_,kept,_⟩ := Loop.State.serviceStep_live link live
    have state := kept.pump.symm
    have observed : o.state.write? = some (bytes,offset) := by rw [state,pending]
    cases previous : old.pump.write? with
    | none =>
      obtain ⟨rfl,event,source⟩ := generated_bytes (prior.reachable launch) previous step observed
      exact ⟨_,[],_,(List.append_nil _).symm,
        .installed host prior link hooks work live previous step state event source launch,.start pending⟩
    | some pair =>
      obtain ⟨data,off⟩ := pair
      obtain ⟨pre,post,created,split,formation,held⟩ := ih previous
      obtain ⟨silent,transport⟩ := Pump.History.pending_step previous step
      have parts : past ++ [i] = pre ++ (post ++ [i]) := by rw [split,List.append_assoc]
      refine ⟨pre,post ++ [i],created,?_⟩
      rcases transport with ⟨n,rfl,_,written⟩ | ⟨same,rest⟩
      · rw [written] at observed
        split at observed <;> try contradiction
        cases observed
        exact ⟨parts,formation,.more host held link hooks work live step state silent
          (.inl ⟨n,rfl,by assumption⟩) pending⟩
      · cases same.symm.trans observed
        rcases rest with ⟨chunk,rfl,staged⟩ | ⟨rfl,ending⟩
        · exact ⟨parts,formation,.more host held link hooks work live step state silent
            (.inr (.inl ⟨chunk,rfl,staged⟩)) pending⟩
        exact ⟨parts,formation,.more host held link hooks work live step state silent
          (.inr (.inr ⟨rfl,ending⟩)) pending⟩

/-- Every position after installation uses the same bytes and model.
The cursor immediately before that occurrence is the sum of earlier
acknowledgments. Even a zero-byte acknowledgment has its own step. -/
theorem Holding.position (h : Holding ρ policy generated bytes post current offset)
    {left right : List (Call σ μ ε)} (split : post = left ++ i :: right) :
    ∃ host : Loop.State β σ μ ε ρ, ∃ old next x out r t o,
      Calls ρ policy generated left old.pump ∧ host.service = some old ∧ old.hooks = policy ∧
      host.Scheduled x out r t i ∧ (host.serviceStep i t).service = some next ∧
      Pump.step old.pump i = .ok o ∧ o.state = next.pump ∧ Pump.Quiet old.pump o ∧
      Loop.supplied i = none ∧ next.queue = old.queue ∧
      old.pump.model = generated.model ∧
      old.pump.write? = some (bytes,(left.map acknowledged).sum) ∧
      next.pump.write? = some (bytes,(left.map acknowledged).sum + acknowledged i) ∧
      (i = .written 0 → next.pump = old.pump) ∧ Calls ρ policy next.pump right current := by
  obtain ⟨host,old,next,x,out,r,t,before,link,hooks,work,live,after⟩ := h.calls.position split
  obtain ⟨o,step,_,kept,_⟩ := Loop.State.serviceStep_live link live
  obtain ⟨s,n,prev⟩ := h.take split
  have through : post = (left ++ [i]) ++ right := by rw [List.append_assoc,split]; rfl
  obtain ⟨u,k,follow⟩ := h.take through
  have nextCalls := Calls.more host before link hooks work live
  have priorEq := before.unique prev.calls
  have finalEq := nextCalls.unique follow.calls
  obtain ⟨model,_,_,cursor,_⟩ := prev.preserves
  have initialWrite := prev.pending
  rw [← priorEq,cursor] at initialWrite
  obtain ⟨silent,action⟩ := Pump.History.pending_step initialWrite step
  have empty : Loop.supplied i = none := by
    rcases action with ⟨_,rfl,_⟩ | ⟨_,⟨_,rfl,_⟩ | ⟨rfl,_⟩⟩ <;> rfl
  refine ⟨host,old,next,x,out,r,t,o,before,link,hooks,work,live,step,kept.pump.symm,silent,
    empty,(Loop.State.serviceStep_preserved link live empty).1,by rw [priorEq,model],
    initialWrite,?_,?_,after⟩
  · obtain ⟨_,_,_,total,_⟩ := follow.preserves
    rw [finalEq,follow.pending,total]
    simp [List.sum_append]
  · rintro rfl
    have noProgress := Pump.History.zero (Pump.History.step_open step) initialWrite
    cases Except.ok.inj (step.symm.trans noProgress)
    exact kept.pump

/-- A positive cursor needs a real positive count in the transport
suffix. No read, EOF, or run of zero-count writes can account for it. -/
theorem Holding.positive (h : Holding ρ policy generated bytes post current offset) :
    0 < offset ↔ ∃ left n right, post = left ++ .written n :: right ∧ 0 < n := by
  obtain ⟨_,_,_,total,_⟩ := h.preserves
  rw [total]
  constructor
  · intro positive
    apply Classical.byContradiction
    intro absent
    have allZero : ∀ i ∈ post, acknowledged i = 0 := by
      intro i mem
      cases i with
      | written n =>
        obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp mem
        exact Nat.eq_zero_of_not_pos (fun gt => absent ⟨left,n,right,eq,gt⟩)
      | _ => rfl
    have sumZero (xs : List (Call σ μ ε)) (all : ∀ i ∈ xs, acknowledged i = 0) :
        (xs.map acknowledged).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        simp [all a (by simp),ih fun i mem => all i (List.mem_cons_of_mem _ mem)]
    have none := sumZero post allZero
    omega
  · rintro ⟨left,n,right,rfl,gt⟩
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,acknowledged]
    omega

variable {address : DBus.Address} {complete : Portal.Dispatch.Completion → Option μ}
  {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {firstBus bus : Loop.Service (Model μ ε) σ μ ε}
  {beginning currentBus : Batch (Model μ ε) σ μ ε ρ}
  {settings : Option (Runtime.Config μ .default)}
  {entries : List (Windows.History.Entry σ μ ε ρ .default)}

/-- A pending write in the initialized service trace has one exact
origin. For an application split, `Evidence.application` recovers the
same callback input and `Evidence.origin` the corresponding release. -/
theorem Evidence.frame
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning currentBus settings entries past)
    (pending : bus.pump.write? = some (bytes,offset)) :
    ∃ pre post created, FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config
      uid firstBus.pump past bus.pump bytes offset pre post created := by
  obtain ⟨_,_,_,_,_,queue,_⟩ := proof.ordered
  exact queue.calls.frame proof.launch pending

/-- Recover the origin directly from the host's scheduled write. No
assumption of permit success or a positive native byte count is used. -/
theorem Evidence.write_frame
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning currentBus settings entries past)
    {host : Loop.State (Model μ ε) σ μ ε ρ} {r : Posix.Ready} {t : Instant}
    (link : host.service = some bus)
    (work : host.work currentBus.display currentBus.out r t = .ok (.write bytes offset)) :
    bus.Writes currentBus.display currentBus.out r t bytes offset ∧
    ∃ pre post created, FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config
      uid firstBus.pump past bus.pump bytes offset pre post created := by
  obtain ⟨_,found,writes⟩ := Loop.State.work_write_iff.mp work
  cases Option.some.inj (found.symm.trans link)
  exact ⟨writes,proof.frame writes.2.1⟩

/-- A generating application input with a source is the most recent
submission. The transport suffix contains no later submissions. The
receipt and its owner therefore precede exactly the remaining queue
in the FIFO conservation equation, even after partial progress. -/
theorem Evidence.frame_release
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning currentBus settings entries past)
    {u : Loop.Update σ μ ε} {item : Item μ ε} {created : Endpoint (Model μ ε) σ μ ε}
    (frame : FrameAt ρ firstBus.hooks (Loop.portals σ μ ε address complete).config
      uid firstBus.pump past bus.pump bytes offset (pre ++ [.application u]) post created)
    (choice : u.source = some item) :
    ∃ earlier entry later front back config input report token op,
      entries = earlier ++ entry :: later ∧ settings = some config ∧
      Windows.History.Entry.budget? p config true entry = some input ∧ entry.report? = some report ∧
      report.records.toList = front ++ item :: back ∧
      (pre.filterMap Loop.supplied).Sublist (earlier.flatMap Batch.records ++ front) ∧
      bus.queue.toList.Sublist (back ++ later.flatMap Batch.records) ∧
      item.2.request = .privileged token op ∧ item.2.command = Cmd.guarded token op ∧
      Windows.History.Released profile (Windows.History.staged profile mode p input).1 entry.result report ∧
      Windows.History.Checked profile (Windows.History.staged profile mode p input).1 item := by
  obtain ⟨_,_,_,_,_,none⟩ := frame.held.preserves
  apply proof.origin (pre.filterMap Loop.supplied) item bus.queue.toList
  rw [frame.split,List.filterMap_append,none,List.append_nil,List.filterMap_append]
  simp [Loop.supplied,choice]

end LeanGtk.Driver.XHost.Source
