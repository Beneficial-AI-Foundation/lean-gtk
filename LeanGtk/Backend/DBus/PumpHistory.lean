import LeanGtk.Backend.DBus.Pump

/-! # D-Bus pump transitions (review/PLAN.md §3c, Plan.md §4.9–10)

The offset belongs to the whole immutable batch. It is not a per-message
cursor. The driver supplies the acknowledgment, so matching actual socket
writes and checking permission at the first byte are separate obligations.
-/

namespace LeanGtk.DBus.Pump.History

variable {σ α μ : Type} {lim : Limits} {cfg : Config σ α μ} {uid : UInt32}
  {s : State σ α μ lim} {out : Output σ α μ lim} {i : Input α}
  {bytes : ByteArray} {offset count : Nat}

/-- Successful prefixes of one connection. Reconnection starts a new prefix. -/
inductive Reachable (cfg : Config σ α μ) (uid : UInt32) : State σ α μ lim → Prop where
  | start {s : State σ α μ lim} : start lim cfg uid = .ok s → Reachable cfg uid s
  | next {s : State σ α μ lim} {i : Input α} {out : Output σ α μ lim} : Reachable cfg uid s → step s i = .ok out → Reachable cfg uid out.state

/-- Every reachable state still uses the handlers supplied to the launch. -/
theorem Reachable.configured (run : Reachable cfg uid s) : s.Configured cfg := by
  induction run with
  | start ok => exact (start_ok ok).1
  | next _ ok ih => exact step_configured ok ih

/-- The cursor points inside the original batch or is zero. -/
theorem Reachable.normalized (run : Reachable cfg uid s) : s.Normalized := by
  induction run with
  | start ok => exact start_normalized ok
  | next _ ok ih => exact step_normalized ok ih

/-- A successful application runs the installed callback before serialization.
It cannot append to an earlier batch. Messages are those of that same decision. -/
theorem Reachable.application (run : Reachable cfg uid s) {value : α}
    (ok : step s (.application value) = .ok out) :
    s.write? = none ∧ s.canSubmit = true ∧
    ∃ d, cfg.application s.model value = .ok d ∧ Batch s d .empty (.ok out) ∧
      out.messages = d.messages ∧ ∃ batch, out.state.Storage batch 0 .empty false := by
  obtain ⟨live,ready,d,handler,batch⟩ := (application_iff run.configured value).mp ok
  have free : s.write? = none := by simp [State.canSubmit] at ready; exact ready.1.2
  obtain ⟨staged,ending,view⟩ := run.normalized.idle free
  obtain ⟨bytes,storage⟩ := batch.fresh.2.2 _ _ _ _ view
  refine ⟨free,ready,d,handler,batch,batch.fresh.1,bytes,?_⟩
  have empty : staged = .empty ∧ ending = false := by
    simp [State.canSubmit,State.more,free,live] at ready
    unfold State.Storage at view
    rw [← view.2.2.1,← view.2.2.2]
    exact ⟨ByteArray.size_eq_zero_iff.mp (eq_of_beq ready.1.2.1.2),ready.1.1⟩
  rw [empty.1,empty.2] at storage
  exact storage

/-- Invert a successful acknowledgment of this exact pending pair. -/
theorem written (pending : s.write? = some (bytes,offset))
    (ok : step s (.written count) = .ok out) :
    count ≤ bytes.size - offset ∧ Written s bytes offset count out := by
  obtain ⟨_,_,_,same,le,w⟩ := (written_iff count).mp ok
  cases pending.symm.trans same
  exact ⟨le,w⟩

/-- Zero means no progress. Repeating the acknowledgment cannot skip
the first byte or mark a pending operation as partially sent. -/
theorem zero (open_ : s.closed = false) (pending : s.write? = some (bytes,offset)) :
    step s (.written 0) = .ok {state := s} := by
  obtain ⟨result,ok⟩ := written_exists open_ pending (Nat.zero_le _)
  exact ok.trans (congrArg Except.ok ((written pending ok).2.zero pending))

/-- A short acknowledgment retains every byte and advances the original cursor.
Completion releases only the buffer, retaining staged bytes and EOF. -/
theorem progress (pending : s.write? = some (bytes,offset))
    (ok : step s (.written count) = .ok out) :
    Quiet s out ∧ offset + count ≤ bytes.size ∧
    out.state.write? = (if offset + count < bytes.size then some (bytes,offset+count) else none) ∧
    ∀ staged ending, s.Storage bytes offset staged ending →
      (if offset + count < bytes.size then out.state.Storage bytes (offset+count) staged ending
       else out.state.Storage .empty 0 staged ending) := by
  obtain ⟨le,w⟩ := written pending ok
  obtain ⟨lt,_,_,view⟩ := State.pending pending
  refine ⟨w.quiet,by omega,?_,?_⟩
  · split
    · rename_i short
      rw [(w.short view short).write,ite_eq_left short]
    · have done : offset + count = bytes.size := by omega
      rw [(w.complete view done).write]
      rfl
  · intro staged ending h
    split
    · exact w.short h (by assumption)
    · exact w.complete h (by omega)

/-- An excess acknowledgment cannot discard a buffer or start a new one. -/
theorem excess (pending : s.write? = some (bytes,offset))
    (over : bytes.size - offset < count) : step s (.written count) ≠ .ok out :=
  fun ok => Nat.not_le_of_lt over (written pending ok).1

/-- No successful step under write pressure runs service code or replaces
the current batch. Reads and EOF retain the original offset. -/
theorem pending_step (pending : s.write? = some (bytes,offset))
    (ok : step s i = .ok out) :
    Quiet s out ∧
      ((∃ n, i = .written n ∧ offset + n ≤ bytes.size ∧
          out.state.write? = if offset + n < bytes.size then some (bytes,offset+n) else none) ∨
        (out.state.write? = some (bytes,offset) ∧
          ((∃ chunk, i = .read chunk ∧ Stage s chunk out) ∨ (i = .eof ∧ EndRead s out)))) := by
  cases i with
  | written n =>
    obtain ⟨quiet,le,view,_⟩ := progress pending ok
    exact ⟨quiet,.inl ⟨n,rfl,le,view⟩⟩
  | read chunk =>
    have stage := ((read_iff chunk).mp ok).2.2.2
    rw [ite_eq_left (by simp [pending])] at stage
    exact ⟨stage.keeps.1,.inr ⟨stage.keeps.2.1.trans pending,.inl ⟨chunk,rfl,stage⟩⟩⟩
  | eof =>
    have eof := (eof_iff.mp ok).2.2
    exact ⟨eof.keeps.1,.inr ⟨eof.keeps.2.1.trans pending,.inr ⟨rfl,eof⟩⟩⟩
  | pump =>
    have more := (pump_iff.mp ok).2.1
    simp [State.more,pending] at more
  | application value =>
    obtain ⟨_,installed⟩ := s.configured
    have ready := ((application_iff installed value).mp ok).2.1
    simp [State.canSubmit,pending] at ready

/-- The source of bytes installed on an idle connection. A pump uses
exactly the staged data, while a direct read uses exactly its new chunk. -/
def Source (cfg : Config σ α μ) (s : State σ α μ lim) (i : Input α)
    (out : Output σ α μ lim) : Prop :=
  (∃ value d, i = .application value ∧ cfg.application s.model value = .ok d ∧
    Batch s d .empty (.ok out)) ∨
  ∃ chunk, Feed s chunk (.ok out) ∧ (i = .read chunk ∨ (i = .pump ∧ s.Staged chunk))

/-- No residue from an old write can turn newly installed traffic into
a partial send. All installation paths start at byte zero. -/
theorem Reachable.fresh_write (run : Reachable cfg uid s) (free : s.write? = none)
    (ok : step s i = .ok out) (writing : out.state.write? = some (bytes,offset)) :
    offset = 0 ∧ Source cfg s i out := by
  have zeroOffset {batch : ByteArray} {ending : Bool}
      (storage : out.state.Storage batch 0 .empty ending) : offset = 0 := by
    rw [storage.write] at writing
    split at writing <;> cases writing
    rfl
  cases i with
  | written n =>
    obtain ⟨_,_,_,pending,_⟩ := (written_iff n).mp ok
    rw [free] at pending
    contradiction
  | eof =>
    rw [(eof_iff.mp ok).2.2.keeps.2.1,free] at writing
    contradiction
  | application value =>
    obtain ⟨_,_,d,handler,batch,_,_,storage⟩ := run.application ok
    exact ⟨zeroOffset storage,.inl ⟨value,d,rfl,handler,batch⟩⟩
  | read chunk =>
    have feed := ((read_iff chunk).mp ok).2.2.2
    rw [ite_eq_right (by simp [free])] at feed
    obtain ⟨_,_,storage⟩ := feed.fresh run.normalized free
    exact ⟨zeroOffset storage,.inr ⟨chunk,feed,.inl rfl⟩⟩
  | pump =>
    obtain ⟨_,_,chunk,staged,feed⟩ := pump_iff.mp ok
    obtain ⟨_,_,storage⟩ := feed.fresh run.normalized free
    exact ⟨zeroOffset storage,.inr ⟨chunk,feed,.inr ⟨rfl,staged⟩⟩⟩

/-- Inverting a nonzero cursor recovers the preceding write of the same
whole buffer and the exact acknowledgment. Zero progress also covers a
staged read or EOF. The service model cannot have changed on that edge. -/
theorem Reachable.partial_write (run : Reachable cfg uid s)
    (ok : step s i = .ok out) (writing : out.state.write? = some (bytes,offset))
    (partial_ : 0 < offset) :
    Quiet s out ∧ ∃ prior, s.write? = some (bytes,prior) ∧
      (offset = prior ∨ ∃ n, i = .written n ∧ 0 < n ∧ prior + n = offset) := by
  cases h : s.write? with
  | none =>
    have zeroOffset := (run.fresh_write h ok writing).1
    omega
  | some pair =>
    obtain ⟨batch,prior⟩ := pair
    obtain ⟨quiet,change⟩ := pending_step h ok
    refine ⟨quiet,prior,?_⟩
    rcases change with ⟨n,rfl,_,view⟩ | ⟨same,_⟩
    · rw [view] at writing
      split at writing <;> try contradiction
      cases writing
      by_cases zeroCount : n = 0
      · exact ⟨rfl,.inl (by omega)⟩
      · exact ⟨rfl,.inr ⟨n,rfl,by omega,rfl⟩⟩
    · cases writing.symm.trans same
      exact ⟨rfl,.inl rfl⟩

end LeanGtk.DBus.Pump.History

namespace LeanGtk.DBus.Pump

variable {σ α μ : Type} {lim : Limits} {cfg : Config σ α μ}
  {s : State σ α μ lim} {d : Decision σ μ} {out : Output σ α μ lim}
  {reply : ByteArray} {frames : List (Frame lim)} {wire final : Session.State lim}
  {cmds : List Command}

/-- Send commands, keeping tags, payloads and order, excluding only the
session table changes which do not allocate a wire serial. -/
def sends (cmds : List Command) : List (UInt32 × Request) :=
  cmds.filterMap fun cmd => match cmd with
    | .send tag req => some (tag,req)
    | _ => none

/-- No spurious, skipped, duplicated or reordered send in a successful batch. -/
theorem Serialized.order (h : Serialized wire reply cmds frames final) :
    frames.map (fun f => (f.tag,f.request)) = sends cmds := by
  induction h with
  | nil => rfl
  | cancel _ _ ih | expose _ _ ih => exact ih
  | send _ _ _ ih => exact congrArg (List.cons _) ih

/-- Recover the exact original command and both session transitions on
either side of this particular send. Duplicate commands remain distinct. -/
theorem Serialized.position (h : Serialized wire reply cmds frames final)
    {before after : List (Frame lim)} {f : Frame lim} (pos : frames = before ++ f :: after) :
    ∃ pre post, cmds = pre ++ .send f.tag f.request :: post ∧
      Serialized wire reply pre before f.prior ∧
      f.offset = (frameBytes reply before).size ∧
      f.request.Runs f.prior (.ok f.write) ∧
      lim.check .displayReply (f.offset + f.write.bytes.size) = .ok () ∧
      Serialized f.write.state (frameBytes reply before ++ f.write.bytes) post after final := by
  induction h generalizing before with
  | nil => simp at pos
  | cancel ok _ ih =>
    obtain ⟨pre,post,rfl,left,rest⟩ := ih pos
    exact ⟨_ :: pre,post,rfl,.cancel ok left,rest⟩
  | expose ok _ ih =>
    obtain ⟨pre,post,rfl,left,rest⟩ := ih pos
    exact ⟨_ :: pre,post,rfl,.expose ok left,rest⟩
  | send ok fits right ih =>
    cases before with
    | nil =>
      cases pos
      exact ⟨[],_,rfl,.nil,rfl,ok,fits,right⟩
    | cons first more =>
      obtain ⟨rfl,tail⟩ := List.cons.inj pos
      obtain ⟨pre,post,rfl,left,rest⟩ := ih tail
      exact ⟨_ :: pre,post,rfl,.send ok fits left,rest⟩

/-- The bytes at a send position start after the protocol reply and all
earlier frames. Each subsequent service model starts from the issued callback
for this exact frame and tag. -/
theorem Installed.position (h : Installed s d reply frames final out)
    (configured : s.Configured cfg) {before after : List (Frame lim)} {f : Frame lim}
    (pos : frames = before ++ f :: after) :
    out.state.model = frameModel cfg
      (cfg.issued (frameModel cfg d.model before) f.tag f.write.serial) after ∧
    ∃ staged ending, out.state.Storage
      (frameBytes reply before ++ f.write.bytes ++ frameBytes .empty after) 0 staged ending := by
  obtain ⟨_,model,_,storage⟩ := h.result configured
  obtain ⟨_,_,staged,ending,view⟩ := s.storage
  obtain h' := storage _ _ _ _ view
  rw [pos] at model h'
  simp only [frameModel,frameBytes,List.foldl_append,List.foldl_cons] at model h'
  have append (xs : List (Frame lim)) (bytes : ByteArray) :
      frameBytes bytes xs = bytes ++ frameBytes .empty xs := by
    have aux (xs : List (Frame lim)) (a b : ByteArray) :
        frameBytes (a ++ b) xs = a ++ frameBytes b xs := by
      induction xs generalizing b with
      | nil => rfl
      | cons f rest ih =>
        change frameBytes (a ++ b ++ f.write.bytes) rest = a ++ frameBytes (b ++ f.write.bytes) rest
        rw [ByteArray.append_assoc,ih]
    simpa using aux xs bytes .empty
  refine ⟨model,staged,ending,?_⟩
  rw [← append]
  exact h'

/-- A singleton send has neither an earlier service frame nor an extra
callback. The caller may still have a protocol-generated reply prefix. -/
theorem Batch.singleton (ok : Batch s d reply (.ok out)) (configured : s.Configured cfg)
    {tag : UInt32} {req : Request} (one : d.commands = #[.send tag req]) :
    ∃ wire w, s.SessionIs wire ∧ req.Runs wire (.ok w) ∧
      out.state.SessionIs w.state ∧ out.state.model = cfg.issued d.model tag w.serial ∧
      out.messages = d.messages ∧
      ∃ staged ending, out.state.Storage (reply ++ w.bytes) 0 staged ending := by
  obtain ⟨_,wire,frames,final,prior,h,installed⟩ := batch_iff.mp ok
  rw [one] at h
  change Serialized wire reply [.send tag req] frames final at h
  cases h with
  | send sent _ tail =>
    cases tail
    obtain ⟨session,model,messages,storage⟩ := installed.result configured
    obtain ⟨_,_,_,_,view⟩ := s.storage
    exact ⟨wire,_,prior,sent,session,model,messages,_,_,storage _ _ _ _ view⟩

/-- The ordered method headers on the wire, including the optional
signature and interface. The local expected reply owner is session metadata. -/
def CallHeaders (m : Wire.Message) (c : Client.Call) : Prop :=
  let text := fun k value => Wire.Message.field k "s" (.atom (.string value))
  let base := [Wire.Message.field 1 "o" (.atom (.objectPath c.path)),
    text 3 c.member,text 6 c.destination]
  let fields := match c.interface with
    | some name => text 2 name :: base
    | none => base
  m.endian = .little ∧ m.kind = 1 ∧ m.flags = (if c.noReply then 1 else 0) ∧
  m.fields = if c.signature.isEmpty then fields
    else Wire.Message.field 8 "g" (.atom (.signature c.signature)) :: fields

/-- A method send produces an encoded message with the assigned serial and
actual call body. The wire decoder accepts exactly these bytes. -/
theorem call_message {call : Client.Call} {w : Session.Write lim}
    (ok : wire.call call = .ok w) :
    16 ≤ w.bytes.size ∧
    ∃ m, Wire.Message.encode lim m = .ok w.bytes ∧ Wire.Message.decode lim w.bytes = .ok m ∧
      CallHeaders m call ∧ m.serial = w.serial ∧ m.body = call.body := by
  simp only [Session.State.call,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i write made
  cases ok
  simp only [Client.State.call,bind,Except.bind,pure,Except.pure] at made
  repeat' first | contradiction | split at made
  all_goals
    rename_i b encoded
    cases made
    obtain ⟨⟨frame,frameOk,_⟩,_,decoded⟩ := Wire.Message.encoded encoded
    refine ⟨?_,_,encoded,decoded,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
    have size : 16 ≤ b.size := by
      rw [(Wire.Frame.encoded frameOk).2.1]
      simp only [ByteArray.size_append,Wire.Frame.fixed_size]
      omega
    exact size

/-- A single method command with no protocol reply prefix becomes precisely
one nonempty batch at byte zero. The same assigned serial reaches the service
callback and appears in the decoded message. -/
theorem Batch.call (ok : Batch s d .empty (.ok out)) (configured : s.Configured cfg)
    {tag : UInt32} {call : Client.Call} (one : d.commands = #[.send tag (.call call)]) :
    ∃ wire w, s.SessionIs wire ∧ wire.call call = .ok w ∧
      out.state.SessionIs w.state ∧ out.state.model = cfg.issued d.model tag w.serial ∧
      out.state.write? = some (w.bytes,0) ∧ 16 ≤ w.bytes.size ∧
      ∃ m, Wire.Message.encode lim m = .ok w.bytes ∧ Wire.Message.decode lim w.bytes = .ok m ∧
        CallHeaders m call ∧ m.serial = w.serial ∧ m.body = call.body := by
  obtain ⟨wire,w,prior,sent,session,model,_,_,_,storage⟩ := ok.singleton configured one
  change wire.call call = .ok w at sent
  obtain ⟨size,msg⟩ := call_message sent
  refine ⟨wire,w,prior,sent,session,model,?_,size,msg⟩
  rw [ByteArray.empty_append] at storage
  rw [storage.write,ite_eq_left (by omega)]

/-- At offset zero the pump forwards no part of the untouched old batch.
Any nonempty parting bytes come from the configured farewell. The service
still has to prove which commands its farewell may propose. -/
theorem parting_zero (configured : s.Configured cfg)
    {bytes staged : ByteArray} {ending : Bool}
    (storage : s.Storage bytes 0 staged ending) (sent : s.parting ≠ .empty) :
    ∃ out wire frames final, Batch s (farewell cfg s.model) .empty (.ok out) ∧
      s.SessionIs wire ∧ Serialized wire .empty (cfg.farewell s.model).toList frames final ∧
      Installed s (farewell cfg s.model) .empty frames final out ∧
      s.parting = frameBytes .empty frames := by
  have h := parting_eq configured storage
  split at h
  · exact absurd h sent
  rcases h with ⟨_,_,empty⟩ | ⟨out,wire,frames,final,ok,prior,trace,install,eq⟩
  · exact absurd empty sent
  exact ⟨out,wire,frames,final,ok,prior,trace,install,by simpa using eq⟩

/-- When a farewell produces output during a partial write, the parting
buffer starts with every remaining byte of the original batch. The guard
on nonempty output matters because failure can terminate the connection. -/
theorem parting_partial (configured : s.Configured cfg)
    {bytes : ByteArray} {offset : Nat}
    (pending : s.write? = some (bytes,offset)) (begun : 0 < offset)
    (sent : s.parting ≠ .empty) :
    ∃ out wire frames final, Batch s (farewell cfg s.model) .empty (.ok out) ∧
      s.SessionIs wire ∧ Serialized wire .empty (cfg.farewell s.model).toList frames final ∧
      Installed s (farewell cfg s.model) .empty frames final out ∧
      s.parting = bytes.extract offset bytes.size ++ frameBytes .empty frames := by
  obtain ⟨_,_,_,storage⟩ := State.pending pending
  have h := parting_eq configured storage
  split at h
  · exact absurd h sent
  rcases h with ⟨_,_,empty⟩ | ⟨out,wire,frames,final,ok,prior,trace,install,eq⟩
  · exact absurd empty sent
  exact ⟨out,wire,frames,final,ok,prior,trace,install,by simpa [Nat.ne_of_gt begun] using eq⟩

/-! ## Registered identity and event delivery -/

/-- Every supported wire send retains the bus name assigned by Hello. -/
theorem Request.Runs.name {req : Request} {w : Session.Write lim} (ok : req.Runs wire (.ok w)) :
    w.state.uniqueName = wire.uniqueName := by
  cases req with
  | call _ => exact Session.State.call_name ok
  | resolve _ => exact Session.State.resolve_name ok
  | signal => exact Session.State.emit_name ok
  | subscribe r => exact Session.rule_name (add := true) (rule := r) ok
  | unsubscribe r => exact Session.rule_name (add := false) (rule := r) ok

/-- Session operations during serialization do not replace the caller. -/
theorem Serialized.name (trace : Serialized wire reply cmds frames final) :
    final.uniqueName = wire.uniqueName := by
  induction trace with
  | nil => rfl
  | cancel ok _ ih => exact ih.trans (Session.State.cancel_name ok)
  | expose ok _ ih => exact ih.trans (Session.State.expose_name ok)
  | send ok _ _ ih => exact ih.trans ok.name

/-- The installed model follows the proposed callback and its ordered issued
tags. Only the actual session reply precedes the command bytes. -/
structure Committed (cfg : Config σ α μ) (t : State σ α μ lim) (d : Decision σ μ)
    (reply : ByteArray) (out : Output σ α μ lim) : Prop where
  batch : Batch t d reply (.ok out)
  configured : t.Configured cfg
  name : out.state.uniqueName = t.uniqueName
  live : out.state.closed = false
  messages : out.messages = d.messages
  issued : ∃ wire frames final, t.SessionIs wire ∧ Serialized wire reply d.commands.toList frames final ∧
    Installed t d reply frames final out ∧ out.state.model = frameModel cfg d.model frames ∧
    ∃ ending, out.state.Storage (frameBytes reply frames) 0 .empty ending

/-- A successful batch from an open pump with no staged input is a commit. -/
theorem Batch.committed (batch : Batch s d reply (.ok out)) (installed : s.Configured cfg)
    (live : s.closed = false) (empty : s.Staged .empty) :
    Committed cfg s d reply out := by
  obtain ⟨_,wire,frames,final,start,trace,result⟩ := batch_iff.mp batch
  obtain ⟨session,model,messages,storage⟩ := result.result installed
  have open_ := batch.fresh.2.1.trans live
  obtain ⟨_,_,staged,ending,view⟩ := s.storage
  have e : staged = .empty := Eq.trans (Eq.symm view.read_side.1) empty
  subst staged
  exact ⟨batch,installed,(session.name open_).trans (trace.name.trans (start.name live).symm),
    open_,messages,wire,frames,final,start,trace,result,model,ending,storage _ _ _ _ view⟩

namespace History

variable {uid : UInt32} {i : Input α} {chunk : ByteArray}

/-- Successful steps which can dispatch wire events. A staged read cannot
enter this relation, even if it contains one or several complete messages. -/
def Feeding (s : State σ α μ lim) (i : Input α) (chunk : ByteArray) : Prop :=
  s.closed = false ∧ s.write? = none ∧
    ((i = .read chunk ∧ chunk.isEmpty = false ∧ chunk.size ≤ s.readLimit) ∨
      (i = .pump ∧ s.more = true ∧ s.Staged chunk))

/-- A turn selected for feeding has exactly the actual feed result,
for every successful output. -/
theorem Feeding.step_iff (h : Feeding s i chunk) :
    step s i = .ok out ↔ Feed s chunk (.ok out) := by
  obtain ⟨live,free,⟨rfl,data,bound⟩ | ⟨rfl,more,staged⟩⟩ := h
  · rw [read_iff]
    simp [live,free,data,bound]
  · rw [pump_iff]
    unfold State.Staged at *
    simp [live,more,staged]

/-- Service-visible effects. The registration case has no previous bus
name. Application and receive callbacks require one and retain that name.
Read-side EOF only retires the connection on a later completed drain. -/
inductive Transition (cfg : Config σ α μ) (s : State σ α μ lim)
    (i : Input α) (out : Output σ α μ lim) : Prop where
  | silent : out.state.closed = false → out.state.uniqueName = s.uniqueName →
      out.state.model = s.model → out.messages = #[] → Transition cfg s i out
  | startup {chunk : ByteArray} {wire : Session.State lim} {r : Session.Step lim}
      {t : State σ α μ lim} {name : String} {d : Decision σ μ} :
      Feeding s i chunk → s.SessionIs wire → wire.feed chunk = .ok r →
      Prepared s chunk r t → r.event = .registered name → r.send = .empty →
      s.uniqueName = none → out.state.uniqueName = some name →
      cfg.startup s.model name = .ok d → Committed cfg t d .empty out → Transition cfg s i out
  | receive {chunk : ByteArray} {wire : Session.State lim} {r : Session.Step lim}
      {t : State σ α μ lim} {d : Decision σ μ} :
      Feeding s i chunk → s.SessionIs wire → wire.feed chunk = .ok r →
      Prepared s chunk r t → ServiceEvent r.event → s.uniqueName.isSome →
      out.state.uniqueName = s.uniqueName →
      cfg.receive s.model r.event = .ok d → Committed cfg t d r.send out → Transition cfg s i out
  | application {value : α} {d : Decision σ μ} :
      i = .application value → s.uniqueName.isSome → cfg.application s.model value = .ok d →
      Committed cfg s d .empty out → Transition cfg s i out
  | retired {chunk : ByteArray} {wire : Session.State lim} {r : Session.Step lim} :
      Feeding s i chunk → s.Ending → s.SessionIs wire → wire.feed chunk = .ok r →
      r.event = .need → r.state.eof = .ok () → out.state.closed = true →
      out.state.uniqueName = none → out.state.model = s.model →
      out.messages = cfg.disconnected s.model → Transition cfg s i out


private theorem service_name {r : Session.Step lim} {name : Option String}
    (id : Session.Identity name r) (event : ServiceEvent r.event) : r.state.uniqueName = name := by
  cases r with
  | mk wire ev reply => cases ev <;> first | exact id | exact False.elim event

private theorem protocol_name {r : Session.Step lim} {name : Option String}
    (id : Session.Identity name r)
    (event : r.event = .ignored ∨ ∃ guid, r.event = .authenticated guid) :
    r.state.uniqueName = name := by
  unfold Session.Identity at id
  rcases event with eq | ⟨_,eq⟩ <;> rw [eq] at id <;> exact id

/-- Derive the callback and its exact ordered batch from a real feed with
an idle write cursor. Read chunks and staged drains use the same proof. -/
theorem Feeding.transition (selected : Feeding s i chunk) (run : Reachable cfg uid s)
    (ok : step s i = .ok out) : Transition cfg s i out := by
  obtain ⟨wire,r,t,prior,feed,prep,action⟩ :=
    ((selected.step_iff).mp ok).delivered run.configured
  obtain ⟨config,model,closed,wire',storage⟩ := prep.keeps run.configured
  obtain ⟨_,ending,idle⟩ := run.normalized.idle selected.2.1
  have view := storage _ _ _ _ idle
  have live := closed.trans selected.1
  have before := prior.name selected.1
  have after := wire'.name live
  have identity := Session.State.feed_identity feed
  cases action with
  | waiting need _ _ eq =>
    unfold Session.Identity at identity
    rw [need] at identity
    rw [eq]
    exact .silent live (after.trans (identity.1.trans before.symm)) model rfl
  | retired need ending' eof _ eq =>
    have endingS := idle.read_side.2.mpr (view.read_side.2.mp ending')
    rw [eq]
    exact .retired selected endingS prior feed need eof rfl rfl model
      (congrArg cfg.disconnected model)
  | protocol event _ eq =>
    rw [eq]
    exact .silent live (after.trans ((protocol_name identity event).trans before.symm)) model rfl
  | startup registered called batch =>
    unfold Session.Identity at identity
    rw [registered] at identity
    rw [model] at called
    rw [identity.2.2] at batch
    have commit := batch.committed config live view.read_side.1
    exact .startup selected prior feed prep registered identity.2.2 (before.trans identity.1)
      (commit.name.trans (after.trans identity.2.1)) called commit
  | receive event named called batch =>
    have same := service_name identity event
    rw [model] at called
    have commit := batch.committed config live view.read_side.1
    exact .receive selected prior feed prep event (by rw [before,← same]; exact named)
      (commit.name.trans (after.trans (same.trans before.symm))) called commit

/-- Every actual successful step is covered, including transport steps
that must be silent with respect to the service. -/
theorem Reachable.transition (run : Reachable cfg uid s) (ok : step s i = .ok out) :
    Transition cfg s i out := by
  have silent (live : s.closed = false) (quiet : Quiet s out) : Transition cfg s i out := by
    obtain ⟨model,closed,name,msg,_⟩ := quiet.keeps
    exact .silent (closed.trans live) name model msg
  cases i with
  | read chunk =>
    obtain ⟨live,data,bound,branch⟩ := (read_iff chunk).mp ok
    cases w : s.write? with
    | none => exact Feeding.transition ⟨live,w,.inl ⟨rfl,data,bound⟩⟩ run ok
    | some pair =>
      rw [ite_eq_left (by simp [w])] at branch
      exact silent live branch.keeps.1
  | pump =>
    obtain ⟨live,more,chunk,staged,_⟩ := pump_iff.mp ok
    have free : s.write? = none := by simp [State.more] at more; exact more.1.2
    exact Feeding.transition ⟨live,free,.inr ⟨rfl,more,staged⟩⟩ run ok
  | written count =>
    obtain ⟨live,_,_,_,_,w⟩ := (written_iff count).mp ok
    exact silent live w.quiet
  | eof =>
    obtain ⟨live,_,h⟩ := eof_iff.mp ok
    exact silent live h.keeps.1
  | application value =>
    obtain ⟨live,ready,d,call,batch⟩ := (application_iff run.configured value).mp ok
    obtain ⟨free,_,_⟩ := run.application ok
    simp [State.canSubmit,State.more,free,live] at ready
    have empty : s.Staged .empty :=
      ByteArray.size_eq_zero_iff.mp (eq_of_beq ready.1.2.1.2)
    exact .application rfl ready.2 call (batch.committed run.configured live empty)


/-- No successful step is possible after retirement. Any new connection
must be separately initialized. -/
theorem step_open (ok : step s i = .ok out) : s.closed = false := by
  obtain ⟨_,config⟩ := s.configured
  cases i with
  | read _ => exact ((read_iff _).mp ok).1
  | written _ => exact ((written_iff _).mp ok).1
  | pump => exact (pump_iff.mp ok).1
  | eof => exact (eof_iff.mp ok).1
  | application _ => exact ((application_iff config _).mp ok).1

/-- Startup has not run at a live but unregistered pump. The premise on
closure distinguishes this case from a retired, previously active connection. -/
theorem Reachable.initial (run : Reachable cfg uid s)
    (live : s.closed = false) (none_ : s.uniqueName = none) : s.model = cfg.initial := by
  induction run with
  | start ok => exact (start_ok ok).2.1
  | next prior ok ih =>
    cases prior.transition ok with
    | silent _ name model _ =>
      exact model.trans (ih (step_open ok) (name.symm.trans none_))
    | startup _ _ _ _ _ _ _ name _ _ => rw [name] at none_; contradiction
    | receive _ _ _ _ _ named name _ _ =>
      rw [← name,none_] at named
      contradiction
    | application _ named _ commit =>
      rw [← commit.name,none_] at named
      contradiction
    | retired _ _ _ _ _ _ closed _ _ _ => rw [closed] at live; contradiction

/-- Until retirement a registered pump keeps the very same name. A later
step cannot register again, even with an equal name. -/
theorem Reachable.registered_next (run : Reachable cfg uid s)
    {name : String} (named : s.uniqueName = some name)
    (ok : step s i = .ok out) (live : out.state.closed = false) :
    out.state.uniqueName = some name ∧
    ∀ chunk wire r, Feeding s i chunk → s.SessionIs wire → wire.feed chunk = .ok r →
      ∀ n, r.event ≠ .registered n := by
  constructor
  · cases run.transition ok with
    | silent _ same _ _ | receive _ _ _ _ _ _ same _ _ => exact same.trans named
    | application _ _ _ commit => exact commit.name.trans named
    | startup _ _ _ _ _ _ none_ _ _ _ => rw [none_] at named; contradiction
    | retired _ _ _ _ _ _ closed _ _ _ => rw [closed] at live; contradiction
  · intro chunk wire r selected prior fed n registered
    have id := Session.State.feed_identity fed
    unfold Session.Identity at id
    rw [registered] at id
    rw [prior.name selected.1,id.1] at named
    contradiction

/-- The only successful retirement is a staged drain after read-side EOF,
with the session's end check successful. No new write is made by that step. -/
theorem Reachable.retirement (run : Reachable cfg uid s)
    (ok : step s i = .ok out) (closed : out.state.closed = true) :
    i = .pump ∧ s.Ending ∧ s.write? = none ∧ out.state.write? = none ∧
    out.state.uniqueName = none ∧ out.state.model = s.model ∧
    out.messages = cfg.disconnected s.model ∧
    ∃ chunk wire r, s.Staged chunk ∧ s.SessionIs wire ∧ wire.feed chunk = .ok r ∧
      r.event = .need ∧ r.state.eof = .ok () := by
  cases run.transition ok with
  | silent live _ _ _ => rw [live] at closed; contradiction
  | startup _ _ _ _ _ _ _ _ _ commit | receive _ _ _ _ _ _ _ _ commit
  | application _ _ _ commit => rw [commit.live] at closed; contradiction
  | @retired chunk wire r selected ending prior fed need eof _ name model msgs =>
    have free := selected.2.1
    have pump : i = .pump ∧ s.Staged chunk := by
      rcases selected.2.2 with ⟨_,data,bound⟩ | ⟨kind,_,staged⟩
      · unfold State.Ending at ending
        simp [State.readLimit,ending] at bound
        rw [bound] at data
        contradiction
      · exact ⟨kind,staged⟩
    refine ⟨pump.1,ending,free,?_,name,model,msgs,chunk,wire,r,pump.2,prior,fed,need,eof⟩
    obtain ⟨original,reply,t,originalSession,step_,prep,action⟩ :=
      (selected.step_iff.mp ok).delivered run.configured
    cases originalSession.unique prior
    cases Except.ok.inj (step_.symm.trans fed)
    obtain ⟨_,_,tLive,_,storage⟩ := prep.keeps run.configured
    obtain ⟨_,_,view⟩ := run.normalized.idle free
    have empty := (storage _ _ _ _ view).write
    cases action with
    | waiting _ _ _ eq => rw [eq]; exact empty
    | retired _ _ _ _ eq => rw [eq]; exact empty
    | startup _ _ batch | receive _ _ _ batch =>
      rw [batch.fresh.2.1,tLive,selected.1] at closed
      contradiction
    | protocol event => rcases event with e | ⟨_,e⟩ <;> rw [need] at e <;> contradiction

private theorem issued_all {P : σ → Prop} {t : State σ α μ lim}
    (commit : Committed cfg t d reply out) (decision : P d.model)
    (issue : ∀ model, P model → ∀ tag serial, P (cfg.issued model tag serial)) :
    P out.state.model := by
  obtain ⟨_,frames,_,_,_,_,model,_⟩ := commit.issued
  rw [model]
  have aux (xs : List (Frame lim)) (m : σ) (h : P m) : P (frameModel cfg m xs) := by
    induction xs generalizing m with
    | nil => exact h
    | cons f rest ih => exact ih _ (issue _ h f.tag f.write.serial)
  exact aux _ _ decision

/-- Induct on the registered service model with the original caller name.
The startup handler uses the configured initial model. Only successful
application and receive decisions and their ordered issued callbacks advance
the model. The stronger step theorem also exposes the wire transcript. -/
theorem Reachable.registered_induction (run : Reachable cfg uid s)
    {name : String} (named : s.uniqueName = some name) (P : σ → Prop)
    (startup : ∀ d, cfg.startup cfg.initial name = .ok d → P d.model)
    (issue : ∀ model, P model → ∀ tag serial, P (cfg.issued model tag serial))
    (app : ∀ model, P model → ∀ value d, cfg.application model value = .ok d → P d.model)
    (receive : ∀ model, P model → ∀ event d, ServiceEvent event →
      cfg.receive model event = .ok d → P d.model) : P s.model := by
  induction run with
  | start ok =>
    obtain ⟨_,_,session,prior⟩ := start_session ok
    rw [prior.name (start_ok ok).2.2.1,Session.start_name session] at named
    contradiction
  | next prior ok ih =>
    cases prior.transition ok with
    | silent _ same model _ =>
      rw [model]
      exact ih (same.symm.trans named)
    | startup _ _ _ _ _ _ none_ current called commit =>
      cases Option.some.inj (current.symm.trans named)
      rw [prior.initial (step_open ok) none_] at called
      exact issued_all commit (startup _ called) issue
    | receive _ _ _ _ event _ same called commit =>
      exact issued_all commit (receive _ (ih (same.symm.trans named)) _ _ event called) issue
    | application _ _ called commit =>
      exact issued_all commit (app _ (ih (commit.name.symm.trans named)) _ _ called) issue
    | retired _ _ _ _ _ _ _ absent _ _ => rw [absent] at named; contradiction


/-- Exact byte provenance of newly pending writes on a session feed.
A service-silent event can itself have protocol bytes. When the service
also sends commands, its frames follow the protocol bytes in the same batch. -/
theorem Feeding.bytes (selected : Feeding s i chunk) (run : Reachable cfg uid s)
    (ok : step s i = .ok out) {bytes : ByteArray} {offset : Nat}
    (pending : out.state.write? = some (bytes,offset)) :
    offset = 0 ∧ ∃ wire r t, s.SessionIs wire ∧ wire.feed chunk = .ok r ∧
      Prepared s chunk r t ∧
      (((r.event = .ignored ∨ ∃ guid, r.event = .authenticated guid) ∧
        bytes = r.send ∧ out.state.model = s.model ∧ out.messages = #[]) ∨
       ∃ d frames final, Committed cfg t d r.send out ∧
        Serialized r.state r.send d.commands.toList frames final ∧
        bytes = frameBytes r.send frames ∧ out.state.model = frameModel cfg d.model frames ∧
        ((∃ name, r.event = .registered name ∧ r.send = .empty ∧ s.model = cfg.initial ∧
          cfg.startup cfg.initial name = .ok d) ∨
          (ServiceEvent r.event ∧ cfg.receive s.model r.event = .ok d))) := by
  obtain ⟨wire,r,t,prior,feed,prep,action⟩ :=
    (selected.step_iff.mp ok).delivered run.configured
  obtain ⟨config,model,closed,wire',storage⟩ := prep.keeps run.configured
  obtain ⟨_,_,idle⟩ := run.normalized.idle selected.2.1
  have view := storage _ _ _ _ idle
  have live := closed.trans selected.1
  have buffered {batch : ByteArray} {ending : Bool}
      (written : out.state.Storage batch 0 .empty ending) : bytes = batch := by
    rw [written.write] at pending
    split at pending <;> cases pending
    rfl
  refine ⟨(run.fresh_write selected.2.1 ok pending).1,wire,r,t,prior,feed,prep,?_⟩
  cases action with
  | waiting _ _ _ eq | retired _ _ _ _ eq =>
    have free : out.state.write? = none := by rw [eq]; exact view.write
    rw [free] at pending
    contradiction
  | protocol event _ eq =>
    refine .inl ⟨event,?_,by rw [eq]; exact model,by rw [eq]⟩
    exact buffered (by rw [eq]; exact ⟨rfl,view.2⟩)
  | startup registered called batch =>
    have identity := Session.State.feed_identity feed
    unfold Session.Identity at identity
    rw [registered] at identity
    have initial := run.initial selected.1 ((prior.name selected.1).trans identity.1)
    rw [model,initial] at called
    have commit := batch.committed config live view.read_side.1
    obtain ⟨_,frames,final,start,trace,_,issued,_,written⟩ := commit.issued
    rw [start.unique wire'] at trace
    exact .inr ⟨_,frames,final,commit,trace,buffered written,issued,
      .inl ⟨_,registered,identity.2.2,initial,called⟩⟩
  | receive event _ called batch =>
    rw [model] at called
    have commit := batch.committed config live view.read_side.1
    obtain ⟨_,frames,final,start,trace,_,issued,_,written⟩ := commit.issued
    rw [start.unique wire'] at trace
    exact .inr ⟨_,frames,final,commit,trace,buffered written,issued,.inr ⟨event,called⟩⟩

/-! ## Claims about every state (Plan.md §4.1 S-6) -/

/-- What a connection keeps is bounded in every reachable state. -/
theorem Reachable.small (run : Reachable cfg uid s) : s.Small := by
  induction run with
  | start ok => exact start_small ok
  | next _ ok ih => exact step_small ih ok

/-- A claim about the model of a service that each callback keeps holds in every state, also before the name of the
connection is known and after its end. -/
theorem Reachable.model_induction (run : Reachable cfg uid s) (P : σ → Prop) (initial : P cfg.initial)
    (startup : ∀ model, P model → ∀ name d, cfg.startup model name = .ok d → P d.model)
    (issue : ∀ model, P model → ∀ tag serial, P (cfg.issued model tag serial))
    (app : ∀ model, P model → ∀ value d, cfg.application model value = .ok d → P d.model)
    (receive : ∀ model, P model → ∀ event d, cfg.receive model event = .ok d → P d.model) : P s.model := by
  induction run with
  | start ok => rw [(start_ok ok).2.1]; exact initial
  | next prior ok ih =>
    cases prior.transition ok with
    | silent _ _ model _ => rw [model]; exact ih
    | startup _ _ _ _ _ _ _ _ called commit => exact issued_all commit (startup _ ih _ _ called) issue
    | receive _ _ _ _ _ _ _ called commit => exact issued_all commit (receive _ ih _ _ called) issue
    | application _ _ called commit => exact issued_all commit (app _ ih _ _ called) issue
    | retired _ _ _ _ _ _ _ _ model _ => rw [model]; exact ih

end History

end LeanGtk.DBus.Pump
