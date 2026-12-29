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

end LeanGtk.DBus.Pump
