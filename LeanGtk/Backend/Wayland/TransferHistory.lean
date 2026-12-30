import LeanGtk.Backend.Wayland.History

/-! # Wayland clipboard service history (Plan.md §4.10 B-7, §4.11 C-1, review/PLAN.md §3c)

Follow the actual receipt fold, including a failed or refused copy. Only
successful session updates contribute a copied payload. The compositor's
input serial and the runtime's activation token are distinct checks.
For deferred sends, follow a live source back to the last successful copy.
For deferred replies, trace the reader position through each FIFO prefix
to the issuing callback or field ticket, including when delivery fails.
-/

namespace LeanGtk.Wayland.Backend.History
open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ}
  {mode : Runtime.Mode μ} {cfg : Config μ lim} {startTime : Instant}
  {s t : State σ μ ε ρ lim} {rt : Runtime.State σ μ lim} {u : Session lim}
  {out : Output μ ε} {host : HostOutput μ ε} {calls : List (Call μ ρ)}
  {before after : List (Commands.Receipt μ ε)} {r : Commands.Receipt μ ε}
  {payload : Clipboard.Payload lim} {ledger : Activation.State}

/-- Common input to the proven data-device copy gate for all six operations,
including the repeat timer and clipboard completions. -/
theorem Call.copied {op : Call μ ρ} (ok : op.invoke s = .ok (t,out)) :
    Copied s.session t.session (approvals t out) := by
  cases op with
  | step input => exact (step_ordinary ok).1
  | keymap bytes => exact (keymap_ordinary ok).1
  | served => exact (served_ordinary ok).1
  | denied source => exact (denied_ordinary ok).1
  | pasted result => exact (pasted_ends ok).1
  | repeated now => exact (repeated_ordinary ok).1

/-- The exact command, bounded bytes, sampled ledger and gesture authorizing
a clipboard write. A later clock recheck has the absolute inclusive deadline. -/
def Authorized (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (calls : List (Call μ ρ)) (t : State σ μ ε ρ lim)
    (out : Output μ ε) (r : Commands.Receipt μ ε) (payload : Clipboard.Payload lim) : Prop :=
  ∃ token epoch rt last entries ledger time,
    Recorded p cfg mode startTime calls (t,out) epoch rt last entries ∧
    r.request = .privileged token (.clipboardWrite payload.text) ∧
    r.command = Cmd.guarded token (.clipboardWrite payload.text) ∧ r.command.check = .ok () ∧
    t.ledger = some ledger ∧ Clipboard.write lim ledger token payload.text = .ok payload ∧
    Utf8.encode payload.text = payload.bytes ∧ ledger.accepts lim token = true ∧
    Gesture p entries token time ∧ time ≤ ledger.now ∧ ledger.now ≤ time + lim.activationWindow ∧
    ∀ sample, (ledger.tick lim (sample - epoch)).accepts lim token = true ↔
      sample ≤ epoch + (time + lim.activationWindow)

/-- Recover the issue-time and handoff checks for the original record,
including a witness for every byte of the payload. -/
theorem Execution.authorized (run : Execution p cfg mode startTime calls (.ok (t,out)))
    (visible : host ∈ out.outputs) (inside : r ∈ host.records)
    (current : t.ledger = some ledger) (accepted : approved ledger r = some payload) :
    Authorized p cfg mode startTime calls t out r payload := by
  unfold approved at accepted
  split at accepted <;> try contradiction
  rename_i token text req
  cases wrote : Clipboard.write lim ledger token text with
  | error why => simp [wrote,Except.toOption] at accepted
  | ok bytes =>
    simp only [wrote,Except.toOption,Option.some.injEq] at accepted
    subst bytes
    obtain ⟨cmd,check,epoch,runtime,last,entries,l,time,recorded,found,live,g,lo,hi,expiry⟩ :=
      run.handoff visible inside req
    change t.ledger = some l at found
    cases Option.some.inj (found.symm.trans current)
    have textEq := (Clipboard.write_ok _ _ _ _ wrote).2
    subst text
    exact ⟨_,_,_,_,_,_,_,recorded,req,cmd,check,found,wrote,payload.exact,live,g,lo,hi,expiry⟩

/-- Invert a particular occurrence in the approval list, preserving the
ordered prefix and suffix of approvals even when payloads are identical.
This composes directly with the ordered sublist from the data-device gate. -/
theorem Execution.approval_position (run : Execution p cfg mode startTime calls (.ok (t,out)))
    {left right : List (Clipboard.Payload lim)}
    (pos : approvals t out = left ++ payload :: right) :
    ∃ ledger report before receipt after,
      t.ledger = some ledger ∧ out.outputs = #[report] ∧
      report.records = before ++ receipt :: after ∧
      before.filterMap (approved ledger) = left ∧ approved ledger receipt = some payload ∧
      after.filterMap (approved ledger) = right ∧
      Authorized p cfg mode startTime calls t out receipt payload := by
  unfold approvals at pos
  split at pos
  · rename_i ledger current
    have one : ∃ report, out.outputs = #[report] := by
      rcases run.record with ⟨_,_,quiet⟩ | ⟨_,_,_,_,recorded⟩
      · change out.outputs = #[] at quiet
        simp [quiet] at pos
      cases recorded with
      | launch _ _ _ shown => exact ⟨_,shown⟩
      | commit _ _ _ _ shown _ _ => exact ⟨_,shown⟩
      | quiet _ _ _ silent =>
        have quiet := silent.1
        change out.outputs = #[] at quiet
        simp [quiet] at pos
    obtain ⟨report,shown⟩ := one
    rw [shown] at pos
    change ([report].flatMap (·.records)).filterMap (approved ledger) = _ at pos
    rw [List.flatMap_singleton] at pos
    obtain ⟨pre,rest,split,head,back⟩ := List.filterMap_eq_append_iff.mp pos
    obtain ⟨skip,receipt,after,order,none_,yes,tail⟩ := List.filterMap_eq_cons_iff.mp back
    have position : report.records = (pre ++ skip) ++ receipt :: after := by
      rw [split,order,List.append_assoc]
    refine ⟨ledger,report,_,receipt,after,current,shown,position,?_,yes,tail,
      run.authorized (host := report) (by simp [shown]) (by rw [position]; simp) current yes⟩
    rw [List.filterMap_append,head,List.filterMap_eq_nil_iff.mpr none_,List.append_nil]
  · simp at pos


/-- Any returned privileged receipt was processed by a concrete successful
commit. Neither discovery nor a quiet turn can be its origin. -/
theorem Execution.commit_service (run : Execution p cfg mode startTime calls (.ok (t,out)))
    (visible : host ∈ out.outputs) (inside : r ∈ host.records) {token : UserActivation}
    {op : Privileged} (req : r.request = .privileged token op) :
    ∃ staged next full session, Served staged next full session t out ∧
      full.records = host.records ∧ staged.cfg = cfg := by
  rcases run.record with ⟨_,_,none_⟩ | ⟨_,_,_,_,recorded⟩
  · change out.outputs = #[] at none_
    simp [none_] at visible
  cases recorded with
  | launch _ init _ shown =>
    change out.outputs = #[_] at shown
    rw [shown,Array.mem_singleton] at visible
    subst host
    exact False.elim (Runtime.History.start_unprivileged (p := p) (mode := mode)
      (model := p.init.1) (initial := p.init.2) init inside token op req)
  | quiet _ _ _ silent =>
    have quiet := silent.1
    change out.outputs = #[] at quiet
    simp [quiet] at visible
  | commit _ _ made _ _ _ _ =>
    obtain ⟨staged,next,full,session,live,_,service⟩ := made.service
    change Served staged next full session t out at service
    rw [service.result.1,Array.mem_singleton] at visible
    exact ⟨_,_,_,_,service,by rw [visible]; rfl,live.config⟩

/-- The actual production ledger at the clipboard fold. -/
def sampled (rt : Runtime.State σ μ lim) : Activation.State :=
  rt.host.route.activation.tick lim rt.host.clock.now

/-- Only the copy that succeeded at this precise receipt position contributes
a payload. The projection is for the live branch only. -/
def applied (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (u : Session lim)
    (pre : List (Commands.Receipt μ ε)) : List (Commands.Receipt μ ε) → List (Clipboard.Payload lim)
  | [] => []
  | r :: rs =>
    ((service s rt u pre).sent (sampled rt) r).toList ++ applied s rt u (pre ++ [r]) rs

private theorem path_from (live : Available s rt) (u : Session lim)
    (pre rs : List (Commands.Receipt μ ε)) :
    ∃ xs, Session.Run (service s rt u pre).session xs (service s rt u (pre ++ rs)).session ∧
      xs.filterMap Session.Turn.copied = applied s rt u pre rs := by
  induction rs generalizing pre with
  | nil =>
    rw [List.append_nil]
    exact ⟨[],.refl _,rfl⟩
  | cons r rs ih =>
    obtain ⟨xs,one,first⟩ := Service.session_path (sampled rt) (service s rt u pre) r
    obtain ⟨ys,more,rest⟩ := ih (pre ++ [r])
    rw [List.append_assoc,List.singleton_append,service_snoc live] at more
    exact ⟨_,one.trans more,by rw [List.filterMap_append,first,rest]; rfl⟩

/-- Exact successful copies from the live service. The final backend
flush or orderly shutdown cannot append another copy. -/
theorem Served.copies (served : Served s rt host u t out) (live : Available s rt) :
    Copied u t.session (applied s rt u [] host.records) ∧
    ∃ xs, Session.Run u xs (service s rt u host.records).session ∧
      xs.filterMap Session.Turn.copied = applied s rt u [] host.records := by
  obtain ⟨xs,begin,quiet⟩ := service_start s rt u
  obtain ⟨ys,run,eq⟩ := path_from live u [] host.records
  have actual : Session.Run u (xs ++ ys) (service s rt u host.records).session := begin.trans run
  have copied : (xs ++ ys).filterMap Session.Turn.copied = applied s rt u [] host.records := by
    rw [List.filterMap_append,quiet,List.nil_append,eq]
  obtain ⟨zs,v,more,none_,finish⟩ := served.result.2.2.2.2.2
  have sub : (((xs ++ ys) ++ zs).filterMap Session.Turn.copied).Sublist (applied s rt u [] host.records) := by
    rw [List.filterMap_append,copied,List.sublist_nil.mp none_,List.append_nil]
    exact .refl _
  exact ⟨⟨_,v,actual.trans more,sub,finish⟩,_,actual,copied⟩

/-- The success of a single service update entails an actual session
transition and the exact approved payload. -/
theorem Service.sent_ok {c : Service μ lim} (yes : c.sent ledger r = some payload) :
    attempt lim ledger r = some payload ∧ approved ledger r = some payload ∧
    ∃ next, c.session.copy payload = .ok (.done next) ∧
      c.take ledger r = {c with session := next} := by
  simp only [sent,bind,Option.bind] at yes
  split at yes <;> try contradiction
  rename_i value requested
  dsimp only at yes
  split at yes <;> try contradiction
  rename_i next done
  cases yes
  have result := c.copy_result requested
  rw [done] at result
  exact ⟨requested,(attempt_approved requested).2,next,done,result.1⟩


/-- Locate a successful copy by its exact index. Skipped requests, duplicate
texts, and failed copies do not alter the source receipt. -/
theorem applied_position {pre rs : List (Commands.Receipt μ ε)}
    {left right : List (Clipboard.Payload lim)}
    (pos : applied s rt u pre rs = left ++ payload :: right) :
    ∃ before r after, rs = before ++ r :: after ∧
      applied s rt u pre before = left ∧
      (service s rt u (pre ++ before)).sent (sampled rt) r = some payload ∧
      applied s rt u ((pre ++ before) ++ [r]) after = right := by
  induction rs generalizing pre left with
  | nil => simp [applied] at pos
  | cons r rs ih =>
    rw [applied] at pos
    cases sent : (service s rt u pre).sent (sampled rt) r with
    | none =>
      rw [sent,Option.toList_none,List.nil_append] at pos
      obtain ⟨before,x,after,order,first,yes,rest⟩ := ih pos
      refine ⟨r :: before,x,after,by rw [order,List.cons_append],?_,?_,?_⟩
      · rw [applied,sent]; exact first
      · simpa only [List.append_assoc,List.singleton_append] using yes
      · simpa only [List.append_assoc,List.singleton_append] using rest
    | some p =>
      rw [sent,Option.toList_some,List.singleton_append] at pos
      cases left with
      | nil =>
        obtain ⟨rfl,tail⟩ := List.cons.inj pos
        exact ⟨[],r,rs,rfl,rfl,by rw [List.append_nil,sent],by rw [List.append_nil,tail]⟩
      | cons y ys =>
        obtain ⟨rfl,tail⟩ := List.cons.inj pos
        obtain ⟨before,x,after,order,first,yes,rest⟩ := ih tail
        refine ⟨r :: before,x,after,by rw [order,List.cons_append],?_,?_,?_⟩
        · rw [applied,sent,first]; rfl
        · simpa only [List.append_assoc,List.singleton_append] using yes
        · simpa only [List.append_assoc,List.singleton_append] using rest

/-- A successful offer sets the source with exactly this serial and payload.
Reuse with that same live serial sends no new selection request. A new
source contributes a real request, encoded in the returned packets. -/
def SourceUpdate (u v : Session lim) (payload : Clipboard.Payload lim) : Prop :=
  ∃ seat serial output source, u.seat = some seat ∧ seat.serial = some serial ∧
    u.clipboard.copy u.client.registry payload serial = .ok output ∧
    v.clipboard.source = some source ∧ source.payload = payload ∧ source.serial = serial ∧
    v.display = output.packets.foldl (· ++ ·) u.display ∧
    DataDevice.Request.Written lim output.registry.endian output.requests output.packets.toList ∧
    ((∃ old, u.clipboard.holder u.client.registry serial = some old ∧
      source.handle = old.handle ∧ output.requests = []) ∨
      (u.clipboard.holder u.client.registry serial = none ∧
        ∃ device, .setSelection device source.handle serial ∈ output.requests))

private theorem copy_update {v : Session lim} (ok : u.copy payload = .ok (.done v)) :
    SourceUpdate u v payload := by
  obtain ⟨seat,serial,output,has,number,made,rfl⟩ := Session.copy_done ok
  refine ⟨seat,serial,output,?_⟩
  have actual := made
  simp only [DataDevice.State.copy,bind,Except.bind] at made
  split at made <;> try contradiction
  rename_i manager device hasManager hasDevice
  split at made
  · rename_i old holder
    obtain ⟨eq,encoded⟩ := DataDevice.Step.write_ok made
    have identity : old.serial = serial := by
      unfold DataDevice.State.holder at holder
      obtain ⟨_,test⟩ := Option.filter_eq_some_iff.mp holder
      simp only [Bool.and_eq_true] at test
      exact eq_of_beq test.1
    refine ⟨{old with payload},has,number,actual,?_,rfl,identity,rfl,?_,.inl ⟨old,holder,rfl,?_⟩⟩
    · rw [eq]
    · rw [eq]; exact encoded
    · rw [eq]
  · rename_i none_
    split at made <;> try contradiction
    split at made <;> try contradiction
    rename_i created child
    obtain ⟨eq,encoded⟩ := DataDevice.Step.write_ok made
    refine ⟨⟨created.2,payload,serial⟩,has,number,actual,?_,rfl,rfl,rfl,?_,.inr
      ⟨Option.eq_none_iff_forall_ne_some.mpr none_,device.handle,?_⟩⟩
    · rw [eq]
    · rw [eq]; exact encoded
    · rw [eq]; simp


/-- The applied copy occurrence comes from the actual session at this
receipt prefix. Both the actor's authorized bytes and the session's
compositor serial are fixed by the transition. -/
theorem Execution.applied_position (run : Execution p cfg mode startTime calls (.ok (t,out)))
    (served : Served s rt host u t out) (live : Available s rt)
    {left right : List (Clipboard.Payload lim)}
    (pos : applied s rt u [] host.records = left ++ payload :: right) :
    ∃ pre receipt post next, host.records = pre ++ receipt :: post ∧
      applied s rt u [] pre = left ∧ applied s rt u (pre ++ [receipt]) post = right ∧
      Authorized p cfg mode startTime calls t out receipt payload ∧
      let prior := service s rt u pre
      prior.session.copy payload = .ok (.done next) ∧ SourceUpdate prior.session next payload ∧
      service s rt u (pre ++ [receipt]) = {prior with session := next} ∧
      prior.sent (sampled rt) receipt = some payload := by
  obtain ⟨pre,receipt,post,order,front,sent,back⟩ := History.applied_position pos
  rw [List.nil_append] at sent back
  obtain ⟨_,yes,next,done,changed⟩ := Service.sent_ok sent
  refine ⟨pre,receipt,post,next,order,front,back,?_,done,copy_update done,?_,sent⟩
  · exact run.authorized (host := passed host) (by simp [served.result.1])
      (by change receipt ∈ host.records; rw [order]; simp) served.result.2.1 yes
  · rw [service_snoc live]; exact changed

/-- A successful backend turn may contain a failed copy attempt. Even
these attempts require an authorized receipt at that precise position. -/
theorem Execution.attempted (run : Execution p cfg mode startTime calls (.ok (t,out)))
    (served : Served s rt host u t out) (live : Available s rt)
    (position : host.records = before ++ r :: after)
    (requested : attempt lim (sampled rt) r = some payload) :
    Authorized p cfg mode startTime calls t out r payload ∧
    let prior := service s rt u before
    let next := service s rt u (before ++ [r])
    match prior.session.copy payload with
    | .ok (.done v) => next = {prior with session := v} ∧ SourceUpdate prior.session v payload
    | .ok (.refused why) | .error why =>
        next = {prior with refused := prior.refused ++ [why]} ∧ prior.sent (sampled rt) r = none := by
  refine ⟨run.authorized (host := passed host) (by simp [served.result.1])
    (by change r ∈ host.records; rw [position]; simp) served.result.2.1
    (attempt_approved requested).2,?_⟩
  dsimp only
  rw [service_snoc live]
  have h := (service s rt u before).copy_result requested
  split
  · rename_i v copied
    rw [copied] at h
    exact ⟨h.1,copy_update copied⟩
  all_goals rename_i why failed; rw [failed] at h; exact h

/-- Every successful service either runs the receipt fold with an exact
session history, bypasses a disabled clipboard, or refuses all live work
on retirement. The two latter branches copy nothing. -/
theorem Served.cases (served : Served s rt host u t out) :
    (Available s rt ∧ Copied u t.session (applied s rt u [] host.records) ∧
      ∃ xs, Session.Run u xs (service s rt u host.records).session ∧
        xs.filterMap Session.Turn.copied = applied s rt u [] host.records) ∨
    (Copied u t.session [] ∧ t.reader = none ∧ t.waiting = {} ∧
      ((s.cfg.clipboard = false ∧ t.refused = []) ∨
        (s.cfg.clipboard = true ∧ (stopped s rt) = true ∧
          t.refused = List.replicate (s.reader.toList.length + s.waiting.readers.length +
            (host.records.filter (Clipboard.accepted ·.request)).length)
            (.notFound "retired clipboard window")))) := by
  obtain ⟨_,_,reader,waiting,refused,quiet⟩ := served.result
  cases enabled : s.cfg.clipboard with
  | false =>
    rw [service_disabled enabled] at reader waiting refused quiet
    exact .inr ⟨quiet,reader,waiting,.inl ⟨rfl,refused⟩⟩
  | true =>
    cases ended : stopped s rt with
    | false =>
      have live := Available.of_active enabled ended
      exact .inl ⟨live,served.copies live⟩
    | true =>
      rw [service_retired enabled ended] at reader waiting refused quiet
      exact .inr ⟨quiet,reader,waiting,.inr ⟨rfl,rfl,refused⟩⟩


/-- Final decision at the exact position of one public write receipt.
Encoding or volume checks can still fail after the command was issued.
A compositor may also ignore a correctly serialized selection request. -/
def CopyDecision (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (calls : List (Call μ ρ)) (t : State σ μ ε ρ lim)
    (out : Output μ ε) (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (u : Session lim)
    (before : List (Commands.Receipt μ ε)) (r : Commands.Receipt μ ε) : Prop :=
  let prior := service s rt u before
  let next := service s rt u (before ++ [r])
  (Copied u t.session [] ∧ t.reader = none ∧ t.waiting = {} ∧
    (s.cfg.clipboard = false ∨ stopped s rt = true)) ∨
  (Available s rt ∧
    match Clipboard.request lim (sampled rt) r.request with
    | .error why => next = {prior with refused := prior.refused ++ [why]} ∧
        attempt lim (sampled rt) r = none
    | .ok (some (.copy payload)) =>
      Authorized p cfg mode startTime calls t out r payload ∧
      match prior.session.copy payload with
      | .ok (.done v) => next = {prior with session := v} ∧ SourceUpdate prior.session v payload
      | .ok (.refused why) | .error why =>
        next = {prior with refused := prior.refused ++ [why]} ∧ prior.sent (sampled rt) r = none
    | _ => False)

/-- The original initialized execution determines the service path. No
assumption about the ledger, availability, or success of a copy is needed. -/
theorem Execution.copy_decision (run : Execution p cfg mode startTime calls (.ok (t,out)))
    (visible : host ∈ out.outputs) (position : host.records = before ++ r :: after)
    {token : UserActivation} {text : String} (req : r.request = .privileged token (.clipboardWrite text)) :
    ∃ staged next full session, Served staged next full session t out ∧
      staged.cfg = cfg ∧ full.records = before ++ r :: after ∧
      CopyDecision p cfg mode startTime calls t out staged next session before r := by
  obtain ⟨staged,next,full,session,served,records,config⟩ :=
    run.commit_service visible (r := r) (by rw [position]; simp) req
  have atReceipt := records.trans position
  refine ⟨staged,next,full,session,served,config,atReceipt,?_⟩
  rcases served.cases with ⟨live,_⟩ | ⟨quiet,reader,waiting,off⟩
  · refine .inr ⟨live,?_⟩
    have exactRequest : Clipboard.request lim (sampled next) r.request =
        (do return some (.copy (← Clipboard.write lim (sampled next) token text))) := by
      rw [req]; rfl
    rw [exactRequest]
    cases checked : Clipboard.write lim (sampled next) token text with
    | error why =>
      have no : Clipboard.request lim (sampled next) r.request = .error why := by
        rw [exactRequest,checked]; rfl
      rw [service_snoc live]
      exact Service.rejected _ no
    | ok value =>
      have yes : attempt lim (sampled next) r = some value := by
        rw [attempt,exactRequest,checked]; rfl
      exact run.attempted served live atReceipt yes
  · refine .inl ⟨quiet,reader,waiting,?_⟩
    exact off.imp And.left (fun h => h.2.1)


/-- In a live queue there is no waiting reader without an active one. -/
def ReadyReaders (reader : Option (Transfer.Reader μ lim)) (waiting : Transfer.Waiting μ lim) :
    Prop := reader = none → waiting.readers = []

/-- Starting preserves the entire FIFO or refuses the entire FIFO. -/
theorem Started.order {c d : Service μ lim} (started : Started c d) :
    ReadyReaders d.reader d.waiting ∧
    (d.reader.toList ++ d.waiting.readers).Sublist (c.reader.toList ++ c.waiting.readers) := by
  unfold Started at started
  split at started
  · subst d
    simp_all [ReadyReaders]
  · subst d
    simp_all [ReadyReaders]
  · split at started
    · obtain ⟨_,open_,tail,_⟩ := started
      simp_all [ReadyReaders]
    all_goals subst d; simp [ReadyReaders]

private theorem take_order {c : Service μ lim} (ready : ReadyReaders c.reader c.waiting)
    (ledger : Activation.State) (r : Commands.Receipt μ ε) :
    let d := c.take ledger r
    ReadyReaders d.reader d.waiting ∧ (d.reader.toList ++ d.waiting.readers).Sublist
      (c.reader.toList ++ c.waiting.readers ++ (reading lim r).toList) := by
  have h := c.readers_step ledger r
  dsimp only at h ⊢
  split at h
  · rename_i reader read
    unfold Asked at h
    split at h
    · simpa [read] using h.order
    · rw [h]
      exact ⟨ready,List.sublist_append_left ..⟩
  · rename_i read
    rw [h.1,h.2,read]
    exact ⟨ready,by simp⟩

private theorem remaining_order (live : Available s rt) (u : Session lim)
    (pre rs : List (Commands.Receipt μ ε))
    (ready : ReadyReaders (service s rt u pre).reader (service s rt u pre).waiting) :
    let c := service s rt u pre
    let d := service s rt u (pre ++ rs)
    ReadyReaders d.reader d.waiting ∧ (d.reader.toList ++ d.waiting.readers).Sublist
      (c.reader.toList ++ c.waiting.readers ++ rs.filterMap (reading lim)) := by
  induction rs generalizing pre with
  | nil => simp [ready]
  | cons x xs ih =>
    have h := take_order ready (sampled rt) x
    unfold sampled at h
    dsimp only at h
    rw [← service_snoc live] at h
    have later := ih (pre ++ [x]) h.1
    dsimp only at later ⊢
    rw [List.append_assoc pre [x] xs] at later
    refine ⟨later.1,later.2.trans ?_⟩
    have sub := h.2.append (List.Sublist.refl (xs.filterMap (reading lim)))
    cases hx : reading lim x <;> simpa [hx] using sub

/-- Queue order through any actual receipt prefix. Disabled and retiring
services erase every reader. The precise refusals are in service_retired. -/
theorem service_order (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (u : Session lim) (records : List (Commands.Receipt μ ε)) :
    let c := service s rt u records
    ReadyReaders c.reader c.waiting ∧ (c.reader.toList ++ c.waiting.readers).Sublist
      (s.reader.toList ++ s.waiting.readers ++ records.filterMap (reading lim)) := by
  cases enabled : s.cfg.clipboard with
  | false => simp [service_disabled enabled,ReadyReaders]
  | true =>
    cases ended : stopped s rt with
    | true => simp [service_retired enabled ended,ReadyReaders]
    | false =>
      have live := Available.of_active enabled ended
      have init := (service_readers live u).order
      have rest := remaining_order live u [] records init.1
      exact ⟨rest.1,rest.2.trans (init.2.append (List.Sublist.refl _))⟩


/-- The public receipts made by one call, in order. -/
def reported (out : Output μ ε) : List (Commands.Receipt μ ε) :=
  out.outputs.toList.flatMap (·.records)

/-- The open reader followed by every waiting reader. -/
def pendingReaders (s : State σ μ ε ρ lim) : List (Transfer.Reader μ lim) :=
  s.reader.toList ++ s.waiting.readers

/-- The old reader that ended, including failures. A late reply with no
active reader consumes nothing. -/
def Call.ended (s : State σ μ ε ρ lim) : Call μ ρ → List (Transfer.Reader μ lim)
  | .pasted _ => s.reader.toList
  | _ => []

/-- Existing FIFO entries carried forward to this call's service fold. -/
def Call.kept (s : State σ μ ε ρ lim) : Call μ ρ → List (Transfer.Reader μ lim)
  | .pasted _ => s.waiting.readers
  | _ => pendingReaders s

/-- All slots are accounted for, before considering new receipts. -/
theorem Call.partition (s : State σ μ ε ρ lim) (op : Call μ ρ) :
    op.ended s ++ op.kept s = pendingReaders s := by
  cases op <;> rfl

private theorem committed_order (served : Served s rt host u t out) :
    ReadyReaders t.reader t.waiting ∧
    (pendingReaders t).Sublist (pendingReaders s ++ (reported out).filterMap (reading lim)) := by
  obtain ⟨outputs,_,reader,waiting,_⟩ := served.result
  simpa [pendingReaders,reported,outputs,reader,waiting,passed] using
    service_order s rt u host.records

private theorem ordinary_order (ready : ReadyReaders s.reader s.waiting)
    (flow : Flow s.reader s.waiting t out) :
    ReadyReaders t.reader t.waiting ∧
    (pendingReaders t).Sublist (pendingReaders s ++ (reported out).filterMap (reading lim)) := by
  rcases flow with ⟨reader,waiting,outputs⟩ | ⟨stage,_,_,_,reader,waiting,served⟩
  · simp [pendingReaders,reported,outputs,reader,waiting,ready]
  · simpa only [pendingReaders,reader,waiting] using committed_order served

/-- Exact head removal precedes all new requests. Even if a callback
requests another paste, the old waiting readers come first. -/
theorem Call.reader_order {op : Call μ ρ} (ready : ReadyReaders s.reader s.waiting)
    (ok : op.invoke s = .ok (t,out)) :
    ReadyReaders t.reader t.waiting ∧ (pendingReaders t).Sublist
      (op.kept s ++ (reported out).filterMap (reading lim)) := by
  cases op with
  | step input => exact ordinary_order ready (step_slots ok)
  | keymap bytes => exact ordinary_order ready (keymap_slots ok)
  | served => exact ordinary_order ready (served_slots ok)
  | denied _ => exact ordinary_order ready (denied_transfer ok).slots
  | repeated now => exact ordinary_order ready (repeated_slots ok)
  | pasted result =>
    rcases pasted_slots ok with ⟨none_,empty,same,quiet,_⟩ |
      ⟨reader,rt,active,runtime,(⟨why,failed,head,tail,_,quiet,_⟩ | ⟨bytes,payload,u,_,_,served⟩)⟩
    · simp [pendingReaders,empty,same,ReadyReaders,ready none_]
    · simpa [pendingReaders,head,tail,reported,quiet,kept,released] using
        service_order (released s) rt s.session.clear []
    · simpa [pendingReaders,kept,released] using committed_order served


/-- Ghost projection of actual successful prefixes. Retain full receipts
and completed readers rather than deduplicating equal callbacks. -/
inductive ReaderLog (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) : List (Call μ ρ) → State σ μ ε ρ lim × Output μ ε →
      List (Commands.Receipt μ ε) → List (Transfer.Reader μ lim) → Prop where
  | start {pair} {asks : ε → Bool} {held : Bool} : Backend.start p cfg mode startTime asks held = .ok pair →
      ReaderLog p cfg mode startTime [] pair (reported pair.2) []
  | next {calls prev pair op records closed} :
      ReaderLog p cfg mode startTime calls prev records closed →
      Call.invoke prev.1 op = .ok pair →
      ReaderLog p cfg mode startTime (calls ++ [op]) pair
        (records ++ reported pair.2) (closed ++ op.ended prev.1)

/-- Every successful prefix has this log. A terminal error supplies no
successor from which further replies could be processed. -/
theorem Execution.reader_log {pair : State σ μ ε ρ lim × Output μ ε}
    (run : Execution p cfg mode startTime calls (.ok pair)) :
    ∃ records closed, ReaderLog p cfg mode startTime calls pair records closed := by
  generalize h : (Except.ok pair : Result _) = result at run
  induction run generalizing pair with
  | start ok => cases h; exact ⟨_,_,.start ok⟩
  | next _ ok ih =>
    cases h
    obtain ⟨_,_,log⟩ := ih rfl
    exact ⟨_,_,.next log ok⟩

/-- Completed, active and waiting readers form a single ordered sublist
of real accepted reads. In particular an occurrence cannot be used twice,
even across failed answers, retirement, or a callback that requests more
work. Waiting slots are empty whenever the active slot is empty. -/
theorem ReaderLog.order {pair : State σ μ ε ρ lim × Output μ ε}
    {records : List (Commands.Receipt μ ε)} {closed : List (Transfer.Reader μ lim)}
    (log : ReaderLog p cfg mode startTime calls pair records closed) :
    ReadyReaders pair.1.reader pair.1.waiting ∧
      (closed ++ pendingReaders pair.1).Sublist (records.filterMap (reading lim)) := by
  induction log with
  | start ok =>
    obtain ⟨reader,waiting,_⟩ := start_slots ok
    simp [pendingReaders,reader,waiting,ReadyReaders]
  | @next calls prev pair op records closed _ ok ih =>
    obtain ⟨ready,sub⟩ := Call.reader_order ih.1 ok
    refine ⟨ready,?_⟩
    rw [List.filterMap_append]
    have prior := ih.2.append (List.Sublist.refl ((reported pair.2).filterMap (reading lim)))
    rw [← op.partition prev.1] at prior
    apply List.Sublist.trans _ prior
    simpa only [List.append_assoc] using (List.Sublist.refl (closed ++ op.ended prev.1)).append sub


/-- The open reader is backed by an earlier ticket or exact application
callback, before any receipts made by the reply turn. -/
theorem Execution.open_origin (run : Execution p cfg mode startTime calls (.ok (s,out)))
    {reader : Transfer.Reader μ lim} (active : s.reader = some reader) :
    ∃ records closed r, ReaderLog p cfg mode startTime calls (s,out) records closed ∧
      r ∈ records ∧ ((∃ ticket, r.request = .fieldPaste ticket ∧ reader = .field ticket) ∨
        ∃ k, r.request = .clipboardRead k ∧ reader = .paste (fun payload => k payload.text)) := by
  obtain ⟨records,closed,log⟩ := run.reader_log
  have found : reader ∈ records.filterMap (reading lim) :=
    log.order.2.subset (by simp [pendingReaders,active])
  obtain ⟨r,inside,reads⟩ := List.mem_filterMap.mp found
  refine ⟨_,_,_,log,inside,?_⟩
  unfold reading at reads
  split at reads <;> try contradiction
  · exact .inr ⟨_,by assumption,(Option.some.inj reads).symm⟩
  · exact .inl ⟨_,by assumption,(Option.some.inj reads).symm⟩

/-- A delivered payload uses the exact bounded UTF-8 bytes. The original
receipt determines whether delivery retries the program's message or
addresses a text field. A reply cannot supply its own originating request. -/
theorem Execution.delivery {prior : Output μ ε}
    (run : Execution p cfg mode startTime calls (.ok (s,prior)))
    {bytes : ByteArray} (ok : pasted s (.ok bytes) = .ok (t,out))
    (visible : out.outputs ≠ #[]) :
    ∃ records closed r rt input u,
      ReaderLog p cfg mode startTime calls (s,prior) records closed ∧ r ∈ records ∧
      s.runtime = some rt ∧ bytes.size ≤ lim.clipboard ∧ Utf8.validate bytes = true ∧
      ((∃ ticket, r.request = .fieldPaste ticket ∧ input = HostInput.pasted ticket (Utf8.decode bytes)) ∨
        ∃ k, r.request = .clipboardRead k ∧ input = .retry [{message := k (Utf8.decode bytes)}]) ∧
      let pair := s.turn rt input
      Served (released s) pair.1 pair.2 u t out := by
  rcases pasted_slots ok with ⟨_,_,_,quiet,_⟩ |
    ⟨reader,rt,active,runtime,(⟨_,_,_,_,_,quiet,_⟩ | ⟨_,payload,u,eq,decoded,served⟩)⟩
  · contradiction
  · contradiction
  cases eq
  have same := Clipboard.decode_bytes _ _ decoded
  obtain ⟨_,_,_,log,inside,source⟩ := run.open_origin active
  refine ⟨_,_,_,rt,reply reader payload,u,log,inside,runtime,?_,?_,?_,served⟩
  · rw [← same]; exact payload.bounded
  · rw [← same]; exact payload.valid
  · rw [← same]
    rcases source with ⟨ticket,req,rfl⟩ | ⟨k,req,rfl⟩
    · exact .inl ⟨ticket,req,rfl⟩
    · exact .inr ⟨k,req,rfl⟩


variable {op : Call μ ρ} {source : DataDevice.Source lim}

/-- A call with no receipt either retains the readers it did not consume
or clears the remaining queue on failure. Otherwise the staged service
gets exactly these readers, and no source was inserted before service. -/
def ServicePath (s : State σ μ ε ρ lim) (op : Call μ ρ)
    (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  (out.outputs = #[] ∧ Survives s.session t.session ∧
    (pendingReaders t = op.kept s ∨ pendingReaders t = [])) ∨
  ∃ staged rt host u, pendingReaders staged = op.kept s ∧
    Served staged rt host u t out ∧ Survives s.session u

private theorem normal_path (flow : TransferStep s.session s.descriptor s.reader s.waiting t out)
    (eq : op.kept s = pendingReaders s) : ServicePath s op t out := by
  rcases flow.2 with ⟨r,w,e,same⟩ | ⟨staged,rt,host,u,r,w,served,same⟩
  · exact .inl ⟨e,same,.inl (by simp [eq,pendingReaders,r,w])⟩
  · exact .inr ⟨_,_,_,_,by simp [eq,pendingReaders,r,w],served,same⟩

private theorem empty_fifo (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (u : Session lim) :
    let c := service s rt u []
    c.reader.toList ++ c.waiting.readers = pendingReaders s ∨ c.reader.toList ++ c.waiting.readers = [] := by
  cases enabled : s.cfg.clipboard with
  | false => simp [service_disabled enabled]
  | true =>
    cases ended : stopped s rt with
    | true => simp [service_retired enabled ended]
    | false =>
      have h := service_readers (Available.of_active enabled ended) u
      unfold Started at h
      split at h
      · simp [h,pendingReaders]
      · simp [h,pendingReaders]
      · split at h
        · obtain ⟨_,open_,tail,_⟩ := h
          simp_all [pendingReaders]
        all_goals simp [h]

/-- Derive the path from every public backend call, including descriptor
continuations and malformed replies. -/
theorem Call.path (ok : op.invoke s = .ok (t,out)) : ServicePath s op t out := by
  cases op with
  | step _ => exact normal_path (step_transfer ok) rfl
  | keymap _ => exact normal_path (keymap_transfer ok) rfl
  | served => exact normal_path (served_transfer ok) rfl
  | denied _ => exact normal_path (denied_transfer ok) rfl
  | repeated _ => exact normal_path (repeated_transfer ok) rfl
  | pasted result =>
    rcases (pasted_transfer ok).2 with ⟨quiet,same⟩ | ⟨rt,host,u,served,same⟩
    · refine .inl ⟨quiet,same,?_⟩
      rcases pasted_slots ok with ⟨none_,empty,w,_⟩ |
        ⟨reader,rt,active,runtime,(⟨_,_,r,w,_⟩ | ⟨_,_,_,_,_,served⟩)⟩
      · simp [pendingReaders,kept,empty,w]
      · rw [pendingReaders,r,w]
        exact empty_fifo (released s) rt s.session.clear
      · simp [served.result.1] at quiet
    · exact .inr ⟨_,_,_,_,rfl,served,same⟩

/-- A new sink is taken from the previous session's exact live source. -/
theorem Call.sink (ok : op.invoke s = .ok (t,out)) (has : t.descriptor = some (.sink payload)) :
    s.descriptor = some (.sink payload) ∨
      ∃ source, s.session.clipboard.source = some source ∧ source.payload = payload := by
  cases op with
  | step _ => exact (step_transfer ok).1 _ has
  | keymap _ => exact (keymap_transfer ok).1 _ has
  | served => exact (served_transfer ok).1 _ has
  | denied _ => exact (denied_transfer ok).1 _ has
  | repeated _ => exact (repeated_transfer ok).1 _ has
  | pasted _ => exact .inl ((pasted_transfer ok).1.symm.trans has)


/-- A suffix with no successful copy preserves the approved source,
including refusals, paste requests and empty batches. -/
theorem quiet_grant {pre rs : List (Commands.Receipt μ ε)} (live : Available s rt)
    (quiet : applied s rt u pre rs = []) :
    serviceGrant s rt u (pre ++ rs) = serviceGrant s rt u pre := by
  induction rs generalizing pre with
  | nil => simp
  | cons r rs ih =>
    rw [applied,List.append_eq_nil_iff,Option.toList_eq_nil_iff] at quiet
    have kept := ih quiet.2
    rw [List.append_assoc,List.singleton_append] at kept
    rw [kept,serviceGrant_snoc live]
    unfold sampled at quiet
    simp [quiet.1]

/-- Active service with no successful copy preserves the prior grant.
An unavailable service clears it, so no authority can be created. -/
theorem Served.quiet_grant (served : Served s rt host u t out)
    (no : ¬ Available s rt ∨ applied s rt u [] host.records = []) :
    t.copyGrant = s.copyGrant ∨ t.copyGrant = none := by
  rw [served.grant]
  by_cases live : Available s rt
  · left
    exact (History.quiet_grant live (no.resolve_left (not_not_intro live))).trans
      (serviceGrant_start live u)
  · exact .inr (serviceGrant_disabled live _ _)

/-- This exact receipt occurrence performed the last successful copy in a
service batch. Its source, serial, and payload persist through the suffix. -/
def LastCopy (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (calls : List (Call μ ρ)) (t : State σ μ ε ρ lim)
    (out : Output μ ε) (source : DataDevice.Source lim) : Prop :=
  ∃ s rt host u pre r post next earlier,
    Served s rt host u t out ∧ Available s rt ∧
    host.records = pre ++ r :: post ∧
    applied s rt u [] host.records = earlier ++ [source.payload] ∧
    applied s rt u [] pre = earlier ∧ applied s rt u (pre ++ [r]) post = [] ∧
    Authorized p cfg mode startTime calls t out r source.payload ∧
    let prior := service s rt u pre
    prior.session.copy source.payload = .ok (.done next) ∧
    SourceUpdate prior.session next source.payload ∧ next.clipboard.source = some source ∧
    service s rt u (pre ++ [r]) = {prior with session := next} ∧
    t.copyGrant = receiptGrant lim (sampled rt) r

private theorem last_applied (run : Execution p cfg mode startTime calls (.ok (t,out)))
    (served : Served s rt host u t out) (live : Available s rt)
    (has : t.session.clipboard.source = some source)
    {earlier : List (Clipboard.Payload lim)}
    (eq : applied s rt u [] host.records = earlier ++ [payload]) :
    LastCopy p cfg mode startTime calls t out source := by
  obtain ⟨pre,r,post,next,position,left,right,auth,copied,updated,changed,sent⟩ :=
    run.applied_position served live (right := []) eq
  have final := copied_quiet served.result.2.2.2.2.2 _ has
  obtain ⟨xs,path,quiet⟩ := path_from live u (pre ++ [r]) post
  rw [right] at quiet
  rw [List.append_assoc,List.singleton_append,← position,changed] at path
  have kept : next.clipboard.source = some source :=
    copied_quiet ⟨xs,_,path,by rw [quiet]; exact .refl _,.inl rfl⟩ _ final
  have data : source.payload = payload := by
    obtain ⟨_,_,_,src,_,_,_,same,identity,_⟩ := updated
    cases Option.some.inj (kept.symm.trans same)
    exact identity
  subst payload
  refine ⟨_,_,_,_,_,_,_,_,_,served,live,position,eq,left,right,auth,copied,updated,kept,changed,?_⟩
  have stable := quiet_grant live right
  rw [List.append_assoc,List.singleton_append,← position] at stable
  rw [served.grant,stable,serviceGrant_snoc live]
  unfold sampled at *
  simp [sent]

/-- The successful source's stored grant belongs to the very same
receipt and mint, with the absolute deadline under the discovery epoch.
The ledger test is an equivalence at every later sample. -/
theorem LastCopy.grant (lastCopy : LastCopy p cfg mode startTime calls t out source) :
    ∃ r token epoch rt last entries ledger time,
      Authorized p cfg mode startTime calls t out r source.payload ∧
      r.request = .privileged token (.clipboardWrite source.payload.text) ∧
      Recorded p cfg mode startTime calls (t,out) epoch rt last entries ∧
      Gesture p entries token time ∧ t.ledger = some ledger ∧
      t.copyGrant = some ⟨token,time + lim.activationWindow⟩ ∧
      t.sinkGrant = some ⟨token,epoch + (time + lim.activationWindow)⟩ ∧
      ∀ sample, (ledger.tick lim (sample - epoch)).accepts lim token = true ↔
        sample ≤ epoch + (time + lim.activationWindow) := by
  obtain ⟨s,rt,host,u,pre,r,post,next,earlier,served,_,_,_,_,_,auth,_,_,_,_,stored⟩ := lastCopy
  have approvedCopy := auth
  obtain ⟨token,epoch,runtime,last,entries,ledger,time,run,req,_,_,found,_,_,accept,
    gesture,_,_,expiry⟩ := auth
  have same : sampled rt = ledger := Option.some.inj (served.result.2.1.symm.trans found)
  have deadline : ledger.deadline? lim token = some (time + lim.activationWindow) := by
    obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp ((ledger.deadline_isSome lim token).trans accept)
    obtain ⟨stamp,record,_,_,rfl⟩ := ledger.deadline_recorded lim token hit
    have minted : Activation.Trace.Mint lim (entries.flatMap Entry.actions) token stamp := by
      rw [State.ledger,run.ready.running.active,Option.map_some] at found
      cases Option.some.inj found
      have prior := Activation.State.tick_recorded _ _ _ record
      rw [run.ready.aligned.ledger] at prior
      exact Activation.Trace.recorded prior
    rw [gesture.mint.same_time minted]
    exact hit
  have grant : t.copyGrant = some ⟨token,time + lim.activationWindow⟩ := by
    simp [stored,same,receiptGrant,req,deadline]
  refine ⟨r,token,epoch,runtime,last,entries,ledger,time,?_,req,run,gesture,found,grant,?_,expiry⟩
  · exact approvedCopy
  · simp only [State.sinkGrant,grant,Option.map_some]
    have origin := run.ready.running.origin
    rw [origin]




/-- A descriptor with a sink cannot coincide with service. While the
backend is quiet it preserves the grant. Otherwise the grant reaches
the fold unchanged, before the next copy or retirement decision. -/
def GrantPath (s t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  (out.outputs = #[] ∧ Survives s.session t.session ∧ t.copyGrant = s.copyGrant) ∨
    ∃ stage rt host u, Served stage rt host u t out ∧ Survives s.session u ∧
      stage.copyGrant = s.copyGrant ∧ t.descriptor = none

private theorem ordinary_grants (flow : GrantStep s.copyGrant s.session none s.reader s.waiting t out) :
    GrantPath s t out := by
  rcases flow.2 with ⟨_,_,e,same,g,_⟩ | ⟨_,_,_,_,_,_,served,same,g,empty⟩
  · exact .inl ⟨e,copied_quiet same,g⟩
  · exact .inr ⟨_,_,_,_,served,copied_quiet same,g,empty⟩

/-- All public calls including malformed replies and a late reply with no
reader preserve the incoming approval until service. -/
theorem Call.grant_path (ok : op.invoke s = .ok (t,out)) : GrantPath s t out := by
  cases op with
  | step _ => exact ordinary_grants (step_grant ok)
  | keymap _ => exact ordinary_grants (keymap_grant ok)
  | served => exact ordinary_grants (served_grant ok)
  | denied _ => exact ordinary_grants (denied_grant ok)
  | repeated _ => exact ordinary_grants (repeated_grant ok)
  | pasted _ =>
    rcases (pasted_grant ok).2 with ⟨quiet,same,g,_⟩ | ⟨rt,host,u,served,same,empty⟩
    · exact .inl ⟨quiet,same,g⟩
    · exact .inr ⟨_,_,_,_,served,same,rfl,empty⟩

/-- A newly selected sink keeps the previous grant, as does a held one
while waiting for the descriptor. -/
theorem Call.held_grant (ok : op.invoke s = .ok (t,out))
    (has : t.descriptor = some (.sink payload)) :
    out.outputs = #[] ∧ t.copyGrant = s.copyGrant := by
  rcases Call.grant_path ok with ⟨quiet,_,same⟩ | ⟨_,_,_,_,_,_,_,empty⟩
  · exact ⟨quiet,same⟩
  · rw [empty] at has
    contradiction

/-- No successful service copy occurred during this turn. The tail of a
source history keeps these facts across every later real operation. -/
def NoCopy (s : State σ μ ε ρ lim) (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  Survives s.session t.session ∧
  ((out.outputs = #[] ∧ t.copyGrant = s.copyGrant) ∨
    ∃ staged rt host u, Served staged rt host u t out ∧ staged.copyGrant = s.copyGrant ∧
    (¬ Available staged rt ∨ applied staged rt u [] host.records = []))

private theorem source_change (run : Execution p cfg mode startTime calls (.ok (t,out)))
    (ok : op.invoke s = .ok (t,out)) (has : t.session.clipboard.source = some source) :
    LastCopy p cfg mode startTime calls t out source ∨ NoCopy s t out := by
  rcases Call.grant_path ok with ⟨quiet,same,g⟩ | ⟨stage,rt,host,u,served,same,g,_⟩
  · exact .inr ⟨same,.inl ⟨quiet,g⟩⟩
  rcases served.cases with ⟨live,copies,_⟩ | ⟨quiet,_,_,off⟩
  · cases eq : (applied stage rt u [] host.records).reverse with
    | nil =>
      have empty := List.reverse_eq_nil_iff.mp eq
      rw [empty] at copies
      exact .inr ⟨fun _ h => same _ (copied_quiet copies _ h),.inr ⟨_,_,_,_,served,g,.inr empty⟩⟩
    | cons payload earlier =>
      have all := congrArg List.reverse eq
      rw [List.reverse_reverse,List.reverse_cons] at all
      exact .inl (last_applied run served live has all)
  · refine .inr ⟨fun _ h => same _ (copied_quiet quiet _ h),.inr ⟨_,_,_,_,served,g,.inl ?_⟩⟩
    rintro ⟨enabled,connected,closing,closed⟩
    simp [enabled,stopped,connected,closing,closed] at off

/-- Exact source provenance up to the present. A successful replacement,
even with identical text, starts a fresh history. -/
inductive Offered (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (source : DataDevice.Source lim) :
    List (Call μ ρ) → State σ μ ε ρ lim × Output μ ε → Prop where
  | copied {calls pair} : Execution p cfg mode startTime calls (.ok pair) →
      LastCopy p cfg mode startTime calls pair.1 pair.2 source →
      pair.1.session.clipboard.source = some source → Offered p cfg mode startTime source calls pair
  | kept {calls pair op next} : Offered p cfg mode startTime source calls pair →
      Call.invoke pair.1 op = .ok next → NoCopy pair.1 next.1 next.2 →
      next.1.session.clipboard.source = some source →
      Offered p cfg mode startTime source (calls ++ [op]) next

/-- An installed source has an initialized history with a last successful
copy and no intervening replacements, including through other callbacks. -/
theorem Execution.live_source {pair : State σ μ ε ρ lim × Output μ ε}
    (run : Execution p cfg mode startTime calls (.ok pair))
    (has : pair.1.session.clipboard.source = some source) :
    Offered p cfg mode startTime source calls pair := by
  generalize eq : (Except.ok pair : Result _) = result at run
  induction run generalizing pair with
  | start ok =>
    cases eq
    rw [(start_empty ok).1] at has
    contradiction
  | next prior ok ih =>
    cases eq
    rcases source_change (.next prior ok) ok has with latest | quiet
    · exact .copied (.next prior ok) latest has
    · exact .kept (ih (quiet.1 _ has) rfl) ok quiet has

/-- The source history ends at the exact operation which installed the
descriptor. The descriptor may remain pending over later public calls. -/
inductive Sink (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (payload : Clipboard.Payload lim) :
    List (Call μ ρ) → State σ μ ε ρ lim × Output μ ε → Prop where
  | requested {calls prev op pair source} : Offered p cfg mode startTime source calls prev →
      source.payload = payload → prev.1.descriptor ≠ some (.sink payload) →
      Call.invoke prev.1 op = .ok pair → pair.1.descriptor = some (.sink payload) →
      Sink p cfg mode startTime payload (calls ++ [op]) pair
  | pending {calls prev op pair} : Sink p cfg mode startTime payload calls prev →
      Call.invoke prev.1 op = .ok pair → pair.1.descriptor = some (.sink payload) →
      Sink p cfg mode startTime payload (calls ++ [op]) pair

/-- The handoff to the scheduler's sink path comes from an authorized
receipt of this connection. No initial source or ledger hypothesis. -/
theorem Execution.sink {pair : State σ μ ε ρ lim × Output μ ε}
    (run : Execution p cfg mode startTime calls (.ok pair))
    (has : pair.1.descriptor = some (.sink payload)) :
    Sink p cfg mode startTime payload calls pair := by
  generalize eq : (Except.ok pair : Result _) = result at run
  induction run generalizing pair with
  | start ok =>
    cases eq
    rw [(start_empty ok).2] at has
    contradiction
  | @next calls prev op result prior ok ih =>
    cases eq
    by_cases existing : prev.1.descriptor = some (.sink payload)
    · exact .pending (ih existing rfl) ok has
    · obtain ⟨_,live,data⟩ := (Call.sink ok has).resolve_left existing
      exact .requested (prior.live_source live) data existing ok has

/-- Extract the authorization witness and distinguish the copy operation
from the later descriptor handoff. -/
theorem Sink.authorized {pair : State σ μ ε ρ lim × Output μ ε}
    (sink : Sink p cfg mode startTime payload calls pair) :
    ∃ priorCalls op tail state report r, calls = priorCalls ++ op :: tail ∧
      Execution p cfg mode startTime priorCalls (.ok (state,report)) ∧
      Authorized p cfg mode startTime priorCalls state report r payload := by
  have origin {priorCalls prev source} (provided : Offered p cfg mode startTime source priorCalls prev)
      (data : source.payload = payload) :
      ∃ start rest state report r, priorCalls = start ++ rest ∧
        Execution p cfg mode startTime start (.ok (state,report)) ∧
        Authorized p cfg mode startTime start state report r payload := by
    induction provided with
    | copied run latest _ =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,auth,_⟩ := latest
      exact ⟨_,[],_,_,_,by simp,run,data ▸ auth⟩
    | @kept _ _ op _ _ _ _ _ ih =>
      obtain ⟨start,rest,_,_,_,eq,run,auth⟩ := ih
      exact ⟨_,rest ++ [op],_,_,_,by rw [eq,List.append_assoc],run,auth⟩
  induction sink with
  | @requested priorCalls prev op _ _ offered data _ _ _ =>
    obtain ⟨start,rest,_,_,_,eq,run,auth⟩ := origin offered data
    cases rest with
    | nil => exact ⟨_,op,[],_,_,_,by simp [eq],run,auth⟩
    | cons x xs => exact ⟨_,x,xs ++ [op],_,_,_,by simp [eq],run,auth⟩
  | @pending _ _ call _ _ _ _ ih =>
    obtain ⟨priorCalls,op,tail,_,_,_,eq,run,auth⟩ := ih
    exact ⟨_,op,tail ++ [call],_,_,_,by simp [eq],run,auth⟩

/-- Full reader order at a service prefix, with the active reader first. -/
def Service.queue (c : Service μ lim) := c.reader.toList ++ c.waiting.readers

private theorem take_growth (c : Service μ lim) (ledger : Activation.State)
    (r : Commands.Receipt μ ε) :
    let d := c.take ledger r
    d.queue = [] ∨ d.queue = c.queue ∨
      ∃ reader, reading lim r = some reader ∧ c.waiting.readers.length < 16 ∧
        d.queue = c.queue ++ [reader] := by
  have h := c.readers_step ledger r
  dsimp only at h ⊢
  split at h
  · rename_i reader read
    unfold Asked at h
    split at h
    · rename_i room
      refine Or.imp_right (fun eq => Or.inr ⟨reader,read,room,eq⟩) ?_
      unfold Started at h
      split at h
      · simp [Service.queue,h]
      · simp [Service.queue,h]
      · split at h
        · obtain ⟨_,o,w,_⟩ := h
          simp_all [Service.queue]
        all_goals simp [Service.queue,h]
    · simp [Service.queue,h]
  · exact .inr (.inl (by simp [Service.queue,h.1,h.2]))

/-- The receipt actually enlarged this queue at this exact position.
A failed read, an overflowing queue or a later equal callback cannot
explain this insertion. -/
def Inserted (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (u : Session lim)
    (records : List (Commands.Receipt μ ε)) (ahead : List (Transfer.Reader μ lim))
    (reader : Transfer.Reader μ lim) : Prop :=
  ∃ pre r post, records = pre ++ r :: post ∧ reading lim r = some reader ∧
    (service s rt u pre).waiting.readers.length < 16 ∧
    (service s rt u pre).queue = ahead ∧ (service s rt u (pre ++ [r])).queue = ahead ++ [reader] ∧
    ∀ mid rest, post = mid ++ rest →
      ∃ tail, (service s rt u (pre ++ r :: mid)).queue = ahead ++ reader :: tail

private theorem prefix_of_snoc {α : Type} {xs pre post : List α} {x y : α}
    (eq : xs ++ [x] = pre ++ y :: post) :
    (xs = pre ∧ x = y ∧ post = []) ∨ ∃ rest, xs = pre ++ y :: rest ∧ post = rest ++ [x] := by
  cases posts : post.reverse with
  | nil =>
    have empty := List.reverse_eq_nil_iff.mp posts
    rw [empty] at eq
    obtain ⟨rfl,same⟩ := List.append_inj' eq rfl
    exact .inl ⟨rfl,(List.cons.inj same).1,empty⟩
  | cons z zs =>
    have split := congrArg List.reverse posts
    rw [List.reverse_reverse,List.reverse_cons] at split
    rw [split,← List.cons_append,← List.append_assoc] at eq
    obtain ⟨rfl,same⟩ := List.append_inj' eq rfl
    have xz := (List.cons.inj same).1
    subst z
    exact .inr ⟨_,rfl,split⟩

variable {ahead tail : List (Transfer.Reader μ lim)} {reader : Transfer.Reader μ lim}

/-- The same occurrence persists across every service prefix. In
particular a cleared slot followed by an equal insertion cannot qualify. -/
def Retained (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (u : Session lim)
    (records : List (Commands.Receipt μ ε)) (ahead : List (Transfer.Reader μ lim))
    (reader : Transfer.Reader μ lim) : Prop :=
  (∃ old, pendingReaders s = ahead ++ reader :: old) ∧
  ∀ mid rest, records = mid ++ rest →
    ∃ tail, (service s rt u mid).queue = ahead ++ reader :: tail

private theorem reader_position (live : Available s rt) {records : List (Commands.Receipt μ ε)}
    (atEnd : (service s rt u records).queue = ahead ++ reader :: tail) :
    Retained s rt u records ahead reader ∨
      Inserted s rt u records ahead reader := by
  rw [← List.reverse_reverse records] at atEnd ⊢
  generalize records.reverse = xs at atEnd ⊢
  induction xs generalizing tail with
  | nil =>
    rcases empty_fifo s rt u with same | empty
    · refine .inl ⟨⟨tail,same.symm.trans atEnd⟩,?_⟩
      intro mid rest eq
      have h := (List.append_eq_nil_iff.mp eq.symm).1
      exact ⟨tail,by rw [h]; exact atEnd⟩
    · change (service s rt u []).queue = _ at atEnd
      rw [show (service s rt u []).queue = [] from empty] at atEnd
      simp at atEnd
  | cons x xs ih =>
    rw [List.reverse_cons] at atEnd ⊢
    have preserve {rest}
        (prior : (service s rt u xs.reverse).queue = ahead ++ reader :: rest) :
        Retained s rt u (xs.reverse ++ [x]) ahead reader ∨
        Inserted s rt u (xs.reverse ++ [x]) ahead reader := by
      rcases ih prior with old | ⟨pre,r,post,split,read,room,init,added,all⟩
      · refine .inl ⟨old.1,?_⟩
        intro mid last eq
        cases last with
        | nil =>
          rw [List.append_nil] at eq
          exact ⟨tail,by rw [← eq]; exact atEnd⟩
        | cons y ys =>
          rcases prefix_of_snoc eq with ⟨e,_,_⟩ | ⟨_,e,_⟩
          · exact old.2 _ [] (by simp [e])
          · exact old.2 _ _ e
      refine .inr ⟨pre,r,post ++ [x],by simp [split],read,room,init,added,?_⟩
      intro mid last eq
      cases last with
      | nil =>
        rw [List.append_nil] at eq
        subst mid
        exact ⟨tail,by simpa [split] using atEnd⟩
      | cons y ys =>
        rcases prefix_of_snoc eq with ⟨e,_,_⟩ | ⟨_,e,_⟩
        · exact all _ [] (by simp [e])
        · exact all _ _ e
    have growth := take_growth (service s rt u xs.reverse) (sampled rt) x
    dsimp only [sampled] at growth
    rw [← service_snoc live] at growth
    rcases growth with empty | same | ⟨z,read,room,added⟩
    · simp [empty] at atEnd
    · exact preserve (same.symm.trans atEnd)
    · rcases prefix_of_snoc (added.symm.trans atEnd) with ⟨init,rfl,_⟩ | ⟨_,e,_⟩
      · refine .inr ⟨_,x,[],rfl,read,room,init,by rw [added,init],?_⟩
        intro mid rest e
        have h := (List.append_eq_nil_iff.mp e.symm).1
        exact ⟨[],by rw [h,added,init]⟩
      · exact preserve e

/-- A carried reader crosses either an empty report with unchanged
remaining FIFO or every prefix of a live service fold. -/
def Carried (s : State σ μ ε ρ lim) (op : Call μ ρ) (t : State σ μ ε ρ lim) (out : Output μ ε)
    (ahead : List (Transfer.Reader μ lim)) (reader : Transfer.Reader μ lim) : Prop :=
  (out.outputs = #[] ∧ pendingReaders t = op.kept s) ∨
  ∃ staged rt host u, pendingReaders staged = op.kept s ∧ Served staged rt host u t out ∧
    Available staged rt ∧ Retained staged rt u host.records ahead reader

/-- Trace an occurrence one call backwards. Earlier readers are consumed
only at a completion, even if the very same ticket occurs again. -/
theorem Call.position (ok : op.invoke s = .ok (t,out))
    (has : pendingReaders t = ahead ++ reader :: tail) :
    ((∃ rest, pendingReaders s = (op.ended s ++ ahead) ++ reader :: rest) ∧
      Carried s op t out ahead reader) ∨
    ∃ staged rt host u, pendingReaders staged = op.kept s ∧ Served staged rt host u t out ∧
      Available staged rt ∧ Inserted staged rt u host.records ahead reader := by
  have carry {rest} (same : op.kept s = ahead ++ reader :: rest) :
      ∃ old, pendingReaders s = (op.ended s ++ ahead) ++ reader :: old :=
    ⟨rest,by rw [← op.partition s,same,List.append_assoc]⟩
  rcases Call.path ok with ⟨quiet,_,same | empty⟩ | ⟨stage,rt,host,u,input,served,_⟩
  · exact .inl ⟨carry (same.symm.trans has),.inl ⟨quiet,same⟩⟩
  · simp [empty] at has
  · obtain ⟨_,_,r,w,_⟩ := served.result
    rcases served.cases with ⟨live,_⟩ | ⟨_,empty,idle,_⟩
    · have atEnd : (service stage rt u host.records).queue = ahead ++ reader :: tail := by
        rw [Service.queue,← r,← w]; exact has
      rcases reader_position live atEnd with retained | inserted
      · obtain ⟨_,prev⟩ := retained.1
        exact .inl ⟨carry (input.symm.trans prev),.inr ⟨_,_,_,_,input,served,live,retained⟩⟩
      · exact .inr ⟨_,_,_,_,input,served,live,inserted⟩
    · simp [pendingReaders,empty,idle] at has

/-- A reader's identity follows its position. Inserting behind earlier
work gives the exact receipt and FIFO prefix. Carrying it forward subtracts
only the reader completed by that call. -/
inductive Tracked (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (reader : Transfer.Reader μ lim) :
    List (Call μ ρ) → State σ μ ε ρ lim × Output μ ε → List (Transfer.Reader μ lim) → Prop where
  | issued {calls prev op pair ahead tail staged rt host u} :
      Execution p cfg mode startTime calls (.ok prev) → Call.invoke prev.1 op = .ok pair →
      pendingReaders staged = op.kept prev.1 → Served staged rt host u pair.1 pair.2 →
      Available staged rt → Inserted staged rt u host.records ahead reader →
      pendingReaders pair.1 = ahead ++ reader :: tail →
      Tracked p cfg mode startTime reader (calls ++ [op]) pair ahead
  | carried {calls prev op pair ahead tail} :
      Tracked p cfg mode startTime reader calls prev (op.ended prev.1 ++ ahead) →
      Call.invoke prev.1 op = .ok pair → Carried prev.1 op pair.1 pair.2 ahead reader →
      pendingReaders pair.1 = ahead ++ reader :: tail →
      Tracked p cfg mode startTime reader (calls ++ [op]) pair ahead

/-- Any reader in any initialized queue has an exact insertion history.
No uniqueness assumption on messages, tickets, or callback functions. -/
theorem Execution.reader_position {pair : State σ μ ε ρ lim × Output μ ε}
    (run : Execution p cfg mode startTime calls (.ok pair))
    (has : pendingReaders pair.1 = ahead ++ reader :: tail) :
    Tracked p cfg mode startTime reader calls pair ahead := by
  generalize eq : (Except.ok pair : Result _) = result at run
  induction run generalizing pair ahead tail with
  | start ok =>
    cases eq
    obtain ⟨r,w,_⟩ := start_slots ok
    simp [pendingReaders,r,w] at has
  | next prior ok ih =>
    cases eq
    rcases Call.position ok has with ⟨⟨_,before⟩,carried⟩ | ⟨_,_,_,_,kept,served,live,inserted⟩
    · exact .carried (ih before rfl) ok carried has
    · exact .issued prior ok kept served live inserted has

/-- The exact insertion point in a real reported batch. The input
constructor distinguishes field tickets from program callbacks. -/
theorem Tracked.request {pair : State σ μ ε ρ lim × Output μ ε}
    (tracked : Tracked p cfg mode startTime reader calls pair ahead) :
    ∃ earlier op later state report host before r after,
      calls = earlier ++ op :: later ∧
      Execution p cfg mode startTime (earlier ++ [op]) (.ok (state,report)) ∧
      report.outputs = #[host] ∧ host.records = before ++ r :: after ∧
      ((∃ ticket, r.request = .fieldPaste ticket ∧ reader = .field ticket) ∨
       ∃ k, r.request = .clipboardRead k ∧ reader = .paste (fun payload => k payload.text)) := by
  induction tracked with
  | @issued prior _ op _ _ _ _ _ host _ run ok _ served _ inserted _ =>
    obtain ⟨pre,r,post,records,reads,_⟩ := inserted
    refine ⟨prior,op,[],_,_,passed host,pre,r,post,rfl,.next run ok,served.result.1,records,?_⟩
    unfold reading at reads
    split at reads <;> try contradiction
    · exact .inr ⟨_,by assumption,(Option.some.inj reads).symm⟩
    · exact .inl ⟨_,by assumption,(Option.some.inj reads).symm⟩
  | @carried _ _ call _ _ _ _ _ _ _ ih =>
    obtain ⟨prior,op,later,_,_,_,_,_,_,eq,run,shown,pos,kind⟩ := ih
    exact ⟨prior,op,later ++ [call],_,_,_,_,_,_,by simp [eq],run,shown,pos,kind⟩

/-- Exact refusal categories. An error returned by the pipe is distinct
from rejecting an oversized or malformed completed selection. -/
def BadReply (lim : Limits) (result : Result ByteArray) (why : Error) : Prop :=
  result = .error why ∨ ∃ bytes, result = .ok bytes ∧
    ((lim.clipboard < bytes.size ∧ why = .limitExceeded .clipboard bytes.size lim.clipboard) ∨
    (bytes.size ≤ lim.clipboard ∧ Utf8.validate bytes = false ∧
      why = .malformed "clipboard" 0 "invalid UTF-8"))

private theorem bad_reply {result : Result ByteArray} {why : Error}
    (failed : result.bind (Clipboard.decode lim) = .error why) : BadReply lim result why := by
  cases result with
  | error e => cases failed; exact .inl rfl
  | ok bytes =>
    refine .inr ⟨bytes,rfl,?_⟩
    change Clipboard.decode lim bytes = .error why at failed
    unfold Clipboard.decode at failed
    split at failed
    · split at failed <;> try contradiction
      cases failed
      exact .inr ⟨by assumption,by simp_all,rfl⟩
    · cases failed
      exact .inl ⟨by omega,rfl⟩

/-- Completion of a deferred paste. A late reply does nothing. Both
failure and success retire exactly the current occurrence before any
further service. The failure keeps the runtime and skips the callback.
On success the original reader determines the actual runtime input. -/
theorem Execution.paste_handoff {prior : Output μ ε} {result : Result ByteArray}
    (run : Execution p cfg mode startTime calls (.ok (s,prior)))
    (ok : pasted s result = .ok (t,out)) :
    Execution p cfg mode startTime (calls ++ [.pasted result]) (.ok (t,out)) ∧
    ((s.reader = none ∧ t.reader = none ∧ t.waiting.readers = [] ∧ out.outputs = #[] ∧
      t.runtime = s.runtime ∧ t.refused = []) ∨
    ∃ reader rt, s.reader = some reader ∧ Tracked p cfg mode startTime reader calls (s,prior) [] ∧
      s.runtime = some rt ∧
      ((∃ why, BadReply lim result why ∧
        let c := service (released s) rt s.session.clear []
        t.reader = c.reader ∧ t.waiting = c.waiting ∧ t.refused = reader.told why :: c.refused ∧
        out.outputs = #[] ∧ t.runtime = s.runtime) ∨
      ∃ bytes payload u, result = .ok bytes ∧ Clipboard.decode lim bytes = .ok payload ∧
        bytes.size ≤ lim.clipboard ∧ Utf8.validate bytes = true ∧ Utf8.encode payload.text = bytes ∧
        let pair := s.turn rt (reply reader payload)
        Served (released s) pair.1 pair.2 u t out)) := by
  refine ⟨.next run ok,?_⟩
  rcases pasted_slots ok with ⟨none_,empty,waiting,quiet,same,no⟩ |
      ⟨reader,rt,active,runtime,answer⟩
  · obtain ⟨_,_,log⟩ := run.reader_log
    exact .inl ⟨none_,empty,by rw [waiting]; exact log.order.1 none_,quiet,same,no⟩
  · have head : pendingReaders s = [] ++ reader :: s.waiting.readers := by
      simp [pendingReaders,active]
    refine .inr ⟨_,_,active,run.reader_position head,runtime,?_⟩
    rcases answer with ⟨why,failed,next⟩ | ⟨bytes,payload,u,e,decoded,served⟩
    · exact .inl ⟨why,bad_reply failed,next⟩
    · have bytesEq := Clipboard.decode_bytes _ _ decoded
      exact .inr ⟨_,_,_,e,decoded,by rw [← bytesEq]; exact payload.bounded,
        by rw [← bytesEq]; exact payload.valid,payload.exact.trans bytesEq,served⟩

/-- A quiet path either retains the grant or clears it during disabled
or retiring service. After clearing, more quiet paths cannot restore it. -/
theorem NoCopy.grant (quiet : NoCopy s t out) :
    t.copyGrant = s.copyGrant ∨
    (t.copyGrant = none ∧ ∃ stage rt host u, Served stage rt host u t out ∧
      stage.copyGrant = s.copyGrant ∧ ¬ Available stage rt) := by
  rcases quiet.2 with ⟨_,g⟩ | ⟨stage,rt,host,u,served,same,no⟩
  · exact .inl g
  rcases served.quiet_grant no with kept | cleared
  · exact .inl (kept.trans same)
  by_cases live : Available stage rt
  · refine .inl ?_
    rw [served.grant,← same,← serviceGrant_start live u]
    have kept := History.quiet_grant (pre := []) live (no.resolve_left (not_not_intro live))
    exact kept
  · exact .inr ⟨cleared,_,_,_,_,served,same,live⟩

/-- Exact origin at offer time. Keep the activation, clock origin and
ledger sample of the actual successful receipt even after later callbacks
or token expiry. No present-day ledger equality is required. -/
def IssuedGrant (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (issued : List (Call μ ρ)) (payload : Clipboard.Payload lim)
    (epoch : Instant) (grant : Transfer.Grant) : Prop :=
  ∃ s out source r rt last entries ledger time,
    Execution p cfg mode startTime issued (.ok (s,out)) ∧
    LastCopy p cfg mode startTime issued s out source ∧
    s.session.clipboard.source = some source ∧ source.payload = payload ∧
    Authorized p cfg mode startTime issued s out r payload ∧
    r.request = .privileged grant.token (.clipboardWrite payload.text) ∧
    Recorded p cfg mode startTime issued (s,out) epoch rt last entries ∧
    Gesture p entries grant.token time ∧ s.ledger = some ledger ∧
    (∃ discovery rest, issued = discovery ++ rest ∧ epoch = discovery.foldl Call.origin startTime) ∧
    s.copyGrant = some ⟨grant.token,time + lim.activationWindow⟩ ∧
    s.sinkGrant = some grant ∧ grant.deadline = epoch + (time + lim.activationWindow) ∧
    ∀ sample, (ledger.tick lim (sample - epoch)).accepts lim grant.token = true ↔
      sample ≤ grant.deadline

/-- A real service turn after the originating copy cleared its grant.
The source may still be in the session object table. -/
def Clearing (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (issued calls : List (Call μ ρ)) (grant : Transfer.Grant) : Prop :=
  ∃ pre op prev pair stage rt host u,
    issued <+: pre ∧ pre ++ [op] <+: calls ∧
    Execution p cfg mode startTime pre (.ok prev) ∧
    Call.invoke prev.1 op = .ok pair ∧ prev.1.sinkGrant = some grant ∧
    Served stage rt host u pair.1 pair.2 ∧ ¬ Available stage rt ∧
    pair.1.copyGrant = none

private theorem Clearing.later {issued : List (Call μ ρ)} {grant : Transfer.Grant}
    (cleared : Clearing p cfg mode startTime issued calls grant) (op : Call μ ρ) :
    Clearing p cfg mode startTime issued (calls ++ [op]) grant := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b,rest⟩ := cleared
  exact ⟨_,_,_,_,_,_,_,_,a,b.trans (List.prefix_append ..),rest⟩

/-- State of an issued grant at a subsequent operation. The discovery
epoch is invariant even across rollback or protocol-only operations. -/
def GrantState (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (issued calls : List (Call μ ρ))
    (pair : State σ μ ε ρ lim × Output μ ε) (epoch : Instant) (grant : Transfer.Grant) : Prop :=
  (∃ rt last entries, Recorded p cfg mode startTime calls pair epoch rt last entries) ∧
  (pair.1.sinkGrant = some grant ∨
    (pair.1.sinkGrant = none ∧ Clearing p cfg mode startTime issued calls grant))

variable {pair prev : State σ μ ε ρ lim × Output μ ε}
  {issued : List (Call μ ρ)} {epoch : Instant}

private theorem GrantState.advance {grant : Transfer.Grant}
    (h : GrantState p cfg mode startTime issued calls prev epoch grant)
    (prior : issued <+: calls)
    (ok : Call.invoke prev.1 op = .ok pair) (quiet : NoCopy prev.1 pair.1 pair.2) :
    GrantState p cfg mode startTime issued (calls ++ [op]) pair epoch grant := by
  obtain ⟨⟨_,_,_,recorded⟩,status⟩ := h
  obtain ⟨_,_,_,next⟩ := recorded.extend ok
  refine ⟨⟨_,_,_,next⟩,?_⟩
  have keep (same : pair.1.copyGrant = prev.1.copyGrant) :
      pair.1.sinkGrant = prev.1.sinkGrant := by
    simp only [State.sinkGrant,same,next.ready.running.origin,recorded.ready.running.origin]
  rcases quiet.grant with same | ⟨empty,stage,rt,host,u,served,_,disabled⟩
  · rw [keep same]
    exact status.imp_right (fun h => ⟨h.1,h.2.later op⟩)
  · refine .inr ⟨by simp [State.sinkGrant,empty],?_⟩
    rcases status with active | gone
    · exact ⟨calls,op,prev,pair,stage,rt,host,u,prior,List.prefix_refl _,recorded.execution,
        ok,active,served,disabled,empty⟩
    · exact gone.2.later op

/-- Every still-offered source has the exact grant from its latest copy
or an explicit clearing after that copy. -/
theorem Offered.grant (offered : Offered p cfg mode startTime source calls pair) :
    ∃ issued epoch g, issued <+: calls ∧
      IssuedGrant p cfg mode startTime issued source.payload epoch g ∧
      GrantState p cfg mode startTime issued calls pair epoch g := by
  induction offered with
  | copied run latest live =>
    obtain ⟨r,token,epoch,rt,last,entries,ledger,time,auth,req,recorded,gesture,found,localGrant,
      absolute,expiry⟩ := latest.grant
    refine ⟨_,epoch,⟨token,epoch + (time + lim.activationWindow)⟩,List.prefix_refl _,?_,
      ⟨_,_,_,recorded⟩,.inl absolute⟩
    exact ⟨_,_,_,r,rt,last,entries,ledger,time,run,latest,live,rfl,auth,req,recorded,gesture,
      found,recorded.origin.2,localGrant,absolute,rfl,expiry⟩
  | kept _ ok quiet _ ih =>
    obtain ⟨_,_,_,prior,issued,state⟩ := ih
    exact ⟨_,_,_,prior.trans (List.prefix_append ..),issued,state.advance prior ok quiet⟩

private theorem Call.held_quiet (ok : op.invoke s = .ok (t,out))
    (has : t.descriptor = some (.sink payload)) : NoCopy s t out := by
  rcases Call.grant_path ok with ⟨quiet,same,g⟩ | ⟨_,_,_,_,_,_,_,empty⟩
  · exact ⟨same,.inl ⟨quiet,g⟩⟩
  · rw [empty] at has
    contradiction

/-- A sink is always observed strictly after its copy. Retaining a held
sink, including across late replies, neither renews nor changes the grant. -/
theorem Sink.grant (sink : Sink p cfg mode startTime payload calls pair) :
    ∃ issued epoch g, issued <+: calls ∧ issued.length < calls.length ∧
      IssuedGrant p cfg mode startTime issued payload epoch g ∧
      GrantState p cfg mode startTime issued calls pair epoch g := by
  induction sink with
  | requested offered data _ ok has =>
    obtain ⟨_,_,_,prior,issued,state⟩ := offered.grant
    refine ⟨_,_,_,prior.trans (List.prefix_append ..),?_,data ▸ issued,
      state.advance prior ok (Call.held_quiet ok has)⟩
    have shorter := prior.length_le
    simp; omega
  | pending _ ok has ih =>
    obtain ⟨_,_,_,prior,shorter,issued,state⟩ := ih
    exact ⟨_,_,_,prior.trans (List.prefix_append ..),by simp; omega,issued,
      state.advance prior ok (Call.held_quiet ok has)⟩

/-- Historical evidence carried by an outgoing scheduler write. Its
authority is fixed before the sink opens, even when an unrelated command
or a newer source is installed before the first byte. -/
def GrantOrigin (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (calls : List (Call μ ρ)) (payload : Clipboard.Payload lim)
    (grant : Transfer.Grant) : Prop :=
  ∃ issued epoch, issued <+: calls ∧ issued.length < calls.length ∧
    IssuedGrant p cfg mode startTime issued payload epoch grant

/-- Recover authority from an observed descriptor carrying a grant,
without supplying a ledger or an initial epoch. -/
theorem Execution.sink_grant {g : Transfer.Grant}
    (run : Execution p cfg mode startTime calls (.ok pair))
    (has : pair.1.descriptor = some (.sink payload)) (stored : pair.1.sinkGrant = some g) :
    GrantOrigin p cfg mode startTime calls payload g := by
  obtain ⟨issued,epoch,grant,prior,shorter,origin,_,same | ⟨gone,_⟩⟩ := (run.sink has).grant
  · cases Option.some.inj (stored.symm.trans same)
    exact ⟨issued,epoch,prior,shorter,origin⟩
  · rw [gone] at stored
    contradiction

/-- If a descriptor lacks a grant, there was a service clearing after
its actual originating copy. The scheduler cannot reconstruct authority
from the payload or the current clock. -/
theorem Execution.sink_cleared (run : Execution p cfg mode startTime calls (.ok pair))
    (has : pair.1.descriptor = some (.sink payload)) (missing : pair.1.sinkGrant = none) :
    ∃ issued epoch g, issued <+: calls ∧ issued.length < calls.length ∧
      IssuedGrant p cfg mode startTime issued payload epoch g ∧
      Clearing p cfg mode startTime issued calls g := by
  obtain ⟨_,_,_,prior,shorter,origin,_,same | ⟨_,cleared⟩⟩ := (run.sink has).grant
  · rw [missing] at same
    contradiction
  · exact ⟨_,_,_,prior,shorter,origin,cleared⟩

/-- Historical provenance persists through later call prefixes. This
does not extend the activation window. -/
theorem GrantOrigin.extend {g : Transfer.Grant} {later : List (Call μ ρ)}
    (origin : GrantOrigin p cfg mode startTime calls payload g)
    (sub : calls <+: later) : GrantOrigin p cfg mode startTime later payload g := by
  obtain ⟨_,_,prior,shorter,issued⟩ := origin
  exact ⟨_,_,prior.trans sub,Nat.lt_of_lt_of_le shorter sub.length_le,issued⟩

/-- Project the exact successful receipt, including its position among
duplicates. The token is the one in the stored grant and its inclusive
deadline is equivalent to rechecking that receipt's offer ledger. -/
theorem GrantOrigin.receipt {g : Transfer.Grant}
    (origin : GrantOrigin p cfg mode startTime calls payload g) :
    ∃ issued s out host pre r post epoch rt last entries ledger time,
      issued <+: calls ∧ issued.length < calls.length ∧
      Execution p cfg mode startTime issued (.ok (s,out)) ∧
      out.outputs = #[host] ∧ host.records = pre ++ r :: post ∧
      Authorized p cfg mode startTime issued s out r payload ∧
      r.request = .privileged g.token (.clipboardWrite payload.text) ∧
      Recorded p cfg mode startTime issued (s,out) epoch rt last entries ∧
      Gesture p entries g.token time ∧ s.ledger = some ledger ∧
      s.sinkGrant = some g ∧ g.deadline = epoch + (time + lim.activationWindow) ∧
      ∀ sample, (ledger.tick lim (sample - epoch)).accepts lim g.token = true ↔
        sample ≤ g.deadline := by
  obtain ⟨_,_,prior,shorter,_,_,_,_,_,_,_,_,_,execution,latest,_,rfl,_,_,recorded,gesture,
    found,_,stored,absolute,expiry,check⟩ := origin
  obtain ⟨stage,next,host,u,pre,r,post,_,_,served,_,position,_,_,_,auth,_,_,_,_,made⟩ := latest
  have same := made.symm.trans stored
  have original := auth
  obtain ⟨token,_,_,_,_,_,_,_,req,_⟩ := auth
  rw [receiptGrant,req] at same
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp same
  have identity : token = g.token := congrArg Transfer.Grant.token eq
  rw [identity] at req
  exact ⟨_,_,_,passed host,pre,r,post,_,_,_,_,_,_,prior,shorter,execution,served.result.1,
    position,original,req,recorded,gesture,found,absolute,expiry,check⟩

/-- Even if the late call was a paste completion, a held descriptor
cannot renew a grant or change its absolute timestamp. -/
theorem Execution.held_unchanged (run : Execution p cfg mode startTime calls (.ok prev))
    (ok : Call.invoke prev.1 op = .ok pair) (has : pair.1.descriptor = some (.sink payload)) :
    pair.2.outputs = #[] ∧ pair.1.copyGrant = prev.1.copyGrant ∧
      pair.1.sinkGrant = prev.1.sinkGrant := by
  obtain ⟨quiet,same⟩ := Call.held_grant ok has
  refine ⟨quiet,same,?_⟩
  have ready : ∃ time rt last entries, Recorded p cfg mode startTime calls prev time rt last entries := by
    rcases Call.sink ok has with old | ⟨_,live,_⟩
    · obtain ⟨_,_,_,_,_,_,⟨_,_,_,recorded⟩,_⟩ := (run.sink old).grant
      exact ⟨_,_,_,_,recorded⟩
    · obtain ⟨_,_,_,_,_,⟨_,_,_,recorded⟩,_⟩ := (run.live_source live).grant
      exact ⟨_,_,_,_,recorded⟩
  obtain ⟨_,_,_,_,recorded⟩ := ready
  obtain ⟨_,_,_,next⟩ := recorded.extend ok
  simp only [State.sinkGrant,same,next.ready.running.origin,recorded.ready.running.origin]


/-! ## Fresh and retained clipboard pipes -/

/-- Only a pasted result consumes the incoming head before service.
This distinction also applies to two identical consecutive readers. -/
def Call.priorReader (s : State σ μ ε ρ lim) : Call μ ρ → Option (Transfer.Reader μ lim)
  | .pasted _ => none
  | _ => s.reader

/-- Exactly the reader left after handling a possible completion is the
one whose pipe can be retained on this call. -/
theorem Call.pipes (ok : op.invoke s = .ok (t,out)) :
    Pipes (op.priorReader s) t.session.receives t.reader := by
  cases op with
  | step _ => exact step_pipes ok
  | keymap _ => exact keymap_pipes ok
  | served => exact served_pipes ok
  | denied _ => exact denied_pipes ok
  | repeated _ => exact repeated_pipes ok
  | pasted _ => exact (pasted_pipes ok).1

/-- A retained or retired active head never asks the loop for a second
pipe on a call that did not consume that head. -/
theorem Call.retained (ok : op.invoke s = .ok (t,out))
    (prior : op.priorReader s = some reader) :
    t.session.receives = [] ∧ (t.reader = some reader ∨ t.reader = none) := by
  rcases Call.pipes ok with same | ⟨none_,_⟩
  · rwa [prior] at same
  · rw [prior] at none_; contradiction

/-- Installing a head when no pipe was retained always emits one offset.
In particular a missing read operation cannot be treated as acquisition. -/
theorem Call.opened (ok : op.invoke s = .ok (t,out))
    (empty : op.priorReader s = none) (active : t.reader = some reader) :
    ∃ offset, t.session.receives = [offset] := by
  rcases Call.pipes ok with ⟨_,same⟩ | ⟨_,_,_,_,_,_,_,one⟩
  · simp [empty,active] at same
  · exact ⟨_,one⟩

/-- Each observed receive starts its one active reader. The old head
was absent or consumed by this exact pasted call. -/
theorem Call.fresh (ok : op.invoke s = .ok (t,out)) {offset : Nat}
    (has : offset ∈ t.session.receives) :
    op.priorReader s = none ∧ t.session.receives = [offset] ∧
    ∃ reader, t.reader = some reader ∧
      ∃ v w : Session lim, v.receives = [] ∧ v.read = .ok (.done w) ∧ offset = v.display.size := by
  rcases Call.pipes ok with ⟨empty,_⟩ | ⟨prior,reader,v,w,active,empty,got,one⟩
  · simp [empty] at has
  · rw [one] at has
    obtain rfl := List.mem_singleton.mp has
    exact ⟨prior,one,reader,active,v,w,empty,got,rfl⟩

private theorem take_head {c : Service μ lim} (active : c.reader = some reader)
    (ledger : Activation.State) (r : Commands.Receipt μ ε) :
    (c.take ledger r).reader = some reader := by
  have h := c.readers_step ledger r
  dsimp only at h
  split at h
  · unfold Asked at h
    split at h
    · simp only [Started,active] at h
      rw [h]
    · rw [h]; exact active
  · exact h.1.trans active

private theorem service_head (live : Available s rt) (active : s.reader = some reader)
    (u : Session lim) (records : List (Commands.Receipt μ ε)) :
    (service s rt u records).reader = some reader := by
  rw [← List.reverse_reverse records]
  generalize records.reverse = xs
  induction xs with
  | nil =>
    have h := service_readers live u
    simp only [Started,active] at h
    simp only [List.reverse_nil,h]
  | cons r rs ih =>
    rw [List.reverse_cons,service_snoc live]
    exact take_head ih _ r

/-- Except on completion, a reader stays in place through every service
prefix. Its disappearance requires the disabled or retired branch. -/
theorem Call.preserved (ok : op.invoke s = .ok (t,out))
    (prior : op.priorReader s = some reader) :
    t.session.receives = [] ∧
    (t.reader = some reader ∨ (t.reader = none ∧ ∃ staged rt host u,
      staged.reader = some reader ∧ Served staged rt host u t out ∧ ¬Available staged rt)) := by
  obtain ⟨empty,same⟩ := Call.retained ok prior
  refine ⟨empty,?_⟩
  rcases same with held | dropped
  · exact .inl held
  refine .inr ⟨dropped,?_⟩
  have path : Flow (some reader) s.waiting t out := by
    rw [← prior]
    cases op with
    | step _ => exact (step_transfer ok).slots
    | keymap _ => exact (keymap_transfer ok).slots
    | served => exact (served_transfer ok).slots
    | denied _ => exact (denied_transfer ok).slots
    | repeated _ => exact (repeated_transfer ok).slots
    | pasted _ => contradiction
  rcases path with ⟨held,_⟩ | ⟨staged,rt,host,u,active,_,served⟩
  · rw [dropped] at held; contradiction
  · refine ⟨staged,rt,host,u,active,served,?_⟩
    intro live
    have impossible := served.result.2.2.1.trans (service_head live active u host.records)
    rw [dropped] at impossible
    contradiction

/-- Every incoming pipe in an initialized result belongs to the new head
at FIFO position zero. Its insertion history determines the exact issuing
receipt, even when an earlier callback or field ticket was identical. -/
theorem Execution.receive_head (run : Execution p cfg mode startTime calls (.ok pair))
    {offset : Nat} (has : offset ∈ pair.1.session.receives) :
    ∃ earlier prev op reader, calls = earlier ++ [op] ∧
      Execution p cfg mode startTime earlier (.ok prev) ∧ op.invoke prev.1 = .ok pair ∧
      op.priorReader prev.1 = none ∧ pair.1.session.receives = [offset] ∧
      pair.1.reader = some reader ∧ Tracked p cfg mode startTime reader calls pair [] := by
  generalize eq : (Except.ok pair : Result _) = result at run
  cases run with
  | start ok =>
    cases eq
    simp [start_receives ok] at has
  | next prior ok =>
    cases eq
    obtain ⟨empty,one,reader,active,_⟩ := Call.fresh ok has
    refine ⟨_,_,_,reader,rfl,prior,ok,empty,one,active,?_⟩
    apply (Execution.next prior ok).reader_position (tail := pair.1.waiting.readers)
    simp [pendingReaders,active]


/-! ## Authority of the selection request before display flushing -/

/-- Every new request is retained even if later receipts replace the text.
Reusing a living source with the same serial changes no bytes and contributes
no new claim. This also covers an already transmitted source. -/
theorem Served.copy_claim (served : Served s rt host u t out) (live : Available s rt)
    (position : host.records = before ++ r :: after)
    (sent : (service s rt u before).sent (sampled rt) r = some payload) :
    let prior := service s rt u before
    let next := service s rt u (before ++ [r])
    (∃ x serial, prior.session.clipboard.holder prior.session.client.registry serial = some x ∧
      prior.session.seat.bind (·.serial) = some serial ∧
      next.session.clipboard.source = some {x with payload} ∧
      next.session.display = prior.session.display ∧
      serviceClaims s rt u (before ++ [r]) = serviceClaims s rt u before) ∨
    (∃ frame, let claim := SelectionClaim.mk frame (receiptGrant lim (sampled rt) r)
      claim ∈ t.claims ∧ serviceClaims s rt u (before ++ [r]) =
        claim :: serviceClaims s rt u before ∧
      next.session.clipboard.source = some ⟨frame.source,payload,frame.serial⟩ ∧
      prior.session.display.size ≤ frame.start ∧
      frame.In lim next.session.client.registry.endian next.session.display) := by
  obtain ⟨_,_,v,ok,changed⟩ := Service.sent_ok sent
  intro prior next
  have update : next = {prior with session := v} := (service_snoc live u before r).trans changed
  rw [update,serviceClaims_snoc live]
  rcases Session.copyLocated_done ok with
      ⟨x,serial,held,seat,no,src,bytes⟩ | ⟨frame,_,mark,_,_,serial,src,bound,exactFrame⟩
  · refine .inl ⟨x,serial,held,seat,src,bytes,?_⟩
    unfold sampled at sent
    simp [Service.claim,sent,no]
  · have added : prior.claim (sampled rt) r =
        some ⟨frame,receiptGrant lim (sampled rt) r⟩ := by
      simp [prior,Service.claim,sent,mark]
    refine .inr ⟨frame,?_,?_,src,bound,exactFrame⟩
    · rw [served.claims,serviceClaims_iff live]
      exact ⟨before,r,after,position,added⟩
    · unfold prior sampled at added
      rw [added]
      rfl

/-- The exact receipt and selection frame immediately after the originating
copy. A suffix can replace the source's payload under a different grant. -/
def ClaimOrigin (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (startTime : Instant) (calls : List (Call μ ρ)) (t : State σ μ ε ρ lim)
    (out : Output μ ε) (claim : SelectionClaim) : Prop :=
  ∃ stage rt host u pre r post payload v token epoch runtime last entries ledger time,
    Served stage rt host u t out ∧ Available stage rt ∧ host.records = pre ++ r :: post ∧
    Authorized p cfg mode startTime calls t out r payload ∧
    r.request = .privileged token (.clipboardWrite payload.text) ∧
    Recorded p cfg mode startTime calls (t,out) epoch runtime last entries ∧
    Gesture p entries token time ∧ t.ledger = some ledger ∧
    claim.grant = some ⟨token,time + lim.activationWindow⟩ ∧
    t.claimGrant claim = some ⟨token,epoch + (time + lim.activationWindow)⟩ ∧
    (∀ sample, (ledger.tick lim (sample - epoch)).accepts lim token = true ↔
      sample ≤ epoch + (time + lim.activationWindow)) ∧
    let prior := service stage rt u pre
    prior.claim ledger r = some claim ∧ prior.session.copy payload = .ok (.done v) ∧
    service stage rt u (pre ++ [r]) = {prior with session := v} ∧
    (∃ d, prior.session.clipboard.device = some d ∧ claim.frame.device = d.handle) ∧
    prior.session.seat.bind (·.serial) = some claim.frame.serial ∧
    v.clipboard.source = some ⟨claim.frame.source,payload,claim.frame.serial⟩ ∧
    prior.session.display.size ≤ claim.frame.start ∧
    claim.frame.In lim v.client.registry.endian v.display

/-- Invert the marker retained by a committed report. Its timestamp comes
from its own validated gesture even when a later copy has the same text. -/
theorem Execution.claim_origin (run : Execution p cfg mode startTime calls (.ok (t,out)))
    (served : Served s rt host u t out) {claim : SelectionClaim} (seen : claim ∈ t.claims) :
    ClaimOrigin p cfg mode startTime calls t out claim := by
  rw [served.claims] at seen
  have live : Available s rt := by
    apply Classical.byContradiction
    intro off
    simp [serviceClaims_disabled off] at seen
  obtain ⟨pre,r,post,pos,added⟩ := (serviceClaims_iff live u host.records claim).mp seen
  have traced := added
  unfold Service.claim at added
  obtain ⟨payload,sent,marker⟩ := Option.bind_eq_some_iff.mp added
  obtain ⟨frame,marked,eq⟩ := Option.bind_eq_some_iff.mp marker
  cases eq
  obtain ⟨_,yes,v,ok,changed⟩ := Service.sent_ok sent
  have auth := run.authorized (host := passed host) (r := r)
    (by simp [served.result.1]) (by change r ∈ host.records; rw [pos]; simp) served.result.2.1 yes
  have earlier := auth
  obtain ⟨token,epoch,runtime,last,entries,ledger,time,recorded,req,_,_,found,_,_,accept,
    gesture,_,_,expiry⟩ := auth
  have same := Option.some.inj (served.result.2.1.symm.trans found)
  have deadline : ledger.deadline? lim token = some (time + lim.activationWindow) := by
    obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp ((ledger.deadline_isSome lim token).trans accept)
    obtain ⟨stamp,record,_,_,rfl⟩ := ledger.deadline_recorded lim token hit
    have minted : Activation.Trace.Mint lim (entries.flatMap Entry.actions) token stamp := by
      rw [State.ledger,recorded.ready.running.active,Option.map_some] at found
      cases Option.some.inj found
      have prior := Activation.State.tick_recorded _ _ _ record
      rw [recorded.ready.aligned.ledger] at prior
      exact Activation.Trace.recorded prior
    rw [gesture.mint.same_time minted]
    exact hit
  rcases Session.copyLocated_done ok with
      ⟨_,_,_,_,no,_⟩ | ⟨f,d,located,device,id,serial,src,bound,exactFrame⟩
  · rw [marked] at no
    contradiction
  cases Option.some.inj (located.symm.trans marked)
  refine ⟨s,rt,host,u,pre,r,post,payload,v,token,epoch,runtime,last,entries,ledger,time,
    served,live,pos,earlier,req,recorded,gesture,found,?_,?_,expiry,?_,ok,
    (service_snoc live u pre r).trans changed,⟨d,device,id⟩,serial,?_,bound,exactFrame⟩
  · simp [same,receiptGrant,req,deadline]
  · simp [State.claimGrant,same,receiptGrant,req,deadline]
    exact recorded.ready.running.origin
  · rw [← same]
    exact traced
  · exact src

private theorem Call.claim_path {op : Call μ ρ} (ok : op.invoke s = .ok (t,out)) :
    t.claims = [] ∨ ∃ stage rt host u, Served stage rt host u t out := by
  have ordinary (h : GrantStep s.copyGrant s.session none s.reader s.waiting t out) :
      t.claims = [] ∨ ∃ stage rt host u, Served stage rt host u t out := by
    rcases h.2 with ⟨_,_,_,_,_,empty⟩ | ⟨_,_,_,_,_,_,served,_⟩
    · exact .inl empty
    · exact .inr ⟨_,_,_,_,served⟩
  cases op with
  | step _ => exact ordinary (step_grant ok)
  | keymap _ => exact ordinary (keymap_grant ok)
  | served => exact ordinary (served_grant ok)
  | denied _ => exact ordinary (denied_grant ok)
  | repeated _ => exact ordinary (repeated_grant ok)
  | pasted _ =>
    rcases (pasted_claims ok).2 with ⟨_,_,_,empty,_⟩ | ⟨_,_,_,served,_⟩
    · exact .inl empty
    · exact .inr ⟨_,_,_,_,served⟩

/-- Every marker installed by an initialized backend has an actual
committed report. No service premise is required from the caller. -/
theorem Execution.selection_claim (run : Execution p cfg mode startTime calls (.ok (t,out)))
    {claim : SelectionClaim} (seen : claim ∈ t.claims) :
    ClaimOrigin p cfg mode startTime calls t out claim := by
  have earlier := run
  cases run with
  | start ok => simp [start_claims ok] at seen
  | next _ ok =>
    rcases Call.claim_path ok with empty | ⟨_,_,_,_,served⟩
    · simp [empty] at seen
    · exact earlier.claim_origin served seen

/-- The output of an initialized backend holds at most one claimed selection request, as a whole frame
that can be left out. -/
theorem Execution.claims_display (run : Execution p cfg mode startTime calls (.ok (t,out))) :
    t.claims.length ≤ 1 ∧ ∀ c ∈ t.claims, DataDevice.Separable lim c.frame out.display := by
  cases run with
  | start ok => simp [start_claims ok]
  | next _ ok =>
    rcases Call.claim_path ok with empty | ⟨_,_,_,_,served⟩
    · simp [empty]
    · exact served.claims_display

/-! ## Every selection request has its mark (review/PLAN.md §3c) -/

/-- A part of a turn without a copy makes no selection request. -/
theorem Copied.unselected {u v : Session lim} (h : Copied u v []) :
    ∃ ys, Session.Course u.desk ys v.desk ∧ Session.selections ys = 0 := by
  obtain ⟨xs,w,run,none_,last⟩ := h
  obtain ⟨ys,course,sub⟩ := Session.run_copies run
  have quiet := List.sublist_nil.mp (sub.trans none_)
  rcases last with rfl | last
  · exact ⟨ys,course,course.quiet_selections quiet⟩
  · obtain ⟨⟨zs,more,still⟩,_⟩ := Session.finish_quiet last
    refine ⟨_,course.trans more,?_⟩
    rw [Session.selections_append,course.quiet_selections quiet,more.quiet_selections still]

/-- The service of a report makes as many selection requests as it marks. -/
theorem service_selections (live : Available s rt) (u : Session lim)
    (rs : List (Commands.Receipt μ ε)) :
    ∃ ys, Session.Course u.desk ys (service s rt u rs).session.desk ∧
      Session.selections ys = (serviceClaims s rt u rs).length := by
  have all : ∀ n (rs : List (Commands.Receipt μ ε)), rs.length = n →
      ∃ ys, Session.Course u.desk ys (service s rt u rs).session.desk ∧
        Session.selections ys = (serviceClaims s rt u rs).length := by
    intro n
    induction n with
    | zero =>
      intro rs empty
      cases List.length_eq_zero_iff.mp empty
      obtain ⟨xs,run,quiet⟩ := service_start s rt u
      rw [serviceClaims_start live]
      exact Copied.unselected ⟨xs,_,run,quiet ▸ .refl _,.inl rfl⟩
    | succ n ih =>
      intro rs size
      obtain ⟨before,r,rfl⟩ : ∃ before r, rs = before ++ [r] :=
        ⟨rs.dropLast,rs.getLast (by intro e; simp [e] at size),(List.dropLast_concat_getLast _).symm⟩
      obtain ⟨ys,course,same⟩ := ih before (by simpa using size)
      rw [service_snoc live,serviceClaims_snoc live,List.length_append]
      cases sent : (service s rt u before).sent (sampled rt) r with
      | none =>
        obtain ⟨xs,run,quiet⟩ := Service.session_path (sampled rt) (service s rt u before) r
        rw [sent] at quiet
        obtain ⟨zs,more,zero⟩ := Copied.unselected ⟨xs,_,run,quiet ▸ .refl _,.inl rfl⟩
        refine ⟨_,course.trans more,?_⟩
        unfold sampled at sent
        rw [Session.selections_append,zero,same]
        simp [Service.claim,sent]
      | some payload =>
        obtain ⟨_,_,v,ok,changed⟩ := Service.sent_ok sent
        obtain ⟨zs,more,one⟩ := Session.copy_selections ok
        refine ⟨ys ++ zs,?_,?_⟩
        · unfold sampled at changed
          rw [changed]
          exact course.trans more
        · unfold sampled at sent
          rw [Session.selections_append,one,same]
          cases mark : ((service s rt u before).session.copyLocated payload).2 <;>
            simp [Service.claim,sent,mark,Nat.add_comm]
  exact all _ rs rfl

/-- From the session before the service to the end of the turn. -/
theorem Served.selections (served : Served s rt host u t out) :
    ∃ ys, Session.Course u.desk ys t.session.desk ∧ Session.selections ys = t.claims.length := by
  obtain ⟨zs,more,zero⟩ := Copied.unselected served.result.2.2.2.2.2
  rw [served.claims]
  by_cases live : Available s rt
  · obtain ⟨ys,course,same⟩ := service_selections live u host.records
    exact ⟨_,course.trans more,by rw [Session.selections_append,zero,same]; rfl⟩
  · have same : (service s rt u host.records).session = u := by
      cases enabled : s.cfg.clipboard with
      | false => rw [service_disabled enabled]
      | true =>
        cases ended : stopped s rt with
        | false => exact absurd (Available.of_active enabled ended) live
        | true => rw [service_retired enabled ended]
    rw [same] at more
    rw [serviceClaims_disabled live]
    exact ⟨zs,more,zero⟩

/-- A call of the backend makes as many selection requests as its output has marks. -/
theorem Call.selections {op : Call μ ρ} (ok : op.invoke s = .ok (t,out)) :
    ∃ ys, Session.Course s.session.desk ys t.session.desk ∧
      Session.selections ys = t.claims.length := by
  have joined {stage rt host u} (first : Copied s.session u [])
      (served : Served stage rt host u t out) : ∃ ys, Session.Course s.session.desk ys t.session.desk ∧
        Session.selections ys = t.claims.length := by
    obtain ⟨xs,course,zero⟩ := Copied.unselected first
    obtain ⟨ys,more,same⟩ := served.selections
    exact ⟨_,course.trans more,by rw [Session.selections_append,zero,same,Nat.zero_add]⟩
  have ordinary (h : GrantStep s.copyGrant s.session none s.reader s.waiting t out) :
      ∃ ys, Session.Course s.session.desk ys t.session.desk ∧
        Session.selections ys = t.claims.length := by
    rcases h.2 with ⟨_,_,_,quiet,_,empty⟩ | ⟨_,_,_,_,_,_,served,first,_⟩
    · rw [empty]; exact Copied.unselected quiet
    · exact joined first served
  cases op with
  | step _ => exact ordinary (step_grant ok)
  | keymap _ => exact ordinary (keymap_grant ok)
  | served => exact ordinary (served_grant ok)
  | denied _ => exact ordinary (denied_grant ok)
  | repeated _ => exact ordinary (repeated_grant ok)
  | pasted _ =>
    rcases (pasted_claims ok).2 with ⟨_,quiet,_,empty,_⟩ | ⟨_,_,_,served,first,_⟩
    · rw [empty]; exact Copied.unselected quiet
    · exact joined first served

end LeanGtk.Wayland.Backend.History
