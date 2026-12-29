import LeanGtk.Backend.Wayland.History

/-! # Wayland clipboard service history (Plan.md §4.10 B-7, §4.11 C-1, review/PLAN.md §3c)

Follow the actual receipt fold, including a failed or refused copy. Only
successful session updates contribute a copied payload. The compositor's
input serial and the runtime's activation token are distinct checks.
-/

namespace LeanGtk.Wayland.Backend.History
open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ}
  {mode : Runtime.Mode μ} {cfg : Config μ lim} {startTime : Instant}
  {s t : State σ μ ε ρ lim} {rt : Runtime.State σ μ lim} {u : Session lim}
  {out : Output μ ε} {host : HostOutput μ ε} {calls : List (Call μ ρ)}
  {before after : List (Commands.Receipt μ ε)} {r : Commands.Receipt μ ε}
  {payload : Clipboard.Payload lim} {ledger : Activation.State}

/-- Common input to the proven data-device copy gate for all five operations,
including the repeat timer and clipboard completions. -/
theorem Call.copied {op : Call μ ρ} (ok : op.invoke s = .ok (t,out)) :
    Copied s.session t.session (approvals t out) := by
  cases op with
  | step input => exact (step_ordinary ok).1
  | keymap bytes => exact (keymap_ordinary ok).1
  | served => exact (served_ordinary ok).1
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
      | quiet _ _ _ quiet =>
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
  | quiet _ _ _ quiet =>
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
    rename_i created child
    split at made <;> try contradiction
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
      service s rt u (pre ++ [receipt]) = {prior with session := next} := by
  obtain ⟨pre,receipt,post,order,front,sent,back⟩ := History.applied_position pos
  rw [List.nil_append] at sent back
  obtain ⟨_,yes,next,done,changed⟩ := Service.sent_ok sent
  refine ⟨pre,receipt,post,next,order,front,back,?_,done,copy_update done,?_⟩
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
  | start {pair} : Backend.start p cfg mode startTime = .ok pair →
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

end LeanGtk.Wayland.Backend.History
