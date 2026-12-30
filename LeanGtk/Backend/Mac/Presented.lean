import LeanGtk.App.NativePastes
import LeanGtk.Backend.Mac.TransferHistory

/-! # The presented view on macOS (Plan.md §4.6 H-1, H-4, H-8, H-9, §4.11 C-1, review/PLAN.md §6)

Every initialized run of the AppKit loop is a run of `Runtime.Native`. So the claims about the presented view,
the monitor of protected actions and the holder of the pointer hold here as on X11.

Three things are special.

* A new backing scale comes with a resize, with the new scale on both sides (`Stages.resize`), and the saved one
  comes back if the view cannot be shown (`Stores.back`).
* A record can stand for several that waited (`Mac.Merge`). Nobody looked at the places between them. Such a
  record is given to `State.interrupted`, so the entry of its budget is `restarted`, and the monitor counts no
  rest from before it. `Recorded` keeps this mark with each call, and `Loop.Dispatch.Reachable.skipped` and `.waits` follow it through the loop.
* A press that its stamp shows to be made before the rest was over gets the same mark (`State.late`). The stamp is
  beside the event in its entry, because the runtime does not get it. So the runs are `Punctual`
  (docs/publications.md §4).
-/

namespace LeanGtk.Mac.Backend

open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {cfg : Config μ lim} {services : Service.Config σ μ} {epoch : Instant}
  {s : State σ μ ε ρ lim} {r : State σ μ ε ρ lim × Output μ ε}

/-- The scale that the backend keeps for the case that the staged view cannot be shown. -/
def held (s : State σ μ ε ρ lim) : Option Scale := (kept s).map (·.1.scale)

/-- The window that gets a call. With the mark the rest on a secure action starts anew first. -/
def State.marked (s : State σ μ ε ρ lim) (restarted : Bool) : State σ μ ε ρ lim :=
  if restarted then s.interrupted else s

/-- The driver asked for this call: a press that was made too early is marked. The driver also gives no event to
the window that did not come from a record. -/
def Asks (s : State σ μ ε ρ lim) (restarted : Bool) (call : Call μ ρ) : Prop :=
  (∀ raw, call ≠ .give raw) ∧ ∀ input, call = .step input → s.late input = true → restarted = true

/-- An entry of this driver as one of `Runtime.Native`, with the stamp of its record. -/
def native (restarted : Bool) (stamp : Option UInt32) (x : Runtime.History.Entry σ μ ε ρ lim) :
    Runtime.Native.Entry σ μ ε ρ lim :=
  {restarted,stamp,prior := x.prior,feed := .input x.input,commands := x.commands,result := x.result,output := x.output}

/-- A run of the backend, from its start through successful calls. A call is marked if the driver started the rest
on a secure action anew before it. `records` are the budgets of the calls, as in `Path`. -/
inductive Recorded (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ) (epoch : Instant)
    (services : Service.Config σ μ) : List (Bool × Call μ ρ) → State σ μ ε ρ lim × Output μ ε →
    List (Record σ μ ε ρ lim) → List (Runtime.Native.Entry σ μ ε ρ lim) → Prop where
  /-- The first budget, of the first record. -/
  | start {geometry result config initial report}
      (ok : Backend.start p cfg geometry mode epoch services = .ok result)
      (actual : Runtime.startWith mode p config = (initial,report))
      (policy : config.host = cfg.host) (done : Committed p mode epoch initial report result)
      (back : Restored none initial report result.1) :
      Recorded p cfg mode epoch services [] result
        [⟨none,⟨Runtime.History.seed config p.init.1,.pump,p.init.2,initial,report⟩,result⟩]
        [native false none ⟨Runtime.History.seed config p.init.1,.pump,p.init.2,initial,report⟩]
  /-- One more call. -/
  | next {calls old records entries restarted result} {call : Call μ ρ} {x : Runtime.History.Entry σ μ ε ρ lim}
      (prior : Recorded p cfg mode epoch services calls old records entries)
      (asks : Asks old.1 restarted call)
      (ok : call.perform (old.1.marked restarted) = .ok result)
      (src : Source (old.1.marked restarted) call.origin x.prior x.input)
      (input : call.enters (old.1.marked restarted) x.prior x.input)
      (retry : x.commands = (old.1.marked restarted).deferred) (actual : x.Actual mode p)
      (done : Committed p mode epoch x.result x.output result) :
      Recorded p cfg mode epoch services (calls ++ [(restarted,call)]) result
        (records ++ [⟨some (old.1.marked restarted,call),x,result⟩]) (entries ++ [native restarted call.stamp x])

variable {calls : List (Bool × Call μ ρ)} {old : State σ μ ε ρ lim × Output μ ε}
  {records : List (Record σ μ ε ρ lim)} {entries : List (Runtime.Native.Entry σ μ ε ρ lim)}

/-- The mark is one of the adjustments of a path. -/
theorem Path.marked (path : Path p cfg mode epoch services s records) (restarted : Bool) :
    Path p cfg mode epoch services (s.marked restarted) records := by
  cases restarted with
  | false => exact path
  | true => exact path.adjust .interrupted

/-- The budgets are those of the histories that `mac_history` and the transfers use. -/
theorem Recorded.path (run : Recorded p cfg mode epoch services calls r records entries) :
    Path p cfg mode epoch services r.1 records := by
  induction run with
  | start ok actual _ done => exact .start ok actual done
  | @next _ _ _ _ restarted _ _ _ _ _ ok src input retry actual done ih =>
    exact .turn (ih.marked restarted) ok src input retry actual done

/-- The time that the record of this budget has beside its event. -/
def Record.stamp (x : Record σ μ ε ρ lim) : Option UInt32 := x.source.bind fun s => s.2.stamp

/-- Each entry is the budget of one record, and each mark is that of one call. -/
theorem Recorded.aligned (run : Recorded p cfg mode epoch services calls r records entries) :
    entries = ((false :: calls.map Prod.fst).zip records).map (fun x => native x.1 x.2.stamp x.2.entry) ∧
      records.length = calls.length + 1 := by
  induction run with
  | start => exact ⟨rfl,rfl⟩
  | next _ _ _ _ _ _ _ _ ih =>
    obtain ⟨rfl,size⟩ := ih
    refine ⟨?_,by simp [size]⟩
    rw [List.map_append,← List.cons_append,List.zip_append (by simp [size]),List.map_append]
    rfl

/-- Every successful call is one more step. -/
theorem Recorded.extend (run : Recorded p cfg mode epoch services calls old records entries) {restarted : Bool}
    {call : Call μ ρ} (asks : Asks old.1 restarted call) (ok : call.perform (old.1.marked restarted) = .ok r) :
    ∃ record x, Recorded p cfg mode epoch services (calls ++ [(restarted,call)]) r (records ++ [record])
      (entries ++ [native restarted call.stamp x]) ∧ call.enters (old.1.marked restarted) x.prior x.input := by
  obtain ⟨_,h⟩ := (run.path.marked restarted).boundary
  obtain ⟨prior,i,next,report,src,enters,actual,c⟩ := Call.budget ok h.bound
  rw [h.time] at c
  let x : Runtime.History.Entry σ μ ε ρ lim := ⟨prior,i,(old.1.marked restarted).deferred,next,report⟩
  exact ⟨_,x,.next (x := x) run asks ok src enters rfl actual c,enters⟩

/-- The first record starts such a run. -/
theorem Recorded.begin {geometry : ByteArray} (ok : Backend.start p cfg geometry mode epoch services = .ok r) :
    ∃ records entries, Recorded p cfg mode epoch services [] r records entries := by
  obtain ⟨_,_,_,policy,actual,done,back⟩ := start_restored ok
  exact ⟨_,_,.start ok actual policy done back⟩

private theorem never_scale {rt : Runtime.State σ μ lim} {out : HostOutput μ ε} {value : Scale} :
    Runtime.continuation (ρ := ρ) rt out ≠ some (.scale value) := by
  unfold Runtime.continuation
  repeat' split
  all_goals exact fun no => by cases no

private theorem Restored.idle {rt : Runtime.State σ μ lim} {out : HostOutput μ ε} {mid}
    (back : Restored mid rt out r.1) (done : Committed p mode epoch rt out r) (none_ : r.1.continuation = none) :
    kept r.1 = none := by
  cases h : kept r.1 with
  | none => rfl
  | some x =>
    refine absurd (Option.isNone_iff_eq_none.mp ?_) (back.waits (by rw [h]; rfl))
    rw [← Runtime.Native.continuation_any (ρ := ρ),← done.next,none_]
    rfl

/-- What the driver does before a budget, as a change of `Runtime.Native`. -/
private theorem Prepared.changes {restarted : Bool} {prior : Runtime.State σ μ lim} {i : HostInput μ ρ} {mid}
    (h : Prepared (s.marked restarted) prior i mid) (sync : prior.host.route.activation.now = prior.host.clock.now)
    (idle : s.continuation = none → kept s = none) :
    Runtime.Native.Between restarted s.runtime prior ∧
    Runtime.Native.Stages s.runtime prior (held s) (mid.map (·.1.scale)) := by
  obtain ⟨_,⟨ledger,long,route⟩,clock,host,closed,paste,stored,geometry⟩ := h
  constructor
  · have routed : ∃ gate, gate = (if restarted then {} else s.runtime.host.route.gate) ∧
        prior.host.route = {s.runtime.host.route with
          activation := ledger,gate,grab := Grab.spend long s.runtime.host.route.grab} := by
      cases restarted <;> exact ⟨_,rfl,route⟩
    obtain ⟨gate,is,eq⟩ := routed
    have clock : prior.host.clock = s.runtime.host.clock := by cases restarted <;> exact clock
    have host : prior.cfg.host = s.runtime.cfg.host := by cases restarted <;> exact host
    have closed : prior.closed = s.runtime.closed := by cases restarted <;> exact closed
    have paste : prior.paste = s.runtime.paste := by cases restarted <;> exact paste
    have stored : s.runtime.Stored → prior.Stored := by
      cases restarted <;> exact fun h => stored {h with}
    exact ⟨by rw [eq]; exact ⟨rfl,rfl⟩,by rw [eq]; exact is,by rw [eq],⟨long,by rw [eq]⟩,by rw [eq]; rfl,by rw [eq],clock,fun _ => sync,
      by rw [host],by rw [host],closed,paste,stored⟩
  · rcases geometry with ⟨same,rfl⟩ | ⟨none_,rfl,new⟩
    · have eq : (kept (s.marked restarted)).map (·.1.scale) = held s := by cases restarted <;> rfl
      rw [eq]
      exact .same (by cases restarted <;> exact same)
    · have none_ : s.continuation = none := by cases restarted <;> exact none_
      unfold held
      rw [idle none_]
      have scale : (s.marked restarted).runtime.cfg = s.runtime.cfg := by cases restarted <;> rfl
      rw [scale] at new ⊢
      exact .resize new

/-- Every recorded run of the backend is a run of `Runtime.Native` from the program's initializer and the
policy of this configuration. The saved scale is the one of the last shown view, and the marked calls are the
entries with a new start. -/
theorem Recorded.native (run : Recorded p cfg mode epoch services calls r records entries) :
    ∃ rc : Runtime.Config μ lim, rc.host = cfg.host ∧
      Runtime.Native.Run mode p rc r.1.runtime (held r.1) entries := by
  suffices h : ∃ rc : Runtime.Config μ lim, rc.host = cfg.host ∧
      Runtime.Native.Run mode p rc r.1.runtime (held r.1) entries ∧ (r.1.continuation = none → kept r.1 = none) by
    obtain ⟨rc,host,native,_⟩ := h
    exact ⟨rc,host,native⟩
  induction run with
  | @start _ result config initial report ok actual policy done back =>
    exact ⟨config,policy,.start rfl rfl rfl rfl actual back.between back.stores,back.idle done⟩
  | @next calls old records entries restarted result call x prior _ ok src input retry actual done ih =>
    obtain ⟨rc,host,native,idle⟩ := ih
    obtain ⟨_,h⟩ := (prior.path.marked restarted).boundary
    have real : Runtime.stepWith mode p x.prior x.input (old.1.marked restarted).deferred = (x.result,x.output) := by
      rw [← retry]; exact actual
    obtain ⟨mid,before,back⟩ := Call.changes ok h.bound src input real
    obtain ⟨between,stages⟩ := before.changes (src.replay h.ledger h.sync).2.1 idle
    refine ⟨rc,host,native.step between stages (fun value no => ?_) actual back.between back.stores,back.idle done⟩
    have eq := before.plain value (Runtime.Native.Feed.input.inj no)
    rw [h.pending,Runtime.Native.Feed.input.inj no] at eq
    exact never_scale eq

/-- The entries with a new start are those of the marked calls. -/
theorem Recorded.marks (run : Recorded p cfg mode epoch services calls r records entries) :
    entries.map (·.restarted) = false :: calls.map Prod.fst := by
  induction run with
  | start => rfl
  | next _ _ _ _ _ _ _ _ ih => rw [List.map_append,ih,List.map_append]; rfl

/-- The budget of a marked call gets an empty monitor. -/
theorem Recorded.fresh (run : Recorded p cfg mode epoch services calls r records entries) :
    ∀ e ∈ entries, e.restarted = true → e.prior.host.route.gate = {} := by
  induction run with
  | start => intro e mem yes; cases List.mem_singleton.mp mem; cases yes
  | @next calls old records entries restarted result call x prior _ ok src input retry actual _ ih =>
    intro e mem yes
    rcases List.mem_append.mp mem with old_ | new
    · exact ih e old_ yes
    cases List.mem_singleton.mp new
    have mark : restarted = true := yes
    subst mark
    obtain ⟨_,h⟩ := (prior.path.marked true).boundary
    have real : Runtime.stepWith mode p x.prior x.input (old.1.marked true).deferred = (x.result,x.output) := by
      rw [← retry]; exact actual
    obtain ⟨_,before,_⟩ := Call.changes ok h.bound src input real
    obtain ⟨_,_,route⟩ := before.route
    show x.prior.host.route.gate = {}
    rw [route]
    rfl

/-- Each entry has the stamp of its record. -/
theorem Recorded.stamps (run : Recorded p cfg mode epoch services calls r records entries) :
    entries.map (·.stamp) = none :: calls.map (·.2.stamp) := by
  induction run with
  | start => rfl
  | next _ _ _ _ _ _ _ _ ih => rw [List.map_append,ih,List.map_append]; rfl

private theorem Recorded.asked (run : Recorded p cfg mode epoch services calls r records entries) :
    SecureAction.Punctual lim (Runtime.Native.arrivals entries) ∧
    (∀ e ∈ entries, ∀ q, e.feed = .input (.native (.pointer q)) → q.gestureTimeMs = none) ∧
    r.1.Unstamped ∧ heard r.1 = Runtime.Native.memory entries ∧ Runtime.Native.Measured entries := by
  induction run with
  | start ok =>
    obtain ⟨silent,un⟩ := start_unheard ok
    exact ⟨SecureAction.Punctual.nil.snoc rfl,fun e mem q is => (by cases List.mem_singleton.mp mem; cases is),un,silent,.first rfl⟩
  | @next calls old records entries restarted result call x prior asks ok src input retry actual _ ih =>
    obtain ⟨punctual,plain,un,known,measured⟩ := ih
    obtain ⟨_,h⟩ := (prior.path.marked restarted).boundary
    have real : Runtime.stepWith mode p x.prior x.input (old.1.marked restarted).deferred = (x.result,x.output) := by
      rw [← retry]; exact actual
    obtain ⟨_,before,_⟩ := Call.changes ok h.bound src input real
    obtain ⟨un',only,hears,marks⟩ := Call.hears ok asks.1 (by cases restarted <;> exact un) input
    have clock : x.prior.host.clock = old.1.runtime.host.clock := by cases restarted <;> exact before.clock
    have stream : x.prior.host.route.stream = old.1.runtime.host.route.stream := by
      obtain ⟨_,_,route⟩ := before.route
      rw [route]; cases restarted <;> rfl
    have hears : heard result.1 = Runtime.Native.hear x.prior call.stamp (Runtime.Native.Feed.input x.input).raw (heard old.1) := by
      unfold Runtime.Native.hear
      rw [clock,stream]; cases restarted <;> exact hears
    have marks : ∀ raw, x.input = .native raw → Runtime.Native.outlasts x.prior (heard old.1).2 call.stamp raw = true →
        ∀ h, x.prior.host.route.grab = some h → h.recipient.spent = true := by cases restarted <;> exact marks
    rw [known] at hears marks
    refine ⟨?_,?_,un',?_,measured.snoc rfl marks⟩
    · unfold Runtime.Native.arrivals
      rw [List.map_append]
      refine punctual.snoc ?_
      change SecureAction.anyLate _ _ _ _ (Runtime.Native.memory entries).1 = false
      rw [← known]
      show SecureAction.anyLate lim x.prior.host.route.gate x.prior.host.clock.now
        (SecureAction.dated call.stamp (Runtime.Native.Feed.input x.input).raw) (heard old.1).1 = false
      obtain ⟨_,_,route⟩ := before.route
      cases restarted with
      | true =>
        rw [route]
        exact SecureAction.anyLate_empty _ _ _
      | false =>
        have gate : x.prior.host.route.gate = old.1.runtime.host.route.gate := by rw [route]; rfl
        rw [gate,clock]
        exact Call.prompt (fun i is => Bool.eq_false_iff.mpr fun yes => by cases asks.2 i is yes) input only
    · intro e mem q is
      rcases List.mem_append.mp mem with old_ | new
      · exact plain e old_ q is
      cases List.mem_singleton.mp new
      exact only q (Runtime.Native.Feed.input.inj is)
    · exact hears.trans (Runtime.Native.memory_snoc _ (Backend.native restarted call.stamp x)).symm

/-- The driver asked before each press, and no event that the runtime got has a stamp. -/
theorem Recorded.punctual (run : Recorded p cfg mode epoch services calls r records entries) :
    SecureAction.Punctual lim (Runtime.Native.arrivals entries) ∧
    ∀ e ∈ entries, ∀ q, e.feed = .input (.native (.pointer q)) → q.gestureTimeMs = none := ⟨run.asked.1,run.asked.2.1⟩

/-- The driver compared the stamps of each release with those of its press. -/
theorem Recorded.measured (run : Recorded p cfg mode epoch services calls r records entries) :
    Runtime.Native.Measured entries := run.asked.2.2.2.2

end LeanGtk.Mac.Backend

namespace LeanGtk.Mac.Backend

open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {cfg : Config μ lim} {services : Service.Config σ μ} {epoch now : Instant}
  {calls : List (Bool × Call μ ρ)} {old r : State σ μ ε ρ lim × Output μ ε}
  {records : List (Record σ μ ε ρ lim)} {entries : List (Runtime.Native.Entry σ μ ε ρ lim)}

/-- A clock reading that the backend takes is one budget with this time, counted from the start of the
window. -/
theorem Recorded.clocked (run : Recorded p cfg mode epoch services calls old records entries)
    (ok : Backend.step old.1 (.clock now) = .ok r) :
    ∃ record x, Recorded p cfg mode epoch services (calls ++ [(false,.step (.clock now))]) r (records ++ [record])
      (entries ++ [Backend.native false none x]) ∧ x.input = .clock (now - epoch) := by
  obtain ⟨record,x,next,_,admitted,_⟩ := run.extend (restarted := false) (call := .step (.clock now))
    ⟨fun _ no => (by cases no),fun _ is late => by
      cases is; rw [old.1.late_plain fun _ no => by cases no] at late; cases late⟩ ok
  obtain ⟨_,h⟩ := run.path.boundary
  refine ⟨record,x,next,?_⟩
  rw [← h.time]
  exact Admitted.clock admitted

/-- The first record of a window says its size. -/
theorem start_geometry {geometry : ByteArray} (ok : start p cfg geometry mode now services = .ok r) :
    ∃ e size, Event.decode lim geometry = .ok e ∧ e.raw = .window (.resized size) := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact ⟨_,_,by assumption,rfl⟩

end LeanGtk.Mac.Backend

namespace LeanGtk.Mac.Merge

variable {lim : Limits}

/-- What two records become is a move, a scroll or a pinch again. -/
private theorem join_kind {a b c : ByteArray} (h : join? lim a b = some c) : kind lim c ≠ .other := by
  cases k : kind lim a with
  | move e =>
    obtain ⟨rfl,f,same,_⟩ := join?_move k h
    rw [same]; exact fun no => by cases no
  | scroll e =>
    obtain ⟨_,_,_,_,same,_⟩ := join?_scroll k h
    rw [same]; exact fun no => by cases no
  | pinch r =>
    obtain ⟨_,_,_,_,_,same,_⟩ := join?_pinch k h
    rw [same]; exact fun no => by cases no
  | other => rw [join?_other k] at h; cases h

/-- So is what stands for more than one record. -/
theorem Held.several {first : ByteArray} {front : List ByteArray} {held : Held}
    (all : front.foldlM (Held.add? lim) (Held.start first) = some held) (more : front ≠ []) :
    kind lim held.record ≠ .other := by
  obtain ⟨rest,last,rfl⟩ := (List.eq_nil_or_concat front).resolve_left more
  rw [List.concat_eq_append,List.foldlM_append] at all
  obtain ⟨mid,_,one⟩ := Option.bind_eq_some_iff.mp all
  obtain ⟨g,added,same⟩ := Option.bind_eq_some_iff.mp one
  cases same
  exact join_kind (Held.add?_eq.1 added).2.1

/-- A move, a scroll and a pinch begin with a tag of their own. -/
private theorem kind_tag {b : ByteArray} (h : kind lim b ≠ .other) :
    b.size = 128 ∧ ∃ x r, (Bytes.Reader.ofBytes b "AppKit").u32le = .ok (x,r) ∧ (x ≤ 16 ∨ x = 22) := by
  unfold kind at h
  split at h
  · rename_i r read
    obtain ⟨rfl,_⟩ := (Magnify.decode_iff lim b r).1 read
    obtain ⟨rest,tag⟩ := r.record_tag "AppKit"
    exact ⟨r.record_size,_,rest,tag,.inr rfl⟩
  · split at h
    · rename_i e read
      obtain ⟨x,r,tag,low⟩ := Event.decode_tag read
      exact ⟨(Event.decode_ok read).1,x,r,tag,.inl low⟩
    · exact (h rfl).elim

set_option maxRecDepth 4000 in
/-- They are no text of an input method, no notice about files and no report about full screen. So the loop
stages them for the window. -/
theorem kind_plain {b : ByteArray} (h : kind lim b ≠ .other) :
    b.size = 128 ∧ Ime.isText b = false ∧ Files.notice? lim b = .ok none ∧ Service.fullScreen? b = none := by
  obtain ⟨size,x,r,tag,low⟩ := kind_tag h
  have other {y : UInt32} (high : 16 < y) (no : y ≠ 22) : Framing.tag x ≠ Framing.tag y := fun same => by
    have eq := Framing.tag_inj same
    subst eq
    exact low.elim (fun h => absurd high (UInt32.not_lt.mpr h)) no
  have start := Framing.first_word tag
  refine ⟨size,?_,?_,?_⟩
  · unfold Ime.isText
    rw [start,show "LTX1".toUTF8 = Framing.tag 0x3158544c from rfl]
    exact beq_eq_false_iff_ne.mpr (other (by decide) (by decide))
  · have reads : ∃ rest, (Bytes.Reader.ofBytes b "AppKit files").u32le = .ok (x,rest) := by
      have ok := (Bytes.Reader.u32le_isOk_iff (Bytes.Reader.ofBytes b "AppKit files")).2
        (by show 4 ≤ b.size - 0; omega)
      cases read : (Bytes.Reader.ofBytes b "AppKit files").u32le with
      | error e => rw [read] at ok; cases ok
      | ok v =>
        obtain ⟨y,rest⟩ := v
        cases Framing.tag_inj (start.symm.trans (Framing.first_word read))
        exact ⟨rest,rfl⟩
    obtain ⟨rest,read⟩ := reads
    have plain : x ≠ 20 ∧ x ≠ 21 :=
      ⟨fun eq => other (y := 20) (by decide) (by decide) (by rw [eq]),
        fun eq => other (y := 21) (by decide) (by decide) (by rw [eq])⟩
    simp [Files.notice?,size,read,plain,bind,Except.bind,pure,Except.pure]
  · cases full : Service.fullScreen? b with
    | none => rfl
    | some on =>
      have read : ∃ r, (Bytes.Reader.ofBytes (Service.fullScreenRecord on) "AppKit").u32le = .ok (19,r) := by
        cases on <;> exact ⟨_,rfl⟩
      obtain ⟨_,read⟩ := read
      rw [← (Service.fullScreen?_eq b on).1 full,tag] at read
      cases read
      exact (other (y := 19) (by decide) (by decide) rfl).elim

end LeanGtk.Mac.Merge

namespace LeanGtk.Mac.Loop
open LeanGtk.Backend
open Backend Runtime.Native
open LeanGtk.Mac.Loop.Dispatch (Reachable Steps)

variable {σ μ ε ρ τ : Type} {lim : Limits} {p : Program σ μ ε ρ} {config : Config μ lim}
  {mode : Runtime.Mode μ} {services : Service.Config σ μ} {s n : State σ μ ε ρ τ lim}

/-- What a call has to do with the time of input. The input is a record of the shim. -/
def tick : Bool × Call μ ρ → Tick
  | (_,.step (.clock now)) => .time now
  | (_,.step (.display _)) => .input
  | _ => .aside

private theorem tick_aside {restarted : Bool} {call : Call μ ρ} (time : ∀ now, call ≠ .step (.clock now))
    (record : ∀ b, call ≠ .step (.display b)) : tick (restarted,call) = .aside := by
  unfold tick
  split
  · rename_i eq; exact (time _ (Prod.mk.inj eq).2).elim
  · rename_i eq; exact (record _ (Prod.mk.inj eq).2).elim
  · rfl

/-- The recorded run of the backend that a state of the loop has. Its calls are timely. -/
private inductive Read (p : Program σ μ ε ρ) (config : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (s : State σ μ ε ρ τ lim) : Prop where
  | waiting : s.session? = none → s.staging = none →
      s.launching = (fun bytes time => Backend.start p config.backend bytes mode time services) →
      Read p config mode services s
  | running {epoch calls session records entries} : s.session? = some session →
      Recorded p config.backend mode epoch services calls session records entries →
      Timed tick calls (s.staging ≠ none) s.instant → Read p config mode services s

private theorem marked_eq {b : Backend.State σ μ ε ρ lim} {c : Bool} :
    (if c then b.interrupted else b) = b.marked c := rfl

private theorem Read.turn (h : Read p config mode services s) (later : s.instant ≤ n.instant) (turn : Timing s n) :
    Read p config mode services n := by
  cases h with
  | waiting absent free launch =>
    cases turn with
    | still session same kept => exact .waiting (session.trans absent) (kept.1.trans free) (same.trans launch)
    | launch _ ok found same =>
      rw [launch] at ok
      obtain ⟨_,_,run⟩ := Recorded.begin ok
      exact .running found run ⟨.nil _,fun has => (has (same.trans free)).elim⟩
    | other _ found | reply _ found | close found | clock found | display found =>
      rw [absent] at found; cases found
  | @running epoch calls session records entries installed run timed =>
    have extend {b o r} (restarted : Bool) (call : Call μ ρ) (found : s.session? = some (b,o))
        (asks : Backend.Asks b restarted call) (ok : call.perform (b.marked restarted) = .ok r) :=
      run.extend (restarted := restarted) (call := call) (r := r)
        (by rw [Option.some.inj (installed.symm.trans found)]; exact asks)
        (by rw [Option.some.inj (installed.symm.trans found)]; exact ok)
    have calm {b : Backend.State σ μ ε ρ lim} {restarted : Bool} {input : HostInput μ ρ}
        (no : ∀ bytes, input ≠ .display bytes) : Backend.Asks b restarted (.step input) :=
      ⟨fun _ no => (by cases no),fun _ is late => (by
        cases is
        rw [b.late_plain no] at late
        cases late)⟩
    have keep (same : n.staging = s.staging) (has : n.staging ≠ none) : s.staging ≠ none := by
      rw [← same]; exact has
    cases turn with
    | still session _ kept => exact .running (session.trans installed) run (timed.still (keep kept.1) later)
    | launch none => rw [installed] at none; cases none
    | other call found ok next time record direct kept =>
      obtain ⟨_,_,run,_⟩ := extend false call found ⟨direct,fun i is late => by
        subst is; rw [Backend.State.late_plain _ fun bytes eq => record bytes (congrArg _ eq)] at late; cases late⟩ ok
      exact .running next run (timed.other (tick_aside time record) (keep kept.1) later)
    | reply input found _ ok next time record gone =>
      obtain ⟨_,_,run,_⟩ := extend s.merged (.step input) found (calm record) ok
      exact .running next run (timed.other
        (tick_aside (fun now eq => time now (Call.step.inj eq)) fun b eq => record b (Call.step.inj eq))
        (fun has => (has gone).elim) later)
    | close found ok next gone =>
      obtain ⟨_,_,run,_⟩ := extend false (.step (.native (.window .closed))) found
        (calm fun _ no => by cases no) ok
      exact .running next run (timed.other rfl (fun has => (has gone).elim) later)
    | clock found _ ok next =>
      obtain ⟨_,_,run,_⟩ := extend false (.step (.clock n.instant)) found (calm fun _ no => by cases no) ok
      exact .running next run (timed.clock rfl (Nat.le_refl _))
    | @display b _ record _ found has ok next gone =>
      obtain ⟨_,_,run,_⟩ := extend ((s.merged && (Service.fullScreen? record).isNone) || b.late (.display record))
        (.step (.display record)) found
        ⟨fun _ no => (by cases no),fun _ is late => (by cases is; rw [late,Bool.or_true])⟩ ok
      exact .running next run (timed.input (fun no => Option.some_ne_none _ (has.symm.trans no))
        (fun some_ => some_ gone))

private theorem Reachable.read (run : Reachable p config mode services s) :
    s.Prompt ∧ Read p config mode services s := by
  induction run with
  | initial ok =>
    obtain ⟨prompt,none⟩ := Clocked.start ok
    obtain ⟨absent,_,launch⟩ := start_launch ok
    exact ⟨prompt,.waiting absent none launch⟩
  | step _ turn ih =>
    obtain ⟨prompt,later,timing⟩ := Clocked.turn turn ih.1
    exact ⟨prompt,ih.2.turn later timing⟩

/-- In no state of a run a clock reading waits in the loop. -/
theorem Dispatch.Reachable.prompt (run : Reachable p config mode services s) : s.Prompt := (Loop.Reachable.read run).1

/-- Every initialized run of the production loop with a runtime is a run of `Runtime.Native`, with the policy
that the application gave to the driver. Its entries are the budgets of timely calls. -/
theorem Dispatch.Reachable.native (run : Reachable p config mode services s)
    {session : Backend.State σ μ ε ρ lim × Output μ ε} (active : s.session? = some session) :
    ∃ epoch calls records entries, ∃ rc : Runtime.Config μ lim, Runtime.Native.Timely tick calls ∧
      Recorded p config.backend mode epoch services calls session records entries ∧
      rc.host = config.backend.host ∧
      Runtime.Native.Run mode p rc session.1.runtime (Backend.held session.1) entries := by
  cases (Loop.Reachable.read run).2 with
  | waiting absent => rw [absent] at active; cases active
  | running found recorded timed =>
    cases Option.some.inj (found.symm.trans active)
    obtain ⟨rc,host,native⟩ := recorded.native
    exact ⟨_,_,_,_,rc,timed.timely,recorded,host,native⟩

/-- What a turn does with a record that waits: it stays, with the note that it stands for several, or the window
closes, or the window gets it. If it stands for several, or is a press that was made too early, the rest on a
secure action starts anew first. -/
theorem Dispatch.Reachable.waits (run : Reachable p config mode services s)
    {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (turn : OneTurn s n act)
    {record : ByteArray} (has : s.staging = some record) :
    (n.staging = some record ∧ (s.merged = true → n.merged = true)) ∨
    n.staging = none ∧ ∃ b o session, s.session? = some (b,o) ∧ n.session? = some session ∧
      (Backend.step b (.native (.window .closed)) = .ok session ∨
        Backend.step (b.marked ((s.merged && (Service.fullScreen? record).isNone) || b.late (.display record)))
          (.display record) = .ok session) := by
  have busy : s.staging ≠ none := fun no => Option.some_ne_none _ (has.symm.trans no)
  obtain ⟨prompt,read⟩ := Loop.Reachable.read run
  cases (Clocked.turn turn prompt).2.2 with
  | still _ _ kept | other _ _ _ _ _ _ _ kept => exact .inl ⟨kept.1.trans has,kept.2⟩
  | launch absent =>
    cases read with
    | waiting _ free => exact absurd free busy
    | running found => rw [absent] at found; cases found
  | reply _ _ no | clock _ no => exact absurd no busy
  | close found ok next gone => exact .inr ⟨gone,_,_,_,found,next,.inl ok⟩
  | display found was ok next gone =>
    cases Option.some.inj (was.symm.trans has)
    exact .inr ⟨gone,_,_,_,found,next,.inr ok⟩

/-- When a wait of the production loop goes on with a record that stands for several, the loop notes it. That
record then waits for the window, unless the time of `Config.stopAfter` is over. It is no report about full
screen, so the rest on a secure action will start anew before the window gets it. -/
theorem Dispatch.Reachable.skipped {ω : Type} (run : Reachable p config mode services s)
    (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) {w u v : ω} {t : Instant}
    {ms : UInt32} {resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)} (now : ops.now w = .ok t u)
    (p' : s.plan t = .ok (.poll ms resume))
    (h : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v) :
    ∃ got x sample, s.read ops ms u = .ok got x ∧ ops.now x = .ok sample v ∧ (1 < got.count →
      n.merged = true ∧ ∃ record, got.record = some record ∧ Service.fullScreen? record = none ∧
        (n.staging = some record ∨ s.expired (max (s.time t) sample) = true)) := by
  obtain ⟨got,x,sample,next,read,clock,went,_,_,staging,note⟩ :=
    perform_merged ops service transfer accessibility surfaces s n w u v t ms resume now p' h
  refine ⟨got,x,sample,read,clock,fun more => ⟨note more,?_⟩⟩
  obtain ⟨first,front,held,all,is,count⟩ := s.read_several ops ms u x got read more
  have kind := Merge.Held.several all (fun none_ => by subst none_; simp only [List.length_nil] at count; omega)
  obtain ⟨size,text,notice,full⟩ := Merge.kind_plain kind
  refine ⟨held.record,is,full,?_⟩
  rw [is] at went
  rw [staging]
  cases over : s.expired (max (s.time t) sample) with
  | true => exact .inr rfl
  | false =>
    left
    cases (Loop.Reachable.read run).2 with
    | waiting absent free launch =>
      obtain ⟨_,_,ok⟩ := s.first_record p' absent went
      rw [launch] at ok
      obtain ⟨e,size,decoded,window⟩ := Backend.start_geometry ok
      refine (kind ?_).elim
      unfold Merge.kind
      split
      · split
        · rename_i r pinch _
          obtain ⟨eq,_⟩ := (Magnify.decode_iff ..).1 pinch
          obtain ⟨_,tag⟩ := r.record_tag "AppKit"
          obtain ⟨_,_,event,low⟩ := Event.decode_tag decoded
          rw [eq,tag] at event
          cases event
          exact absurd low (by decide)
        · rfl
      · simp only [decoded,window]
    | @running _ _ session _ _ found =>
      have right := s.plan_record t sample ms resume held.record p' (session_program (b := session.1) (out := session.2) found) over text
      refine ((right.2 ?_ fun _ => notice).1 next went)
      apply Classical.byContradiction
      intro wrong
      rw [right.1 wrong] at went
      cases went

end LeanGtk.Mac.Loop

/-! ## The paste key behind a field paste (Plan.md §4.11 C-1) -/

namespace LeanGtk.Mac.Backend
open LeanGtk.Backend
variable {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {cfg : Config μ lim} {services : Service.Config σ μ} {epoch : Instant}
  {r : State σ μ ε ρ lim × Output μ ε} {calls : List (Bool × Call μ ρ)}
  {records : List (Record σ μ ε ρ lim)} {entries : List (Runtime.Native.Entry σ μ ε ρ lim)}

/-- The last entry has the report that the last call returned. -/
theorem Recorded.reported (run : Recorded p cfg mode epoch services calls r records entries) :
    ∃ e, entries.getLast? = some e ∧ Reported e.output r.2 := by
  cases run with
  | start _ _ _ done => exact ⟨_,rfl,done.reported⟩
  | next _ _ _ _ _ _ _ done => exact ⟨_,List.getLast?_concat,done.reported⟩
end LeanGtk.Mac.Backend

namespace LeanGtk.Mac.Loop
open LeanGtk.Backend LeanGtk.Mac.Loop.Dispatch
variable {σ μ ε ρ τ : Type} {lim : Limits} {p : Program σ μ ε ρ} {settings : Config μ lim}
  {mode : Runtime.Mode μ} {services : Service.Config σ μ} {s tail : State σ μ ε ρ τ lim} {sample : Instant}
  {b : Backend.State σ μ ε ρ lim} {r : Commands.Receipt μ ε} {ticket : Nat}

/-- The window of this loop, as a run of the backend and of `Runtime.Native`, and the one budget in it that asked
for the field paste with this ticket. -/
def PasteKey (p : Program σ μ ε ρ) (settings : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (b : Backend.State σ μ ε ρ lim) (r : Commands.Receipt μ ε)
    (ticket : Nat) : Prop :=
  ∃ epoch calls out records entries, ∃ rc : Runtime.Config μ lim, ∃ e turn,
    Backend.Recorded p settings.backend mode epoch services calls (b,out) records entries ∧
    entries.getLast? = some e ∧ r ∈ e.output.records ∧ rc.host = settings.backend.host ∧
    Runtime.Native.Run mode p rc b.runtime (Backend.held b) entries ∧
    Runtime.Native.Pressed entries ticket turn ∧
    ∀ other, Runtime.Native.Pressed entries ticket other → other = turn

/-- The paste of a text field that the loop is about to carry out has the key press that asked for it. -/
theorem Dispatch.Reachable.paste_key (run : Reachable p settings mode services s)
    (turn : s.TransferTurn sample b r tail) (is : r.request = .fieldPaste ticket) :
    PasteKey p settings mode services b r ticket := by
  rcases run.attached with ⟨_,empty,_⟩ | ⟨_,pre,item,visible,done,q⟩
  · have := turn.head.2.1
    rw [empty] at this; cases this
  obtain ⟨epoch,calls,records,entries,rc,_,recorded,host,native⟩ := Reachable.native run q.installed
  obtain ⟨e,last,present,one⟩ := recorded.reported
  have same := one.symm.trans q.report
  have records : visible.records = e.output.records := by
    have := Array.mk.inj same
    cases List.cons.inj this |>.1
    rfl
  have mem : r ∈ e.output.records := by
    rw [← records]
    refine (List.mem_filter.mp (?_ : r ∈ visible.records.filter transferable)).1
    rw [q.order,turn.head.2.1]; simp
  have program : b = item.result.1 :=
    Option.some.inj (turn.head.1.symm.trans (session_program q.installed))
  subst program
  obtain ⟨at_,h,only⟩ := native.pressed_last last mem is
  exact ⟨epoch,calls,item.result.2,_,entries,rc,e,at_,recorded,last,mem,host,native,h,only⟩
end LeanGtk.Mac.Loop
