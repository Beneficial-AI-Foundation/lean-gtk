import LeanGtk.Backend.Portal.History
import LeanGtk.Backend.DBus.PumpHistory

/-! # Portal connection histories from pump callbacks (Plan.md §4.9–11, review/PLAN.md §3c)

An adapter translates application inputs and messages. The service model,
command order and serial callbacks are those of the dispatch configuration.
-/
namespace LeanGtk.Portal.Dispatch.History
open DBus

variable {σ μ ε α ν : Type} {lim : Limits}

/-- Correspondence required of an embedding of the portal in a pump. -/
structure Adapter (address : Address) (cfg : Pump.Config (Dispatch.State μ ε lim) α ν)
    (decode : α → Result (Dispatch.Input σ μ ε lim))
    (route : Decision μ ε lim → Pump.Decision (Dispatch.State μ ε lim) ν) : Prop where
  initial : cfg.initial = (config σ μ ε lim address).initial
  issued : cfg.issued = Dispatch.State.issued
  startup : ∀ m caller, cfg.startup m caller = route <$> (config σ μ ε lim address).startup m caller
  receive : ∀ m e, cfg.receive m e = route <$> m.receive e
  application : ∀ m u, cfg.application m u = (do route <$> m.application (← decode u))
  model : ∀ d, (route d).model = d.model
  commands : ∀ d, (route d).commands = d.commands

variable {address : Address} {cfg : Pump.Config (Dispatch.State μ ε lim) α ν}
  {decode : α → Result (Dispatch.Input σ μ ε lim)}
  {route : Decision μ ε lim → Pump.Decision (Dispatch.State μ ε lim) ν}
  {m : Dispatch.State μ ε lim} {proposal : Pump.Decision (Dispatch.State μ ε lim) ν}
  {s : Pump.State (Dispatch.State μ ε lim) α ν lim} {uid : UInt32}
  {out : Pump.Output (Dispatch.State μ ε lim) α ν lim} {caller : String}
  {calls : List (Callback σ μ ε lim)} {value : α}

private theorem mapped {r : Result (Decision μ ε lim)}
    (ok : route <$> r = .ok proposal) : ∃ d, r = .ok d ∧ proposal = route d := by
  cases r <;> simp [Functor.map,Except.map] at *
  exact ok.symm

/-- A successful handler call exposes both the decoded input and decision. -/
theorem Adapter.application_ok (a : Adapter address cfg decode route)
    (ok : cfg.application m value = .ok proposal) :
    ∃ input d, decode value = .ok input ∧ m.application input = .ok d ∧ proposal = route d := by
  rw [a.application] at ok
  cases inp : decode value <;> simp only [inp,bind,Except.bind] at ok
  · contradiction
  obtain ⟨d,h,r⟩ := mapped ok
  exact ⟨_,d,rfl,h,r⟩

/-- Handler failures are exactly decoding and dispatch failures. -/
theorem Adapter.application_error (a : Adapter address cfg decode route) (m : Dispatch.State μ ε lim)
    (u : α) (err : Error) :
    cfg.application m u = .error err ↔ decode u = .error err ∨
      ∃ input, decode u = .ok input ∧ m.application input = .error err := by
  rw [a.application]
  cases decode u with
  | error => simp [bind,Except.bind]
  | ok i => cases h : m.application i <;> simp [bind,Except.bind,Functor.map,Except.map,h]

/-- Every registered prefix admits a connection history, including those
with no application callbacks yet. -/
theorem Adapter.connection (a : Adapter address cfg decode route)
    (run : Pump.History.Reachable cfg uid s) (named : s.uniqueName = some caller) :
    ∃ calls, Connection (σ := σ) address caller s.model calls := by
  apply run.registered_induction named
    (fun model => ∃ calls, Connection (σ := σ) address caller model calls)
  · intro d ok
    rw [a.startup,a.initial] at ok
    obtain ⟨d,h,rfl⟩ := mapped ok
    rw [a.model]
    exact ⟨_,.startup h⟩
  · rintro m ⟨_,prior⟩ tag serial
    rw [a.issued]
    exact ⟨_,.issued prior tag serial⟩
  · rintro m ⟨_,prior⟩ value d ok
    obtain ⟨_,_,_,h,rfl⟩ := a.application_ok ok
    rw [a.model]
    exact ⟨_,.application prior h⟩
  · rintro m ⟨_,prior⟩ event d _ ok
    rw [a.receive] at ok
    obtain ⟨_,h,rfl⟩ := mapped ok
    rw [a.model]
    exact ⟨_,.receive prior h⟩

/-- Installation consumes just the tags and serials of the serialized frames,
in order. The pump transcript retains the corresponding bytes. -/
theorem Adapter.commit (a : Adapter address cfg decode route) {d : Decision μ ε lim}
    {reply : ByteArray} (commit : Pump.Committed cfg s (route d) reply out)
    (prior : Connection address caller d.model calls) :
    Connection address caller out.state.model calls := by
  obtain ⟨_,frames,_,_,_,_,model,_⟩ := commit.issued
  rw [model,a.model]
  have aux (xs : List (Pump.Frame lim)) (m : Dispatch.State μ ε lim)
      (h : Connection address caller m calls) :
      Connection address caller (Pump.frameModel cfg m xs) calls := by
    induction xs generalizing m with
    | nil => exact h
    | cons f rest ih =>
      apply ih
      rw [a.issued]
      exact .issued h _ _
  exact aux frames _ prior

/-- Before registration the application history is empty. Afterwards it
belongs to the unique name installed by the bus. Used only for live prefixes. -/
def Aligned (address : Address) (s : Pump.State (Dispatch.State μ ε lim) α ν lim)
    (calls : List (Callback σ μ ε lim)) : Prop :=
  match s.uniqueName with
  | none => calls = []
  | some name => Connection address name s.model calls

/-- No application callback has run when authentication starts. -/
theorem Aligned.start (launch : Pump.start lim cfg uid = .ok s) :
    Aligned (σ := σ) address s [] := by
  obtain ⟨_,_,session,prior⟩ := Pump.start_session launch
  unfold Aligned
  rw [prior.name (Pump.start_ok launch).2.2.1,Session.start_name session]

/-- An actual successful application step contributes exactly one callback,
even when it sends nothing. Retain the commit witness for wire attribution. -/
theorem Adapter.application_step (a : Adapter address cfg decode route)
    (run : Pump.History.Reachable cfg uid s) (prior : Aligned address s calls)
    (ok : Pump.step s (.application value) = .ok out) :
    ∃ input d, decode value = .ok input ∧ s.model.application input = .ok d ∧
      Pump.Committed cfg s (route d) .empty out ∧
      Aligned address out.state (calls ++ [⟨s.model,input,d⟩]) := by
  obtain ⟨live,ready,_,call,batch⟩ := (Pump.application_iff run.configured value).mp ok
  obtain ⟨free,_,_⟩ := run.application ok
  simp [Pump.State.canSubmit,Pump.State.more,free,live] at ready
  have empty : s.Staged .empty :=
    ByteArray.size_eq_zero_iff.mp (eq_of_beq ready.1.2.1.2)
  obtain ⟨input,d,decoded,applied,rfl⟩ := a.application_ok call
  have commit := batch.committed run.configured live empty
  refine ⟨_,_,decoded,applied,commit,?_⟩
  unfold Aligned at *
  rw [commit.name]
  cases named : s.uniqueName with
  | none => simp [named] at ready
  | some name =>
    rw [named] at prior
    exact a.commit commit (.application prior applied)

/-- No other live step appends to the application history. A retired pump
must be discarded, since it no longer has the registered name. -/
theorem Adapter.other_step (a : Adapter address cfg decode route) {i : Pump.Input α}
    (run : Pump.History.Reachable cfg uid s) (prior : Aligned address s calls)
    (ok : Pump.step s i = .ok out) (other : ∀ u, i ≠ .application u)
    (live : out.state.closed = false) : Aligned address out.state calls := by
  unfold Aligned at prior ⊢
  cases run.transition ok with
  | silent _ same model _ =>
    rw [same,model]
    exact prior
  | startup _ _ _ _ _ _ none_ current called commit =>
    rw [run.initial (Pump.History.step_open ok) none_,a.startup,a.initial] at called
    obtain ⟨_,h,rfl⟩ := mapped called
    rw [none_] at prior
    rw [current,show calls = [] from prior]
    exact a.commit commit (.startup h)
  | receive _ _ _ _ _ registered same called commit =>
    rw [a.receive] at called
    obtain ⟨_,h,rfl⟩ := mapped called
    rw [same]
    cases named : s.uniqueName with
    | none => simp [named] at registered
    | some name =>
      rw [named] at prior
      exact a.commit commit (.receive prior h)
  | application eq _ _ _ => exact (other _ eq).elim
  | retired _ _ _ _ _ _ closed _ _ _ => rw [closed] at live; contradiction

/-- Neither a rejected decode nor a rejected dispatch can install a model
or issue a command. This includes a closed or busy pump, whose own error
may take precedence. -/
theorem Adapter.rejected (a : Adapter address cfg decode route)
    (run : Pump.History.Reachable cfg uid s) {err : Error}
    (reject : decode value = .error err ∨
      ∃ input, decode value = .ok input ∧ s.model.application input = .error err) :
    ∃ e, Pump.step s (.application value) = .error e := by
  cases attempt : Pump.step s (.application value) with
  | error e => exact ⟨e,rfl⟩
  | ok o =>
    obtain ⟨_,_,d,accepted,_⟩ := (Pump.application_iff run.configured value).mp attempt
    rw [(a.application_error _ _ _).mpr reject] at accepted
    contradiction

/-- Wire order and model order refer to the very same frames. -/
theorem Adapter.frames (a : Adapter address cfg decode route) {d : Decision μ ε lim}
    {reply : ByteArray} (commit : Pump.Committed cfg s (route d) reply out) :
    ∃ wire frames final, s.SessionIs wire ∧
      Pump.Serialized wire reply d.commands.toList frames final ∧
      frames.map (fun f => (f.tag,f.request)) = Pump.sends d.commands.toList ∧
      out.state.model = frames.foldl (fun m f => m.issued f.tag f.write.serial) d.model ∧
      ∃ ending, out.state.Storage (Pump.frameBytes reply frames) 0 .empty ending := by
  obtain ⟨wire,frames,final,initial,trace,_,model,storage⟩ := commit.issued
  rw [a.commands] at trace
  rw [Pump.frameModel,a.model,a.issued] at model
  exact ⟨wire,frames,final,initial,trace,trace.order,model,storage⟩

/-- The single emitted method occupies the full command batch. The serial
that the portal will check comes from this same frame. -/
theorem Adapter.emitted (a : Adapter address cfg decode route) {d : Decision μ ε lim}
    {windows : Windows.State σ μ lim} {now : Instant}
    (emitted : s.model.emit windows now = some d)
    (commit : Pump.Committed cfg s (route d) .empty out) :
    ∃ wire frame final call, s.SessionIs wire ∧
      Pump.Serialized wire .empty d.commands.toList [frame] final ∧
      d.commands = #[.send 0x5052544c (.call call)] ∧
      frame.tag = 0x5052544c ∧ frame.request = .call call ∧
      out.state.model.Tracks frame.write.serial ∧
      ∃ ending, out.state.Storage (Pump.frameBytes .empty [frame]) 0 .empty ending := by
  obtain ⟨wire,frames,final,initial,trace,order,model,storage⟩ := a.frames commit
  obtain ⟨free,call,cmd⟩ := Dispatch.State.emit_tracking emitted
  rw [cmd] at order
  change frames.map _ = [(0x5052544c,Pump.Request.call call)] at order
  obtain ⟨f,rfl,eq⟩ := List.map_eq_singleton_iff.mp order
  obtain ⟨tag,req⟩ := Prod.mk.inj eq
  refine ⟨wire,f,final,call,initial,trace,cmd,tag,req,?_,storage⟩
  rw [model]
  simpa [List.foldl,tag] using Dispatch.State.tracks_issued free f.tag f.write.serial

end LeanGtk.Portal.Dispatch.History
