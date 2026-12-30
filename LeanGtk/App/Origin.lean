import LeanGtk.App.Samples

/-! # Where the messages of a whole run come from (review/PLAN.md §4b.inv)

`Windows.Machine.Every P Q` says what one machine keeps: handlers with `P`, and messages with `Q`. Here it is shown
for each machine that a run can reach, from the start through every input, budget and change of the host. It is a
statement about one run alone.

`P` and `Q` may depend on the model of the program (`Program.Tells`). A view that is still on the screen was drawn for
an older model, so what held for that model must also hold for the ones that come after it.

What the host brings along is no work of the program. `Entry.Brings` names it: the messages of services, of finished
tasks and of the clipboard. All other inputs bring none.

No running code uses this module.
-/

namespace LeanGtk

open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits}

/-- A check changes no window. -/
theorem Scene.checked_windows {s : Scene μ} {lim : Limits} {scale : Scale} {ws : WindowSet μ}
    (ok : s.checked lim scale = .ok ws) : ws.windows = s.windows := by
  simp only [Scene.checked,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-- What a program shows and answers, for each of its models. -/
structure Program.Tells (P : σ → Owner → Handlers μ → Prop) (Q : σ → Owner → μ → Prop) (p : Program σ μ ε ρ) :
    Prop where
  silent : ∀ s o, P s o {}
  handlers : ∀ s o h, P s o h → h.Gives (Q s o)
  answers : ∀ s, p.Gives (Q s)
  shows_ : ∀ s, p.Shows (P s) (Q s) s
  /-- A message takes no old view and no waiting message out of the claim. -/
  views : ∀ s o msg, Q s o msg → ∀ q h, P s q h → P (p.update msg s).1 q h
  says : ∀ s o msg, Q s o msg → ∀ q x, Q s q x → Q (p.update msg s).1 q x

/-- The same for several messages in a row. -/
theorem Program.Tells.after {P : σ → Owner → Handlers μ → Prop} {Q : σ → Owner → μ → Prop} {p : Program σ μ ε ρ}
    (t : p.Tells P Q) (xs : List (Owner × μ)) (s : σ) (given : ∀ x ∈ xs, Q s x.1 x.2) :
    (∀ q h, P s q h → P (p.after s (xs.map Prod.snd)) q h) ∧
      ∀ q x, Q s q x → Q (p.after s (xs.map Prod.snd)) q x := by
  induction xs generalizing s with
  | nil => exact ⟨fun _ _ h => h,fun _ _ h => h⟩
  | cons x xs ih =>
    have own := given x (.head _)
    have rest := ih (p.update x.2 s).1 fun y mem => t.says s x.1 x.2 own _ _ (given y (.tail _ mem))
    exact ⟨fun q h was => rest.1 q h (t.views s x.1 x.2 own q h was),
      fun q y was => rest.2 q y (t.says s x.1 x.2 own q y was)⟩

namespace Windows.History

variable {P : σ → Owner → Handlers μ → Prop} {Q : σ → Owner → μ → Prop} {profile : Option Restricted.Profile}
  {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)}

/-- The messages that the host brings with this call satisfy `Q` for the model before it. -/
def Entry.Brings (Q : σ → Owner → μ → Prop) (e : Entry σ μ ε ρ lim) : Prop :=
  match e.prior,e.stage with
  | some m,.step i _ => i.Gives (Q m.state.model)
  | some m,.host (.clipboard o (some msg)) => Q m.state.model o msg
  | _,_ => True

private theorem policies {host : Host.Config μ lim} {R : Owner → μ → Prop} (given : ∀ o, host.routing.Gives (R o))
    (watched : ∀ o, ∃ a, Monitored host m o a) :
    (∀ (o : Owner) w, m.state.windows[o]? = some w → w.cfg.host.routing.Gives (R o)) ∧
      ∀ o, m.state.cfg.host.routing.Gives (R o) := by
  refine ⟨fun o w there => ?_,fun o => ?_⟩
  · obtain ⟨a,_,holds⟩ := watched o
    rw [there] at holds
    rw [holds.2.2.2.1]
    exact given o
  · obtain ⟨a,same,_⟩ := watched o
    rw [same]
    exact given o

/-- **The second half of a budget**, after any input part: the commands and the new views come from the model that this part
left. -/
theorem after_every [Unicode.LineEndsAlone] (tells : p.Tells P Q) {part : Machine σ μ ε ρ lim × Output μ ε}
    (now : part.1.Every (P part.1.state.model) (Q part.1.state.model)) :
    let next := (afterStage profile .ordinary p part).1
    next.state.model = part.1.state.model ∧ next.Every (P next.state.model) (Q next.state.model) := by
  have same := output_history profile .ordinary p part
  have done : (beforeOutput profile .ordinary p part).1.Every (P part.1.state.model) (Q part.1.state.model) ∧
      (beforeOutput profile .ordinary p part).1.state.model = part.1.state.model := by
    unfold beforeOutput
    split
    · exact ⟨now,rfl⟩
    have flush := flush_every profile part.2 now
    have last := publication_every profile (tells.silent _) (tells.handlers _)
      (flushCommands profile part.1 part.2).2 flush.1 (by rw [flush.2]; exact tells.shows_ _)
    exact ⟨last.1,last.2.trans flush.2⟩
  have model : (afterStage profile .ordinary p part).1.state.model = part.1.state.model :=
    (congrArg (·.model) same.state).trans done.2
  have waits := same.waiting
  have todo := same.todo
  have state := same.state
  have result := done.1
  dsimp only
  rw [model]
  exact ⟨rfl,by rw [state]; exact result.windows,by rw [todo]; exact result.todo,by rw [waits]; exact result.waiting,
    by rw [state]; exact result.declared,by rw [state]; exact result.global,by rw [state]; exact result.subscriptions,
    by rw [state]; exact result.policies⟩

/-- **One budget.** The messages that the program gets satisfy `Q` too. -/
theorem proceed_every [Unicode.LineEndsAlone] (tells : p.Tells P Q) {host : Host.Config μ lim} (given : ∀ s o, host.routing.Gives (Q s o))
    (watched : ∀ o, ∃ a, Monitored host m o a) (h : m.Every (P m.state.model) (Q m.state.model)) :
    let next := (proceed profile p m .ordinary).1
    next.Every (P next.state.model) (Q next.state.model) := by
  have stage : (staged profile .ordinary p m).1.Every (P m.state.model) (Q m.state.model) ∧
      (∀ x ∈ (staged profile .ordinary p m).2.processed, Q m.state.model x.1 x.2) ∧
        (staged profile .ordinary p m).1.state.model =
          p.after m.state.model ((staged profile .ordinary p m).2.processed.map Prod.snd) :=
    stage_every (tells.answers _) (tells.handlers _) h profile
  have mid : ∀ o, ∃ a, Monitored host (staged profile .ordinary p m).1 o a := fun o =>
    (watched o).elim fun _ prior => ⟨_,stage_monitored profile .ordinary p m o prior⟩
  rw [proceed_eq]
  generalize staged profile .ordinary p m = part at *
  have grown := tells.after _ _ stage.2.1
  rw [← stage.2.2] at grown
  have own := policies (given part.1.state.model) mid
  exact (after_every tells (stage.1.mono grown.1 grown.2 own.1 own.2)).2

/-- What a host changes between two budgets. Only an answer of the clipboard to the program brings a message. -/
theorem Between.every {P : Owner → Handlers μ → Prop} {Q : Owner → μ → Prop} (gives : ∀ o h, P o h → h.Gives (Q o))
    {m n : Machine σ μ ε ρ lim} {change : Change μ lim} (step : Between m change n)
    (brings : ∀ o msg, change = .clipboard o (some msg) → Q o msg) (h : m.Every P Q) : n.Every P Q := by
  have todo {t : Machine σ μ ε ρ lim} (state : t.state = m.state) (waits : t.waiting = m.waiting)
      (new : ∀ x ∈ t.todo, x.2.Gives (Q x.1)) : t.Every P Q :=
    ⟨by rw [state]; exact h.windows,new,by rw [waits]; exact h.waiting,by rw [state]; exact h.declared,
      by rw [state]; exact h.global,by rw [state]; exact h.subscriptions,by rw [state]; exact h.policies⟩
  cases step with
  | @clipboard o msg _ ok =>
    obtain ⟨_,state,waits,_⟩ := completeClipboard_ok ok
    refine todo state waits fun x mem => ?_
    rw [Machine.completeClipboard_eq] at ok
    split at ok <;> try contradiction
    split at ok
    · cases ok
      cases msg with
      | none => exact h.todo x mem
      | some msg =>
        cases List.mem_singleton.mp mem
        exact List.forall_mem_singleton.mpr (brings o msg rfl)
    · cases ok; exact h.todo x mem
  | paste ok =>
    obtain ⟨_,state,waits,_,_,_,_,_,_,new⟩ := completePaste_ok ok
    refine todo state waits fun x mem => ?_
    rcases new with none | ⟨_,_,one⟩
    · rw [none] at mem; contradiction
    · rw [one] at mem; cases List.mem_singleton.mp mem; trivial
  | drop ok => exact Machine.fileDrop_every gives ok h
  | drive | discard => exact todo rfl rfl h.todo
  | interrupt q =>
    refine ⟨fun o w stored => ?_,h.todo,h.waiting,h.declared,h.global,h.subscriptions,h.policies⟩
    dsimp only at stored
    rw [Std.HashMap.getElem?_modify] at stored
    split at stored
    · rename_i eq
      obtain rfl := eq_of_beq eq
      obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp stored
      have own := h.windows _ v found
      exact ⟨⟨⟨own.1.1.1,own.1.1.2⟩,own.1.2⟩,own.2⟩
    · exact h.windows o w stored

/-- **Every machine that a run reaches** keeps only handlers with `P` and messages with `Q`, for its model now. The
host may bring any messages with `Q`, and its policies give no others. -/
theorem Run.every [Unicode.LineEndsAlone] (tells : p.Tells P Q) (starts : ∀ c ∈ p.init.2, ∀ o, c.Gives (Q p.init.1 o))
    (given : ∀ s o, cfg.host.routing.Gives (Q s o)) (run : Run profile p cfg .ordinary serialize m entries)
    (brings : ∀ e ∈ entries, e.Brings Q) : m.Every (P m.state.model) (Q m.state.model) := by
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed p cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile p first .ordinary = (n,out) := Except.ok.inj ok
      obtain ⟨own,model⟩ := seed_every (given p.init.1) starts (tells.shows_ _) found
      obtain ⟨same,blank⟩ := seed_blank found
      have fresh (o : Owner) : Monitored cfg.host first o {} := by
        refine ⟨congrArg Runtime.Config.host same,?_⟩
        split
        · rename_i w stored
          obtain ⟨⟨root,session,gate,pointer,grab,time⟩,host⟩ := blank o w stored
          exact .blank rfl rfl rfl root session gate pointer grab time host
        · exact .inl ⟨rfl,rfl,rfl⟩
      have h := proceed_every (profile := profile) tells given (fun o => ⟨_,fresh o⟩) (by rw [model]; exact own)
      rwa [turn] at h
  | @step before _ i next out run ok ih =>
    have h := ih fun e mem => brings e (List.mem_append_left _ mem)
    have new := brings _ (List.mem_append_right _ (.head _))
    obtain ⟨_,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    have model := (accept_admitted accepted).model
    have h := proceed_every (profile := profile) tells given
      (fun o => (run.monitored o).elim fun _ prior => ⟨_,accept_monitored accepted prior.2⟩)
      (by rw [model]; exact accept_every (tells.handlers _) accepted new h)
    rwa [turn] at h
  | @resume before _ next out run ok ih =>
    have h := proceed_every (profile := profile) tells given
      (fun o => (run.monitored o).elim fun _ prior => ⟨_,prior.2⟩) (ih fun e mem => brings e (List.mem_append_left _ mem))
    rwa [ok] at h
  | @host before _ change next run between ih =>
    have h := ih fun e mem => brings e (List.mem_append_left _ mem)
    have new := brings _ (List.mem_append_right _ (.head _))
    have model : next.state.model = before.state.model := by
      cases between with
      | clipboard ok => rw [(completeClipboard_ok ok).2.1]
      | paste ok => rw [(completePaste_ok ok).2.1]
      | drop ok => rw [(Machine.fileDrop_queued _ _ _ _ ok).1]
      | _ => rfl
    rw [model]
    exact between.every (tells.handlers _) (fun o msg eq => by cases eq; exact new) h
  | rejected _ _ ih => exact ih fun e mem => brings e (List.mem_append_left _ mem)

private theorem anything (h : Handlers μ) : h.Gives fun _ => True := by constructor <;> intros <;> simp

private theorem any_command (set : CommandSet μ) : set.Gives fun _ => True := by constructor <;> intros <;> trivial

/-- Nothing is asked of the messages of a subscription. -/
theorem _root_.LeanGtk.Sub.gives_anything (x : Sub μ) : x.Gives fun _ => True := by
  induction x with
  | commands => exact any_command _
  | inWindow _ _ ih => exact ih
  | every => exact trivial
  | _ => intro; intros; exact trivial

/-- Nor of the messages of a command. -/
theorem _root_.LeanGtk.Cmd.gives_anything (c : Cmd μ ε) : c.Gives fun _ => True := by cases c <;> trivial

/-- Nor of those that an input brings along. -/
theorem _root_.LeanGtk.HostInput.gives_anything (i : HostInput μ ρ) : i.Gives fun _ => True := by
  cases i <;> first | exact trivial | exact fun _ _ => trivial

/-- Nor of those of the host. -/
theorem _root_.LeanGtk.Route.Config.gives_anything {α : Type} (cfg : Route.Config μ lim α) : cfg.Gives fun _ => True :=
  ⟨fun x _ => x.gives_anything,any_command _,fun _ _ _ _ _ _ => trivial,fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ => trivial,fun _ _ _ _ => trivial⟩

/-- Every program tells its handlers and messages apart by nothing. What is left of the claims about a run is then about the
editors alone. -/
theorem _root_.LeanGtk.Program.tells_anything (p : Program σ μ ε ρ) : p.Tells (fun _ _ _ => True) fun _ _ _ => True where
  silent _ _ := trivial
  handlers _ _ h _ := anything h
  answers _ := ⟨fun _ _ _ _ c _ => c.gives_anything,fun _ _ _ _ _ => trivial⟩
  shows_ _ := ⟨fun _ _ _ _ _ _ _ _ _ _ => fun _ _ => trivial,fun x _ _ => x.gives_anything⟩
  views _ _ _ _ _ _ _ := trivial
  says _ _ _ _ _ _ _ := trivial

-- What the origin of messages says about any program, when nothing is asked of its messages.
private theorem Run.keeps [Unicode.LineEndsAlone] (run : Run profile p cfg .ordinary serialize m entries) {o : Owner}
    {w : WindowState μ lim} (here : m.state.windows[o]? = some w) :
    w.host.route.Every (fun _ => True) ∧ w.host.route.Seated := by
  have every := run.every p.tells_anything (fun c _ _ => c.gives_anything) (fun _ _ => Route.Config.gives_anything _)
    (fun e _ => by
      unfold Entry.Brings
      split
      · rename_i i _ _ _; cases i <;> exact trivial
      · exact trivial
      · exact trivial)
  exact (every.windows o w here).1.1

/-- **The text of a field of one line has no line end**, now and in each step of its undo history, in every window of every
machine that a run of any program reaches. -/
theorem Run.lined [Unicode.LineEndsAlone] (run : Run profile p cfg .ordinary serialize m entries) {o : Owner}
    {w : WindowState μ lim} (here : m.state.windows[o]? = some w) {ed : Route.Editor lim}
    (editor : w.host.route.editor = some ed) : ed.input.history.Lined := (run.keeps here).1.2.2.2.2.2.2 ed editor

/-- **An editor of one line has a view with the keyboard**, in every window of every machine that a run of any program
reaches. So no text stays in an editor that no view shows. -/
theorem Run.seated [Unicode.LineEndsAlone] (run : Run profile p cfg .ordinary serialize m entries) {o : Owner}
    {w : WindowState μ lim} (here : m.state.windows[o]? = some w) : w.host.route.Seated := (run.keeps here).2

end Windows.History
end LeanGtk
