import LeanGtk.App.LoginFrame

/-! # What the host does between two turns keeps two runs related (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.step)

The part of row 4b.step about `Windows.History.Change`: the answer to a paste or to another request for the
clipboard, a drop of files, the choice of the clock, an interruption, and the end of a request that nobody waits
for any more. `changes` does any of them, so no case is left out. `changes_alike` says that both runs do it or
both refuse it with the same error, and that the machines are related afterwards.

No running code uses this module.
-/

namespace LeanGtk.Login

open Windows

variable {lim : Limits}

/-- Do this. The error is `none` for a drop that nobody takes, which has no reason. -/
def changes (m : Machine lim) : History.Change Msg lim → Except (Option Error) (Machine lim)
  | .clipboard o msg => (m.completeClipboard o msg).mapError some
  | .paste o text => (m.completePaste o text).mapError some
  | .drop o files => match m.fileDrop o files with
    | some next => .ok next
    | none => .error none
  | .drive source => .ok {m with drive := source}
  | .interrupt o => .ok {m with state.windows := m.state.windows.modify o Runtime.Latency.interrupt}
  | .discard => .ok {m with clipboard := none}

/-- `changes` is exactly what a history allows between two turns. -/
theorem changes_iff (m n : Machine lim) (c : History.Change Msg lim) : History.Between m c n ↔ changes m c = .ok n := by
  constructor
  · intro h
    cases h with
    | clipboard h => simp [changes,h,Except.mapError]
    | paste h => simp [changes,h,Except.mapError]
    | drop h => simp [changes,h]
    | _ => rfl
  · intro h
    cases c with
    | clipboard o msg =>
      cases eq : m.completeClipboard o msg with
      | error => simp [changes,eq,Except.mapError] at h
      | ok => simp only [changes,eq,Except.mapError,Except.ok.injEq] at h; exact .clipboard (h ▸ eq)
    | paste o text =>
      cases eq : m.completePaste o text with
      | error => simp [changes,eq,Except.mapError] at h
      | ok => simp only [changes,eq,Except.mapError,Except.ok.injEq] at h; exact .paste (h ▸ eq)
    | drop o files =>
      cases eq : m.fileDrop o files with
      | none => simp [changes,eq] at h
      | some => simp only [changes,eq,Except.ok.injEq] at h; exact .drop (h ▸ eq)
    | drive => cases h; exact .drive _
    | interrupt => cases h; exact .interrupt _
    | discard => cases h; exact .discard

/-- No action of the host changes the configuration of a window. -/
theorem changes_config {m n : Machine lim} {c : History.Change Msg lim} (done : changes m c = .ok n)
    (o : WindowRoster.Owner) (v : WindowState Msg lim) (now : n.state.windows[o]? = some v) :
    ∃ u, m.state.windows[o]? = some u ∧ u.cfg = v.cfg := by
  have kept (h : n.state = m.state) : ∃ u, m.state.windows[o]? = some u ∧ u.cfg = v.cfg := ⟨v,h ▸ now,rfl⟩
  have between := (changes_iff m n c).mpr done
  cases between with
  | clipboard h =>
    refine kept ?_
    rw [Machine.completeClipboard_eq] at h
    repeat' split at h
    all_goals cases h
    all_goals rfl
  | paste h =>
    refine kept ?_
    rw [Machine.completePaste_eq] at h
    repeat' split at h
    all_goals cases h
    all_goals rfl
  | drop h =>
    refine kept ?_
    obtain ⟨_,_,_,_,rfl⟩ := by simpa [Machine.fileDrop,Option.bind_eq_some_iff] using h
    rfl
  | drive => exact kept rfl
  | discard => exact kept rfl
  | interrupt p =>
    dsimp only at now
    rw [Std.HashMap.getElem?_modify] at now
    split at now
    · rename_i e
      obtain rfl := eq_of_beq e
      obtain ⟨u,a,rfl⟩ := Option.map_eq_some_iff.mp now
      exact ⟨u,a,rfl⟩
    · exact ⟨v,now,rfl⟩

/-- What does not read the parts that may differ is equal. -/
theorem Related.part {m n : Machine lim} (same : Related m n) {β : Type} (f : Machine lim → β)
    (blind : ∀ (d : WindowSet Msg) k, f (bare d k) = f k) : f m = f n := by
  rw [← blind m.state.declared m,same.rest,blind]

/-- **Related machines look the same to the observer**, whatever call and output stand beside them. -/
theorem Related.look {m n : Machine lim} (same : Related m n)
    (host : ∀ (o : WindowRoster.Owner) v, m.state.windows[o]? = some v → Discreet lim v.cfg.host)
    (call : LoginObserver.Call) (out : Windows.Output Msg Empty) :
    LoginObserver.look call out m = LoginObserver.look call out n := by
  have slot : m.clipboard = n.clipboard := same.part (·.clipboard) fun _ _ => rfl
  have busy : m.busy = n.busy := by
    have long := same.todo.1
    unfold Windows.Machine.busy
    cases x : m.todo <;> cases y : n.todo <;> simp [x,y] at long ⊢
  simp only [LoginObserver.look,same.trees host,slot,busy]

/-- An input is put into a machine that has none. A message in it must fit. -/
theorem Related.queue {m n : Machine lim} (same : Related m n) (idle : m.busy = false) (o : WindowRoster.Owner)
    {x y : HostInput Msg Unit} (input : TodoAlike m.state.windows[o]? n.state.windows[o]? x y)
    (fits : (x.unread = [] ∧ y.unread = []) ∨
      ∃ p : Host.Pending Msg, x.unread = [p] ∧ y.unread = [p] ∧ Fits m n p.message) :
    Related {m with todo := [(o,x)]} {n with todo := [(o,y)]} := by
  have none : m.todo = [] := by simpa [Windows.Machine.busy] using idle
  have none' : n.todo = [] := by
    have long := same.todo.1
    rw [none] at long
    exact List.length_eq_zero_iff.mp long.symm
  refine {same with todo := ⟨rfl,fun i a b p q => ?_⟩, settled := fun q v w left right => ?_, rest := same.rest}
  · cases i with
    | zero => cases p; cases q; exact ⟨rfl,input⟩
    | succ => cases p
  · have old := same.settled q v w left right
    have alike : WindowAlike v w := by
      have h := same.windows q
      rw [left,right] at h
      cases h with | some h => exact h
    have before (k : Machine lim) (e : k.todo = []) (u : WindowState Msg lim) (z : HostInput Msg Unit) :
        latest {k with todo := [(o,z)]} u = (after (after k.state.model u.host.queue.items.toList) z.unread).secret ∧
          latest k u = (after k.state.model u.host.queue.items.toList).secret := by
      simp [latest,e,after,List.foldl_append]
    have shown := after_shown alike.host.queue same.shown
    unfold Login.settled at old ⊢
    rw [(before m none v x).1,(before n none' w y).1]
    rw [(before m none v x).2,(before n none' w y).2] at old
    revert old shown
    generalize after m.state.model v.host.queue.items.toList = s,after n.state.model w.host.queue.items.toList = t
    intro old shown
    have empty : (v.host.route.editor.filter (!·.stale)).map (fun ed => Secret.empty.holds ed.input.buffer.text) =
        (w.host.route.editor.filter (!·.stale)).map fun ed => Secret.empty.holds ed.input.buffer.text := by
      have h := alike.host.route.editor
      revert h
      generalize v.host.route.editor = a,w.host.route.editor = b
      intro h
      cases h with
      | none => rfl
      | some h =>
        simp only [Option.filter,h.stale]
        split
        · exact congrArg some h.empty
        · rfl
    rcases fits with ⟨p,q⟩ | ⟨p,a,b,fit⟩
    · rw [p,q]; exact old
    · rw [a,b]
      simp only [after,List.foldl_cons,List.foldl_nil]
      cases e : p.message with
      | typed field s =>
        simp only [step,shown]
        split
        · exact fit field s e q v w left right
        · exact old
      | submit =>
        simp only [step,shown]
        cases t.shown.phase <;> exact empty
      | act => exact empty

private theorem Related.freed {m n : Machine lim} (same : Related m n) :
    Related {m with clipboard := none} {n with clipboard := none} :=
  {same with
    settled := same.settled
    rest := fun d => congrArg (fun k : Machine lim => {k with clipboard := none}) (same.rest d)}

private theorem Related.drive {m n : Machine lim} (same : Related m n) (source : Scheduler.Drive) :
    Related {m with drive := source} {n with drive := source} :=
  {same with
    settled := same.settled
    rest := fun d => congrArg (fun k : Machine lim => {k with drive := source}) (same.rest d)}

private theorem Related.targets {m n : Machine lim} (same : Related m n) (busy : m.busy = n.busy)
    (roster : m.state.roster = n.state.roster) (stopping : m.state.stopping = n.state.stopping)
    (o : WindowRoster.Owner) (files : FileDrop.Drop lim) :
    (m.fileTargets o).bind (·.deliver files) = (n.fileTargets o).bind (·.deliver files) := by
  have w := same.windows o
  unfold Machine.fileTargets
  rw [busy,roster,stopping]
  cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at w
  · cases w
  · cases w
  rename_i a b
  have h : WindowAlike a b := by cases w with | some h => exact h
  have rest {β : Type} (f : WindowState Msg lim → β) :
      f {a with host := {},tree := none} = f {b with host := {},tree := none} := congrArg f h.rest
  have cfg : a.cfg = b.cfg := rest (·.cfg)
  have subs : a.subscriptions = b.subscriptions := rest (·.subscriptions)
  have closing : a.closing = b.closing := rest (·.closing)
  have root := h.host.route.root
  rw [show (LaidOut.veil : LaidOut Msg lim → LaidOut Msg lim) = LaidOut.cover (veiled lim) from
    funext LaidOut.veil_cover] at root
  have drop := Route.deliver_same (Host.routing b.cfg.host b.subscriptions) root
    ⟨h.host.route.ids,h.host.route.frame,h.host.route.births⟩ files
  simp only [bind,Option.bind_some,cfg,subs,closing]
  cases (guard (!n.busy && !n.state.stopping && n.state.roster.live o) : Option Unit) with
  | none => rfl
  | some =>
    simp only [Option.bind_some]
    cases (guard (!b.closing) : Option Unit) with
    | none => rfl
    | some => exact drop

private theorem Related.interrupted {m n : Machine lim} (same : Related m n) (o : WindowRoster.Owner) :
    Related {m with state.windows := m.state.windows.modify o Runtime.Latency.interrupt}
      {n with state.windows := n.state.windows.modify o Runtime.Latency.interrupt} := by
  have look (k : Machine lim) (q : WindowRoster.Owner) :
      (k.state.windows.modify o Runtime.Latency.interrupt)[q]? =
        if o = q then k.state.windows[q]?.map Runtime.Latency.interrupt else k.state.windows[q]? := by
    rw [Std.HashMap.getElem?_modify]
    by_cases e : o = q <;> simp [e]
  have gate {a b : WindowState Msg lim} (h : WindowAlike a b) :
      WindowAlike (Runtime.Latency.interrupt a) (Runtime.Latency.interrupt b) := by
    have rest : ({a.host.route.bare with gate := {}} : Route.State Msg lim SecureAction.State) =
        {b.host.route.bare with gate := {}} := by rw [h.host.route.rest]
    exact {h with host := {h.host with route := {h.host.route with rest}}}
  refine {same with windows := fun q => ?_, size := ?_, todo := ⟨same.todo.1,fun i a b p q => ?_⟩,
                    settled := fun q v w left right => ?_, rest := same.rest}
  · dsimp only
    rw [look,look]
    have w := same.windows q
    split
    · cases x : m.state.windows[q]? <;> cases y : n.state.windows[q]? <;> rw [x,y] at w
      · exact .none
      · cases w
      · cases w
      · cases w with | some h => exact .some (gate h)
    · exact w
  · simp only [Std.HashMap.size_modify,same.size]
  · obtain ⟨owner,input⟩ := same.todo.2 i a b p q
    refine ⟨owner,?_⟩
    dsimp only
    rw [look,look]
    generalize a.2 = x at input ⊢
    generalize b.2 = y at input ⊢
    cases input with
    | same _ other => exact .same _ fun open_ => other (by split at open_ <;> simpa using open_)
    | retry messages => exact .retry messages
    | native left right event =>
      rw [left,right,← owner]
      by_cases e : o = a.1
      · simp only [e,↓reduceIte,Option.map_some]
        refine .native rfl rfl ?_
        cases event with
        | same _ elsewhere => exact .same _ elsewhere
        | release key up => exact .release ⟨key.down,key.again,key.part,key.other⟩ up
        | press field field' key does => exact .press field field' ⟨key.down,key.again,key.part,key.other⟩ does
        | text field field' does => exact .text field field' does
      · simp only [e,↓reduceIte]
        exact .native rfl rfl event
    | pasted ticket left right paste =>
      rw [left,right,← owner]
      by_cases e : o = a.1
      · simp only [e,↓reduceIte,Option.map_some]
        exact .pasted ticket rfl rfl ⟨paste.secret,paste.other⟩
      · simp only [e,↓reduceIte]
        exact .pasted ticket rfl rfl paste
  · dsimp only at left right
    rw [look] at left right
    split at left
    · rename_i e
      rw [ite_eq_left e] at right
      obtain ⟨v,a,rfl⟩ := Option.map_eq_some_iff.mp left
      obtain ⟨w,b,rfl⟩ := Option.map_eq_some_iff.mp right
      exact same.settled q v w a b
    · rename_i e
      rw [ite_eq_right e] at right
      exact same.settled q v w left right

/-- **Every action of the host between two turns.** Both runs do it, or both refuse it with the same error, and
the machines are related afterwards. -/
theorem changes_alike {m n : Machine lim} (same : Related m n) {c d : History.Change Msg lim}
    (change : Change.Related m n c d) : Both Related (changes m c) (changes n d) := by
  have busy : m.busy = n.busy := by
    have long := same.todo.1
    unfold Windows.Machine.busy
    cases x : m.todo <;> cases y : n.todo <;> simp [x,y] at long ⊢
  have clipboard : m.clipboard = n.clipboard := same.part (·.clipboard) fun _ _ => rfl
  have roster : m.state.roster = n.state.roster := same.part (·.state.roster) fun _ _ => rfl
  have stopping : m.state.stopping = n.state.stopping := same.part (·.state.stopping) fun _ _ => rfl
  -- What both runs do with the slot. `t` and `u` are the rest of the input afterwards.
  have answer (o : WindowRoster.Owner) (t u : List (WindowRoster.Owner × HostInput Msg Unit))
      (next : m.busy = false → Related {m with clipboard := none, todo := t} {n with clipboard := none, todo := u}) :
      Both Related
        ((if m.busy || !(m.clipboard.any fun r => r.1 == o) then
            .error (.invalidArgument "unexpected clipboard completion")
          else if m.state.roster.live o && !m.state.stopping then .ok {m with clipboard := none, todo := t}
          else .ok {m with clipboard := none} : Result (Machine lim)).mapError some)
        ((if n.busy || !(m.clipboard.any fun r => r.1 == o) then
            .error (.invalidArgument "unexpected clipboard completion")
          else if n.state.roster.live o && !n.state.stopping then .ok {n with clipboard := none, todo := u}
          else .ok {n with clipboard := none} : Result (Machine lim)).mapError some) := by
    rw [← busy,← roster,← stopping]
    split
    · exact .error _
    rename_i free
    split
    · exact .ok (next (by simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at free; exact free.1))
    · exact .ok same.freed
  cases change with
  | paste o left right paste =>
    simp only [changes,Machine.completePaste_eq,← clipboard]
    cases t : m.clipboard.bind (·.2.request.ticket?) with
    | none => exact .error _
    | some ticket =>
      exact answer o _ _ fun idle =>
        same.freed.queue idle o (.pasted ticket left right (paste ticket t)) (.inl ⟨rfl,rfl⟩)
  | same _ other fits =>
    cases c with
    | clipboard o msg =>
      simp only [changes,Machine.completeClipboard_eq,← clipboard]
      cases msg with
      | none => exact answer o m.todo n.todo fun _ => same.freed
      | some msg =>
        exact answer o _ _ fun idle =>
          same.freed.queue idle o (.retry (.refl Waiting.refl _)) (.inr ⟨_,rfl,rfl,fits msg (by simp [brought])⟩)
    | paste o text =>
      simp only [changes,Machine.completePaste_eq,← clipboard]
      cases t : m.clipboard.bind (·.2.request.ticket?) with
      | none => exact .error _
      | some ticket =>
        cases text with
        | none => exact answer o m.todo n.todo fun _ => same.freed
        | some text =>
          cases x : m.state.windows[o]? with
          | some => exact absurd rfl (other o (by simp [x]) text)
          | none =>
            exact answer o _ _ fun idle => same.freed.queue idle o
              (.same _ fun open_ => by rw [show m.state.windows[o]? = _ from x] at open_; cases open_) (.inl ⟨rfl,rfl⟩)
    | drop o files =>
      have one (k : Machine lim) : k.fileDrop o files =
          ((k.fileTargets o).bind (·.deliver files)).map fun msg => {k with todo := [(o,.retry [⟨msg,none,none⟩])]} := by
        unfold Machine.fileDrop
        cases k.fileTargets o with
        | none => rfl
        | some t => cases e : t.deliver files <;> simp [e]
      have targets := same.targets busy roster stopping o files
      simp only [changes,one,← targets]
      cases t : (m.fileTargets o).bind (·.deliver files) with
      | none => exact .error _
      | some msg =>
        have idle : m.busy = false := by
          cases b : m.busy with
          | false => rfl
          | true => simp [Machine.fileTargets,b,guard,failure] at t
        exact .ok (same.queue idle o (.retry (.refl Waiting.refl _)) (.inr ⟨_,rfl,rfl,fits msg (by simp [brought,one,t,HostInput.unread])⟩))
    | drive source => exact .ok (same.drive source)
    | interrupt o =>
      exact .ok (same.interrupted o)
    | discard => exact .ok same.freed

end LeanGtk.Login
