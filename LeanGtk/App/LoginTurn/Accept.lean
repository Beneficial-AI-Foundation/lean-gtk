import LeanGtk.App.LoginPublish
import LeanGtk.App.LoginTurn.Ends

/-! # Two related machines accept two inputs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn, row 1)

`Windows.accept` gives an input to its window, or to all. For two related machines and two inputs that may stand for each other
(`Input.Related`), both accept, with the same errors, and are related afterwards, or both refuse with the same error
(`accept_related`).

The actions of assistive technology need the most. The answer of a view to one does not depend on its private text, and the
password field has no action that sends an edit.

No running code uses this module. -/

namespace LeanGtk.Login

open WindowRoster Windows Windows.History

variable {lim : Limits} {m n : Machine lim}

/-! ## Assistive technology -/

/-- **Two related windows give assistive technology the same answer.** -/
theorem answer_alike {v w : WindowState Msg lim} (same : WindowAlike v w) (host : Discreet lim v.cfg.host) (a : Assist) :
    answer v a = answer w a := by
  have rest {β : Type} (f : WindowState Msg lim → β) :
      f {v with host := {},tree := none} = f {w with host := {},tree := none} := congrArg f same.rest
  have policy : v.accessibilityPolicy = w.accessibilityPolicy := by
    simp only [Runtime.State.accessibilityPolicy,show v.cfg = w.cfg from rest (·.cfg),
      show v.subscriptions = w.subscriptions from rest (·.subscriptions)]
  have blind : v.accessibilityPolicy.Blind (veiled lim) := fun r => by
    rw [← Retained.veil_cover]
    exact host.focusable r
  have focus : v.host.route.focus = w.host.route.focus := congrArg (fun s => s.focus) same.host.route.rest
  have owner := same.host.route.session.owner
  have root := same.host.route.root
  unfold answer
  rw [show v.closing = w.closing from rest (·.closing),show v.closed = w.closed from rest (·.closed),← policy,focus]
  simp only [owner]
  cases x : v.host.route.root <;> cases y : w.host.route.root <;> rw [x,y] at root
  · cases root
  · cases root
  rename_i p q
  have root : p.cover (veiled lim) = q.cover (veiled lim) := by
    rw [← LaidOut.veil_cover,← LaidOut.veil_cover]; exact Option.some.inj root
  have act := A11y.performTransaction_cover (veiled lim) p a.expected.id a.request _ blind
  rw [root,A11y.performTransaction_cover (veiled lim) q _ _ _ blind] at act
  let see (r : LaidOut Msg lim) := ((A11y.nodes r).find? (·.id == a.expected.id)).map
    (A11y.describe w.host.route.focus v.accessibilityPolicy)
  have seen (r : LaidOut Msg lim) : see r = see (r.cover (veiled lim)) := by
    dsimp only [see]
    rw [A11y.nodes_cover,List.find?_map,Option.map_map,show (fun t : LaidOut Msg lim => t.id == a.expected.id) ∘ LaidOut.cover (veiled lim) =
      fun t => t.id == a.expected.id from funext fun t => by simp only [Function.comp_apply,LaidOut.cover_id]]
    exact congrArg (Option.map · _) (funext fun t => (A11y.describe_cover _ _ _ blind t).symm)
  have view : see p = see q := (seen p).trans ((congrArg see root).trans (seen q).symm)
  dsimp only [Option.bind_some,see] at view ⊢
  rw [act]
  cases l : (A11y.nodes p).find? (·.id == a.expected.id) <;> cases r : (A11y.nodes q).find? (·.id == a.expected.id) <;>
    rw [l,r] at view
  · cases view
  · cases view
  have view := Option.some.inj view
  dsimp only [Option.bind_some]
  rw [view]

/-- **No answer is an edit of the password.** The password field does not let assistive technology set its text. -/
theorem answer_plain {w : WindowState Msg lim} {k : Nat} {o : Owner} (held : ∀ r, w.host.route.root = some r → r.Every (Held k o))
    {a : Assist} {token : Lifecycle.Owner} {msg : Msg} {animation : Option Animation}
    (said : answer w a = some (token,.message msg,animation)) : msg.Plain := by
  unfold answer at said
  split at said
  · cases said
  obtain ⟨root,shown,said⟩ := Option.bind_eq_some_iff.mp said
  dsimp only at said
  split at said <;> try contradiction
  obtain ⟨node,_,said⟩ := Option.bind_eq_some_iff.mp said
  split at said <;> try contradiction
  obtain ⟨r,done,eq⟩ := Option.map_eq_some_iff.mp said
  cases eq
  have ok : A11y.performTransaction root a.expected.id a.request w.accessibilityPolicy = .ok (.message msg,animation) := by
    cases h : A11y.performTransaction root a.expected.id a.request w.accessibilityPolicy with
    | error => rw [h] at done; cases done
    | ok => rw [h] at done; cases done; rfl
  clear done
  revert ok
  generalize a.request = request
  intro ok
  have plain := A11y.transaction_reply root a.expected.id request w.accessibilityPolicy
  rw [ok] at plain
  obtain ⟨t,mem,_,_,_,open_,gives⟩ := A11y.perform_ok root a.expected.id request w.accessibilityPolicy (.message msg) plain.symm
  have able := (A11y.advertised none _ t _).mp (open_ none).2
  rcases A11y.nodes_every (held root shown) mem with ⟨_,none_,own⟩ | ⟨_,field,s,_,eq⟩
  · cases request <;> dsimp only at gives
    all_goals first
      | contradiction
      | (obtain ⟨_,has,eq⟩ := Option.map_eq_some_iff.mp gives
         cases eq
         obtain ⟨f,on,said⟩ := Option.bind_eq_some_iff.mp has
         exact own.onAdjust f _ _ on said)
      | (obtain ⟨_,has,eq⟩ := Option.map_eq_some_iff.mp gives
         cases eq
         exact own.onTap _ has)
      | (rw [none_] at gives; cases gives.2)
  · have secret : t.source.handlers.secretInput.isNone = false := by rw [eq]; rfl
    have tap : t.source.handlers.onTap = none := by rw [eq]; rfl
    have adjust : t.source.handlers.onAdjust = none := by rw [eq]; rfl
    cases request <;> dsimp only at gives
    all_goals first
      | contradiction
      | (rw [adjust] at gives; cases gives)
      | (rw [tap] at gives; cases gives)
      | (simp [A11y.supports,A11y.Action.kind,secret] at able)

/-! ## The inputs -/

/-- **More messages that are no edits** keep the editor in step with the secret in both runs or in neither. -/
theorem level_more {a b : Model} {g h : Host.State Msg lim} (editors : Option.Rel Route.Editor.Alike g.route.editor h.route.editor)
    {zs zs' : List (Host.Pending Msg)}
    (messages : Pairs (Waiting lim) zs zs') (plain : ∀ z ∈ zs, z.message.Plain) (before : level a g [] = level b h []) :
    level a g zs = level b h zs' := by
  have plain' : ∀ z ∈ zs', z.message.Plain := fun z mem => by
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    cases there : zs[i]? with
    | none => rw [List.getElem?_eq_none_iff,messages.1,← List.getElem?_eq_none_iff,at_] at there; cases there
    | some y => exact (messages.2 i y z there at_).message.plain (plain y (List.mem_of_getElem? there))
  unfold level ahead at before ⊢
  rw [List.append_nil,List.append_nil] at before
  have cut (m : Model) (xs ys : List (Host.Pending Msg)) : after m (xs ++ ys) = after (after m xs) ys := List.foldl_append
  rw [cut,cut,after_plain _ plain,after_plain _ plain']
  have both : zs = [] ↔ zs' = [] := by rw [← List.length_eq_zero_iff,messages.1,List.length_eq_zero_iff]
  by_cases none_ : zs = []
  · rw [ite_eq_left none_,ite_eq_left (both.mp none_)]
    exact before
  · rw [ite_eq_right none_,ite_eq_right fun h => none_ (both.mpr h)]
    revert editors
    generalize g.route.editor = x
    generalize h.route.editor = y
    intro editors
    cases editors with
    | none => rfl
    | some twins =>
      rw [Option.filter_some,Option.filter_some,twins.stale]
      split
      · exact congrArg some twins.empty
      · rfl

/-- An input for one window, or for each, that brings no message. -/
theorem Related.given (same : Related m n) (idle : m.busy = false) {xs ys : List (Owner × HostInput Msg Unit)}
    (inputs : Pairs (fun x y => x.1 = y.1 ∧ TodoAlike m.state.windows[x.1]? n.state.windows[y.1]? x.2 y.2) xs ys)
    {zs zs' : List (Host.Pending Msg)} (left : xs.flatMap (·.2.unread) = zs) (right : ys.flatMap (·.2.unread) = zs')
    (messages : Pairs (Waiting lim) zs zs') (plain : ∀ z ∈ zs, z.message.Plain) :
    Related {m with todo := xs} {n with todo := ys} := by
  have none_ : m.todo = [] := by simpa [Windows.Machine.busy] using idle
  have none' : n.todo = [] := by
    have long := same.todo.1
    rw [none_] at long
    exact List.length_eq_zero_iff.mp long.symm
  refine {same with todo := inputs, settled := fun o v w here there => ?_}
  have old := same.settled o v w here there
  have alike : WindowAlike v w := by
    have h := same.windows o
    rw [here,there] at h
    cases h with | some h => exact h
  rw [settled_level,settled_level] at old ⊢
  rw [none_,none'] at old
  dsimp only
  rw [left,right]
  exact level_more alike.host.route.editor messages plain old

/-- One input for one window, that brings no message. -/
private theorem Related.single_given (same : Related m n) (idle : m.busy = false) (o : Owner) {x y : HostInput Msg Unit}
    (input : TodoAlike m.state.windows[o]? n.state.windows[o]? x y) (left : x.unread = []) (right : y.unread = []) :
    Related {m with todo := [(o,x)]} {n with todo := [(o,y)]} :=
  same.queue idle o input (.inl ⟨left,right⟩)

/-- The same input for these windows, and then these messages for the first window. -/
private theorem Related.broadcast (same : Related m n) (idle : m.busy = false) (owners : List Owner) (first : Owner)
    (e : HostInput Msg Unit) (none_ : e.unread = []) (event : ∀ x, e ≠ .native x) (paste : ∀ t x, e ≠ .pasted t x) {zs zs' : List (Host.Pending Msg)} (messages : Pairs (Waiting lim) zs zs')
    (plain : ∀ z ∈ zs, z.message.Plain) :
    Related {m with todo := Windows.History.broadcast owners first e zs}
      {n with todo := Windows.History.broadcast owners first e zs'} := by
  have base : (owners.map (·,e)).flatMap (·.2.unread) = [] := by
    simp [List.flatMap_map,none_]
  have both : zs.isEmpty = zs'.isEmpty := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,messages.1]
  have given : Pairs (fun x y : Owner × HostInput Msg Unit => x.1 = y.1 ∧ TodoAlike m.state.windows[x.1]? n.state.windows[y.1]? x.2 y.2)
      (owners.map (·,e)) (owners.map (·,e)) := ⟨rfl,fun i x y p q => by
    cases p.symm.trans q
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? p)
    exact ⟨rfl,.easy e event paste⟩⟩
  unfold Windows.History.broadcast
  dsimp only
  rw [← both]
  split
  · exact same.given idle given base base (.refl Waiting.refl []) (fun _ no => nomatch no)
  · refine same.given idle (given.append ⟨rfl,fun i a b p q => ?_⟩) (zs := zs) (zs' := zs') ?_ ?_ messages plain
    · cases i with
      | zero => cases p; cases q; exact ⟨rfl,.retry messages⟩
      | succ => cases p
    · rw [List.flatMap_append,base]; simp [HostInput.unread]
    · rw [List.flatMap_append,base]; simp [HostInput.unread]

/-- The same view of a window gets the keyboard in both runs. -/
private theorem Related.focused (same : Related m n) (idle : m.busy = false) (o : Owner) {v w : WindowState Msg lim}
    (left : m.state.windows[o]? = some v) (right : n.state.windows[o]? = some w) (alike : WindowAlike v w) (id : NodeId) :
    Related {m with state.windows := m.state.windows.insert o {v with focus := some id,dirty := true}}
      {n with state.windows := n.state.windows.insert o {w with focus := some id,dirty := true}} := by
  have none_ : m.todo = [] := by simpa [Windows.Machine.busy] using idle
  have none' : n.todo = [] := by
    have long := same.todo.1
    rw [none_] at long
    exact List.length_eq_zero_iff.mp long.symm
  have there (k : Machine lim) (u : WindowState Msg lim) (h : k.state.windows[o]? = some u) : o ∈ k.state.windows :=
    Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl)
  refine {same with windows := fun q => ?_,size := ?_,todo := ?_,settled := fun q x y here now => ?_,rest := same.rest}
  · dsimp only
    rw [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_insert]
    split
    · exact .some ⟨alike.host,alike.tree,congrArg (fun u : WindowState Msg lim => {u with focus := some id,dirty := true}) alike.rest⟩
    · exact same.windows q
  · dsimp only
    rw [Std.HashMap.size_insert,Std.HashMap.size_insert,ite_eq_left (there m v left),ite_eq_left (there n w right)]
    exact same.size
  · dsimp only
    rw [none_,none']
    exact ⟨rfl,fun i a b p => by cases p⟩
  · dsimp only at here now
    rw [Std.HashMap.getElem?_insert] at here now
    split at here
    · rename_i eq
      rw [ite_eq_left eq] at now
      cases here; cases now
      exact same.settled o v w left right
    · rename_i eq
      rw [ite_eq_right eq] at now
      exact same.settled q x y here now

-- An input that `accept` only gives its window.
private theorem accept_to (m : Machine lim) {i : Input} {o : Owner} {e : HostInput Msg Unit} (to : i.addressed? = some (o,e))
    (native : ∀ o e, i ≠ .native o e) (paste : ∀ o t x, i ≠ .pasted o t x) :
    accept m i = match m.state.roster.owners.head? with
      | none => .error (.notFound "application has exited")
      | some _ => if m.state.roster.live o then .ok ({m with todo := [(o,e)]},[]) else .error (.notFound "retired window owner") := by
  unfold Windows.accept
  dsimp only
  cases m.state.roster.owners.head? with
  | none => rfl
  | some first =>
    cases i with
    | native o e => exact absurd rfl (native o e)
    | pasted o t x => exact absurd rfl (paste o t x)
    | service | taskDone | effectDone | acknowledge | scale =>
      cases to
      change (do let t ← (if m.state.roster.live _ then .ok {m with todo := [(_,_)]} else .error _ : Result (Machine lim)); pure (t,[])) = _
      split <;> rfl
    | _ => cases to

/-- What two machines are after an accepted input: related, with the same errors. -/
abbrev Agreed (x y : Machine lim × List Error) : Prop := x.2 = y.2 ∧ Related x.1 y.1

/-- **`Windows.accept`.** Two related machines take two inputs that may stand for each other. Both accept, with the same errors, and
are related afterwards, or both refuse with the same error. -/
theorem accept_related [Unicode.LineEndsAlone] (same : Related m n) (idle : m.busy = false)
    (host : ∀ (o : Owner) v, m.state.windows[o]? = some v → Discreet lim v.cfg.host) (quiet : Quiet lim m.state.cfg.host)
    (bare : Bare m) {k : Nat} {old : WindowSet Msg}
    (held : ({m with state.declared := old} : Machine lim).Every (Held k) (Sent k)) {i j : Input} (inputs : Input.Related m n i j) :
    Both Agreed (accept m i) (accept n j) := by
  have roster : m.state.roster = n.state.roster := same.part (·.state.roster) fun _ _ => rfl
  have serialize : m.serializeClipboard = n.serializeClipboard := same.part (·.serializeClipboard) fun _ _ => rfl
  have stop (b : Bool) {t u : Machine lim} (h : Related t u) :
      Related {t with state.stopping := b} {u with state.stopping := b} := {h with
    settled := h.settled
    rest := fun d => congrArg (fun k : Machine lim => {k with state.stopping := b}) (h.rest d)}
  have aimed {i j : Input} {o : Owner} {x y : HostInput Msg Unit} (to : i.addressed? = some (o,x)) (to' : j.addressed? = some (o,y))
      (native : ∀ o e, i ≠ .native o e) (paste : ∀ o t x, i ≠ .pasted o t x) (native' : ∀ o e, j ≠ .native o e)
      (paste' : ∀ o t x, j ≠ .pasted o t x) (next : Related {m with todo := [(o,x)]} {n with todo := [(o,y)]}) :
      Both Agreed (accept m i) (accept n j) := by
    rw [accept_to m to native paste,accept_to n to' native' paste',← roster]
    split
    · exact .error _
    · split
      · exact .ok ⟨rfl,next⟩
      · exact .error _
  have onNative (o : Owner) (e f : RawEvent) (disconnected : (match e with | .window .disconnected => true | _ => false) =
      (match f with | .window .disconnected => true | _ => false))
      (next : Related {m with todo := [(o,.native e)]} {n with todo := [(o,.native f)]}) :
      Both Agreed (accept m (.native o e)) (accept n (.native o f)) := by
    have eq (m : Machine lim) (e : RawEvent) : accept m (.native o e) = match m.state.roster.owners.head? with
        | none => .error (.notFound "application has exited")
        | some _ => if m.state.roster.live o then .ok ({m with todo := [(o,.native e)],state.stopping :=
            (match e with | .window .disconnected => true | _ => false)},[]) else .error (.notFound "retired window owner") := by
      unfold Windows.accept
      dsimp only
      cases m.state.roster.owners.head? with
      | none => rfl
      | some first =>
        change (do let t ← (if m.state.roster.live o then .ok {m with todo := [(o,.native e)]} else .error _ : Result (Machine lim))
                   pure ({t with state.stopping := (match e with | .window .disconnected => true | _ => false)},[])) = _
        split <;> rfl
    rw [eq,eq,← roster,disconnected]
    split
    · exact .error _
    · split
      · exact .ok ⟨rfl,stop _ next⟩
      · exact .error _
  have onPaste (o : Owner) (t : Nat) (x y : String) (next : Related {m with todo := [(o,.pasted t x)]} {n with todo := [(o,.pasted t y)]}) :
      Both Agreed (accept m (.pasted o t x)) (accept n (.pasted o t y)) := by
    have eq (m : Machine lim) (x : String) : accept m (.pasted o t x) = match m.state.roster.owners.head? with
        | none => .error (.notFound "application has exited")
        | some _ => if m.serializeClipboard then .error (.invalidArgument "serialized paste requires slot completion") else
          if m.state.roster.live o then .ok ({m with todo := [(o,.pasted t x)]},[]) else .error (.notFound "retired window owner") := by
      unfold Windows.accept
      dsimp only
      cases m.state.roster.owners.head? with
      | none => rfl
      | some first =>
        by_cases c : m.serializeClipboard = true
        · refine Eq.trans ?_ (ite_eq_left c).symm
          simp only [c,↓reduceIte]
          rfl
        · refine Eq.trans ?_ (ite_eq_right c).symm
          dsimp only
          rw [ite_eq_right c]
          change (do let t ← (if m.state.roster.live o then .ok {m with todo := [(o,.pasted t x)]} else .error _ : Result (Machine lim))
                     pure (t,[])) = _
          split <;> rfl
    rw [eq,eq,← roster]
    split
    · exact .error _
    by_cases c : m.serializeClipboard = true
    · rw [ite_eq_left c,ite_eq_left (serialize.symm.trans c)]
      exact .error _
    rw [ite_eq_right c,ite_eq_right (fun yes => c (serialize.trans yes))]
    split
    · exact .ok ⟨rfl,next⟩
    · exact .error _
  cases inputs with
  | native o left right event =>
    refine onNative o _ _ ?_ (same.single_given idle o ?_ rfl rfl)
    · cases event <;> rfl
    · exact .native left right event
  | pasted o ticket left right paste =>
    exact onPaste o ticket _ _ (same.single_given idle o (.pasted ticket left right paste) rfl rfl)
  | same _ other fits =>
    cases i with
    | native o e =>
      exact onNative o e e rfl
          (same.single_given idle o (.same _ fun open_ => absurd rfl ((other o open_).1 e)) rfl rfl)
    | pasted o t x =>
      exact onPaste o t x x
          (same.single_given idle o (.same _ fun open_ => absurd rfl ((other o open_).2 t x)) rfl rfl)
    | service o msg =>
      exact aimed rfl rfl (by simp) (by simp) (by simp) (by simp)
          (same.queue idle o (.easy _) (.inr ⟨_,rfl,rfl,fits msg (by simp [Input.brings])⟩))
    | scale | taskDone | effectDone | acknowledge =>
      exact aimed rfl rfl (by simp) (by simp) (by simp) (by simp) 
          (same.single_given idle _ (.easy _) rfl rfl)
    | assist o a =>
      have stopping : m.state.stopping = n.state.stopping := same.part (·.state.stopping) fun _ _ => rfl
      rw [accept_answer,accept_answer,← roster,← stopping]
      split
      · exact .error _
      refine .ok ⟨rfl,?_⟩
      have at_ := same.windows o
      dsimp only
      cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at at_
      · exact same
      · cases at_
      · cases at_
      rename_i v w
      have alike : WindowAlike v w := by cases at_ with | some h => exact h
      simp only [Option.filter]
      cases !m.state.stopping && m.state.roster.live o with
      | false => exact same
      | true =>
        simp only [↓reduceIte]
        rw [← answer_alike alike (host o v x) a]
        cases said : answer v a with
        | none => exact same
        | some r =>
          obtain ⟨token,reply,animation⟩ := r
          cases reply with
          | message msg =>
            have plain := answer_plain (fun r root => (held.windows o v x).1.1.1.1 r root) said
            exact same.queue idle o (.easy _) (.inr ⟨_,rfl,rfl,Fits.other _ _ plain⟩)
          | focus id => exact same.focused idle o x y alike id
    | clock now =>
      have eq (m : Machine lim) : accept m (.clock now) = match m.state.roster.owners.head? with
          | none => .error (.notFound "application has exited")
          | some first =>
            let g := Host.clock m.state.cfg.host m.state.subscriptions m.state.global now m.drive
            .ok ({m with state.global := {g.state with queue := {}}
                         todo := Windows.History.broadcast m.state.roster.owners first (.clock now) (g.state.queue.items.toList ++ g.retry)},
              g.errors) := by
        unfold Windows.accept
        dsimp only
        cases m.state.roster.owners.head? <;> rfl
      have drive : n.drive = m.drive := (same.part (·.drive) fun _ _ => rfl).symm
      have global := hostAlike_iff.mp same.global
      have g := Host.clock_alike .same m.state.cfg.host m.state.subscriptions global now m.drive
        (by rw [← global.clock]; exact Route.clock_alike .same (quiet.unread _) (quiet.blind _).tells global.route _)
      rw [eq,eq,← roster,show n.state.cfg = m.state.cfg from (same.part (·.state.cfg) fun _ _ => rfl).symm,
        show n.state.subscriptions = m.state.subscriptions from (same.part (·.state.subscriptions) fun _ _ => rfl).symm,
        drive]
      split
      · exact .error _
      rename_i first _
      have other : ∃ o : Owner, o.key ≠ .main := ⟨⟨statusKey,0⟩,by decide⟩
      obtain ⟨o,other⟩ := other
      have says := Host.clock_says (held.policies o) (fun x mem => held.subscriptions x mem o) (fun _ h => h.gives)
        (held.global o) now m.drive
      have plain : ∀ msg, Sent k o msg → msg.Plain := fun msg h field s eq => other (h field s eq).1
      refine .ok ⟨g.errors,?_⟩
      have ticks := (same.broadcast idle m.state.roster.owners first (.clock now) rfl (by simp) (by simp)
        ((g.state.queue.append g.retry).mono fun _ _ x => ⟨x.message,x.owner,x.animation⟩) fun z mem => by
          rcases List.mem_append.mp mem with mem | mem
          · exact plain _ (says.1.2.1 z (Array.mem_toList_iff.mp mem))
          · exact plain _ (says.2 z mem))
      exact {ticks with
        global := hostAlike_iff.mpr ⟨g.state.route,.refl (Host.Pending.Alike.refl .same) _,g.state.rest⟩
        settled := ticks.settled
        rest := fun d => by
          have rest := ticks.rest d
          rw [drive] at rest
          exact rest}
    | appearance a =>
      have eq (m : Machine lim) : accept m (.appearance a) = match m.state.roster.owners.head? with
          | none => .error (.notFound "application has exited")
          | some first => .ok ({m with
              state.appearance := a,state.cfg.context.env := a.install m.state.cfg.context.env
              todo := Windows.History.broadcast m.state.roster.owners first (.appearance a)
                ((Route.appearance m.state.subscriptions a).map fun x => Host.Pending.mk x none none)},[]) := by
        unfold Windows.accept
        dsimp only
        cases m.state.roster.owners.head? <;> rfl
      rw [eq,eq,← roster,show n.state.subscriptions = m.state.subscriptions from (same.part (·.state.subscriptions) fun _ _ => rfl).symm,
        bare.global]
      split
      · exact .error _
      rename_i first _
      refine .ok ⟨rfl,?_⟩
      have next := same.broadcast idle m.state.roster.owners first (.appearance a) rfl (by simp) (by simp) (zs := []) (zs' := []) (.refl Waiting.refl [])
        fun _ no => nomatch no
      exact {next with
        settled := next.settled
        rest := fun d => congrArg (fun k : Machine lim => {k with
          state.appearance := a,state.cfg.context.env := a.install k.state.cfg.context.env}) (next.rest d)}
    | reopen key =>
      have eq (m : Machine lim) : accept m (.reopen key) = match m.state.roster.owners.head? with
          | none => .error (.notFound "application has exited")
          | some _ => if (m.state.declared.lookup key).isNone then .error (.notFound "undeclared window")
            else .ok ({m with reopen := [key]},[]) := by
        unfold Windows.accept
        dsimp only
        cases m.state.roster.owners.head? with
        | none => rfl
        | some => dsimp only; split <;> rfl
      have known : (m.state.declared.lookup key).isNone = (n.state.declared.lookup key).isNone := by
        have one (ws : WindowSet Msg) : (ws.lookup key).isNone = !(ws.windows.map (·.key)).any (· == key) := by
          unfold WindowSet.lookup
          rw [List.any_map]
          induction ws.windows with
          | nil => rfl
          | cons w ws ih =>
            rw [List.find?_cons,List.any_cons]
            cases h : w.key == key with
            | true => simp [h]
            | false => simpa [h] using ih
        have keys : m.state.declared.windows.map (·.key) = n.state.declared.windows.map (·.key) := same.declared.map_eq
          fun a b h => by
            have key := congrArg (fun x : WindowSpec Msg => x.key) h.rest
            exact key
        rw [one,one,keys]
      rw [eq,eq,← roster,← known]
      split
      · exact .error _
      split
      · exact .error _
      · exact .ok ⟨rfl,{same with
          settled := same.settled
          rest := fun d => congrArg (fun k : Machine lim => {k with reopen := [key]}) (same.rest d)}⟩
    | pump =>
      have eq (m : Machine lim) : accept m .pump = match m.state.roster.owners.head? with
          | none => .error (.notFound "application has exited")
          | some _ => .ok ({m with todo := (m.state.roster.owners.filter fun o =>
              m.state.windows[o]?.any (fun w => w.dirty)).map (·,.pump)},[]) := by
        unfold Windows.accept
        dsimp only
        cases m.state.roster.owners.head? <;> rfl
      have dirty : (fun o : Owner => m.state.windows[o]?.any fun w => w.dirty) = fun o => n.state.windows[o]?.any fun w => w.dirty := by
        funext o
        have at_ := same.windows o
        cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at at_
        · cases at_
        · cases at_
        · cases at_ with
          | some h =>
            have dirty := congrArg (fun u : WindowState Msg lim => u.dirty) h.rest
            exact dirty
      rw [eq,eq,← roster,dirty]
      split
      · exact .error _
      refine .ok ⟨rfl,?_⟩
      have next := same.broadcast idle (m.state.roster.owners.filter fun o => n.state.windows[o]?.any fun w => w.dirty) ⟨.main,0⟩ .pump rfl
        (by simp) (by simp) (zs := []) (zs' := []) (.refl Waiting.refl []) fun _ no => nomatch no
      exact next
    | quit =>
      have eq (m : Machine lim) : accept m .quit = match m.state.roster.owners.head? with
          | none => .error (.notFound "application has exited")
          | some _ => .ok ({m with state.stopping := true},[]) := by
        unfold Windows.accept
        dsimp only
        cases m.state.roster.owners.head? <;> rfl
      rw [eq,eq,← roster]
      split
      · exact .error _
      · exact .ok ⟨rfl,stop true same⟩

end LeanGtk.Login
