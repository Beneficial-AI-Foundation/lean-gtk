import LeanGtk.App.LoginPublish

/-! # An input that moves the keyboard, in two windows (Plan.md §4.9 X-6, review/PLAN.md §4b.turn, row 15)

A press of the pointer, the loss of the input and Tab may give the keyboard to another view (`Route.State.Moved`). If that is a
password field, its editor begins with the text of the view on the screen. Whether this happens follows from the field that had
the keyboard before and the one that has it now, and both are public. So it happens in both runs or in neither.

The new editor is in step with the program if the screen shows the text of the program (`Login.Shown`). This is a condition here,
and not proved for every run. It is about one machine alone, so one lemma about `Login.Reached` can give it.

No running code uses this module. -/

namespace LeanGtk.Login

open Windows

variable {lim : Limits} {account : String} {c d : String → Outcome} {s t : Runtime.State Model Msg lim} {k : Nat}
  {o : WindowRoster.Owner} {i j : HostInput Msg Unit}

/-- **The screen shows the text of the program**, and no message waits. The views on the screen have the private text of the
model, or the route knows that they are behind. Then an editor that is made from them is marked. -/
structure Shown (m : Model) (h : Host.State Msg lim) : Prop where
  idle : h.queue.items.toList = []
  told : h.route.behind = false → ∀ r, h.route.root = some r → r.Each (Nature.Tells m.secret.fieldText)

/-- What such an input leaves in one window: messages that are no edits, and at most one new editor. -/
structure Shifts (top : Nat) (h : Host.State Msg lim) (i : HostInput Msg Unit) (out : Host.Output Msg lim)
    (new : List (Host.Pending Msg)) : Prop extends Adds top h i out new where
  plain : ∀ x ∈ new, x.message.Plain
  moved : out.state.route.Moved h.route

private theorem spatial_or (e : RawEvent) : Route.spatial e = true ∨ (∃ x, e = .text x) ∨ ∃ k, e = .key k := by
  cases e with
  | text x => exact .inr (.inl ⟨x,rfl⟩)
  | key k => exact .inr (.inr ⟨k,rfl⟩)
  | _ => exact .inl rfl

private theorem received_shifts [Unicode.LineEndsAlone] {check : String → Outcome} (quiet : Quiet lim s.cfg.host) (deaf : s.subscriptions = [])
    (ready : s.host.route.Ready (Held k o)) (vowed : s.host.route.Vowed Msg.Plain) {e : RawEvent} (moves : ¬Kept s.host (.native e)) (top : Nat) :
    ∃ new, Shifts top s.host (.native e) (Runtime.receiveInput (program account check) s (.native e)) new := by
  have views : s.dispatchHost.route.Views (Held k o) := by
    obtain ⟨a,b,c,d,e⟩ := ready.every.views
    refine ⟨a,b,c,d,fun x has => e x ?_⟩
    change (if _ then none else s.host.route.contest) = some x at has
    split at has
    · cases has
    · exact has
  have lone : s.dispatchHost.route.Lone := Route.State.Plain.lone ready.plain ready.seated
  have plain := quiet.plain
  let r := Route.native (Host.routing s.cfg.host []) s.dispatchHost.route s.dispatchHost.clock.now e
  have turn : r.state.Moved s.dispatchHost.route ∧ ∀ m ∈ r.messages, m.Plain := by
    rcases spatial_or e with kind | ⟨x,rfl⟩ | ⟨key,rfl⟩
    · have := Route.native_turns (quiet.mute k o) quiet.table plain.subscriptions views lone vowed s.dispatchHost.clock.now kind
      exact ⟨this.moved,this.says⟩
    · exact absurd trivial moves
    · have tabs : Route.tab s.host.route key = true ∧ (key.composition == .plain) = true := by
        change ¬Route.Stays s.host.route key at moves
        unfold Route.Stays at moves
        simpa using moves
      exact Route.native_tab plain lone _ (s := s.dispatchHost.route) tabs.1 tabs.2
  unfold Runtime.receiveInput
  rw [deaf]
  have own : ∀ x ∈ (r.emissions.map fun x => (⟨x.1,none,x.2⟩ : Host.Pending Msg)), x.owner = none ∧ x.message.Plain := by
    intro x mem
    obtain ⟨y,sent,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,turn.2 _ (List.mem_map_of_mem sent)⟩
  refine ⟨r.emissions.map fun x => ⟨x.1,none,x.2⟩,⟨?_,fun x mem => by rw [(own x mem).1]; rfl,fun m mem field s eq => ?_⟩,
    fun x mem => (own x mem).2,?_⟩
  · exact Host.offer_order {s.dispatchHost with route := r.state} _
  · obtain ⟨x,here,rfl⟩ := List.mem_map.mp mem
    exact absurd eq ((own x here).2 field s)
  · exact turn.1.after ⟨rfl,rfl,rfl,rfl⟩

/-- **An event that may move the keyboard, in one window** -/
theorem intake_shifts [Unicode.LineEndsAlone] {check : String → Outcome} (profile : Option Restricted.Profile) (quiet : Quiet lim s.cfg.host)
    (deaf : s.subscriptions = []) (ready : s.host.route.Ready (Held k o)) (vowed : s.host.route.Vowed Msg.Plain) {e : RawEvent}
    (moves : ¬Kept s.host (.native e)) (top : Nat) : ∃ new, Shifts top s.host (.native e) (intake profile account check s (.native e)) new := by
  cases profile with
  | none => exact received_shifts quiet deaf ready vowed moves top
  | some profile =>
    change ∃ new, Shifts top s.host (.native e) (Restricted.cutInput profile (program account check) s (.native e)) new
    unfold Restricted.cutInput
    split
    · exact received_shifts quiet deaf ready vowed moves top
    · rename_i r eq
      unfold Restricted.deniedCut? at eq
      split at eq <;> try contradiction
      split at eq <;> try contradiction
      dsimp only at eq
      split at eq <;> try contradiction
      cases eq
      refine ⟨[],⟨?_,by simp,by simp [Timely]⟩,by simp,Route.State.Still.moved ⟨rfl,rfl,rfl,rfl⟩⟩
      have none : (Route.refusedCut (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route s.dispatchHost.clock.now _ _
          (by assumption)).emissions = [] := by
        rw [deaf]; unfold Route.refusedCut Route.unheard Route.subscribed; dsimp only; split <;> rfl
      rw [none]
      exact Host.offer_order s.dispatchHost []

private theorem queued {top : Nat} {m : Model} {h : Host.State Msg lim} {e : RawEvent} {out : Host.Output Msg lim}
    {new later : List (Host.Pending Msg)} (shifts : Shifts top h (.native e) out new) (shows : Shown m h)
    (plain : ∀ x ∈ later, x.message.Plain) :
    out.state.queue.items.toList ++ (out.retry ++ later) = new ++ later ∧
      ahead m out.state (out.retry ++ later) = if new ++ later = [] then m.secret else .empty := by
  have list : out.state.queue.items.toList ++ (out.retry ++ later) = new ++ later := by
    rw [← List.append_assoc,shifts.order,shows.idle]; rfl
  refine ⟨list,?_⟩
  unfold ahead
  rw [list]
  exact after_plain m fun x mem => (List.mem_append.mp mem).elim (shifts.plain x) (plain x)

/-- **Such an event keeps the editors in step.** An editor that stays has the text that it had. A new one has the text of the
screen, which is that of the program in both runs, or it is marked in both. -/
theorem shift_level [Unicode.LineEndsAlone] {e f : RawEvent} (profile : Option Restricted.Profile) (same : s.Alike (Msg.Alike lim) t)
    (quiet : Quiet lim s.cfg.host) (deaf : s.subscriptions = [])
    (ready : s.host.route.Ready (Held k o)) (ready' : t.host.route.Ready (Held k o))
    (vowed : s.host.route.Vowed Msg.Plain) (vowed' : t.host.route.Vowed Msg.Plain)
    (inputs : Host.InputAlike (Msg.Alike lim) s.host.route t.host.route
      (.native e : HostInput Msg Unit) (.native f))
    (moves : ¬Kept s.host (.native e)) (moves' : ¬Kept t.host (.native f)) (shows : Shown s.model s.host) (shows' : Shown t.model t.host)
    {later later' : List (Host.Pending Msg)}
    (rest : Pairs (Host.Pending.Alike (Msg.Alike lim)) later later') (plain : ∀ x ∈ later, x.message.Plain)
    (before : level s.model s.host later = level t.model t.host later') :
    level s.model (intake profile account c s (.native e)).state ((intake profile account c s (.native e)).retry ++ later) =
      level t.model (intake profile account d t (.native f)).state ((intake profile account d t (.native f)).retry ++ later') := by
  have out := (intake_alike (account := account) (c := c) (d := d) profile same quiet deaf ready ready' inputs).1
  obtain ⟨new,left⟩ := intake_shifts (account := account) (check := c) profile quiet deaf ready vowed moves 0
  obtain ⟨new',right⟩ := intake_shifts (account := account) (check := d) profile
    (show Quiet lim t.cfg.host from (same.part (·.cfg)) ▸ quiet)
    ((same.part (·.subscriptions)).symm.trans deaf) ready' vowed' moves' 0
  have plain' : ∀ x ∈ later', x.message.Plain := fun y mem => by
    obtain ⟨n,at_⟩ := List.getElem?_of_mem mem
    have small := rest.1 ▸ (List.getElem?_eq_some_iff.mp at_).1
    exact (rest.2 n _ _ (List.getElem?_eq_getElem small) at_).message.plain (plain _ (List.getElem_mem small))
  obtain ⟨list,one⟩ := queued left shows plain
  obtain ⟨list',two⟩ := queued right shows' plain'
  have size : (new ++ later).length = (new' ++ later').length := by
    rw [← list,← list']; exact (out.state.queue.append (out.retry.append rest)).1
  have empties : (new' ++ later' = []) ↔ (new ++ later = []) := by
    rw [← List.length_eq_zero_iff,← size,List.length_eq_zero_iff]
  have twins := out.state.route.editor
  have behind : s.host.route.behind = t.host.route.behind := same.host.route.part (·.behind)
  unfold level at before ⊢
  rw [one,two]
  simp only [empties]
  cases a : (intake profile account c s (.native e)).state.route.editor <;>
    cases b : (intake profile account d t (.native f)).state.route.editor <;> rw [a,b] at twins <;> cases twins
  · rfl
  rename_i ed ed' twins
  rw [Option.filter_some,Option.filter_some,← twins.stale]
  cases stale : ed.stale with
  | true => rfl
  | false =>
  simp only [Bool.not_false,↓reduceIte,Option.map_some,Option.some.injEq]
  by_cases none_ : new ++ later = []
  · rw [ite_eq_left none_,ite_eq_left none_]
    have gone : later = [] := (List.append_eq_nil_iff.mp none_).2
    have gone' : later' = [] := (List.append_eq_nil_iff.mp (empties.mpr none_)).2
    have now (m : Model) (h : Host.State Msg lim) (idle : h.queue.items.toList = []) : ahead m h [] = m.secret := by
      unfold ahead; rw [idle]; rfl
    rw [gone,gone',now _ _ shows.idle,now _ _ shows'.idle] at before
    have old := same.host.route.editor
    have told {m : Model} {h : Host.State Msg lim} (shows : Shown m h) (now : h.route.behind = false) {ed : Route.Editor lim}
        (fresh : Route.Fresh h.route ed) : m.secret.holds ed.input.buffer.text = true := by
      obtain ⟨r,v,root,mem,kind,text⟩ := fresh.shown
      rw [Secret.holds_text,text,Route.fieldText_told (shows.told now r root) mem (.inl kind)]
      exact BEq.rfl
    rcases left.moved.editor ed a with ⟨x,was,tag⟩ | fresh <;> rcases right.moved.editor ed' b with ⟨y,was',tag'⟩ | fresh'
    · have mark : x.stale = false := (congrArg (·.2.2.1) tag).trans stale
      have mark' : y.stale = false := (congrArg (·.2.2.1) tag').trans (twins.stale.symm.trans stale)
      have text : x.input.buffer.text = ed.input.buffer.text := congrArg (·.2.2.2) tag
      have text' : y.input.buffer.text = ed'.input.buffer.text := congrArg (·.2.2.2) tag'
      rw [was,was'] at before
      simpa only [Option.filter_some,mark,mark',Bool.not_false,↓reduceIte,Option.map_some,Option.some.injEq,text,text'] using before
    · rw [was] at old
      cases was' : t.host.route.editor <;> rw [was'] at old <;> cases old
      rename_i y old
      exact absurd ⟨old.owner.symm.trans ((congrArg (·.1) tag).trans twins.owner),
        old.hidden.symm.trans ((congrArg (·.2.1) tag).trans twins.hidden)⟩ (fresh'.other y was')
    · rw [was'] at old
      cases was : s.host.route.editor <;> rw [was] at old <;> cases old
      rename_i x old
      exact absurd ⟨old.owner.trans ((congrArg (·.1) tag').trans twins.owner.symm),
        old.hidden.trans ((congrArg (·.2.1) tag').trans twins.hidden.symm)⟩ (fresh.other x was)
    · have now := fresh.stale.symm.trans stale
      rw [told shows now fresh,told shows' (behind ▸ now) fresh']
  · rw [ite_eq_right none_,ite_eq_right none_]
    exact twins.empty

/-- Both inputs leave the keyboard in its field, or both may move it. -/
theorem kept_alike (same : s.Alike (Msg.Alike lim) t)
    (inputs : Host.InputAlike (Msg.Alike lim) s.host.route t.host.route i j) : Kept s.host i ↔ Kept t.host j := by
  cases inputs with
  | native event =>
    rename_i e f
    have tabs : Route.tab s.host.route = Route.tab t.host.route := by
      have active : Route.activeEditor s.host.route = Route.activeEditor t.host.route := by
        simp only [Route.activeEditor,same.host.route.part (·.focus),same.host.route.part (·.multiline),same.host.route.session.owner]
      funext k; simp only [Route.tab,active]
    cases e with
    | key k =>
      cases f with
      | key l =>
        change Route.Stays _ k ↔ Route.Stays _ l
        rcases event.pair with rfl | ⟨_,_,typed,typed'⟩
        · unfold Route.Stays; rw [tabs]
        · have no {k : KeyEvent} (s : Route.State Msg lim SecureAction.State) (typed : Route.types k = true) : Route.Stays s k := by
            refine .inl ?_
            simp only [Route.types,Bool.and_eq_true] at typed
            unfold Route.tab
            cases l : k.logical <;> simp [l] at typed ⊢
          exact ⟨fun _ => no _ typed',fun _ => no _ typed⟩
      | _ => cases event
    | text => cases event <;> exact .rfl
    | _ => cases event; exact .rfl
  | pasted => exact .rfl
  | retry => exact .rfl
  | same =>
    cases i with
    | clock now => change (∀ t ∈ _, _) ↔ ∀ t ∈ _, _; rw [same.host.commands]
    | native e => rename_i no _; exact absurd rfl (no e)
    | _ => exact .rfl

/-- **After any input and one portion the editors are in step with the secrets in both windows or in neither**, if they were
before. For an event that may move the keyboard the screen has to show the text of the program. -/
theorem turned_level [Unicode.LineEndsAlone] (profile : Option Restricted.Profile) (same : s.Alike (Msg.Alike lim) t)
    (shown : s.model.shown = t.model.shown) (quiet : Quiet lim s.cfg.host) (deaf : s.subscriptions = [])
    (ready : s.host.route.Ready (Held s.model.shown.field o)) (ready' : t.host.route.Ready (Held s.model.shown.field o))
    (vowed : s.host.route.Vowed Msg.Plain) (vowed' : t.host.route.Vowed Msg.Plain)
    (tell : ∀ r, s.host.route.root = some r → r.Each Telling) (tell' : ∀ r, t.host.route.root = some r → r.Each Telling)
    (inputs : Host.InputAlike (Msg.Alike lim) s.host.route t.host.route i j)
    (kept : Kept s.host i ∨ (∃ e, i = .native e) ∧ Shown s.model s.host ∧ Shown t.model t.host)
    {later later' : List (Host.Pending Msg)}
    (rest : Pairs (Host.Pending.Alike (Msg.Alike lim)) later later') (plain : ∀ x ∈ later, x.message.Plain)
    (free : Arrives s.host i.unread) (timely : Timely s.model.shown.field (waiting s.host i.unread))
    (current : Current s.model s.host i.unread) (current' : Current t.model t.host j.unread)
    (before : level s.model s.host (i.unread ++ later) = level t.model t.host (j.unread ++ later')) (drive : Scheduler.Drive) :
    level (taken profile account c s i drive).state.model (taken profile account c s i drive).state.host
        ((intake profile account c s i).retry ++ later) =
      level (taken profile account d t j drive).state.model (taken profile account d t j drive).state.host
        ((intake profile account d t j).retry ++ later') := by
  by_cases stays : Kept s.host i
  · exact taken_level profile same shown quiet deaf ready ready' tell tell' inputs stays ((kept_alike same inputs).mp stays) rest
      plain free timely current current' before drive
  · obtain ⟨⟨e,rfl⟩,shows,shows'⟩ := kept.resolve_left stays
    have moves' := fun h => stays ((kept_alike same inputs).mpr h)
    obtain ⟨f,rfl⟩ : ∃ f, j = .native f := by
      cases inputs with
      | native => exact ⟨_,rfl⟩
      | same _ no => exact absurd rfl (no e)
    obtain ⟨new,left⟩ := intake_shifts (account := account) (check := c) profile quiet deaf ready vowed stays s.model.shown.field
    exact portion_after profile same shown quiet deaf ready ready' inputs left.toAdds rest plain free timely
      (shift_level profile same quiet deaf ready ready' vowed vowed' inputs stays moves' shows shows' rest plain before) drive

end LeanGtk.Login
