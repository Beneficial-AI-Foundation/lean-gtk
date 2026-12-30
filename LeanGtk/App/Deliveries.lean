import LeanGtk.App.Samples

/-! # Who was given the pointer (Plan.md §4.6 H-1, H-4, §3.3, review/PLAN.md §6)

A press chooses a view, and that view holds the pointer until the release. This file lists what every
entry of a real run gave to the targets of the pointer, and proves that the whole list is one trace of
the grammar `Grab.Paired`.

* The deliveries of an entry are computed from the call and the state before it: `Runtime.inputSent` for
  its input and `Outcome.sent` for what the turn did to the view. The state after it is not read.
* `Runtime.History.Trace` and `Windows.History.Trace` join them for one window lifetime.
* `Runtime.History.Run.traced` and `Windows.History.Run.traced` prove that the trace begins with nothing
  held and ends with the grab that the router stores, in every reachable state.
* `Replay.place` finds the entry of a delivery, so that a statement about the trace is one about the run.

A press that the policy of protected actions refused is not in a trace, because the router tells nobody of
it. Hover, the gestures of the holder, drops and subscriptions are told besides and are no deliveries. -/

namespace LeanGtk.Presented

variable {σ μ : Type} {lim : Limits}

/-- What a turn gave besides its input, from the state that the publisher got. -/
def Outcome.sent (s : Runtime.State σ μ lim) : Outcome μ lim → List (Grab.Delivery μ lim)
  | .kept => []
  | .drawn x => Runtime.drawnSent s x.root
  | .ended => Runtime.endedSent s

/-- A turn gives a cancellation or nothing. Presses and releases come from input. -/
theorem Outcome.sent_cancel (s : Runtime.State σ μ lim) (c : Outcome μ lim) :
    ∀ d ∈ c.sent s, ∃ h, s.host.route.grab = some h ∧ d = ⟨h.recipient,.cancel h.button⟩ := by
  intro d mem
  cases c with
  | kept => cases mem
  | drawn x =>
    have both := Route.ended_cancels (Host.routing s.cfg.host []) s.host.route x.root
    simp only [Outcome.sent,Runtime.drawnSent] at mem
    split at mem
    · exact both.1 d mem
    · exact both.2 d mem
  | ended =>
    cases root : s.host.route.root with
    | none => simp [Outcome.sent,Runtime.endedSent,Route.settled,Route.context,root] at mem
    | some x => exact (Route.ended_cancels (Host.routing s.cfg.host []) s.host.route x).1 d mem

/-- A trace of deliveries that began with nothing held ends with what this state holds. The holder is a
view of the presented tree. -/
def Holding (ds : List (Grab.Delivery μ lim)) (s : Runtime.State σ μ lim) : Prop :=
  s.host.route.Anchored ∧ Grab.Paired none ds (Grab.token s.host.route.grab)

/-- The publisher, from a state with a known trace. -/
theorem Holding.published {ds : List (Grab.Delivery μ lim)} {s post : Runtime.State σ μ lim}
    (h : Holding ds s) {pub ended : Bool} (did : Runtime.Settles pub ended s post)
    (anchored : post.host.route.Anchored) (c : Outcome μ lim) {a : Screen μ lim}
    (shows : (c.next a).Holds post.host.route) (drawn : pub = true → ∃ x, c = .drawn x)
    (over : pub = false → c = if ended then .ended else .kept) : Holding (ds ++ c.sent s) post := by
  refine ⟨anchored,h.2.append ?_⟩
  unfold Runtime.Settles at did
  cases pub with
  | true =>
    obtain ⟨x,rfl⟩ := drawn rfl
    simp only [↓reduceIte] at did
    obtain ⟨root,installed,did⟩ := did
    have here := shows.1
    rw [installed] at here
    cases Option.some.inj here
    exact did
  | false =>
    rw [over rfl]
    cases ended with
    | true =>
      simp only [Bool.false_eq_true,↓reduceIte] at did
      exact did
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at did ⊢
      rw [did]
      exact .nil _

/-- One element of a joined list comes from one entry. What is before it is the joined list of the entries
before, and then the beginning of the list of this entry. -/
theorem Replay.place {ε β : Type} {Did : ε → List β → Prop} {entries : List ε} {all : List β}
    (h : Replay Did (fun xs acc => acc ++ xs) [] entries all) {left right : List β} {d : β}
    (eq : all = left ++ d :: right) :
    ∃ pre e post before xs ys, entries = pre ++ e :: post ∧
      Replay Did (fun xs acc => acc ++ xs) [] pre before ∧ Did e (xs ++ d :: ys) ∧
      left = before ++ xs := by
  induction h generalizing right with
  | nil => simp at eq
  | @snoc es e a c prior did ih =>
    rcases List.append_eq_append_iff.mp eq with ⟨m,rfl,rest⟩ | ⟨m,rfl,rest⟩
    · exact ⟨es,e,[],a,m,right,rfl,prior,rest ▸ did,rfl⟩
    · cases m with
      | nil =>
        refine ⟨es,e,[],_,[],right,rfl,prior,?_,by simp⟩
        simp only [List.nil_append] at rest ⊢
        exact rest ▸ did
      | cons x m =>
        simp only [List.cons_append,List.cons.injEq] at rest
        obtain ⟨rfl,rfl⟩ := rest
        obtain ⟨pre,e',post,before,xs,ys,rfl,first,given,cut⟩ := ih rfl
        exact ⟨pre,e',post ++ [e],before,xs,ys,by simp,first,given,cut⟩

end LeanGtk.Presented

namespace LeanGtk.Runtime.History
open Presented

variable {σ μ ε ρ : Type} {lim : Limits}

/-- What one entry of a single window gave to the targets of the pointer. -/
def Dealt (mode : Mode μ) (p : Program σ μ ε ρ) (e : Entry σ μ ε ρ lim)
    (ds : List (Grab.Delivery μ lim)) : Prop :=
  ∃ c, Did mode p e c ∧ ds = inputSent e.prior e.input ++ c.sent (published mode p e)

/-- Everything that these entries gave, in order. -/
abbrev Trace (mode : Mode μ) (p : Program σ μ ε ρ) :
    List (Entry σ μ ε ρ lim) → List (Grab.Delivery μ lim) → Prop :=
  Replay (Dealt mode p) (fun ds all => all ++ ds) []

/-- An entry has one list. -/
theorem Dealt.unique {mode : Mode μ} {p : Program σ μ ε ρ} {e : Entry σ μ ε ρ lim}
    {xs ys : List (Grab.Delivery μ lim)} (h : Dealt mode p e xs) (k : Dealt mode p e ys) : xs = ys := by
  obtain ⟨c,did,rfl⟩ := h
  obtain ⟨d,did',rfl⟩ := k
  rw [Delivered.unique did did']

/-- The entries have one trace. -/
theorem Trace.unique {mode : Mode μ} {p : Program σ μ ε ρ} {entries : List (Entry σ μ ε ρ lim)}
    {xs ys : List (Grab.Delivery μ lim)} (x : Trace mode p entries xs) (y : Trace mode p entries ys) :
    xs = ys := Replay.unique (Did := Dealt mode p) (fun _ _ _ => Dealt.unique) x y

/-- One real budget from any state with a known screen and a known trace. -/
theorem step_dealt (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim) (i : HostInput μ ρ)
    (cs : List (Cmd μ ε)) {a : Screen μ lim} (screen : a.Holds s.host.route)
    {all : List (Grab.Delivery μ lim)} (prior : Holding all s) :
    let r := stepWith mode p s i cs
    ∃ ds, Dealt mode p ⟨s,i,cs,r.1,r.2⟩ ds ∧ Holding (all ++ ds) r.1 := by
  intro r
  let incoming := receiveInput p s i
  let w := update mode p s incoming cs i
  have fed : Holding (all ++ inputSent s i) w.state :=
    ⟨update_anchored mode p s cs i .grid prior.1,prior.2.append (receiveInput_sent p s i prior.1)⟩
  obtain ⟨c,did,holds⟩ := step_presented mode p s i cs screen
  refine ⟨_,⟨c,did,rfl⟩,?_⟩
  rw [← List.append_assoc]
  refine fed.published (publish_settles mode p incoming w fed.1)
    (publish_anchored mode p incoming w (.inr fed.1)) c holds ?_ ?_
  · intro pub
    cases did with
    | drawn => exact ⟨_,rfl⟩
    | ended no | kept no => exact absurd (pub.symm.trans no) Bool.noConfusion
  · intro no
    cases did with
    | drawn pub => exact absurd (pub.symm.trans no) Bool.noConfusion
    | ended _ over => exact (ite_eq_left over).symm
    | kept _ over => rw [show (incoming.retry.isEmpty && w.state.ending) = false from over]; rfl

/-- In every reachable state the trace of the run ends with what the router holds. -/
theorem Run.traced {mode : Mode μ} {p : Program σ μ ε ρ} {cfg : Config μ lim} {model : σ}
    {initial : List (Cmd μ ε)} {s : State σ μ lim} {out : HostOutput μ ε}
    {entries : List (Entry σ μ ε ρ lim)} (run : Run p cfg mode model initial s out entries) :
    ∃ all, Trace mode p entries all ∧ Holding all s := by
  induction run with
  | start ok =>
    obtain ⟨ds,dealt,holds⟩ := step_dealt (ρ := ρ) mode p (seed cfg model) .pump initial
      (a := .blank) ⟨rfl,rfl⟩ (all := []) ⟨fun _ held => (by cases held),.nil _⟩
    rw [show stepWith mode p (seed cfg model) .pump initial = _ from ok] at dealt holds
    exact ⟨_,.snoc .nil dealt,holds⟩
  | step before _ ok ih =>
    obtain ⟨all,trace,prior⟩ := ih
    obtain ⟨_,_,screen⟩ := before.presented
    obtain ⟨ds,dealt,holds⟩ := step_dealt mode p _ _ _ screen prior
    rw [ok] at dealt holds
    exact ⟨_,.snoc trace dealt,holds⟩

/-- What is known just before any entry of a run: the expected samples and the trace so far. -/
theorem Run.before {mode : Mode μ} {p : Program σ μ ε ρ} {cfg : Config μ lim} {model : σ}
    {initial : List (Cmd μ ε)} {s : State σ μ lim} {out : HostOutput μ ε}
    {entries : List (Entry σ μ ε ρ lim)} (run : Run p cfg mode model initial s out entries)
    {pre post : List (Entry σ μ ε ρ lim)} {e : Entry σ μ ε ρ lim} (cut : entries = pre ++ e :: post) :
    ∃ a all, Watched mode p cfg.host.routing.accept pre a ∧ a.Holds cfg.host e.prior ∧
      Trace mode p pre all ∧ Holding all e.prior := by
  induction run generalizing post with
  | start ok =>
    cases pre with
    | cons _ pre => cases pre <;> simp at cut
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at cut
      obtain ⟨rfl,_⟩ := cut
      exact ⟨{},[],.nil,.blank rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,.nil,
        ⟨fun _ held => (by cases held),.nil _⟩⟩
  | step prior _ ok ih =>
    rcases List.eq_nil_or_concat post with rfl | ⟨post,x,rfl⟩
    · obtain ⟨rfl,same⟩ := List.append_inj' cut rfl
      cases same
      obtain ⟨a,watched,holds⟩ := prior.watched
      obtain ⟨all,trace,holding⟩ := prior.traced
      exact ⟨a,all,watched,holds,trace,holding⟩
    · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at cut
      exact ih (List.append_inj' cut rfl).1

/-- What the trace of a run gave to somebody and what is no cancellation came from the input of one budget,
with a known monitor before it. -/
theorem Run.entryOf {mode : Mode μ} {p : Program σ μ ε ρ} {cfg : Config μ lim} {model : σ}
    {initial : List (Cmd μ ε)} {s : State σ μ lim} {out : HostOutput μ ε}
    {entries : List (Entry σ μ ε ρ lim)} (run : Run p cfg mode model initial s out entries)
    {all left right : List (Grab.Delivery μ lim)} {d : Grab.Delivery μ lim}
    (trace : Trace mode p entries all) (cut : all = left ++ d :: right) (real : ∀ b, d.signal ≠ .cancel b) :
    ∃ pre e post a, entries = pre ++ e :: post ∧ Watched mode p cfg.host.routing.accept pre a ∧
      a.Holds cfg.host e.prior ∧ (∃ before rest, Trace mode p pre before ∧ left = before ++ rest) ∧
      d ∈ inputSent e.prior e.input := by
  obtain ⟨pre,e,post,before,xs,ys,split,first,⟨c,_,given⟩,eq⟩ := Replay.place trace cut
  obtain ⟨a,_,watched,holds,_⟩ := run.before split
  refine ⟨pre,e,post,a,split,watched,holds,⟨before,xs,first,eq⟩,?_⟩
  have mem : d ∈ inputSent e.prior e.input ++ c.sent (published mode p e) := by rw [← given]; simp
  rcases List.mem_append.mp mem with here | later
  · exact here
  · obtain ⟨_,_,rfl⟩ := Outcome.sent_cancel _ c d later
    exact absurd rfl (real _)

/-- A press in the trace of a run came from the input of one entry, with a known monitor before it. -/
theorem Run.press {mode : Mode μ} {p : Program σ μ ε ρ} {cfg : Config μ lim} {model : σ}
    {initial : List (Cmd μ ε)} {s : State σ μ lim} {out : HostOutput μ ε}
    {entries : List (Entry σ μ ε ρ lim)} (run : Run p cfg mode model initial s out entries)
    {all left right : List (Grab.Delivery μ lim)} {d : Grab.Delivery μ lim} {b : UInt8} {q : PointerEvent}
    (trace : Trace mode p entries all) (cut : all = left ++ d :: right) (down : d.signal = .down b q) :
    ∃ pre e post a, entries = pre ++ e :: post ∧ Watched mode p cfg.host.routing.accept pre a ∧
      a.Holds cfg.host e.prior ∧ (∃ before rest, Trace mode p pre before ∧ left = before ++ rest) ∧
      d ∈ inputSent e.prior e.input :=
  run.entryOf trace cut (by rw [down]; nofun)

end LeanGtk.Runtime.History

namespace LeanGtk.Windows.History
open WindowRoster Presented

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The deliveries of the input part of a budget. Only the window at the head of the queue gets input. -/
def stageSent (m : Machine σ μ ε ρ lim) (o : Owner) : List (Grab.Delivery μ lim) :=
  match m.turn? with
  | some (q,i,w) => if q = o then Runtime.inputSent (m.single w) i else []
  | none => []

/-- The deliveries of a publication to one address. -/
def turnSent (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (o : Owner) (c : Outcome μ lim) :
    List (Grab.Delivery μ lim) :=
  (handed? p t o).elim [] fun w => c.sent w

/-- What one entry gave to the targets of the pointer in one window lifetime. It is computed from the call
and the machine before it. -/
def Dealt (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (o : Owner) (e : Entry σ μ ε ρ lim)
    (ds : List (Grab.Delivery μ lim)) : Prop :=
  ∃ c, Did profile mode p cfg serialize o e c ∧
    let source := e.source? p cfg serialize
    ds = source.elim [] (stageSent · o) ++
      (source.bind (offered? profile mode p)).elim [] (turnSent p · o c)

/-- Everything that these entries gave in one window lifetime, in order. -/
abbrev Trace (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (cfg : Runtime.Config μ lim) (serialize : Bool) (o : Owner) :
    List (Entry σ μ ε ρ lim) → List (Grab.Delivery μ lim) → Prop :=
  Replay (Dealt profile mode p cfg serialize o) (fun ds all => all ++ ds) []

section
variable {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {cfg : Runtime.Config μ lim} {serialize : Bool} {o : Owner}

/-- An entry has one list. -/
theorem Dealt.unique {e : Entry σ μ ε ρ lim} {xs ys : List (Grab.Delivery μ lim)}
    (h : Dealt profile mode p cfg serialize o e xs) (k : Dealt profile mode p cfg serialize o e ys) :
    xs = ys := by
  obtain ⟨c,did,rfl⟩ := h
  obtain ⟨d,did',rfl⟩ := k
  rw [Offered.unique did did']

/-- The entries have one trace. -/
theorem Trace.unique {entries : List (Entry σ μ ε ρ lim)} {xs ys : List (Grab.Delivery μ lim)}
    (x : Trace profile mode p cfg serialize o entries xs)
    (y : Trace profile mode p cfg serialize o entries ys) : xs = ys :=
  Replay.unique (Did := Dealt profile mode p cfg serialize o) (fun _ _ _ => Dealt.unique) x y
end

/-- The claim about one address. Nothing is held at an address without a window. -/
def Handled (m : Machine σ μ ε ρ lim) (o : Owner) (all : List (Grab.Delivery μ lim)) : Prop :=
  match m.state.windows[o]? with
  | some w => Holding all w
  | none => Grab.Paired none all none

/-- Admission and the commands leave every grab alone. -/
private theorem Handled.keep {m n : Machine σ μ ε ρ lim} {o : Owner}
    {all : List (Grab.Delivery μ lim)} (h : Handled m o all)
    (routes : (n.state.windows[o]?).map (·.host.route) = (m.state.windows[o]?).map (·.host.route)) :
    Handled n o all := by
  unfold Handled at *
  cases old : m.state.windows[o]? <;> cases new : n.state.windows[o]? <;>
    rw [old] at h routes <;> rw [new] at routes
  · exact h
  · contradiction
  · contradiction
  · have route := Option.some.inj routes
    dsimp only at route h ⊢
    unfold Holding at *
    rw [route]
    exact h

/-- The input part of a budget, in both profiles. -/
theorem stage_handled (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) {all : List (Grab.Delivery μ lim)}
    (prior : Handled m o all) : Handled (staged profile mode p m).1 o (all ++ stageSent m o) := by
  have still (none : m.turn? = none) (same : (staged profile mode p m).1.state = m.state) :
      Handled (staged profile mode p m).1 o (all ++ stageSent m o) := by
    unfold Handled at *
    simp only [same,stageSent,none,List.append_nil]
    exact prior
  cases head : m.todo with
  | nil =>
    exact still (by simp [Machine.turn?,head])
      (by cases profile <;> simp only [staged,serve,Restricted.stage,head])
  | cons x tail =>
    obtain ⟨q,i⟩ := x
    cases found : m.state.windows[q]? with
    | none =>
      exact still (by simp [Machine.turn?,head,found])
        (by cases profile <;> simp only [staged,serve,Restricted.stage,head,found])
    | some w =>
      have turn : m.turn? = some (q,i,w) := by simp [Machine.turn?,head,found]
      have served (v : WindowState μ lim)
          (eq : (staged profile mode p m).1.state.windows = m.state.windows.insert q v)
          (fed : w.host.route.Anchored → v.host.route.Anchored ∧
            Grab.Paired (Grab.token w.host.route.grab) (Runtime.inputSent (m.single w) i)
              (Grab.token v.host.route.grab)) :
          Handled (staged profile mode p m).1 o (all ++ stageSent m o) := by
        unfold Handled at *
        simp only [eq,Std.HashMap.getElem?_insert,stageSent,turn]
        by_cases same : q = o
        · subst same
          rw [found] at prior
          simp only [beq_self_eq_true,↓reduceIte]
          exact ⟨(fed prior.1).1,prior.2.append (fed prior.1).2⟩
        · simp only [beq_iff_eq,same,↓reduceIte,List.append_nil]
          exact prior
      cases profile with
      | none =>
        obtain ⟨v,τ,p',s',eq,_,route,_,shows,_,_,_,_,grab,_,_,sent⟩ := serve_fed mode p m head found
        refine served v eq fun anchored => ?_
        have before : s'.host.route.Anchored := fun h held => by
          obtain ⟨root,shown,path⟩ := anchored h (grab ▸ held)
          exact ⟨root,shows.1.trans shown,path⟩
        rw [route,← sent,← grab]
        exact ⟨Host.input_anchored _ _ _ s'.dispatchHost (s'.heed i) before,
          Runtime.receiveInput_sent p' s' i before⟩
      | some cfg =>
        obtain ⟨v,eq,_,route,_⟩ := cut_fed cfg mode p m head found
        refine served v eq fun anchored => ?_
        have before : (m.single w).host.route.Anchored := anchored
        rw [route]
        simp only [Restricted.cutInput,Restricted.deniedCut?]
        split
        · exact ⟨Host.input_anchored _ _ _ (m.single w).dispatchHost ((m.single w).heed i) before,
            Runtime.receiveInput_sent p (m.single w) i before⟩
        · rename_i r cut
          split at cut <;> try contradiction
          split at cut <;> try contradiction
          split at cut <;> try contradiction
          cases cut
          refine ⟨anchored,?_⟩
          simp only [Runtime.inputSent,Route.batchSent_key]
          exact .nil _

/-- The publication, for one address. -/
theorem publication_handled (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (out : Output μ ε) (born : Born t.state)
    (o : Owner) {a : Screen μ lim} (screen : Holds t o a) {all : List (Grab.Delivery μ lim)}
    (prior : Handled t o all) (busy : publicationIdle t = false) :
    ∃ c, Turned mode p t o c ∧
      Handled (publication profile mode p t out).1 o (all ++ turnSent p t o c) := by
  obtain ⟨c,did,holds⟩ := publication_presented profile mode p t out born o screen busy
  refine ⟨c,did,?_⟩
  have result := (publication_map profile mode p t out).2
  rw [busy] at result
  simp only [Bool.false_eq_true,↓reduceIte] at result
  obtain ⟨roster,b,windows⟩ := result
  have lookup := congrArg (fun ws : Std.HashMap Owner (WindowState μ lim) => ws[o]?) windows
  rw [posted_lookup] at lookup
  change _ = match slot? p t o with | some x => some (post mode p t x).state | none => _ at lookup
  unfold Holds at holds
  unfold Handled at prior ⊢
  cases found : slot? p t o with
  | some x =>
    rw [found] at lookup
    obtain ⟨mem,rfl⟩ := paintedSlot_mem found
    rw [lookup] at holds ⊢
    dsimp only at holds ⊢
    have before : Holding all x.2 := by
      rcases selection_free p t x mem with stored | ⟨none,free⟩
      · rw [stored] at prior
        exact prior
      · rw [none] at prior
        refine ⟨fun h held => ?_,?_⟩
        · rw [free] at held; cases held
        · rw [free]; exact prior
    have sent : turnSent p t x.1.owner c = c.sent x.2 := by simp [turnSent,handed?,found]
    rw [sent]
    obtain ⟨settles,anchored⟩ :=
      paint_settles mode (refused p t) (remodelled p t) (heard p t) x before.1
    refine before.published settles anchored c holds ?_ ?_
    · intro pub
      cases did with
      | drawn => exact ⟨_,rfl⟩
      | undrawn slot no =>
        cases Option.some.inj (found.symm.trans slot)
        exact absurd (pub.symm.trans no) Bool.noConfusion
      | removed none _ | absent none _ => rw [found] at none; contradiction
    · intro no
      cases did with
      | drawn slot pub =>
        cases Option.some.inj (found.symm.trans slot)
        exact absurd (pub.symm.trans no) Bool.noConfusion
      | undrawn slot _ =>
        cases Option.some.inj (found.symm.trans slot)
        rfl
      | removed none _ | absent none _ => rw [found] at none; contradiction
  | none =>
    rw [found] at lookup
    replace lookup : (publication profile mode p t out).1.state.windows[o]? =
      if o ∈ (selection p t).2.1.removed then departure? t.state.windows o else none := lookup
    rw [lookup]
    have handed : handed? p t o = t.state.windows[o]? := by simp [handed?,found]
    cases stored : t.state.windows[o]? with
    | none =>
      rw [stored] at prior handed
      have gone : departure? t.state.windows o = none := by simp [departure?,stored]
      simp only [turnSent,handed,gone,ite_self,Option.elim_none,List.append_nil]
      exact prior
    | some w =>
      rw [stored] at prior handed
      have over : c = .ended := by
        cases did with
        | drawn slot | undrawn slot => rw [found] at slot; contradiction
        | removed => rfl
        | absent _ no => rw [stored] at no; contradiction
      subst over
      simp only [turnSent,handed,Option.elim_some]
      have left : Grab.Paired none (all ++ Outcome.sent w .ended) none :=
        prior.2.append (Runtime.shutdown_settles w prior.1)
      split
      · rename_i v hit
        have hit : departure? t.state.windows o = some v := by
          split at hit
          · exact hit
          · contradiction
        obtain ⟨u,stored',rfl,_⟩ := departure_ledger _ _ _ hit
        cases Option.some.inj (stored.symm.trans stored')
        exact ⟨Route.close_anchored _ _,left⟩
      · exact left

/-- One real budget from any machine with a known screen and a known trace. -/
theorem proceed_handled (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (born : Born m.state) (o : Owner)
    {a : Screen μ lim} (screen : Holds m o a) {all : List (Grab.Delivery μ lim)}
    (prior : Handled m o all) :
    ∃ c, Offered mode p o (offered? profile mode p m) c ∧
      Handled (proceed profile p m mode).1 o
        (all ++ (stageSent m o ++ (offered? profile mode p m).elim [] (turnSent p · o c))) := by
  let part := staged profile mode p m
  let b := flushCommands profile part.1 part.2
  have roster : part.1.state.roster = m.state.roster := (stage_actions profile mode p m).1
  have ran := issue_history profile part.1 part.2
  have input := stage_handled profile mode p m o prior
  have command : Handled b.1 o _ := input.keep (ran.routes o)
  have shown : Holds b.1 o a := (screen.keep roster (stage_steady profile mode p m o).1).keep ran.roster
    (.of_route (ran.routes o))
  have state := (proceed_state profile p m mode).state
  change (proceed profile p m mode).1.state = (beforeOutput profile mode p part).1.state at state
  simp only [beforeOutput] at state
  have transfer {n : Machine σ μ ε ρ lim} {ds : List (Grab.Delivery μ lim)}
      (eq : (proceed profile p m mode).1.state = n.state) (h : Handled n o ds) :
      Handled (proceed profile p m mode).1 o ds := by
    unfold Handled at *
    rw [eq]
    exact h
  have none {n : Machine σ μ ε ρ lim} (off : offered? profile mode p m = none)
      (eq : (proceed profile p m mode).1.state = n.state) (h : Handled n o (all ++ stageSent m o)) :
      ∃ c, Offered mode p o (offered? profile mode p m) c ∧
        Handled (proceed profile p m mode).1 o
          (all ++ (stageSent m o ++ (offered? profile mode p m).elim [] (turnSent p · o c))) := by
    rw [off]
    exact ⟨_,.idle,by rw [Option.elim_none,List.append_nil]; exact transfer eq h⟩
  have off : offered? profile mode p m = if part.1.busy then Option.none else
    if publicationIdle b.1 then Option.none else some b.1 := rfl
  by_cases busy : part.1.busy = true
  · rw [ite_eq_left busy] at state off
    exact none off state input
  rw [ite_eq_right busy] at state off
  by_cases quiet : publicationIdle b.1 = true
  · rw [ite_eq_left quiet] at off
    have same := (publication_map profile mode p b.1 b.2).2
    rw [ite_eq_left quiet] at same
    exact none off (state.trans (by rw [same])) command
  · rw [ite_eq_right quiet] at off
    have still : Born b.1.state := born.transfer (ran.roster.trans roster) fun q miss => by
      rw [show ledger? b.1 q = _ from ran.ledgers q,
        show ledger? part.1 q = _ from (stage_ledgers profile mode p m).2 q,miss]
      rfl
    obtain ⟨c,did,holds⟩ := publication_handled profile mode p b.1 b.2 still o shown command
      (by simpa using quiet)
    rw [off]
    exact ⟨c,.turned did,by rw [Option.elim_some,← List.append_assoc]; exact transfer state holds⟩

/-- Admission gives nothing to anybody. -/
theorem accept_handled {m t : Machine σ μ ε ρ lim} {i : Input μ ρ} {errors : List Error}
    (ok : accept m i = .ok (t,errors)) {o : Owner} {all : List (Grab.Delivery μ lim)}
    (prior : Handled m o all) : Handled t o all := by
  have h := congrArg (Option.map fun (s : Host.State μ lim) => s.route) ((accept_admitted ok).host o)
  exact prior.keep (by simpa only [Option.map_map,Function.comp_def] using h)

/-- Neither does a change between two budgets. -/
theorem Between.handled {m n : Machine σ μ ε ρ lim} {change : Change μ lim} (h : Between m change n)
    {o : Owner} {all : List (Grab.Delivery μ lim)} (prior : Handled m o all) : Handled n o all := by
  have unchanged (eq : n.state = m.state) : Handled n o all := by
    unfold Handled at *
    rw [eq]
    exact prior
  cases h with
  | clipboard ok => exact unchanged (completeClipboard_ok ok).2.1
  | paste ok => exact unchanged (completePaste_ok ok).2.1
  | drop ok => exact unchanged (Machine.fileDrop_queued _ _ _ _ ok).1
  | drive | discard => exact unchanged rfl
  | interrupt q =>
    unfold Handled at *
    simp only [Std.HashMap.getElem?_modify]
    by_cases same : q = o
    · subst same
      simp only [beq_self_eq_true,↓reduceIte]
      cases stored : m.state.windows[q]? with
      | none => rw [stored] at prior; exact prior
      | some w => rw [stored] at prior; exact prior
    · simp only [beq_iff_eq,same,↓reduceIte]
      exact prior

variable {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)}

/-- In every reachable machine the trace of each address ends with what its window holds. -/
theorem Run.handled (run : Run profile p cfg mode serialize m entries) (o : Owner) :
    ∃ all, Trace profile mode p cfg serialize o entries all ∧ Handled m o all := by
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed p cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile p first mode = (n,out) := Except.ok.inj ok
      have shown : Holds first o .blank := by
        unfold Holds
        split
        · rename_i w stored
          have blank := ((seed_blank found).2 o w stored).1
          exact ⟨blank.1,blank.2.1⟩
        · exact .inl rfl
      have fresh : Handled first o [] := by
        unfold Handled
        split
        · rename_i w stored
          have free := seed_free found o w stored
          refine ⟨fun h held => ?_,?_⟩
          · rw [free] at held; cases held
          · rw [free]; exact .nil _
        · exact .nil _
      obtain ⟨c,did,holds⟩ :=
        proceed_handled profile mode p first (seed_opened found).born o shown fresh
      rw [turn] at holds
      refine ⟨_,.snoc (entries := []) .nil ⟨c,?_,rfl⟩,?_⟩
      · simp only [Did,Entry.source?,found]
        exact did
      · simp only [Entry.source?,found]
        exact holds
  | @step _ _ i next out before ok ih =>
    obtain ⟨all,trace,prior⟩ := ih
    obtain ⟨_,_,screen⟩ := before.presented o
    obtain ⟨_,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    obtain ⟨roster,same⟩ := accept_steady accepted o
    have mid : Born t.state := before.fresh.born.transfer roster fun q miss =>
      ((admit_history accepted).2.2.1 q).trans miss
    obtain ⟨c,did,holds⟩ :=
      proceed_handled profile mode p t mid o (screen.keep roster same) (accept_handled accepted prior)
    rw [turn] at holds
    refine ⟨_,trace.snoc ⟨c,?_,rfl⟩,?_⟩
    · simp only [Did,Entry.source?,accepted]
      exact did
    · simp only [Entry.source?,accepted]
      exact holds
  | @resume _ _ next out before ok ih =>
    obtain ⟨all,trace,prior⟩ := ih
    obtain ⟨_,_,screen⟩ := before.presented o
    obtain ⟨c,did,holds⟩ := proceed_handled profile mode p _ before.fresh.born o screen prior
    rw [ok] at holds
    exact ⟨_,trace.snoc ⟨c,did,rfl⟩,holds⟩
  | host before between ih =>
    obtain ⟨all,trace,prior⟩ := ih
    refine ⟨_,trace.snoc ⟨.kept,Offered.idle,rfl⟩,?_⟩
    simpa only [Entry.source?,Option.elim_none,Option.bind_none,List.append_nil] using
      between.handled prior
  | rejected _ _ ih =>
    obtain ⟨all,trace,prior⟩ := ih
    refine ⟨_,trace.snoc ⟨.kept,Offered.idle,rfl⟩,?_⟩
    simpa only [Entry.source?,Option.elim_none,Option.bind_none,List.append_nil] using prior

/-- The same for one stored window. -/
theorem Run.window_traced (run : Run profile p cfg mode serialize m entries) {o : Owner}
    {w : WindowState μ lim} (stored : m.state.windows[o]? = some w) :
    ∃ all, Trace profile mode p cfg serialize o entries all ∧ Holding all w := by
  obtain ⟨all,trace,holds⟩ := run.handled o
  unfold Handled at holds
  rw [stored] at holds
  exact ⟨all,trace,holds⟩

/-- What is known of the machine that an entry really ran. -/
theorem Run.before (run : Run profile p cfg mode serialize m entries) (o : Owner)
    {pre post : List (Entry σ μ ε ρ lim)} {e : Entry σ μ ε ρ lim} (cut : entries = pre ++ e :: post)
    {t : Machine σ μ ε ρ lim} (source : e.source? p cfg serialize = some t) :
    ∃ a, Watched profile mode p cfg serialize o pre a ∧ Monitored cfg.host t o a := by
  have last {pre' post : List (Entry σ μ ε ρ lim)} {x : Entry σ μ ε ρ lim}
      (cut : pre' ++ [x] = pre ++ e :: post)
      (here : x.source? p cfg serialize = some t →
        ∃ a, Watched profile mode p cfg serialize o pre' a ∧ Monitored cfg.host t o a)
      (ih : ∀ {post}, pre' = pre ++ e :: post →
        ∃ a, Watched profile mode p cfg serialize o pre a ∧ Monitored cfg.host t o a) :
      ∃ a, Watched profile mode p cfg serialize o pre a ∧ Monitored cfg.host t o a := by
    rcases List.eq_nil_or_concat post with rfl | ⟨post,y,rfl⟩
    · obtain ⟨rfl,same⟩ := List.append_inj' cut rfl
      cases same
      exact here source
    · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at cut
      exact ih (List.append_inj' cut rfl).1
  induction run generalizing post with
  | @start n out ok =>
    refine last (pre' := []) cut ?_ (fun eq => by simp at eq)
    intro source
    simp only [Entry.source?] at source
    cases found : seed p cfg serialize with
    | error err => rw [found] at source; cases source
    | ok first =>
      rw [found] at source
      cases source
      refine ⟨{},.nil,?_⟩
      obtain ⟨same,blank⟩ := seed_blank found
      refine ⟨congrArg Runtime.Config.host same,?_⟩
      split
      · rename_i w stored
        obtain ⟨⟨root,session,gate,pointer,grab,time⟩,host⟩ := blank o w stored
        exact .blank rfl rfl rfl root session gate pointer grab time host
      · exact .inl ⟨rfl,rfl,rfl⟩
  | @step _ _ i next out before ok ih =>
    refine last cut (fun source => ?_) (fun eq => ih eq)
    obtain ⟨a,watched,prior⟩ := before.monitored o
    simp only [Entry.source?] at source
    cases accepted : accept _ i with
    | error _ => rw [accepted] at source; cases source
    | ok r =>
      rw [accepted] at source
      cases source
      exact ⟨a,watched,accept_monitored accepted prior⟩
  | resume before _ ih =>
    refine last cut (fun source => ?_) (fun eq => ih eq)
    cases source
    exact before.monitored o
  | host _ _ ih | rejected _ _ ih =>
    exact last cut (fun source => by cases source) (fun eq => ih eq)

/-- What the trace of a run gave to somebody and what is no cancellation came from the input of one budget,
with a known monitor before it. -/
theorem Run.entryOf (run : Run profile p cfg mode serialize m entries) {o : Owner}
    {all left right : List (Grab.Delivery μ lim)} {d : Grab.Delivery μ lim}
    (trace : Trace profile mode p cfg serialize o entries all) (cut : all = left ++ d :: right)
    (real : ∀ b, d.signal ≠ .cancel b) :
    ∃ pre e post a t i w, entries = pre ++ e :: post ∧ Watched profile mode p cfg serialize o pre a ∧
      (∃ before rest, Trace profile mode p cfg serialize o pre before ∧ left = before ++ rest) ∧
      e.source? p cfg serialize = some t ∧ t.turn? = some (o,i,w) ∧ a.Holds cfg.host (t.single w) ∧
      d ∈ Runtime.inputSent (t.single w) i := by
  obtain ⟨pre,e,post,before,xs,ys,split,first,⟨c,_,given⟩,eq⟩ := Replay.place trace cut
  cases source : e.source? p cfg serialize with
  | none => simp [source] at given
  | some t =>
    obtain ⟨a,watched,_,holds⟩ := run.before o split source
    simp only [source,Option.elim_some,Option.bind_some] at given
    have mem : d ∈ stageSent t o ++ (offered? profile mode p t).elim [] (turnSent p · o c) := by
      rw [← given]; simp
    rcases List.mem_append.mp mem with here | later
    · unfold stageSent at here
      split at here
      · rename_i q' i w turn
        split at here
        · rename_i same
          subst same
          have stored : t.state.windows[q']? = some w := by
            obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp turn
            obtain ⟨_,stored,eq⟩ := Option.map_eq_some_iff.mp eq
            cases eq
            exact stored
          rw [stored] at holds
          exact ⟨pre,e,post,a,t,i,w,split,watched,⟨before,xs,first,eq⟩,source,turn,
            holds.same (.refl _) rfl holds.2.2.1 rfl rfl rfl,here⟩
        · cases here
      · cases here
    · cases off : offered? profile mode p t with
      | none => simp [off] at later
      | some n =>
        simp only [off,Option.elim_some,turnSent] at later
        cases to : handed? p n o with
        | none => simp [to] at later
        | some v =>
          rw [to] at later
          obtain ⟨_,_,rfl⟩ := Outcome.sent_cancel _ c d later
          exact absurd rfl (real _)

/-- A press in the trace of an address came from the input of one entry to its window, with a known
monitor before it. -/
theorem Run.press (run : Run profile p cfg mode serialize m entries) {o : Owner}
    {all left right : List (Grab.Delivery μ lim)} {d : Grab.Delivery μ lim} {b : UInt8} {q : PointerEvent}
    (trace : Trace profile mode p cfg serialize o entries all) (cut : all = left ++ d :: right)
    (down : d.signal = .down b q) :
    ∃ pre e post a t i w, entries = pre ++ e :: post ∧ Watched profile mode p cfg serialize o pre a ∧
      (∃ before rest, Trace profile mode p cfg serialize o pre before ∧ left = before ++ rest) ∧
      e.source? p cfg serialize = some t ∧ t.turn? = some (o,i,w) ∧ a.Holds cfg.host (t.single w) ∧
      d ∈ Runtime.inputSent (t.single w) i :=
  run.entryOf trace cut (by rw [down]; nofun)

end LeanGtk.Windows.History
