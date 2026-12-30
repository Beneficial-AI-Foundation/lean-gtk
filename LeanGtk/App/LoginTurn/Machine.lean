import LeanGtk.App.LoginHost.End
import LeanGtk.App.LoginTurn.Stage

/-! # The end of a turn in two runs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn)

Two machines are alike if their windows are and all the rest is equal but the model and the declaration (`Machine.Alike`). Then
they end a turn in the same way: the next wake-up, the end of the program, the shapes of the pointer, the requests for a paste,
and the check of the limits, whose error contains a number (`settled_alike`, `Machine.permit_alike`).

All this is for any program and any relation of messages. It starts from the machine after the input, whatever read that. So a
host that reads a paste in another way can use it too.

No running code uses this module. -/

namespace LeanGtk

/-- What is equal for each pair is equal for the lists. -/
theorem Pairs.map_eq {α β γ : Type} {r : α → β → Prop} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β} (h : Pairs r xs ys)
    (each : ∀ x y, r x y → f x = g y) : xs.map f = ys.map g := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map,List.getElem?_map]
  cases x : xs[i]? <;> cases y : ys[i]?
  · rfl
  · rw [List.getElem?_eq_none_iff,h.1,← List.getElem?_eq_none_iff,y] at x; cases x
  · rw [List.getElem?_eq_none_iff,← h.1,← List.getElem?_eq_none_iff,x] at y; cases y
  · exact congrArg some (each _ _ (h.2 i _ _ x y))

namespace Windows
open WindowRoster

variable {σ τ μ ε ρ : Type} {lim : Limits} {r : μ → μ → Prop}

/-- A machine without its windows, its inputs, its model and its declaration, which these take the place of. -/
def Machine.stripped (declared : WindowSet μ) (m : Machine σ μ ε ρ lim) : Machine Unit μ ε ρ lim where
  state := {m.state with model := (),declared,windows := ∅,global := {}}
  todo := []
  pending := m.pending
  staged := m.staged
  weight := m.weight
  changed := m.changed
  reopen := m.reopen
  added := m.added
  serializeClipboard := m.serializeClipboard
  clipboard := m.clipboard
  drive := m.drive
  pointed := m.pointed
  pastes := m.pastes
  scope := m.scope

/-- **Two machines that nobody can tell apart**, up to the relation `r` of messages. What their models and their declarations have
in common is a matter of the program. -/
structure Machine.Alike (r : μ → μ → Prop) (m n : Machine σ μ ε ρ lim) : Prop where
  windows : ∀ o : Owner, Option.Rel (Runtime.State.Alike r) m.state.windows[o]? n.state.windows[o]?
  size : m.state.windows.size = n.state.windows.size
  global : m.state.global.Alike r n.state.global
  /-- The same windows wait for an input, with equally many messages. -/
  todo : m.todo.map (fun x => (x.1,x.2.unread.length)) = n.todo.map fun x => (x.1,x.2.unread.length)
  rest : ∀ declared, m.stripped declared = n.stripped declared

/-- **What two turns report**, up to the relation `r` of messages. The events are not compared. The observer does not see them. -/
structure Output.Alike (r : μ → μ → Prop) (a b : Output μ ε) : Prop where
  processed : Pairs (fun x y => x.1 = y.1 ∧ r x.2 y.2) a.processed b.processed
  rest : a = {b with processed := a.processed,events := a.events}

variable {m n : Machine σ μ ε ρ lim} {a b : Output μ ε}

/-- What does not read the parts that may differ is equal. -/
theorem Machine.Alike.part {β : Type} (same : m.Alike r n) (f : Machine Unit μ ε ρ lim → β) :
    f (m.stripped m.state.declared) = f (n.stripped m.state.declared) := congrArg f (same.rest _)

theorem Machine.Alike.busy (same : m.Alike r n) : m.busy = n.busy := by
  have long := congrArg List.length same.todo
  rw [List.length_map,List.length_map] at long
  unfold Machine.busy
  cases x : m.todo <;> cases y : n.todo <;> rw [x,y] at long <;> first | rfl | cases long

theorem Machine.Alike.roster (same : m.Alike r n) : m.state.roster = n.state.roster := same.part (·.state.roster)

/-- Something about each window is equal if it is for alike windows. -/
theorem Machine.Alike.window (same : m.Alike r n) {β : Type} (f : WindowState μ lim → β)
    (each : ∀ v w, v.Alike r w → f v = f w) (o : Owner) : m.state.windows[o]?.map f = n.state.windows[o]?.map f := by
  have at_ := same.windows o
  cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at at_ <;> cases at_
  rename_i alike
  exact congrArg some (each _ _ alike)

/-! ## The next wake-up and the end -/

/-- **`Windows.plan`**: both programs want to be woken at the same time, and want a picture or not. -/
theorem plan_alike (same : m.Alike r n) : plan m = plan n := by
  have base := Host.plan_alike m.state.cfg.host m.state.subscriptions same.global (Route.deadline_alike same.global.route) false false
  unfold plan
  dsimp only
  rw [same.busy,same.global.clock,same.roster,show m.state.stopping = n.state.stopping from same.part (·.state.stopping),base,
    show m.state.cfg = n.state.cfg from same.part (·.state.cfg),
    show m.state.subscriptions = n.state.subscriptions from same.part (·.state.subscriptions)]
  congr 2
  refine congrArg (fun f => List.foldl f _ _) (funext fun acc => funext fun o => ?_)
  have at_ := same.windows o
  cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at at_ <;> cases at_
  rename_i alike
  dsimp only
  rw [Runtime.schedule_alike alike .nil]

/-! ## The limits -/

/-- The largest number of actions of the user is equal. -/
theorem activations_alike (same : m.Alike r n) : m.activations = n.activations := by
  have go {m n : Machine σ μ ε ρ lim} (same : ∀ o : Owner, m.state.windows[o]?.map (·.host.route.activation.size) =
      n.state.windows[o]?.map (·.host.route.activation.size)) : m.activations ≤ n.activations := by
    refine (m.activations_max _).mpr fun o v left => ?_
    have at_ := same o
    rw [left] at at_
    obtain ⟨w,right,eq⟩ := Option.map_eq_some_iff.mp at_.symm
    dsimp only at eq
    rw [← eq]
    exact (n.activations_max _).mp (Nat.le_refl _) o w right
  have each := same.window (·.host.route.activation.size) fun v w alike => alike.host.route.part (·.activation.size)
  exact Nat.le_antisymm (go each) (go fun o => (each o).symm)

/-- So is the largest total of a list of subscriptions. -/
theorem subscribed_alike (same : m.Alike r n) : m.subscribed = n.subscribed := by
  have go {m n : Machine σ μ ε ρ lim} (all : m.state.subscriptions = n.state.subscriptions)
      (same : ∀ o : Owner, m.state.windows[o]?.map (·.subscriptions) = n.state.windows[o]?.map (·.subscriptions)) :
      m.subscribed ≤ n.subscribed := by
    have top := (n.subscribed_max _).mp (Nat.le_refl _)
    refine (m.subscribed_max _).mpr ⟨by rw [all]; exact top.1,fun o v left => ?_⟩
    have at_ := same o
    rw [left] at at_
    obtain ⟨w,right,eq⟩ := Option.map_eq_some_iff.mp at_.symm
    dsimp only at eq
    rw [← eq]
    exact top.2 o w right
  have all : m.state.subscriptions = n.state.subscriptions := same.part (·.state.subscriptions)
  have each := same.window (·.subscriptions) fun v w alike => alike.part (·.subscriptions)
  exact Nat.le_antisymm (go all each) (go all.symm fun o => (each o).symm)

/-- And the number of messages without a place. -/
theorem unread_alike (same : m.Alike r n) : m.unread = n.unread := by
  have := congrArg (fun xs => (xs.map Prod.snd).sum) same.todo
  rw [m.unread_eq,n.unread_eq]
  simpa [Function.comp_def] using this

/-- The number of commands that wait, and the bytes of their texts. -/
theorem weight_alike (same : m.Alike r n) : m.weight.val = n.weight.val := same.part (·.weight.val)

/-- **`Machine.permit`**: both turns are admitted, or both are refused with the same error and the same number in it. -/
theorem Machine.permit_alike (same : m.Alike r n) (out : a.Alike r b) : m.permit a = n.permit b := by
  have records : a.records = b.records := by rw [out.rest]
  have exit : a.exit = b.exit := by rw [out.rest]
  unfold Machine.permit Machine.allow
  rw [records,exit,weight_alike same,activations_alike same,unread_alike same,subscribed_alike same]

/-! ## The last steps -/

/-- The wake-up and the end, as `Windows.finish` reports them. That one is private, and this is equal to it by definition. -/
def finished (portion : Machine σ μ ε ρ lim × Output μ ε) : Machine σ μ ε ρ lim × Output μ ε :=
  let (m,out) := portion
  let done := m.state.stopping && !m.busy && m.pending.isEmpty && m.state.roster.order.isEmpty
  (m,{out with plan := plan m,exit := if done then some 0 else none})

/-- The shapes of the pointer, as `Windows.point` reports them. -/
def shaped (portion : Machine σ μ ε ρ lim × Output μ ε) : Machine σ μ ε ρ lim × Output μ ε :=
  let (m,out) := portion
  let now := m.state.roster.owners.map fun o => (o,m.pointer o)
  ({m with pointed := now.filter (·.2 != .arrow)},{out with pointers := now.filter fun x => x.2 != m.told x.1})

/-- The requests for a paste, as `Windows.ask` hands them over. -/
def asking (portion : Machine σ μ ε ρ lim × Output μ ε) : Machine σ μ ε ρ lim × Output μ ε :=
  let (m,out) := portion
  if m.pastes.isEmpty || m.busy then (m,out) else
  let live := m.pastes.filter (m.state.roster.live ·.1)
  if !m.waiting.isEmpty then ({m with pastes := live},out) else
  if m.serializeClipboard then
    match m.clipboard,live with
    | none,(o,ticket) :: rest => ({m with clipboard := some (o,.paste ticket),pastes := rest},out)
    | _,_ => ({m with pastes := live},out)
  else ({m with pastes := []},
    {out with records := out.records ++ (live.map fun x => (x.1,.paste x.2)).toArray})

/-- What follows the publication in a turn. A restricted profile may refuse the paste, and cleans the report. -/
def closing (profile : Option Restricted.Profile) (portion : Machine σ μ ε ρ lim × Output μ ε) (waits : Bool) :
    Machine σ μ ε ρ lim × Output μ ε :=
  let last := if waits then finished portion else shaped (finished portion)
  match profile with
  | none => asking last
  | some cfg =>
    let (next,out) := Restricted.checkedAsk cfg.policy last.1 last.2
    (next,Restricted.release cfg out)

-- A copy of the private `advanceWith` of `App/Windows.lean`, equal to it by definition.
private def advancing (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (portion : Machine σ μ ε ρ lim × Output μ ε) : Machine σ μ ε ρ lim × Output μ ε :=
  let (m,out) := portion
  if m.busy then finished (m,out) else
  let (m,out) := History.flushCommands profile m out
  let (m,out) := History.publication profile mode p m out
  let (m,out) := finished (m,out)
  shaped (m,out)

/-- **A turn after its input** is the commands with the publication, and then these last steps. -/
theorem History.afterStage_closing (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (portion : Machine σ μ ε ρ lim × Output μ ε) :
    History.afterStage profile mode p portion = closing profile (History.beforeOutput profile mode p portion) portion.1.busy := by
  have whole : History.afterStage profile mode p portion = (match profile with
      | none => asking (advancing profile mode p portion)
      | some cfg =>
        let (next,out) := Restricted.checkedAsk cfg.policy (advancing profile mode p portion).1 (advancing profile mode p portion).2
        (next,Restricted.release cfg out)) := by cases profile <;> rfl
  have last : advancing profile mode p portion = if portion.1.busy then finished (History.beforeOutput profile mode p portion)
      else shaped (finished (History.beforeOutput profile mode p portion)) := by
    unfold advancing History.beforeOutput
    dsimp only
    split <;> rfl
  rw [whole,last]
  rfl

/-! ## The last steps of two machines -/

/-- Another shape of the pointer, request in the slot, or paste that waits, the same in both. -/
theorem Machine.Alike.close (same : m.Alike r n) (pointed : List (Owner × PointerShape))
    (clipboard : Option (Owner × Commands.Receipt μ ε)) (pastes : List (Owner × Nat)) :
    ({m with pointed,clipboard,pastes} : Machine σ μ ε ρ lim).Alike r {n with pointed,clipboard,pastes} where
  windows := same.windows
  size := same.size
  global := same.global
  todo := same.todo
  rest declared := congrArg (fun u : Machine Unit μ ε ρ lim => {u with pointed,clipboard,pastes}) (same.rest declared)

/-- **The same was done to both machines**: nothing but the shapes of the pointer, the slot for the clipboard and the pastes that wait
is new, and that is the same in both. So whatever else two machines have in common, they still have it. -/
structure Closed (r : μ → μ → Prop) (m n : Machine σ μ ε ρ lim) (x y : Machine σ μ ε ρ lim × Output μ ε) : Prop where
  machines : ∃ pointed clipboard pastes, x.1 = {m with pointed,clipboard,pastes} ∧ y.1 = {n with pointed,clipboard,pastes}
  outputs : x.2.Alike r y.2

/-- What looks at no message of the report changes both in the same way. -/
theorem Output.Alike.map (same : a.Alike r b) (f : Output μ ε → Output μ ε)
    (blind : ∀ (o : Output μ ε) processed events, f {o with processed,events} = {f o with processed,events}) :
    (f a).Alike r (f b) := by
  have own (o : Output μ ε) : (f o).processed = o.processed ∧ (f o).events = o.events := by
    have := blind o o.processed o.events
    exact ⟨congrArg (·.processed) this,congrArg (·.events) this⟩
  refine ⟨by rw [(own a).1,(own b).1]; exact same.processed,?_⟩
  rw [(own a).1,(own a).2,← blind]
  exact congrArg f same.rest

theorem Closed.trans {x y z w : Machine σ μ ε ρ lim × Output μ ε} (first : Closed r m n x y) (next : Closed r x.1 y.1 z w) :
    Closed r m n z w := by
  obtain ⟨_,_,_,left,right⟩ := first.machines
  obtain ⟨p,c,q,left',right'⟩ := next.machines
  rw [left] at left'
  rw [right] at right'
  exact ⟨⟨p,c,q,left',right'⟩,next.outputs⟩

theorem Closed.alike {x y : Machine σ μ ε ρ lim × Output μ ε} (same : m.Alike r n) (closed : Closed r m n x y) : x.1.Alike r y.1 := by
  obtain ⟨_,_,_,left,right⟩ := closed.machines
  rw [left,right]
  exact same.close ..

/-- **`Windows.finish`**: the same next wake-up, and the same end of the program. -/
theorem finished_alike (same : m.Alike r n) (out : a.Alike r b) : Closed r m n (finished (m,a)) (finished (n,b)) := by
  have done : (m.state.stopping && !m.busy && m.pending.isEmpty && m.state.roster.order.isEmpty) =
      (n.state.stopping && !n.busy && n.pending.isEmpty && n.state.roster.order.isEmpty) := by
    rw [same.busy,same.roster,show m.state.stopping = n.state.stopping from same.part (·.state.stopping),
      show m.pending = n.pending from same.part (·.pending)]
  have pointed : m.pointed = n.pointed := same.part (·.pointed)
  have clipboard : m.clipboard = n.clipboard := same.part (·.clipboard)
  have pastes : m.pastes = n.pastes := same.part (·.pastes)
  refine ⟨⟨m.pointed,m.clipboard,m.pastes,rfl,by rw [pointed,clipboard,pastes]; rfl⟩,?_⟩
  unfold finished
  dsimp only
  rw [done,plan_alike same]
  exact out.map (fun o => {o with plan := _,exit := _}) fun _ _ _ => rfl

/-- **`Windows.point`**: the same shapes of the pointer, if each window asks for the same shape. -/
theorem shaped_alike (same : m.Alike r n) (out : a.Alike r b) (pointer : ∀ o, m.pointer o = n.pointer o) :
    Closed r m n (shaped (m,a)) (shaped (n,b)) := by
  have now : (m.state.roster.owners.map fun o => (o,m.pointer o)) = n.state.roster.owners.map fun o => (o,n.pointer o) := by
    rw [same.roster]
    exact List.map_congr_left fun o _ => by rw [pointer]
  have told : m.told = n.told := by
    funext o
    unfold Machine.told
    rw [show m.pointed = n.pointed from same.part (·.pointed)]
  have clipboard : m.clipboard = n.clipboard := same.part (·.clipboard)
  have pastes : m.pastes = n.pastes := same.part (·.pastes)
  unfold shaped
  dsimp only
  rw [now,told]
  exact ⟨⟨_,m.clipboard,m.pastes,rfl,by rw [clipboard,pastes]⟩,
    out.map (fun o => {o with pointers := _}) fun _ _ _ => rfl⟩

/-- **`Windows.ask`**: the same requests for a paste. The number of a request is in both runs the same, because the router counts
them and not the characters. -/
theorem asking_alike (same : m.Alike r n) (out : a.Alike r b) : Closed r m n (asking (m,a)) (asking (n,b)) := by
  have pointed : m.pointed = n.pointed := same.part (·.pointed)
  have clipboard : m.clipboard = n.clipboard := same.part (·.clipboard)
  have pastes : m.pastes = n.pastes := same.part (·.pastes)
  have waiting : m.waiting = n.waiting := same.part (·.waiting)
  have serialize : m.serializeClipboard = n.serializeClipboard := same.part (·.serializeClipboard)
  unfold asking
  dsimp only
  rw [pastes,same.busy,same.roster,waiting,serialize,clipboard]
  split
  · exact ⟨⟨m.pointed,m.clipboard,m.pastes,rfl,by rw [pointed,clipboard,pastes]⟩,out⟩
  split
  · exact ⟨⟨m.pointed,n.clipboard,_,by rw [← serialize],by rw [pointed]⟩,out⟩
  split
  · split
    · exact ⟨⟨m.pointed,_,_,by rw [← serialize],by rw [pointed]⟩,out⟩
    · exact ⟨⟨m.pointed,n.clipboard,_,by rw [← serialize],by rw [pointed]⟩,out⟩
  · exact ⟨⟨m.pointed,n.clipboard,_,by rw [← serialize],by rw [pointed]⟩,
      out.map (fun o => {o with records := o.records ++ _}) fun _ _ _ => rfl⟩

/-- **`Restricted.checkedAsk`**: a profile without this right refuses the same requests. -/
theorem checkedAsk_alike (policy : Capability.Policy) (same : m.Alike r n) (out : a.Alike r b) :
    Closed r m n (Restricted.checkedAsk policy m a) (Restricted.checkedAsk policy n b) := by
  have pointed : m.pointed = n.pointed := same.part (·.pointed)
  have clipboard : m.clipboard = n.clipboard := same.part (·.clipboard)
  have pastes : m.pastes = n.pastes := same.part (·.pastes)
  have waiting : m.waiting = n.waiting := same.part (·.waiting)
  unfold Restricted.checkedAsk
  split
  · exact asking_alike same out
  · rw [pastes,same.busy,same.roster,waiting]
    split
    · exact ⟨⟨m.pointed,m.clipboard,m.pastes,rfl,by rw [pointed,clipboard,pastes]⟩,out⟩
    dsimp only
    split
    · exact ⟨⟨m.pointed,m.clipboard,_,rfl,by rw [pointed,clipboard]⟩,out⟩
    · refine ⟨⟨m.pointed,m.clipboard,_,rfl,by rw [pointed,clipboard]⟩,out.map (fun o => List.foldl _ o _) fun o p e => ?_⟩
      generalize List.filter _ _ = xs
      induction xs generalizing o with
      | nil => rfl
      | cons x xs ih =>
        rw [List.foldl_cons,List.foldl_cons]
        refine Eq.trans ?_ (ih _)
        rfl

/-- **The last steps of a turn**: both machines change in the same way, and both reports are alike. The shape of the pointer in each
window is asked for only if the turn ends here. -/
theorem closing_alike (profile : Option Restricted.Profile) (waits : Bool) (same : m.Alike r n) (out : a.Alike r b)
    (pointer : waits = false → ∀ o, m.pointer o = n.pointer o) :
    Closed r m n (closing profile (m,a) waits) (closing profile (n,b) waits) := by
  have first := finished_alike same out
  have last : Closed r m n (if waits then finished (m,a) else shaped (finished (m,a)))
      (if waits then finished (n,b) else shaped (finished (n,b))) := by
    cases waits with
    | true => exact first
    | false => exact first.trans (shaped_alike same first.outputs (pointer rfl))
  unfold closing
  dsimp only
  generalize (if waits then finished (m,a) else shaped (finished (m,a))) = x at last
  generalize (if waits then finished (n,b) else shaped (finished (n,b))) = y at last
  cases profile with
  | none => exact last.trans (asking_alike (last.alike same) last.outputs)
  | some cfg =>
    have asked := last.trans (checkedAsk_alike cfg.policy (last.alike same) last.outputs)
    exact ⟨asked.machines,asked.outputs.map (Restricted.release cfg) fun _ _ _ => rfl⟩

end Windows
end LeanGtk
