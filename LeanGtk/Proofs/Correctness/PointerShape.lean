import LeanGtk.Spec.Correctness.PointerShape

/-! # Proofs of `LeanGtk.Spec.Correctness.PointerShape`

The walk along a path is in `Event/Pointing.lean`, the owner of a grab in `App/Route.lean`, and the
reports of a set of windows in `App/Windows.lean`. -/

namespace LeanGtk.Proofs

open LeanGtk.Runtime

variable {σ μ ε ρ : Type} {lim : Limits}

private theorem able_iff (t : LaidOut μ lim) (h : Pointing.able t = true) :
    t.style.hidden = false ∧ t.style.disabled = false ∧ t.source.props.hidden = false ∧
      t.source.props.disabled = false ∧ t.source.props.opacity ≠ 0 := by
  simpa [Pointing.able,and_assoc] using h

-- A view around a target is itself a target of the same tree.
private theorem route_up {root node : LaidOut μ lim} {as : List (LaidOut μ lim)}
    (r : HitTarget.Route root node as) :
    ∀ t ∈ node :: as, ∃ n : HitTarget μ lim, n.node = t ∧ HitTarget.Route root n.node n.ancestors := by
  induction r with
  | self => intro t mem; cases List.mem_singleton.mp mem; exact ⟨⟨root,[]⟩,rfl,.self⟩
  | @child a b as up mem ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨⟨t,a :: as⟩,rfl,.child up mem⟩
    · exact ih t ht

private theorem first {α β : Type} (f : α → Option β) (inner outer : List α) (a : α) (b : β)
    (none : ∀ i ∈ inner, f i = none) (some : f a = some b) :
    (inner ++ a :: outer).findSome? f = Option.some b := by
  rw [List.findSome?_append,List.findSome?_eq_none_iff.mpr none,Option.none_or,List.findSome?_cons,some]

private theorem free (s : State σ μ lim) (root : LaidOut μ lim) (p : Point) (live : s.closed = false)
    (idle : s.host.route.grab = none) (shown : s.host.route.root = some root)
    (there : s.host.route.pointer = some p) :
    s.pointer = if s.host.route.stream.inside then
      (Pointing.over s.cfg.host.routing.accept root p).getD .arrow else .arrow := by
  simp [State.pointer,live,Route.shape,idle,shown,there]

theorem pointer_shape_source : Spec.pointer_shape_source := by
  intro σ μ lim s anchored
  cases live : s.closed with
  | true => exact .inl (by simp [State.pointer,live])
  | false =>
  cases held : s.host.route.grab with
  | some h =>
    have eq : s.pointer = (Pointing.held h.recipient.target
        (s.host.route.pointer.getD s.host.route.stream.last)).getD .arrow := by
      simp [State.pointer,live,Route.shape,held]
    cases ans : Pointing.held h.recipient.target
        (s.host.route.pointer.getD s.host.route.stream.last) with
    | none => rw [ans] at eq; exact .inl eq
    | some x =>
      rw [ans] at eq
      obtain ⟨root,shown,route⟩ := anchored h held
      obtain ⟨t,mem,able,asked⟩ := Pointing.held_source _ _ _ ans
      obtain ⟨n,rfl,up⟩ := route_up route t mem
      obtain ⟨a,b,c,d,e⟩ := able_iff _ able
      exact .inr ⟨rfl,root,shown,n,_,up,by rw [eq]; exact asked,a,b,c,d,e,rfl,mem⟩
  | none =>
    cases shown : s.host.route.root with
    | none => exact .inl (by simp [State.pointer,live,Route.shape,held,shown])
    | some root =>
    cases there : s.host.route.pointer with
    | none => exact .inl (by simp [State.pointer,live,Route.shape,held,shown,there])
    | some p =>
      have eq := free s root p live held shown there
      cases inside : s.host.route.stream.inside with
      | false => exact .inl (by simpa [inside] using eq)
      | true =>
        cases ans : Pointing.over s.cfg.host.routing.accept root p with
        | none => exact .inl (by simpa [inside,ans] using eq)
        | some x =>
          simp only [inside,ans,↓reduceIte,Option.getD_some] at eq
          obtain ⟨n,route,ok,able,asked⟩ := Pointing.over_source _ _ _ _ ans
          obtain ⟨a,b,c,d,e⟩ := able_iff _ able
          exact .inr ⟨rfl,root,rfl,n,p,route,by rw [eq]; exact asked,a,b,c,d,e,rfl,rfl,ok⟩

theorem pointer_shape_innermost : Spec.pointer_shape_innermost := by
  intro σ μ lim s root p front inner outer view x live idle shown there inside hit path none under asked
  rw [free s root p live idle shown there,inside]
  have hit : hitTest root p (Pointing.accept s.cfg.host.routing.accept) = some front := hit
  simp only [Pointing.over,hit,Option.bind_some,path,↓reduceIte]
  rw [first _ inner outer view x (fun i mem => by split <;> simp_all) (by simp [under,asked])]
  rfl

theorem pointer_shape_grab : Spec.pointer_shape_grab := by
  intro σ μ lim s h inner outer view x p live held path none able asked
  have eq : s.pointer = (Pointing.held h.recipient.target p).getD .arrow := by
    simp [State.pointer,live,Route.shape,held,p]
  rw [eq,Pointing.held,path,
    first _ inner outer view x (fun i mem => by split <;> simp_all) (by simp [able,asked])]
  rfl

theorem pointer_shape_arrow : Spec.pointer_shape_arrow := by
  intro σ μ lim s
  refine ⟨fun h => by simp [State.pointer,h],fun idle => ⟨?_,?_⟩⟩
  · intro h
    simp only [State.pointer,Route.shape,idle]
    split
    · rfl
    · split
      · rename_i shown there
        simp_all
      · rfl
  · intro root p shown there front
    cases live : s.closed with
    | true => simp [State.pointer,live]
    | false =>
    have silent (h : ∀ n, front = some n → ∀ t ∈ n.node :: n.ancestors, t.frame.contains p →
        Pointing.ask t p = none) : s.pointer = .arrow := by
      rw [free s root p live idle shown there]
      have over : Pointing.over s.cfg.host.routing.accept root p = none := by
        unfold Pointing.over
        change front.bind _ = none
        cases hit : front with
        | none => rfl
        | some n =>
          refine List.findSome?_eq_none_iff.mpr fun t mem => ?_
          split
          · exact h n hit t mem (by assumption)
          · rfl
      rw [over]
      split <;> rfl
    refine ⟨silent,fun chrome content bars eq strip => silent fun n hit => ?_⟩
    have : front = none := by
      subst eq
      exact guardRoot_strip chrome content bars p _ strip
    rw [this] at hit
    cases hit

theorem pointer_shape_fresh : Spec.pointer_shape_fresh := by
  intro μ lim mode
  have step {σ ε ρ : Type} (p : Program σ μ ε ρ) (s : State σ μ lim) (e : HostInput μ ρ)
      (commands : List (Cmd μ ε)) (h : (stepWith mode p s e commands).2.published = true ∨
        s.host.route.Anchored) : (stepWith mode p s e commands).1.host.route.Anchored :=
    publish_anchored mode p (receiveInput p s e) (update mode p s (receiveInput p s e) commands e)
      (h.imp id (update_anchored mode p s commands e .grid))
  refine ⟨fun σ ε ρ p s e commands drive => ⟨update_anchored mode p s commands e drive,step p s e commands⟩,
    fun σ ε ρ p cfg => step p _ .pump _ (.inr fun _ held => by cases held),
    fun s w subs => publishWindow_anchored mode s w subs⟩

private theorem step_once (mode : Mode μ) (p : Program σ μ ε ρ) (s : State σ μ lim)
    (e : HostInput μ ρ) (commands : List (Cmd μ ε)) :
    let r := stepWith mode p s e commands
    r.1.pointed = r.1.pointer ∧
    r.2.pointer = if r.1.closed || r.1.pointer == s.pointed then none else some r.1.pointer := by
  have same : (publish mode p (receiveInput p s e)
      (update mode p s (receiveInput p s e) commands e)).state.pointed = s.pointed :=
    (publish_pointed ..).trans (update_pointed ..)
  refine ⟨rfl,?_⟩
  rw [← same]
  rfl

theorem pointer_shape_once : Spec.pointer_shape_once :=
  ⟨fun _ _ _ _ _ mode p s e commands => step_once mode p s e commands,
    fun _ _ _ _ _ mode p _ => step_once mode p _ .pump _,
    fun _ _ _ _ _ mode p m => Windows.resume_pointers mode p m⟩

private theorem anywhere_none (t : LaidOut μ lim) (as : List (LaidOut μ lim))
    (h : ∀ n ∈ HitTarget.paintOrder t as, n.node.source.props.pointer = none) :
    Pointing.anywhere t = false := by
  rw [Pointing.anywhere]
  rw [HitTarget.paintOrder] at h
  simp only [Bool.or_eq_false_iff,Array.any_eq_false']
  have own : t.source.props.pointer = none := h ⟨t,as⟩ List.mem_cons_self
  refine ⟨by simp [Pointing.names,own],fun c mem => ?_⟩
  rw [Bool.not_eq_true]
  exact anywhere_none c.val (t :: as) fun n hn => h n
    (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,Array.mem_toList_iff.mpr mem,hn⟩))
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

theorem pointer_shape_plain : Spec.pointer_shape_plain := by
  intro σ μ lim silent
  have arrow (s : State σ μ lim) (h : silent s) : s.pointer = .arrow := by
    unfold State.pointer
    split
    · rfl
    · exact Route.shape_silent _ _ h.1 fun root shown => anywhere_none root [] (h.2 root shown)
  refine ⟨arrow,?_⟩
  intro ε ρ mode p s e commands r quiet before
  rw [(step_once mode p s e commands).2,arrow _ quiet,before]
  simp

theorem pointer_shape_passive : Spec.pointer_shape_passive := fun _ _ _ => ⟨rfl,rfl⟩

theorem pointer_shape_fast : Spec.pointer_shape_fast := fun _ _ _ accept s => Route.shapeFast_eq accept s

end LeanGtk.Proofs
