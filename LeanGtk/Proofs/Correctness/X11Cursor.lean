import LeanGtk.Spec.Correctness.X11Cursor

/-! # Proofs for the mouse pointer on X11 (Plan.md §3.4, §4.10 B-3 to B-5) -/

namespace LeanGtk.Proofs
open X11 X11.Pointer
open WindowRoster (Owner)
open Cursor (Shape)

private theorem lookup_cons {β : Type} (xs : List (Shape × β)) (k b : Shape) (v : β) :
    List.lookup b ((k,v) :: xs) = if b = k then some v else xs.lookup b := by
  rw [List.lookup_cons]
  by_cases h : b = k
  · simp [h]
  · have : (b == k) = false := by simpa using h
    simp [this,h]

private theorem lookup_filter {β : Type} (xs : List (Shape × β)) (a b : Shape) :
    (xs.filter (·.1 != a)).lookup b = if b = a then none else xs.lookup b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    by_cases h : k = a
    · have : (k != a) = false := by simpa using h
      rw [List.filter_cons,ite_eq_right (by simp [this]),ih,lookup_cons]
      by_cases g : b = a
      · simp [g]
      · simp [g,h]
    · have : (k != a) = true := by simpa using h
      rw [List.filter_cons,ite_eq_left this,lookup_cons,lookup_cons,ih]
      by_cases g : b = k
      · subst g; simp [h]
      · simp [g]

private theorem lookup_put (s : State) (x y : Shape) (c : Option Ids.Handle) :
    (s.put x c).cursors.lookup y = if y = x then some c else s.cursors.lookup y := by
  show List.lookup y ((x,c) :: s.cursors.filter (·.1 != x)) = _
  rw [lookup_cons,lookup_filter]
  by_cases h : y = x <;> simp [h]

/-- What `next` guarantees of its answer. -/
private def Justified (s : State) (live : Owner → Option Ids.Handle) : Request → Prop
  | .openFont => s.font = .unopened ∧ ∃ v ∈ s.views, v.want ≠ v.shown
  | .create x f => s.font = .opened f ∧ s.cursors.lookup x = none ∧ x ≠ .arrow
  | .install o w x c => live o = some w ∧ (∃ v ∈ s.views, v.owner = o ∧ v.want = x ∧ v.shown ≠ x) ∧
      ((x = .arrow ∧ c = none) ∨ x ≠ .arrow ∧ s.font ≠ .gone ∧ ∃ h, c = some h ∧ s.cursors.lookup x = some (some h))
  | .free x c => s.font ≠ .gone ∧ (x,some c) ∈ s.cursors
  | .closeFont f => s.font = .opened f ∧ ∀ c ∈ s.cursors, c.2 = none

private theorem release_justified {s : State} {live : Owner → Option Ids.Handle} {r : Request}
    (ok : s.release = some r) : Justified s live r := by
  unfold State.release at ok
  split at ok
  · cases ok
  rename_i alive
  split at ok
  · rename_i found
    cases ok
    obtain ⟨⟨x,c⟩,mem,eq⟩ := List.exists_of_findSome?_eq_some found
    cases c with
    | none => cases eq
    | some c => cases eq; exact ⟨alive,mem⟩
  · rename_i none
    split at ok
    · rename_i f eq
      cases ok
      refine ⟨eq,fun c mem => ?_⟩
      have := List.findSome?_eq_none_iff.mp none c mem
      simpa using this
    · cases ok

private theorem wish_justified {s : State} {live : Owner → Option Ids.Handle} {v : Pointer.View}
    {r : Request} (mem : v ∈ s.views) (ok : s.wish live v = some r) : Justified s live r := by
  simp only [State.wish,guard,bind,Option.bind,pure] at ok
  split at ok
  · cases ok
  rename_i passed
  have differs : v.want ≠ v.shown := by
    intro h
    simp [h] at passed
  split at ok
  · cases ok
  rename_i w alive
  split at ok
  · rename_i arrow
    have arrow : v.want = .arrow := by simpa using arrow
    cases ok
    exact ⟨alive,⟨v,mem,rfl,arrow,fun h => differs (arrow.trans h.symm)⟩,.inl ⟨rfl,rfl⟩⟩
  rename_i shape
  have shape : v.want ≠ .arrow := by simpa using shape
  split at ok
  · cases ok
  · cases ok
  · rename_i _ c found there
    cases ok
    exact ⟨alive,⟨v,mem,rfl,rfl,fun h => differs h.symm⟩,.inr ⟨shape,there,_,rfl,found⟩⟩
  · rename_i font _
    cases ok
    exact ⟨font,v,mem,differs⟩
  · rename_i font absent
    cases ok
    exact ⟨font,absent,shape⟩

private theorem next_justified {s : State} {ending : Bool} {live : Owner → Option Ids.Handle}
    {r : Request} (ok : s.next ending live = some r) : Justified s live r := by
  unfold State.next at ok
  split at ok
  · exact release_justified ok
  · obtain ⟨v,mem,eq⟩ := List.exists_of_findSome?_eq_some ok
    exact wish_justified mem eq

private theorem allowed {s : State} {r : Request} {c : Option Ids.Handle}
    (ok : s.Allows (.sent r c)) : (∃ live, Justified s live r) ∧ (r.creates → c.isSome) := by
  obtain ⟨⟨_,live,next⟩,made⟩ := ok
  exact ⟨⟨live,next_justified next⟩,made⟩

/- Shapes that cannot be had. -/

private theorem available_iff (s : State) (x : Shape) : s.available x = false ↔
    x ≠ .arrow ∧ (s.font = .gone ∨ s.cursors.lookup x = some none) := by
  unfold State.available
  by_cases a : x = .arrow <;> by_cases f : s.font = .gone <;> simp [a,f]

private theorem after_unavailable {s : State} {e : Step} (ok : s.Allows e) {x : Shape}
    (h : s.available x = false) : (s.after e).available x = false := by
  rw [available_iff] at h ⊢
  refine ⟨h.1,?_⟩
  cases e with
  | report o y =>
    simp only [State.after,State.point]
    repeat' split
    all_goals exact h.2
  | forget o => exact h.2
  | quiet => exact h.2
  | refused y reason =>
    cases y with
    | release => exact h.2
    | font =>
      simp only [State.after,State.refuse]
      split <;> simp_all
    | cursor y | window y =>
      simp only [State.after,State.refuse]
      split
      · exact h.2
      · rcases h.2 with f | c
        · exact .inl f
        · refine .inr ?_
          show (s.put y none).cursors.lookup x = _
          rw [lookup_put]
          split <;> simp_all
  | sent r c =>
    obtain ⟨⟨live,just⟩,made⟩ := allowed ok
    cases r with
    | openFont =>
      rcases h.2 with f | k
      · rw [just.1] at f; cases f
      · exact .inr k
    | create y f =>
      rcases h.2 with g | k
      · rw [just.1] at g; cases g
      · refine .inr ?_
        show (s.put y c).cursors.lookup x = _
        rw [lookup_put]
        split
        · rename_i eq
          rw [eq,just.2.1] at k; cases k
        · exact k
    | install o w y d => exact h.2
    | free y d =>
      rcases h.2 with g | k
      · exact absurd g just.1
      · refine .inr ?_
        show (s.put y none).cursors.lookup x = _
        rw [lookup_put]
        split <;> simp_all
    | closeFont f => exact .inl rfl

private theorem refused_shape (s : State) (reason : Error) (x : Shape) (h : x ≠ .arrow) :
    (s.refuse .font reason).available x = false ∧ (s.refuse (.cursor x) reason).available x = false ∧
      (s.refuse (.window x) reason).available x = false := by
  refine ⟨?_,?_,?_⟩ <;> rw [available_iff] <;> refine ⟨h,?_⟩ <;> simp only [State.refuse] <;> split
  · exact .inl (by assumption)
  · exact .inl rfl
  · simp_all
  · refine .inr ?_
    show (s.put x none).cursors.lookup x = _
    simp [lookup_put]
  · simp_all
  · refine .inr ?_
    show (s.put x none).cursors.lookup x = _
    simp [lookup_put]

private theorem requests_append (xs : List Step) (e : Step) :
    requests (xs ++ [e]) = requests xs ++ requests [e] := by simp [requests]

private theorem reports_append (xs : List Step) (e : Step) :
    reports (xs ++ [e]) = reports xs ++ reports [e] := by simp [reports]

private theorem run_unavailable {s t : State} {xs : List Step} {x : Shape} (run : Run s xs t)
    (h : s.available x = false) : t.available x = false ∧
      ∀ r ∈ requests xs, r.subject ≠ .cursor x ∧ r.subject ≠ .window x := by
  induction run with
  | refl => exact ⟨h,by simp [requests]⟩
  | step _ e ok ih =>
    obtain ⟨gone,none⟩ := ih
    refine ⟨after_unavailable ok gone,fun r mem => ?_⟩
    rw [requests_append,List.mem_append] at mem
    rcases mem with mem | mem
    · exact none r mem
    cases e with
    | sent q c =>
      obtain rfl : r = q := by simpa [requests] using mem
      obtain ⟨⟨live,just⟩,_⟩ := allowed ok
      rw [available_iff] at gone
      cases r with
      | openFont | free | closeFont => exact ⟨nofun,nofun⟩
      | create y f =>
        refine ⟨?_,nofun⟩
        intro eq
        cases eq
        rcases gone.2 with g | k
        · rw [just.1] at g; cases g
        · rw [just.2.1] at k; cases k
      | install o w y d =>
        refine ⟨nofun,?_⟩
        intro eq
        cases eq
        rcases just.2.2 with ⟨a,_⟩ | ⟨_,f,c,_,k⟩
        · exact gone.1 a
        · rcases gone.2 with g | g
          · exact f g
          · rw [k] at g; cases g
    | _ => simp [requests] at mem

private def opens (rs : List Request) : Nat := rs.countP (· matches .openFont)

private def makes (x : Shape) (rs : List Request) : Nat :=
  rs.countP (fun | .create y _ => y == x | _ => false)

private theorem opens_append (rs : List Request) (r : Request) :
    opens (rs ++ [r]) = opens rs + if r matches .openFont then 1 else 0 := by
  simp [opens,List.countP_append,List.countP_cons]

private theorem makes_append (x : Shape) (rs : List Request) (r : Request) :
    makes x (rs ++ [r]) = makes x rs + match r with
      | .create y _ => if y = x then 1 else 0
      | _ => 0 := by
  cases r <;> simp [makes,List.countP_append,List.countP_cons]

private def Once (rs : List Request) (t : State) : Prop :=
  (opens rs ≤ 1 ∧ (t.font = .unopened → opens rs = 0)) ∧
  ∀ x, makes x rs ≤ 1 ∧ (t.cursors.lookup x = none → makes x rs = 0)

private theorem Once.mono {rs : List Request} {t u : State} (h : Once rs t)
    (font : u.font = .unopened → t.font = .unopened)
    (cursors : ∀ x, u.cursors.lookup x = none → t.cursors.lookup x = none) : Once rs u :=
  ⟨⟨h.1.1,fun k => h.1.2 (font k)⟩,fun x => ⟨(h.2 x).1,fun k => (h.2 x).2 (cursors x k)⟩⟩

private theorem put_mono (t : State) (y : Shape) (c : Option Ids.Handle) (x : Shape)
    (h : (t.put y c).cursors.lookup x = none) : t.cursors.lookup x = none := by
  rw [lookup_put] at h
  split at h
  · cases h
  · exact h

/-- Resources are made once, because their entries stay. -/
theorem x11_cursor_once : Spec.x11_cursor_once := by
  intro xs t run
  suffices h : Once (requests xs) t from ⟨h.1.1,fun x => (h.2 x).1⟩
  induction run with
  | refl => exact ⟨⟨by simp [requests,opens],fun _ => rfl⟩,fun x => ⟨by simp [requests,makes],fun _ => rfl⟩⟩
  | step before e ok ih =>
    rename_i t xs
    have quiet : ∀ {e}, requests [e] = [] → requests (xs ++ [e]) = requests xs := by
      intro e h
      rw [requests_append,h,List.append_nil]
    cases e with
    | report o y =>
      rw [quiet rfl]
      refine ih.mono ?_ ?_ <;> simp only [State.after,State.point] <;> repeat' split
      all_goals simp
    | forget | quiet => rw [quiet rfl]; exact ih.mono id fun _ => id
    | refused y reason =>
      rw [quiet rfl]
      cases y with
      | release => exact ih.mono id fun _ => id
      | font =>
        simp only [State.after,State.refuse]
        split
        · exact ih
        · exact ih.mono nofun fun _ => id
      | cursor y | window y =>
        simp only [State.after,State.refuse]
        split
        · exact ih
        · exact ih.mono id (put_mono t y none)
    | sent r c =>
      obtain ⟨⟨live,just⟩,made⟩ := allowed ok
      have single : requests [Step.sent r c] = [r] := rfl
      rw [requests_append,single]
      cases r with
      | openFont =>
        have z := ih.1.2 just.1
        obtain ⟨h,rfl⟩ := Option.isSome_iff_exists.mp (made rfl)
        refine ⟨⟨by simp [opens_append,z],nofun⟩,fun x => ?_⟩
        rw [makes_append]
        exact ih.2 x
      | create y f =>
        refine ⟨?_,fun x => ?_⟩
        · rw [opens_append]; exact ih.1
        · rw [makes_append]
          by_cases eq : y = x
          · subst eq
            have z := (ih.2 y).2 just.2.1
            refine ⟨by simp [z],fun h => ?_⟩
            have h : (t.put y c).cursors.lookup y = none := h
            simp [lookup_put] at h
          · simp only [eq,↓reduceIte,Nat.add_zero]
            exact ⟨(ih.2 x).1,fun h => (ih.2 x).2 (put_mono t y c x h)⟩
      | install =>
        refine ⟨?_,fun x => ?_⟩
        · rw [opens_append]; exact ih.1
        · rw [makes_append]; exact ih.2 x
      | free y d =>
        refine ⟨?_,fun x => ?_⟩
        · rw [opens_append]; exact ih.1
        · rw [makes_append]; exact ⟨(ih.2 x).1,fun h => (ih.2 x).2 (put_mono t y none x h)⟩
      | closeFont =>
        refine ⟨⟨?_,nofun⟩,fun x => ?_⟩
        · rw [opens_append]; exact ih.1.1
        · rw [makes_append]; exact ih.2 x

/- The list of views is what the history says about each window. -/

private theorem report_append (o : Owner) (xs : List Step) (e : Step) :
    lastReport o (xs ++ [e]) = match e with
      | .report p y => if p = o then y else lastReport o xs
      | .forget p => if p = o then .arrow else lastReport o xs
      | _ => lastReport o xs := by
  simp only [lastReport,List.foldl_append,List.foldl_cons,List.foldl_nil]
  cases e <;> rfl

private theorem sent_append (o : Owner) (xs : List Step) (e : Step) :
    lastSent o (xs ++ [e]) = match e with
      | .sent (.install p _ y _) _ => if p = o then y else lastSent o xs
      | .forget p => if p = o then .arrow else lastSent o xs
      | _ => lastSent o xs := by
  simp only [lastSent,List.foldl_append,List.foldl_cons,List.foldl_nil]
  cases e with
  | sent r c => cases r <;> rfl
  | _ => rfl

private def Known (xs : List Step) (t : State) : Prop :=
  (∀ v ∈ t.views, v.want = lastReport v.owner xs ∧ v.shown = lastSent v.owner xs) ∧
  ∀ o, (∀ v ∈ t.views, v.owner ≠ o) → lastReport o xs = .arrow ∧ lastSent o xs = .arrow

private theorem views_refuse (t : State) (x : Subject) (reason : Error) :
    (t.refuse x reason).views = t.views := by
  cases x <;> simp only [State.refuse] <;> (try split) <;> rfl

private theorem known {xs : List Step} {t : State} (run : Run {} xs t) : Known xs t := by
  induction run with
  | refl => exact ⟨nofun,fun _ _ => ⟨rfl,rfl⟩⟩
  | step before e ok ih =>
    rename_i t xs
    obtain ⟨listed,others⟩ := ih
    have same : ∀ (u : State) (e : Step), u.views = t.views →
        (∀ o, lastReport o (xs ++ [e]) = lastReport o xs) →
        (∀ o, lastSent o (xs ++ [e]) = lastSent o xs) → Known (xs ++ [e]) u := by
      intro u e v r s
      unfold Known
      simp only [v,r,s]
      exact ⟨listed,others⟩
    cases e with
    | quiet => exact same _ _ rfl (fun o => report_append o xs _) fun o => sent_append o xs _
    | refused x reason =>
      exact same _ _ (views_refuse t x reason) (fun o => report_append o xs _) fun o => sent_append o xs _
    | forget p =>
      unfold Known
      simp only [report_append,sent_append]
      refine ⟨fun v mem => ?_,fun o none => ?_⟩
      · obtain ⟨mem,ne⟩ := List.mem_filter.mp mem
        have ne : p ≠ v.owner := by simpa using fun h : p = v.owner => (by simp [h] at ne)
        simpa [ne] using listed v mem
      · by_cases eq : p = o
        · simp [eq]
        · simp only [eq,↓reduceIte]
          refine others o fun v mem h => ?_
          exact none v (List.mem_filter.mpr ⟨mem,by simpa [h] using fun h => eq h.symm⟩) h
    | report p y =>
      unfold Known
      simp only [report_append,sent_append,State.after,State.point]
      split
      · rename_i there
        refine ⟨fun v mem => ?_,fun o none => ?_⟩
        · obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mem
          have := listed u mu
          by_cases eq : u.owner = p
          · simpa [eq] using eq ▸ this.2
          · have ne : p ≠ u.owner := fun h => eq h.symm
            simpa [eq,ne] using this
        · have absent : ∀ v ∈ t.views, v.owner ≠ o := by
            intro v mem h
            refine none _ (List.mem_map.mpr ⟨v,mem,rfl⟩) ?_
            split <;> exact h
          have ne : p ≠ o := by
            rintro rfl
            obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp there
            exact absent v mem (by simpa using eq)
          simpa [ne] using others o absent
      · rename_i absent
        have absent : ∀ v ∈ t.views, v.owner ≠ p := by
          intro v mem h
          exact absent (List.any_eq_true.mpr ⟨v,mem,by simpa using h⟩)
        have was := others p absent
        split
        · rename_i arrow
          have arrow : y = .arrow := by simpa using arrow
          refine ⟨fun v mem => ?_,fun o none => ?_⟩
          · have ne : p ≠ v.owner := fun h => absent v mem h.symm
            simpa [ne] using listed v mem
          · by_cases eq : p = o
            · subst eq; simp [arrow,was]
            · simpa [eq] using others o none
        · refine ⟨fun v mem => ?_,fun o none => ?_⟩
          · rcases List.mem_append.mp mem with mem | mem
            · have ne : p ≠ v.owner := fun h => absent v mem h.symm
              simpa [ne] using listed v mem
            · obtain rfl := List.mem_singleton.mp mem
              simp [was]
          · have ne : p ≠ o := none ⟨p,y,.arrow⟩ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
            simpa [ne] using others o fun v mem => none v (List.mem_append_left _ mem)
    | sent r c =>
      cases r with
      | install p w y d =>
        unfold Known
        simp only [report_append,sent_append,State.after,State.sent]
        refine ⟨fun v mem => ?_,fun o none => ?_⟩
        · obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mem
          have := listed u mu
          by_cases eq : u.owner = p
          · simpa [eq] using eq ▸ this.1
          · have ne : p ≠ u.owner := fun h => eq h.symm
            simpa [eq,ne] using this
        · have absent : ∀ v ∈ t.views, v.owner ≠ o := by
            intro v mem h
            refine none _ (List.mem_map.mpr ⟨v,mem,rfl⟩) ?_
            split <;> exact h
          obtain ⟨⟨live,just⟩,_⟩ := allowed ok
          obtain ⟨v,mem,own,_⟩ := just.2.1
          have ne : p ≠ o := own ▸ absent v mem
          simpa [ne] using others o absent
      | _ => exact same _ _ rfl (fun o => report_append o xs _) fun o => sent_append o xs _

/-- When nothing is wished, each view shows what it wants. -/
theorem x11_cursor_last : Spec.x11_cursor_last := by
  intro xs t run live quiet o mapped
  obtain ⟨listed,others⟩ := known run
  by_cases there : ∃ v ∈ t.views, v.owner = o
  · obtain ⟨v,mem,rfl⟩ := there
    obtain ⟨want,shown⟩ := listed v mem
    rw [← want,← shown,available_iff]
    by_cases eq : v.want = v.shown
    · exact .inl eq.symm
    refine .inr ?_
    have none := List.findSome?_eq_none_iff.mp (by simpa [State.next] using quiet) v mem
    obtain ⟨w,alive⟩ := Option.isSome_iff_exists.mp mapped
    simp only [State.wish,guard,bind,Option.bind,pure,bne_iff_ne,ne_eq,eq,not_false_eq_true,
      ↓reduceIte,alive] at none
    split at none
    · cases none
    rename_i shape
    refine ⟨by simpa using shape,?_⟩
    split at none <;> simp_all
  · have := others o fun v mem h => there ⟨v,mem,h⟩
    exact .inl (this.2.trans this.1.symm)

/- Which history made what is held now. -/

private def Holds (t : State) (h : Ids.Handle) : Request → Prop
  | .openFont => t.font = .opened h
  | .create x _ => t.font ≠ .gone ∧ (x,some h) ∈ t.cursors
  | _ => False

private structure Traced (xs : List Step) (t : State) : Prop where
  keys : (t.cursors.map Prod.fst).Nodup
  /-- A cursor was made after the font was opened. -/
  font : t.font = .unopened → ∀ c ∈ t.cursors, c.2 = none
  origin : ∀ x h, (x,some h) ∈ t.cursors → ∃ f, Step.sent (.create x f) (some h) ∈ xs
  made : ∀ r h, Step.sent r (some h) ∈ xs → r.creates = true → Holds t h r ∨
    (∃ r' ∈ requests xs, r'.frees = some h) ∨ ∃ x reason, Step.refused x reason ∈ xs ∧ x.covers r

private theorem put_keys {s : State} (x : Shape) (c : Option Ids.Handle)
    (h : (s.cursors.map Prod.fst).Nodup) : ((s.put x c).cursors.map Prod.fst).Nodup := by
  simp only [State.put,List.map_cons,List.nodup_cons]
  refine ⟨?_,h.sublist (List.filter_sublist.map _)⟩
  simp

private theorem put_mem {s : State} {x y : Shape} {c d : Option Ids.Handle} :
    (y,d) ∈ (s.put x c).cursors ↔ (y = x ∧ d = c) ∨ (y ≠ x ∧ (y,d) ∈ s.cursors) := by
  simp [State.put,and_comm]

private theorem lookup_mem {xs : List (Shape × Option Ids.Handle)} {x : Shape}
    {c : Option Ids.Handle} (h : xs.lookup x = some c) : (x,c) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    obtain ⟨k,v⟩ := y
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      cases h
      have : x = k := by simpa using eq
      simp [this]
    · exact List.mem_cons_of_mem _ (ih h)

private theorem key_unique {xs : List (Shape × Option Ids.Handle)} (h : (xs.map Prod.fst).Nodup)
    {x : Shape} {c d : Option Ids.Handle} (a : (x,c) ∈ xs) (b : (x,d) ∈ xs) : c = d := by
  induction xs with
  | nil => cases a
  | cons y ys ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp a with rfl | a <;> rcases List.mem_cons.mp b with e | b
    · cases e; rfl
    · exact absurd (List.mem_map.mpr ⟨_,b,rfl⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨_,a,rfl⟩) (e ▸ h.1)
    · exact ih h.2 a b

private theorem absent_key {xs : List (Shape × Option Ids.Handle)} {x : Shape}
    (h : xs.lookup x = none) (c : Option Ids.Handle) : (x,c) ∉ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨k,v⟩ := y
    rw [List.lookup_cons] at h
    split at h
    · cases h
    · rename_i ne
      intro mem
      rcases List.mem_cons.mp mem with e | mem
      · cases e; simp at ne
      · exact ih h mem

private theorem traced {xs : List Step} {t : State} (run : Run {} xs t) : Traced xs t := by
  induction run with
  | refl => exact ⟨by simp,by simp,by simp,by simp⟩
  | step before e ok ih =>
    rename_i t xs
    obtain ⟨keys,font,origin,made⟩ := ih
    have later : ∀ {r h} (e : Step), ((∃ r' ∈ requests xs, r'.frees = some h) ∨
        ∃ x reason, Step.refused x reason ∈ xs ∧ x.covers r) →
        (∃ r' ∈ requests (xs ++ [e]), r'.frees = some h) ∨
        ∃ x reason, Step.refused x reason ∈ xs ++ [e] ∧ x.covers r := by
      intro r h e k
      rcases k with ⟨r',mem,eq⟩ | ⟨x,reason,mem,c⟩
      · exact .inl ⟨r',by rw [requests_append]; exact List.mem_append_left _ mem,eq⟩
      · exact .inr ⟨x,reason,List.mem_append_left _ mem,c⟩
    -- Events that neither make nor lose a resource.
    have same : ∀ (u : State) (e : Step), u.font = t.font → u.cursors = t.cursors →
        (∀ r h, e = .sent r (some h) → r.creates = false) → Traced (xs ++ [e]) u := by
      intro u e f c plain
      refine ⟨c ▸ keys,by rw [f,c]; exact font,?_,?_⟩
      · intro x h mem
        obtain ⟨g,was⟩ := origin x h (c ▸ mem)
        exact ⟨g,List.mem_append_left _ was⟩
      · intro r h mem creates
        rcases List.mem_append.mp mem with mem | mem
        · rcases made r h mem creates with held | k
          · refine .inl ?_
            cases r with
            | openFont | create => simpa only [Holds,f,c] using held
            | _ => cases creates
          · exact .inr (later e k)
        · have := plain r h (List.mem_singleton.mp mem).symm
          rw [this] at creates; cases creates
    cases e with
    | report o y =>
      have eq : (t.point o y).font = t.font ∧ (t.point o y).cursors = t.cursors := by
        simp only [State.point]; repeat' split
        all_goals exact ⟨rfl,rfl⟩
      exact same _ _ eq.1 eq.2 (by rintro r h ⟨⟩)
    | forget | quiet => exact same _ _ rfl rfl (by rintro r h ⟨⟩)
    | refused x reason =>
      -- The entry of a refused shape is lost, and the refusal is in the history.
      have drop : ∀ y, (x = .cursor y ∨ x = .window y) →
          Traced (xs ++ [.refused x reason]) {t.put y none with refused := t.refused ++ [reason]} := by
        intro y which
        refine ⟨put_keys (s := t) y none keys,?_,?_,?_⟩
        · intro f c mem
          obtain ⟨k,d⟩ := c
          rcases (put_mem (s := t)).mp mem with ⟨_,h⟩ | ⟨_,h⟩
          · exact h
          · exact font f _ h
        · intro z h mem
          rcases (put_mem (s := t)).mp mem with ⟨_,h⟩ | ⟨_,h⟩
          · cases h
          · obtain ⟨f,was⟩ := origin z _ h
            exact ⟨f,List.mem_append_left _ was⟩
        · intro r h mem creates
          have mem : Step.sent r (some h) ∈ xs := by simpa using mem
          rcases made r h mem creates with held | k
          · cases r with
            | openFont => exact .inl held
            | create z f =>
              by_cases eq : z = y
              · refine .inr (.inr ⟨x,reason,by simp,?_⟩)
                rcases which with rfl | rfl <;> exact eq.symm
              · exact .inl ⟨held.1,(put_mem (s := t)).mpr (.inr ⟨eq,held.2⟩)⟩
            | _ => cases creates
          · exact .inr (later _ k)
      cases x with
      | release => exact same _ _ rfl rfl (by rintro r h ⟨⟩)
      | font =>
        simp only [State.after,State.refuse]
        split
        · exact same _ _ rfl rfl (by rintro r h ⟨⟩)
        · refine ⟨keys,nofun,?_,?_⟩
          · intro z h mem
            obtain ⟨f,was⟩ := origin z h mem
            exact ⟨f,List.mem_append_left _ was⟩
          · intro r h _ _
            exact .inr (.inr ⟨.font,reason,by simp,trivial⟩)
      | cursor y =>
        simp only [State.after,State.refuse]
        split
        · exact same _ _ rfl rfl (by rintro r h ⟨⟩)
        · exact drop y (.inl rfl)
      | window y =>
        simp only [State.after,State.refuse]
        split
        · exact same _ _ rfl rfl (by rintro r h ⟨⟩)
        · exact drop y (.inr rfl)
    | sent q c =>
      obtain ⟨⟨live,just⟩,creates⟩ := allowed ok
      cases q with
      | install => exact same _ _ rfl rfl (by rintro r h ⟨⟩; rfl)
      | openFont =>
        obtain ⟨f,rfl⟩ := Option.isSome_iff_exists.mp (creates rfl)
        refine ⟨keys,nofun,?_,?_⟩
        · intro z h mem
          obtain ⟨g,was⟩ := origin z h mem
          exact ⟨g,List.mem_append_left _ was⟩
        · intro r h mem made'
          rcases List.mem_append.mp mem with mem | mem
          · rcases made r h mem made' with held | k
            · cases r with
              | openFont => have e : t.font = _ := held; rw [just.1] at e; cases e
              | create z g => exact .inl ⟨nofun,held.2⟩
              | _ => cases made'
            · exact .inr (later _ k)
          · cases List.mem_singleton.mp mem
            exact .inl rfl
      | create y f =>
        obtain ⟨d,rfl⟩ := Option.isSome_iff_exists.mp (creates rfl)
        refine ⟨put_keys (s := t) y _ keys,?_,?_,?_⟩
        · intro g
          have g : t.font = .unopened := g
          rw [just.1] at g; cases g
        · intro z h mem
          rcases (put_mem (s := t)).mp mem with ⟨rfl,h⟩ | ⟨_,h⟩
          · cases h; exact ⟨f,by simp⟩
          · obtain ⟨g,was⟩ := origin z _ h
            exact ⟨g,List.mem_append_left _ was⟩
        · intro r h mem made'
          rcases List.mem_append.mp mem with mem | mem
          · rcases made r h mem made' with held | k
            · cases r with
              | openFont => exact .inl held
              | create z g =>
                have ne : z ≠ y := by
                  rintro rfl
                  exact absent_key just.2.1 _ held.2
                exact .inl ⟨held.1,(put_mem (s := t)).mpr (.inr ⟨ne,held.2⟩)⟩
              | _ => cases made'
            · exact .inr (later _ k)
          · cases List.mem_singleton.mp mem
            refine .inl ⟨?_,(put_mem (s := t)).mpr (.inl ⟨rfl,rfl⟩)⟩
            show t.font ≠ _
            rw [just.1]; nofun
      | free y d =>
        refine ⟨put_keys (s := t) y none keys,?_,?_,?_⟩
        · intro f c mem
          obtain ⟨k,e⟩ := c
          rcases (put_mem (s := t)).mp mem with ⟨_,h⟩ | ⟨_,h⟩
          · exact h
          · exact font f _ h
        · intro z h mem
          rcases (put_mem (s := t)).mp mem with ⟨_,h⟩ | ⟨_,h⟩
          · cases h
          · obtain ⟨g,was⟩ := origin z _ h
            exact ⟨g,List.mem_append_left _ was⟩
        · intro r h mem made'
          rcases List.mem_append.mp mem with mem | mem
          · rcases made r h mem made' with held | k
            · cases r with
              | openFont => exact .inl held
              | create z g =>
                by_cases eq : z = y
                · subst eq
                  cases key_unique keys held.2 just.2
                  exact .inr (.inl ⟨.free z d,by simp [requests],rfl⟩)
                · exact .inl ⟨held.1,(put_mem (s := t)).mpr (.inr ⟨eq,held.2⟩)⟩
              | _ => cases made'
            · exact .inr (later _ k)
          · cases List.mem_singleton.mp mem
            cases made'
      | closeFont f =>
        refine ⟨keys,nofun,?_,?_⟩
        · intro z h mem
          obtain ⟨g,was⟩ := origin z h mem
          exact ⟨g,List.mem_append_left _ was⟩
        · intro r h mem made'
          rcases List.mem_append.mp mem with mem | mem
          · rcases made r h mem made' with held | k
            · cases r with
              | openFont =>
                have e : t.font = _ := held
                rw [just.1] at e
                cases e
                exact .inr (.inl ⟨.closeFont f,by simp [requests],rfl⟩)
              | create z g => cases just.2 _ held.2
              | _ => cases made'
            · exact .inr (later _ k)
          · cases List.mem_singleton.mp mem
            cases made'

/-- An attribute follows from the wish of its window. -/
theorem x11_cursor_change : Spec.x11_cursor_change := by
  intro before after t o w shape cursor made run
  -- The state in which the request was sent.
  have cut : ∀ {s t : State} {zs : List Step}, Run s zs t → ∀ xs e ys, zs = xs ++ e :: ys →
      ∃ u, Run s xs u ∧ u.Allows e := by
    intro s t zs run
    induction run with
    | refl => intro xs e ys eq; simp at eq
    | step run e ok ih =>
      intro xs e' ys eq
      rcases List.eq_nil_or_concat ys with rfl | ⟨init,last,rfl⟩
      · obtain ⟨rfl,h⟩ := List.append_inj' eq rfl
        cases h
        exact ⟨_,run,ok⟩
      · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at eq
        exact ih _ _ _ (List.append_inj' eq rfl).1
  obtain ⟨u,past,ok⟩ := cut run _ _ _ rfl
  obtain ⟨⟨live,just⟩,_⟩ := allowed ok
  obtain ⟨v,mem,rfl,want,shown⟩ := just.2.1
  obtain ⟨a,b⟩ := (known past).1 v mem
  refine ⟨b ▸ shown,a ▸ want,?_⟩
  rcases just.2.2 with ⟨rfl,rfl⟩ | ⟨ne,_,h,rfl,found⟩
  · exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,nofun⟩
  · refine ⟨⟨nofun,fun h => absurd h ne⟩,fun k eq => ?_⟩
    cases eq
    exact (traced past).origin _ _ (lookup_mem found)

/-- Without a wish there is no request. -/
theorem x11_cursor_silent : Spec.x11_cursor_silent := by
  intro xs t run
  suffices h : (∀ r ∈ reports xs, r.2 = .arrow) → requests xs = [] ∧ t.views = [] ∧
      (∀ f, t.font ≠ .opened f) ∧ ∀ c ∈ t.cursors, c.2 = none from fun all => (h all).1
  induction run with
  | refl => exact fun _ => ⟨rfl,rfl,nofun,nofun⟩
  | step before e ok ih =>
    rename_i t xs
    intro all
    rw [reports_append] at all
    obtain ⟨none,views,font,cursors⟩ := ih fun r mem => all r (List.mem_append_left _ mem)
    rw [requests_append,none]
    cases e with
    | quiet => exact ⟨rfl,views,font,cursors⟩
    | forget o => exact ⟨rfl,by simp [State.after,State.forget,views],font,cursors⟩
    | report o y =>
      have : y = .arrow := all (o,y) (by simp [reports])
      have still : t.point o y = t := by simp [State.point,views,this]
      refine ⟨rfl,?_⟩
      simp only [State.after,still]
      exact ⟨views,font,cursors⟩
    | refused x reason =>
      refine ⟨rfl,(views_refuse t x reason).trans views,?_⟩
      cases x with
      | release => exact ⟨font,cursors⟩
      | font =>
        simp only [State.after,State.refuse]
        split
        · exact ⟨font,cursors⟩
        · exact ⟨nofun,cursors⟩
      | cursor y | window y =>
        simp only [State.after,State.refuse]
        split
        · exact ⟨font,cursors⟩
        · refine ⟨font,fun c mem => ?_⟩
          obtain ⟨k,d⟩ := c
          rcases (put_mem (s := t)).mp mem with ⟨_,h⟩ | ⟨_,h⟩
          · exact h
          · exact cursors _ h
    | sent r c =>
      obtain ⟨⟨live,just⟩,_⟩ := allowed ok
      cases r with
      | openFont => obtain ⟨_,v,mem,_⟩ := just; simp [views] at mem
      | create y f => exact absurd just.1 (font f)
      | install => obtain ⟨_,⟨v,mem,_⟩,_⟩ := just; simp [views] at mem
      | free y d => cases cursors _ just.2
      | closeFont f => exact absurd just.1 (font f)

/-- The end releases one resource after the other. -/
theorem x11_cursor_freed : Spec.x11_cursor_freed := by
  refine ⟨?_,fun s t ok => (Multi.State.finish_held ok).1,?_⟩
  · intro xs t run empty r h mem creates
    rcases (traced run).made r h mem creates with held | k
    · exfalso
      cases r with
      | openFont => have f : t.font = _ := held; simp [State.held,f] at empty
      | create x f =>
        have there : h ∈ t.held := by
          have mem : h ∈ t.cursors.filterMap Prod.snd := List.mem_filterMap.mpr ⟨_,held.2,rfl⟩
          unfold State.held
          split
          · exact absurd (by assumption) held.1
          · exact mem
          · exact List.mem_append_left _ mem
        rw [empty] at there; cases there
      | _ => cases creates
    · exact k
  · intro s live some
    have alive : s.font ≠ .gone := fun h => some (by simp [State.held,h])
    obtain ⟨r,next⟩ : ∃ r, s.next true live = Option.some r := by
      cases h : s.next true live with
      | some r => exact ⟨r,rfl⟩
      | none =>
        refine absurd ?_ some
        simp only [State.next,↓reduceIte,State.release] at h
        split at h
        · contradiction
        split at h
        · cases h
        rename_i nothing _ no
        have empty : s.cursors.filterMap Prod.snd = [] := by
          refine List.filterMap_eq_nil_iff.mpr fun c mem => ?_
          simpa using List.findSome?_eq_none_iff.mp nothing c mem
        cases f : s.font with
        | gone => exact absurd f alive
        | unopened => simp [State.held,f,empty]
        | opened g => exact absurd f (no g)
    have just : Justified s live r := by
      simp only [State.next,↓reduceIte] at next
      exact release_justified next
    have kind : ∀ {r}, s.release = Option.some r → r.frees.isSome := by
      intro r h
      unfold State.release at h
      split at h
      · cases h
      split at h
      · rename_i found
        cases h
        obtain ⟨⟨x,c⟩,_,eq⟩ := List.exists_of_findSome?_eq_some found
        cases c with
        | none => cases eq
        | some c => cases eq; rfl
      · split at h <;> cases h
        rfl
    have frees := kind (by simpa [State.next] using next)
    refine ⟨r,?_⟩
    cases r with
    | openFont | create | install => cases frees
    | free x c =>
      have mem : c ∈ s.cursors.filterMap Prod.snd := List.mem_filterMap.mpr ⟨_,just.2,rfl⟩
      have less : ((s.put x none).cursors.filterMap Prod.snd).length <
          (s.cursors.filterMap Prod.snd).length := by
        have : ∀ ys : List (Shape × Option Ids.Handle), (x,Option.some c) ∈ ys →
            ((ys.filter (·.1 != x)).filterMap Prod.snd).length < (ys.filterMap Prod.snd).length := by
          intro ys mem
          have le : ∀ ys : List (Shape × Option Ids.Handle),
              ((ys.filter (·.1 != x)).filterMap Prod.snd).length ≤ (ys.filterMap Prod.snd).length :=
            fun ys => (List.filter_sublist.filterMap _).length_le
          induction ys with
          | nil => cases mem
          | cons y ys ih =>
            rcases List.mem_cons.mp mem with rfl | mem
            · have := le ys
              simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
                List.filterMap_cons,List.length_cons]
              omega
            · have := ih mem
              obtain ⟨k,d⟩ := y
              by_cases e : k = x <;> cases d <;>
                simp only [List.filter_cons,e,bne_self_eq_false,bne_iff_ne,ne_eq,not_false_eq_true,
                  Bool.false_eq_true,↓reduceIte,List.filterMap_cons,List.length_cons] <;> omega
        simpa [State.put] using this _ just.2
      refine ⟨c,next,rfl,?_,fun made => ?_⟩
      · unfold State.held
        split
        · contradiction
        · exact mem
        · exact List.mem_append_left _ mem
      · show (State.held (s.put x none)).length < _
        have same : (s.put x none).font = s.font := rfl
        unfold State.held
        rw [same]
        split
        · contradiction
        · exact less
        · simp only [List.length_append]; omega
    | closeFont f =>
      refine ⟨f,next,rfl,?_,fun made => ?_⟩
      · simp [State.held,just.1]
      · simp [State.sent,State.held,just.1]

/-- Only errors with one of our tags are treated in another way. -/
theorem x11_cursor_refused : Spec.x11_cursor_refused := by
  refine ⟨?_,fun s reason x h => refused_shape s reason x h,fun s t xs x run h => run_unavailable run h⟩
  intro σ μ ε ρ lim s wire r got ok
  simp only [Multi.State.receivePointed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i v read
  split at ok
  · rename_i u msg events next answer
    split at ok
    · rename_i own
      cases ok
      refine .inr ?_
      unfold refusal? at own
      split at own
      · rename_i d
        split at own
        · rename_i err bad
          rw [Option.isSome_map,Option.isSome_iff_exists] at own
          obtain ⟨x,tag⟩ := own
          exact ⟨u,d,err,x,events,next,answer,read,bad,tag,rfl,rfl⟩
        · cases own
      · cases own
    · cases ok; exact .inl read
  · cases ok; exact .inl read

/-- The loop makes a history, and its packets are the checked requests. -/
theorem x11_cursor_loop : Spec.x11_cursor_loop := by
  refine ⟨fun s t outs h => let ⟨xs,run,all,_⟩ := h.points; ⟨xs,run,all⟩,?_,?_⟩
  · intro σ μ ε ρ lim p cfg name data mode now s out shared vsync latching ok
    simp only [Multi.start,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; rfl)
  · intro lim s client ending live w ok
    obtain ⟨_,_,_,_,h⟩ := State.poll_run ok
    exact h

end LeanGtk.Proofs
