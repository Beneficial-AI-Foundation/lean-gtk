import LeanGtk.Backend.X11.Cursor
import LeanGtk.App.WindowRoster

/-! # The mouse pointer over the windows of one connection (Plan.md §3.4, §4.10 B-4/B-5;
docs/requests-plan.md §5.4)

`Backend/X11/Multi.lean` keeps one `State` beside its session and asks `poll` for the next request
whenever nothing else is being sent.

* **What is wanted.** `point` records the shape that the runtime reported for a window. There is no
  queue: a newer shape replaces the older one, so an animation that changes the shape while the
  server is busy leaves one request.
* **What is sent.** `next` compares the wanted shape of each window with the last cursor attribute
  sent for it. The cursor font is opened when the first shape other than the arrow is needed, a
  cursor is made when its shape is first needed, and all windows share both. So a program that names
  no shape sends nothing.
* **The arrow** is the attribute None: the window shows the cursor of its parent, as it did before
  the program named a shape. That is the arrow of the desktop with its theme, which the cursor font
  does not have. A bare server without a desktop shows its own root cursor there.
* **Refusal.** Requests are sent without waiting for an answer. Each has a tag, so an error is known
  as one of ours and does not close the connection. A shape that was refused, or the whole font, is
  not tried again. The pointer then keeps the last cursor that the server accepted. One refusal gives
  one reason in `refused`, although the requests that build on it fail too.
* **The end.** With `ending`, `next` frees each cursor and then the font. `State.held` lists what is
  left. After a lost connection the server frees them itself.

There are no other windows to care for: menus, tooltips and popovers are drawn inside their window,
and the helper window of a transfer is never shown.
-/

namespace LeanGtk.X11.Pointer
open Ids (Handle)
open WindowRoster (Owner)
open Cursor (Shape)

/-- The cursor font of a connection. It never comes back once it is gone. -/
inductive Font where
  | unopened
  | opened (font : Handle)
  /-- Closed at the end, or refused. -/
  | gone
  deriving DecidableEq, Repr

/-- The pointer over one window. A window that is not listed has the arrow. -/
structure View where
  owner : Owner
  /-- The shape reported last. -/
  want : Shape := .arrow
  /-- The shape of the last cursor attribute that was sent. -/
  shown : Shape := .arrow
  deriving DecidableEq, Repr

/-- The cursors of a connection and what each window needs. -/
structure State where
  font : Font := .unopened
  /-- The cursor made for a shape, or none if it was refused or freed. Entries stay, so no shape
  is made twice. -/
  cursors : List (Shape × Option Handle) := []
  views : List View := []
  /-- Reasons that the host has not seen yet. -/
  refused : List Error := []

/-- What a request is about. An error of the server names the request by the tag of this. -/
inductive Subject where
  | font
  | cursor (shape : Shape)
  | window (shape : Shape)
  /-- Something is given back. -/
  | release
  deriving DecidableEq, Repr

/-- The tag of a request in the sequence queue. All other requests of a connection have tag 0. -/
def Subject.tag : Subject → Nat
  | .font => 1
  | .release => 2
  | .cursor x => 256 + x.glyph.toNat
  | .window x => 512 + x.glyph.toNat

/-- Every subject, once. -/
def Subject.all : List Subject :=
  [.font,.release] ++ Shape.all.map .cursor ++ Shape.all.map .window

/-- The subject of a tag. -/
def Subject.ofTag (n : Nat) : Option Subject := all.find? (·.tag == n)

/-- Each tag names its subject. -/
theorem Subject.ofTag_tag (x : Subject) : ofTag x.tag = some x := by
  cases x with
  | font | release => decide
  | cursor x | window x => cases x <;> decide

/-- Tag 0 is not ours. -/
theorem Subject.ofTag_zero : ofTag 0 = none := by decide

/-- The next request, with everything it needs. -/
inductive Request where
  | openFont
  | create (shape : Shape) (font : Handle)
  | install (owner : Owner) (window : Handle) (shape : Shape) (cursor : Option Handle)
  | free (shape : Shape) (cursor : Handle)
  | closeFont (font : Handle)
  deriving DecidableEq, Repr

/-- The request on the wire. -/
def Request.operation : Request → Sequence.Operation
  | .openFont => Cursor.openFontRequest
  | .create x font => Cursor.createRequest font x
  | .install _ w _ c => Cursor.installRequest w c
  | .free _ c => Cursor.freeRequest c
  | .closeFont font => Cursor.closeFontRequest font

/-- The resources that must be alive when it is sent. -/
def Request.uses : Request → List Handle
  | .openFont => []
  | .create _ font | .closeFont font => [font]
  | .install _ w _ c => w :: c.toList
  | .free _ c => [c]

/-- What an error for it means. -/
def Request.subject : Request → Subject
  | .openFont => .font
  | .create x _ => .cursor x
  | .install _ _ x _ => .window x
  | .free .. | .closeFont _ => .release

/-- It makes a resource. -/
def Request.creates : Request → Bool
  | .openFont | .create .. => true
  | _ => false

/-- The resource that it gives back. -/
def Request.frees : Request → Option Handle
  | .free _ h | .closeFont h => some h
  | _ => none

/-- Remember a cursor, or that there will be none. -/
def State.put (s : State) (shape : Shape) (cursor : Option Handle) : State :=
  {s with cursors := (shape,cursor) :: s.cursors.filter (·.1 != shape)}

/-- The runtime reports the shape over a window. -/
def State.point (s : State) (o : Owner) (shape : Shape) : State :=
  if s.views.any (·.owner == o) then
    {s with views := s.views.map fun v => if v.owner == o then {v with want := shape} else v}
  else if shape == .arrow then s
  else {s with views := s.views ++ [{owner := o,want := shape}]}

/-- The window closes. A request that waited for it is not sent any more. -/
def State.forget (s : State) (o : Owner) : State :=
  {s with views := s.views.filter (·.owner != o)}

/-- Forget the windows that are gone, and those behind the first `most`. There are no more windows than that,
so the second rule only says what the list can become. -/
def State.keep (s : State) (live : Owner → Bool) (most : Nat) : State :=
  let gone := s.views.filter (!live ·.owner) ++ (s.views.filter (live ·.owner)).drop most
  gone.foldl (fun s v => s.forget v.owner) s

/-- What the server or the resource table did not grant. Only the first failure for a shape has a
reason, and none has one after the font. -/
def State.refuse (s : State) (x : Subject) (reason : Error) : State :=
  match x with
  | .release => s
  | .font => if s.font = .gone then s else {s with font := .gone,refused := s.refused ++ [reason]}
  | .cursor shape | .window shape =>
    if s.font = .gone || s.cursors.lookup shape == some none then s
    else {s.put shape none with refused := s.refused ++ [reason]}

/-- The host has taken the reasons. -/
def State.quiet (s : State) : State := {s with refused := []}

/-- What must be freed. After a refused font the cursors made from it do not exist either. -/
def State.held (s : State) : List Handle :=
  match s.font with
  | .gone => []
  | .unopened => s.cursors.filterMap Prod.snd
  | .opened f => s.cursors.filterMap Prod.snd ++ [f]

/-- The cursor for a shape can still be had. -/
def State.available (s : State) (shape : Shape) : Bool :=
  shape == .arrow || (s.font != .gone && s.cursors.lookup shape != some none)

/-- What one window needs. -/
def State.wish (s : State) (live : Owner → Option Handle) (v : View) : Option Request := do
  guard (v.want != v.shown)
  let w ← live v.owner
  if v.want == .arrow then return .install v.owner w .arrow none
  match s.font,s.cursors.lookup v.want with
  | .gone,_ | _,some none => none
  | _,some (some c) => some (.install v.owner w v.want (some c))
  | .unopened,none => some .openFont
  | .opened f,none => some (.create v.want f)

/-- What is given back next. The font is last, but no cursor needs it any more. -/
def State.release (s : State) : Option Request :=
  match s.font with
  | .gone => none
  | font => match s.cursors.findSome? fun x => x.2.map (Request.free x.1) with
    | some r => some r
    | none => match font with
      | .opened f => some (.closeFont f)
      | _ => none

/-- The next request, or none if every window shows what it can. `live` gives the window of an owner
once it is mapped and as long as it does not close. -/
def State.next (s : State) (ending : Bool) (live : Owner → Option Handle) : Option Request :=
  if ending then s.release else s.views.findSome? (s.wish live)

/-- A request was queued. -/
def State.sent (s : State) (r : Request) (created : Option Handle) : State :=
  match r with
  | .openFont => {s with font := created.elim .gone .opened}
  | .create x _ => s.put x created
  | .install o _ x _ =>
    {s with views := s.views.map fun v => if v.owner == o then {v with shown := x} else v}
  | .free x _ => s.put x none
  | .closeFont _ => {s with font := .gone}

variable {lim : Limits}

/-- One packet and the state after it. A barrier has no request, and neither has a cursor for which
there was no resource ID. That one sends nothing. -/
structure Write (lim : Limits) where
  state : State
  client : Client.State lim
  bytes : ByteArray := .empty
  request : Option Request := none

/-- Send the next request. None means that there is none or that the queue is blocked. -/
def State.poll (s : State) (client : Client.State lim) (ending : Bool)
    (live : Owner → Option Handle) : Result (Option (Write lim)) :=
  match s.next ending live with
  | none => .ok none
  | some r => match client.issue r.operation r.uses r.subject.tag with
    | .error e => if r.creates then .ok (some ⟨s.refuse r.subject e,client,.empty,none⟩) else .error e
    | .ok none => .ok none
    | .ok (some w) =>
      if w.retry then .ok (some ⟨s,w.state,w.bytes,none⟩)
      else if r.creates && w.created.isNone then .error (.protocol "X11" "cursor creation failed")
      else .ok (some ⟨s.sent r w.created,w.state,w.bytes,some r⟩)

/-- An error of the server for one of the requests of this file. -/
def refusal? : Client.Message → Option (Subject × Error)
  | .response d => match d.response with
    | .error e => (Subject.ofTag d.entry.tag).map
        (·,.unsupported s!"X11 cursor, server error {repr e.code} for opcode {e.major}")
    | .reply _ => none
  | _ => none

/-- What a packet from the server means for the cursors. -/
def State.hear (s : State) (msg : Client.Message) : State :=
  match refusal? msg with
  | some (x,reason) => s.refuse x reason
  | none => s

/-! ## Histories -/

/-- What can happen to the state. -/
inductive Step where
  | report (owner : Owner) (shape : Shape)
  | forget (owner : Owner)
  /-- A request was queued. A creation has its new resource. -/
  | sent (request : Request) (created : Option Handle)
  | refused (subject : Subject) (reason : Error)
  | quiet

/-- The state after an event. -/
def State.after (s : State) : Step → State
  | .report o x => s.point o x
  | .forget o => s.forget o
  | .sent r c => s.sent r c
  | .refused x e => s.refuse x e
  | .quiet => s.quiet

/-- Only what `next` names is sent. -/
def State.Allows (s : State) : Step → Prop
  | .sent r c => (∃ ending live, s.next ending live = some r) ∧ (r.creates → c.isSome)
  | _ => True

/-- A history of the state, oldest event first. -/
inductive Run : State → List Step → State → Prop where
  | refl (s : State) : Run s [] s
  | step {s t : State} {xs : List Step} (run : Run s xs t) (e : Step) (ok : t.Allows e) :
      Run s (xs ++ [e]) (t.after e)

/-- The requests of a history. -/
def requests (xs : List Step) : List Request :=
  xs.filterMap fun | .sent r _ => some r | _ => none

/-- The shapes that the runtime reported. -/
def reports (xs : List Step) : List (Owner × Shape) :=
  xs.filterMap fun | .report o x => some (o,x) | _ => none

/-- The last shape reported for a window. A new window has the arrow. -/
def lastReport (o : Owner) (xs : List Step) : Shape :=
  xs.foldl (fun x e => match e with
    | .report p y => if p = o then y else x
    | .forget p => if p = o then .arrow else x
    | _ => x) .arrow

/-- The shape of the last cursor attribute that was sent for a window. -/
def lastSent (o : Owner) (xs : List Step) : Shape :=
  xs.foldl (fun x e => match e with
    | .sent (.install p _ y _) _ => if p = o then y else x
    | .forget p => if p = o then .arrow else x
    | _ => x) .arrow

/-- The server did not grant the resource of this request, or the request that uses it first. -/
def Subject.covers : Subject → Request → Prop
  | .font,_ => True
  | .cursor x,.create y _ | .window x,.create y _ => x = y
  | _,_ => False

/-- One event. -/
theorem Run.one {s : State} (e : Step) (ok : s.Allows e) : Run s [e] (s.after e) :=
  (Run.refl s).step e ok

/-- Histories follow each other. -/
theorem Run.trans {s t u : State} {xs ys : List Step} (h : Run s xs t) (k : Run t ys u) :
    Run s (xs ++ ys) u := by
  induction k with
  | refl => simpa using h
  | step _ e ok ih => rw [← List.append_assoc]; exact ih.step e ok

/-- A packet is one event, and the bytes are those of its request. -/
theorem State.poll_run {s : State} {client : Client.State lim} {ending : Bool}
    {live : Owner → Option Handle} {w : Write lim} (ok : s.poll client ending live = .ok (some w)) :
    ∃ xs, Run s xs w.state ∧ requests xs = w.request.toList ∧ reports xs = [] ∧
      ∀ r, w.request = some r → s.next ending live = some r ∧ ∃ x : Client.Write lim,
        client.issue r.operation r.uses r.subject.tag = .ok (some x) ∧ x.retry = false ∧
        w.bytes = x.bytes ∧ w.client = x.state := by
  unfold State.poll at ok
  split at ok
  · cases ok
  rename_i r next
  split at ok
  · split at ok
    · cases ok
      exact ⟨_,.one (.refused r.subject _) trivial,rfl,rfl,nofun⟩
    · cases ok
  · cases ok
  rename_i x issued
  split at ok
  · cases ok
    exact ⟨[],.refl _,rfl,rfl,nofun⟩
  rename_i normal
  split at ok
  · cases ok
  rename_i made
  cases ok
  refine ⟨_,.one (.sent r x.created) ⟨⟨ending,live,next⟩,fun c => ?_⟩,rfl,rfl,?_⟩
  · cases h : x.created <;> simp_all
  · intro r' eq
    cases eq
    exact ⟨next,x,issued,by simpa using normal,rfl,rfl⟩

/-- A packet from the server is at most one event. -/
theorem State.hear_run (s : State) (msg : Client.Message) :
    ∃ xs, Run s xs (s.hear msg) ∧ requests xs = [] ∧ reports xs = [] := by
  unfold State.hear
  split
  · exact ⟨_,.one (.refused _ _) trivial,rfl,rfl⟩
  · exact ⟨[],.refl _,rfl,rfl⟩

/-- The reports of one output, in order. -/
theorem State.points_run (s : State) (ps : List (Owner × Shape)) :
    ∃ xs, Run s xs (ps.foldl (fun s p => s.point p.1 p.2) s) ∧ requests xs = [] ∧ reports xs = ps := by
  induction ps generalizing s with
  | nil => exact ⟨[],.refl _,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨xs,run,none,all⟩ := ih (s.point p.1 p.2)
    refine ⟨[.report p.1 p.2] ++ xs,(Run.one (.report p.1 p.2) trivial).trans run,?_,?_⟩
    · simpa [requests] using none
    · simpa [reports] using all

private theorem forget_run (gone : List View) (s : State) :
    ∃ xs, Run s xs (gone.foldl (fun s v => s.forget v.owner) s) ∧ requests xs = [] ∧ reports xs = [] ∧
      (gone.foldl (fun s v => s.forget v.owner) s).views =
        s.views.filter fun v => gone.all fun g => v.owner != g.owner := by
  induction gone generalizing s with
  | nil => exact ⟨[],.refl _,rfl,rfl,(List.filter_eq_self.mpr fun _ _ => rfl).symm⟩
  | cons g gone ih =>
    obtain ⟨xs,run,none,quiet,left⟩ := ih (s.forget g.owner)
    refine ⟨[.forget g.owner] ++ xs,(Run.one (.forget g.owner) trivial).trans run,?_,?_,?_⟩
    · simpa [requests] using none
    · simpa [reports] using quiet
    · rw [List.foldl_cons,left]
      simp only [State.forget,List.filter_filter,List.all_cons]
      exact List.filter_congr fun v _ => Bool.and_comm _ _

/-- To forget windows is a history without a request. -/
theorem State.keep_run (s : State) (live : Owner → Bool) (most : Nat) :
    ∃ xs, Run s xs (s.keep live most) ∧ requests xs = [] ∧ reports xs = [] := by
  obtain ⟨xs,run,none,quiet,_⟩ := forget_run
    (s.views.filter (!live ·.owner) ++ (s.views.filter (live ·.owner)).drop most) s
  exact ⟨xs,run,none,quiet⟩

/-- Only windows that are there are left, and no more than `most`. -/
theorem State.keep_few (s : State) (live : Owner → Bool) (most : Nat) :
    (s.keep live most).views.length ≤ most ∧ ∀ v ∈ (s.keep live most).views, live v.owner = true := by
  obtain ⟨_,_,_,_,left⟩ := forget_run
    (s.views.filter (!live ·.owner) ++ (s.views.filter (live ·.owner)).drop most) s
  change (s.keep live most).views = _ at left
  rw [left]
  constructor
  · -- Nothing of the dropped part is left, and nothing without a window.
    have all : (s.views.filter fun v => (s.views.filter (!live ·.owner) ++
          (s.views.filter (live ·.owner)).drop most).all fun g => v.owner != g.owner) =
        (s.views.filter (live ·.owner)).filter fun v =>
          ((s.views.filter (live ·.owner)).drop most).all fun g => v.owner != g.owner := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro v mem
      rw [List.all_append]
      cases h : live v.owner with
      | true =>
        have : (s.views.filter (!live ·.owner)).all (fun g => v.owner != g.owner) = true := by
          rw [List.all_eq_true]
          intro g hg
          have dead := (List.mem_filter.mp hg).2
          rw [bne_iff_ne]
          intro same
          rw [← same,h] at dead
          contradiction
        rw [this,Bool.true_and,Bool.and_true]
      | false =>
        have : (s.views.filter (!live ·.owner)).all (fun g => v.owner != g.owner) = false := by
          rw [List.all_eq_false]
          exact ⟨v,List.mem_filter.mpr ⟨mem,by rw [h]; rfl⟩,by simp⟩
        rw [this,Bool.false_and,Bool.and_false]
    rw [all]
    generalize s.views.filter (live ·.owner) = l
    conv => lhs; arg 1; arg 2; rw [← List.take_append_drop most l]
    rw [List.filter_append,List.length_append]
    have none : ((l.drop most).filter fun v => (l.drop most).all fun g => v.owner != g.owner) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v mem
      rw [List.all_eq_true]
      intro free
      have := free v mem
      simp at this
    rw [none,List.length_nil,Nat.add_zero]
    exact Nat.le_trans (List.length_filter_le ..) (by rw [List.length_take]; exact Nat.min_le_left ..)
  · intro v mem
    obtain ⟨here,free⟩ := List.mem_filter.mp mem
    cases h : live v.owner with
    | true => rfl
    | false =>
      have := List.all_eq_true.mp free v (List.mem_append_left _ (List.mem_filter.mpr ⟨here,by rw [h]; rfl⟩))
      simp at this

/-- Without a report no window is added. -/
theorem Run.views {s t : State} {xs : List Step} (run : Run s xs t) (quiet : reports xs = []) :
    t.views.length ≤ s.views.length := by
  induction run with
  | refl => exact Nat.le_refl _
  | @step t xs _ e _ ih =>
    have split_ : reports xs = [] ∧ reports [e] = [] := by
      rw [← List.append_eq_nil_iff,← quiet]; simp [reports]
    refine Nat.le_trans ?_ (ih split_.1)
    cases e with
    | report o x => simp [reports] at split_
    | forget o => exact List.length_filter_le ..
    | sent r c => cases r <;> simp [State.after,State.sent,State.put]
    | refused x e =>
      simp only [State.after,State.refuse]
      repeat' split
      all_goals exact Nat.le_refl _
    | quiet => exact Nat.le_refl _

/-- However the pointer moves and whatever the server refuses, there is one place for each shape. -/
theorem Run.cursors {t : State} {xs : List Step} (run : Run {} xs t) :
    (t.cursors.map (·.1)).Nodup ∧ t.cursors.length ≤ 13 := by
  have once : (t.cursors.map (·.1)).Nodup := by
    generalize base : ({} : State) = s at run
    induction run with
    | refl => subst base; exact List.nodup_nil
    | @step t _ _ e _ ih =>
      have put (x : Shape) (c : Option Handle) : ((t.put x c).cursors.map (·.1)).Nodup := by
        simp only [State.put,List.map_cons,List.nodup_cons]
        refine ⟨?_,((ih).sublist (List.filter_sublist.map _))⟩
        simp
      cases e with
      | report o x => simp only [State.after,State.point]; (repeat' split) <;> exact ih
      | forget o => exact ih
      | sent r c => cases r <;> first | exact ih | exact put ..
      | refused x e =>
        simp only [State.after,State.refuse]
        repeat' split
        all_goals first | exact ih | exact put ..
      | quiet => exact ih
  refine ⟨once,?_⟩
  have := once.length_le_of_subset (l₂ := Shape.all) fun x _ => by cases x <;> simp [Shape.all]
  simpa [Shape.all] using this

end LeanGtk.X11.Pointer
