import LeanGtk.Anim.Transaction
import LeanGtk.Tree.Origin
import LeanGtk.Tree.ToLayout

/-!
# Animated layout projection (Plan.md §4.8 A-7, §5.6)

Sample absolute coordinates against the current model layout. Retain the
model's text shaping, event handlers and state. A scroll viewport uses the
first sampled content origin to recover its requested position, unless that
child has an independent visual offset. Reclamp to sampled extents, then
pack the direct children in scroll order. Propagate
any vertical correction through their whole subtrees, including text.
-/

namespace LeanGtk.LaidOut
variable {μ : Type} {lim : Limits}

/-- A sparse sample for the current presentation. Only channels selected by
the mask override the model, so unanimated controls retain dynamic styling. -/
abbrev Samples := NodeId → Option ((Anim.Attribute → Bool) × Anim.Attributes)

private def pick (sample : Option ((Anim.Attribute → Bool) × Anim.Attributes)) (k : Anim.Attribute) : Option k.Value := do
  let (active,attrs) ← sample
  guard (active k)
  return attrs.get k

private def geometry (s : Samples) (t : LaidOut μ lim) : Rect :=
  (pick (s t.id) .frame).getD t.frame

-- An overshooting spring may temporarily invert one or both edges.
private def extent (r : Rect) : Size := ⟨max 0 r.width,max 0 r.height⟩

private def localSample (s : Samples) (t : LaidOut μ lim) (ancestor : Option Rect)
    (hidden : Bool) (dy : Len) : LaidOut μ lim :=
  let sample := s t.id
  let r : Rect := (pick sample .frame).getD t.frame
  let size := extent r
  let origin : Point := ⟨r.x0,r.y0 + dy⟩
  let frame := GRect.ofOriginSize origin size
  let clip := if t.box.clip then some ((ancestor.getD frame) ∩ frame) else ancestor
  let text : Point := (pick sample .textOrigin).getD t.textOrigin
  let p := t.source.props
  let opacity : UInt8 := (pick sample .opacity).getD p.opacity
  let fill : Option Rgba := pick sample .background
  let ink : Option Rgba := pick sample .foreground
  let props := {p with opacity, background := fill <|> p.background}
  let style := {t.style with hidden := hidden || p.hidden || opacity == 0
                             foreground := ink <|> t.style.foreground}
  {t with origin, clip, style, source := {t.source with props}
          textOrigin := ⟨text.x,text.y + dy⟩, box := {t.box with size}}

-- Only scroll owners constrain absolute samples further. Child baselines
-- are retained as layout metadata and never determine a sampled text origin.
-- A declaration of zero still matters when animating back from a drag.
-- The viewport position is distinct from this child's sampled displacement.
private def viewportPosition (t : LaidOut μ lim) : Option Len := do
  guard (t.source.kind == .scrollView)
  let first ← t.children[0]?
  guard first.source.props.offset.isSome
  return t.box.scrollState.offset

private def corrections (s : Samples) (u : LaidOut μ lim) (dy : Len) : Array Len := Id.run do
  if u.source.kind != .scrollView then return #[]
  let rs := u.children.map (geometry s)
  let some first := rs[0]? | return #[]
  let height := (rs.toList.map (fun r => (extent r).h)).sum
  let axis := Scroll.Axis.mk height u.box.h
  let offset := axis.clamp (u.box.scrollPosition.getD (u.origin.y - (first.y0 + dy)))
  let mut y := u.origin.y - offset
  let mut shifts := #[]
  for r in rs, child in u.children do
    -- Displaced children sample absolute positions themselves. Their heights
    -- still reserve exactly one slot each, independently of that translation.
    shifts := shifts.push (if child.source.props.offset.isSome then dy else y - r.y0)
    y := y + (extent r).h
  return shifts

private def project (s : Samples) (t : LaidOut μ lim) (ancestor : Option Rect)
    (hidden : Bool) (dy : Len) : LaidOut μ lim :=
  let u := localSample s t ancestor hidden dy
  let u := {u with box.scrollPosition := viewportPosition t}
  let shifts := corrections s u dy
  let children := t.children.attach.mapIdx fun i c =>
    project s c.val u.clip u.style.hidden (shifts[i]?.getD dy)
  let placed := children.map fun c => Placed.mk (c.origin - u.origin) c.box
  {u with children, box := {u.box with children := placed}}
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

/-- Present a complete model layout. Supply the initial window clip passed
to MeasuredTree.place, before intersecting any animated frames. Use the
result for both painting and routing. Sample each frame from the model. -/
def present (t : LaidOut μ lim) (samples : Samples) (clip : Option Rect := none) :
    LaidOut μ lim := project samples t clip false 0

private theorem project_child (s : Samples) (t : LaidOut μ lim) (a : Option Rect)
    (h : Bool) (d : Len) (i : Nat) :
    let u := localSample s t a h d
    let u := {u with box.scrollPosition := viewportPosition t}
    (project s t a h d).children[i]? = t.children[i]?.map fun c =>
      project s c u.clip u.style.hidden ((corrections s u d)[i]?.getD d) := by
  rw [project]
  by_cases hi : i < t.children.size
  · simp [hi]
  · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem project_id (s : Samples) (t : LaidOut μ lim) (a : Option Rect)
    (h : Bool) (d : Len) (path : List Nat) :
    ((project s t a h d).locate path).map id = (t.locate path).map id := by
  induction path generalizing t a h d with
  | nil => rw [project]; rfl
  | cons i rest ih =>
    rw [locate,locate,project_child]
    cases t.children[i]? with
    | none => rfl
    | some child => exact ih child _ _ _

/-- Every valid layout path retains its identity, and no absent path appears. -/
theorem present_id (t : LaidOut μ lim) (s : Samples) (a : Option Rect) (path : List Nat) :
    ((t.present s a).locate path).map id = (t.locate path).map id :=
  project_id s t a false 0 path

/-- Child boxes and local origins always describe the presented children,
including when a viewport has reclamped during animation. -/
theorem present_boxes (t : LaidOut μ lim) (s : Samples) (a : Option Rect) :
    let u := t.present s a
    u.box.children = u.children.map (fun c => Placed.mk (c.origin - u.origin) c.box) := by
  unfold present
  rw [project]

/-- A child inherits the presented clip and opacity restrictions of its parent.
The scroll bar's local placement boxes use the very same frames as routing. -/
def Consistent (u : LaidOut μ lim) : Prop :=
  u.box.children = u.children.map (fun c => Placed.mk (c.origin - u.origin) c.box) ∧
  ∀ c ∈ u.children,
    c.clip = (if c.box.clip then some ((u.clip.getD c.frame) ∩ c.frame) else u.clip) ∧
    c.style.hidden = (u.style.hidden || c.source.props.hidden || c.source.props.opacity == 0)

private theorem consistent_project (s : Samples) (t : LaidOut μ lim) (a : Option Rect)
    (h : Bool) (d : Len) : (project s t a h d).Consistent := by
  constructor
  · rw [project]
  · intro c mem
    obtain ⟨i,eq⟩ := Array.mem_iff_getElem?.mp mem
    rw [project_child] at eq
    obtain ⟨child,_,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [project, project]
    exact ⟨rfl,rfl⟩

private theorem consistent_at (s : Samples) (t : LaidOut μ lim) (a : Option Rect)
    (h : Bool) (d : Len) (path : List Nat) (u : LaidOut μ lim)
    (found : (project s t a h d).locate path = some u) : u.Consistent := by
  induction path generalizing t a h d with
  | nil =>
    simp only [locate,Option.some.injEq] at found
    exact found ▸ consistent_project s t a h d
  | cons i rest ih =>
    rw [locate,project_child] at found
    cases hx : t.children[i]? with
    | none => simp [hx] at found
    | some child => rw [hx] at found; exact ih child _ _ _ found

/-- Consistency applies at every depth, including nested scroll viewports. -/
theorem present_consistent (t : LaidOut μ lim) (s : Samples) (a : Option Rect)
    (path : List Nat) (u : LaidOut μ lim) (found : (t.present s a).locate path = some u) :
    u.Consistent := consistent_at s t a false 0 path u found

private theorem project_depth (s : Samples) (t : LaidOut μ lim) (a : Option Rect) (h : Bool) (d : Len) :
    Nested.depth (project s t a h d) = Nested.depth t ∧ Nested.nodes (project s t a h d) = Nested.nodes t := by
  induction t using Nested.induct generalizing a h d with | step t ih =>
  have same (f : LaidOut μ lim → Nat) (eq : ∀ c ∈ t.children, ∀ a h d, f (project s c a h d) = f c) :
      (project s t a h d).children.toList.map f = t.children.toList.map f := by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map,List.getElem?_map,Array.getElem?_toList,Array.getElem?_toList,project_child]
    cases found : t.children[i]? with
    | none => rfl
    | some c => exact congrArg some (eq c (Array.mem_of_getElem? found) ..)
  exact ⟨Nested.depth_congr (same _ fun c mem _ _ _ => (ih c (Array.mem_toList_iff.mpr mem) ..).1),
    Nested.nodes_congr (same _ fun c mem _ _ _ => (ih c (Array.mem_toList_iff.mpr mem) ..).2)⟩

/-- An animated presentation has the levels and nodes of its layout (Plan.md §4.1 S-4). -/
theorem present_depth (t : LaidOut μ lim) (s : Samples) (a : Option Rect) :
    Nested.depth (t.present s a) = Nested.depth t ∧ Nested.nodes (t.present s a) = Nested.nodes t :=
  project_depth s t a false 0

/-- An animation changes values of the retained root, not its shape. -/
theorem present_source (t : LaidOut μ lim) (s : Samples) (a : Option Rect) :
    (t.present s a).source.children = t.source.children := by
  unfold present
  rw [project]
  rfl

private theorem project_cover (g : String → String) (s : Samples) (t : LaidOut μ lim) (a : Option Rect)
    (h : Bool) (d : Len) : project s (t.cover g) a h d = (project s t a h d).cover g := by
  induction t using Nested.induct generalizing a h d with | step t ih =>
  have here : localSample s (t.cover g) a h d = (localSample s t a h d).cover g := by
    simp only [cover_eq,Retained.cover_eq,localSample,id,frame]
  have kind : (localSample s t a h d).source.kind = t.source.kind := rfl
  have view : viewportPosition (t.cover g) = viewportPosition t := by
    simp only [viewportPosition,cover_source,Retained.cover_kind,cover_children,cover_box,Array.getElem?_map]
    cases t.children[0]? <;> simp
  have geo (c : LaidOut μ lim) : geometry s (c.cover g) = geometry s c := by
    simp only [geometry,cover_id,cover_frame]
    rfl
  have shift (u : LaidOut μ lim) : corrections s (u.cover g) d = corrections s u d := by
    unfold corrections
    simp only [cover_source,Retained.cover_kind,cover_children,Array.map_map,Function.comp_def,geo,cover_box,
      cover_origin,toStream_cover]
    split
    · rfl
    cases (u.children.map fun x => geometry s x)[0]? with
    | none => rfl
    | some first =>
      let φ := fun a : Len × Array Len × Subarray (LaidOut μ lim) => (a.1,a.2.1,streamCover (cover g) a.2.2)
      show _ = (φ (forIn (m := Id) (u.children.map (geometry s)) (_,_,_) _)).2.1
      refine congrArg (fun a : Len × Array Len × Subarray (LaidOut μ lim) => a.2.1)
        (loop_state φ _ (fun r a => ?_) (_,_,_))
      simp only [φ,next_cover]
      cases Std.Stream.next? a.2.2 with
      | none => rfl
      | some c => simp only [Option.map_some,cover_source,Retained.cover_props]; rfl
  let u := {localSample s t a h d with box.scrollPosition := viewportPosition t}
  have top : {localSample s (t.cover g) a h d with box.scrollPosition := viewportPosition (t.cover g)} = u.cover g := by
    rw [here,view]
    simp only [u,cover_eq]
  have kids : (project s (t.cover g) a h d).children = (project s t a h d).children.map (cover g) := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_map,project_child,project_child,cover_children,Array.getElem?_map]
    cases found : t.children[i]? with
    | none => rfl
    | some c =>
      simp only [Option.map_some]
      rw [top,shift,here,cover_clip,cover_style,ih c (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))]
  have parts (t : LaidOut μ lim) : project s t a h d =
      let v := localSample s t a h d
      let kids := (project s t a h d).children
      {v with children := kids,box := {v.box with
        scrollPosition := viewportPosition t,children := kids.map fun c => Placed.mk (c.origin - v.origin) c.box}} := by
    rw [project]
  rw [parts,parts t,kids,here,view]
  simp only [cover_eq,Array.map_map,Function.comp_def]

/-- **A moving view is where it is whatever its private text is.** -/
theorem present_cover (g : String → String) (t : LaidOut μ lim) (s : Samples) (a : Option Rect) :
    (t.cover g).present s a = (t.present s a).cover g := project_cover g s t a false 0

private theorem project_worded (s : Samples) (t : LaidOut μ lim) (a : Option Rect) (h : Bool) (d : Len)
    (few : t.Worded) : (project s t a h d).Worded := by
  induction t using Nested.induct generalizing a h d with | step t ih =>
  refine .node ?_ fun c mem => ?_
  · intro p eq
    rw [project] at eq
    exact few t .self p eq
  · obtain ⟨i,at'⟩ := Array.mem_iff_getElem?.mp mem
    rw [project_child] at at'
    obtain ⟨child,found,rfl⟩ := Option.map_eq_some_iff.mp at'
    have mem := Array.mem_of_getElem? found
    exact ih child (Array.mem_toList_iff.mpr mem) _ _ _ (few.child mem)

/-- An animated presentation has the paragraphs of its layout (Plan.md §4.1 S-4). -/
theorem present_worded {t : LaidOut μ lim} (few : t.Worded) (s : Samples) (a : Option Rect) :
    (t.present s a).Worded := project_worded s t a false 0 few

private theorem project_each {R : Nature μ → Prop} (s : Samples) (t : LaidOut μ lim) (a : Option Rect) (h : Bool)
    (d : Len) (from_ : t.Each R) : (project s t a h d).Each R := by
  induction t using Nested.induct generalizing a h d with | step t ih =>
  refine .node (P := fun u : LaidOut μ lim => u.source.Each R) ?_ fun c mem => ?_
  · rw [project]
    exact from_.own.root rfl rfl
  · obtain ⟨i,at'⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp mem)
    rw [project_child] at at'
    obtain ⟨child,found,rfl⟩ := Option.map_eq_some_iff.mp at'
    have mem : child ∈ Nested.kids t := Array.mem_toList_iff.mpr (Array.mem_of_getElem? found)
    exact ih child mem _ _ _ (from_.kid mem)

/-- A moving view keeps the natures of its layout (review/PLAN.md §4b.inv). -/
theorem present_each {R : Nature μ → Prop} {t : LaidOut μ lim} (from_ : t.Each R) (s : Samples)
    (a : Option Rect) : (t.present s a).Each R := project_each s t a false 0 from_

/-- A moving view has the handlers of its layout (review/PLAN.md §4b.inv). -/
theorem present_every {P : Handlers μ → Prop} {t : LaidOut μ lim} (from_ : t.Every P) (s : Samples)
    (a : Option Rect) : (t.present s a).Every P := present_each (R := fun f => P f.handlers) from_ s a

end LeanGtk.LaidOut
