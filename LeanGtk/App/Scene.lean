import LeanGtk.View.Basic
import LeanGtk.Core.Scale
import Std.Data.HashSet.Lemmas

/-! # Declarative application windows (Plan.md §3.3, §4.6 H-5, §4.10 B-5, §5.7)

An application declares a nonempty scene in display order. Identity is
independent of that order, the current title, view and requested geometry.
A key belongs to the application, never to a particular display connection.
-/

namespace LeanGtk

/-- Stable identity across scene updates. The default main window and
user-supplied names and numbers occupy distinct key spaces. -/
inductive WindowKey where
  /-- The key of a window that names no other, as made by `Window`. -/
  | main
  /-- A key by name. A blank name or one with a NUL character is an error. -/
  | named (name : String)
  /-- A key by number, for windows that belong to numbered data. -/
  | number (id : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Logical client sizes. The initial size applies on creation. Bounds and
the full-screen request remain live when the scene is recomputed. The host
reports actual geometry independently of the request. -/
structure WindowOptions where
  /-- Size of the content when the window opens. Later changes have no effect. `none` takes the
  driver's size, moved into the bounds. A size outside the bounds is an error. -/
  initial : Option Size := none
  /-- Smallest size the user may choose. `none` sets no bound. -/
  minimum : Option Size := none
  /-- Largest size the user may choose. `none` sets no bound. -/
  maximum : Option Size := none
  /-- Ask for full screen while true. The runtime then keeps a strip with the application's name
  above the content. -/
  fullScreen : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace WindowOptions

private def checkSize (lim : Limits) (scale : Scale) (s : Size) : Result Unit := do
  let w := scale.edge s.w
  let h := scale.edge s.h
  if w ≤ 0 || h ≤ 0 then throw (.invalidArgument "window needs positive device dimensions")
  lim.check .side w.toNat
  lim.check .side h.toNat

/-- Constrain the host's proposed size, with inclusive endpoints. -/
def constrain (opts : WindowOptions) (s : Size) : Size :=
  let lo := opts.minimum.getD s
  let t : Size := ⟨max s.w lo.w,max s.h lo.h⟩
  let hi := opts.maximum.getD t
  ⟨min t.w hi.w,min t.h hi.h⟩

/-- Reject contradictory bounds even if they round to the same device pixel.
Only a host default can be clamped. An explicit initial request must fit. -/
def validate (opts : WindowOptions) (lim : Limits) (scale : Scale) : Result Unit := do
  for size in [opts.minimum,opts.maximum,opts.initial] do
    if let some s := size then checkSize lim scale s
  if let some lo := opts.minimum then
    if let some hi := opts.maximum then
      if lo.w > hi.w || lo.h > hi.h then throw (.invalidArgument "inverted window size limits")
  if let some size := opts.initial then
    if opts.constrain size != size then throw (.invalidArgument "initial window size outside limits")

/-- Resolve a host default at the selected device scale for a new window. -/
def openingSize (opts : WindowOptions) (fallback : Size) (lim : Limits := .default)
    (scale : Scale := .one) : Result Size := do
  opts.validate lim scale
  let size := opts.initial.getD (opts.constrain fallback)
  checkSize lim scale size
  return size

end WindowOptions

/-- One window with a typed message channel shared by all its siblings. -/
structure WindowSpec (μ : Type) where
  /-- Text of the title bar. It may be empty, but it may not contain a NUL character. -/
  title : String
  /-- The view that fills the window. -/
  content : View μ
  /-- Which window this is from one scene to the next. Two windows of a scene may not share a
  key. -/
  key : WindowKey := .main
  /-- Size, bounds and full screen. -/
  options : WindowOptions := {}

/-- A primary window with zero or more siblings. Legacy single-window
snapshots read the primary title and content directly. -/
structure Scene (μ : Type) extends WindowSpec μ where
  /-- The other windows, in order. A window that the user has closed stays closed while its key is
  still listed. -/
  additional : Array (WindowSpec μ) := #[]

variable {μ : Type}

/-- Make a single application window. Empty titles are permitted. -/
def Window (title : String) (content : ViewM μ PUnit) : Scene μ := {title,content}

/-- Append a sibling without changing the primary or any earlier keys. -/
def Scene.addWindow (s : Scene μ) (key : WindowKey) (title : String)
    (content : ViewM μ PUnit) (options : WindowOptions := {}) : Scene μ :=
  {s with additional := s.additional.push {key,title,content,options}}

/-- Declaration order, including the primary. -/
def Scene.windows (s : Scene μ) : List (WindowSpec μ) :=
  s.toWindowSpec :: s.additional.toList

/-- A checked, nonempty window set. The declaration order drives all
iteration. The hash set used during validation is never traversed. -/
structure WindowSet (μ : Type) where
  private mk ::
  windows : List (WindowSpec μ)
  nonempty : windows ≠ []
  unique : (windows.map WindowSpec.key).Nodup

/-- Lookup uses only the key, so title and position changes preserve identity. -/
def WindowSet.lookup (s : WindowSet μ) (key : WindowKey) : Option (WindowSpec μ) :=
  s.windows.find? (·.key == key)

/-- Every declared window is found under its key, independent of its index. -/
theorem WindowSet.lookup_mem (s : WindowSet μ) (w : WindowSpec μ) (mem : w ∈ s.windows) :
    s.lookup w.key = some w := by
  have keys := s.unique
  unfold lookup
  generalize s.windows = ws at *
  induction ws with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at keys
    rcases List.mem_cons.mp mem with rfl | rest
    · simp
    · have diff : x.key ≠ w.key := fun h => keys.1 (List.mem_map.mpr ⟨w,rest,h.symm⟩)
      simp [diff,ih rest keys.2]

private def repeated (seen : Std.HashSet WindowKey) : List WindowKey → Option WindowKey
  | [] => none
  | k :: ks => if k ∈ seen then some k else repeated (seen.insert k) ks

private theorem repeated_none (seen : Std.HashSet WindowKey) (ks : List WindowKey) :
    repeated seen ks = none ↔ ks.Nodup ∧ ∀ k ∈ ks, k ∉ seen := by
  induction ks generalizing seen with
  | nil => simp [repeated]
  | cons k ks ih =>
    rw [repeated]
    split
    · simp_all
    · simp only [ih,List.nodup_cons,List.forall_mem_cons,Std.HashSet.mem_insert]
      grind

/-- Check the whole declaration before opening any windows. Window count
uses the scene root's child budget. Each window has its own view budget.
A repeated key rejects the set, without a positional fallback. -/
def Scene.checked (s : Scene μ) (lim : Limits := .default) (scale : Scale := .one) :
    Result (WindowSet μ) := do
  lim.check .children (s.additional.size + 1)
  let windows := s.windows
  for w in windows do
    if let .named name := w.key then
      lim.check .paragraphBytes name.utf8ByteSize
      if name.trimAscii.isEmpty || name.contains (Char.ofNat 0) then
        throw (.invalidArgument "invalid window key")
    lim.check .paragraphBytes w.title.utf8ByteSize
    if w.title.contains (Char.ofNat 0) then throw (.invalidArgument "NUL in window title")
    w.options.validate lim scale
  match h : repeated ∅ (windows.map WindowSpec.key) with
  | some key => throw (.invalidArgument s!"duplicate window key {repr key}")
  | none =>
    for w in windows do
      let _ ← w.content.checked lim
    return ⟨windows,by simp [windows,Scene.windows],((repeated_none ..).mp h).1⟩

/-- A checked declaration has at most `Limits.children` windows. -/
theorem Scene.checked_count {s : Scene μ} {lim : Limits} {scale : Scale} {ws : WindowSet μ}
    (ok : s.checked lim scale = .ok ws) : ws.windows.length ≤ lim.children := by
  simp only [Scene.checked,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  · contradiction
  rename_i count
  have count : s.additional.size + 1 ≤ lim.children := (Limits.check_eq_ok_iff ..).mp count
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases ok
  simpa [Scene.windows] using count

private theorem loop_eq {α β γ : Type} (g : α → γ) (f : α → β → Result (ForInStep β)) (each : ∀ x y, g x = g y → f x = f y) :
    ∀ {xs ys : List α}, xs.map g = ys.map g → ∀ b, forIn xs b f = forIn ys b f
  | [],[],_,_ => rfl
  | [],_ :: _,no,_ => by cases no
  | _ :: _,[],no,_ => by cases no
  | x :: xs,y :: ys,eq,b => by
    rw [List.map_cons,List.map_cons,List.cons.injEq] at eq
    rw [List.forIn_cons,List.forIn_cons,each x y eq.1]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | done => rfl
    | yield => exact loop_eq g f each eq.2 _

/-- **Of the views, a declaration looks only at whether each is within the limits.** Two scenes whose windows have the same titles,
keys and options, and views that pass or fail the same check, are both declared as they are or both refused with the same
error. -/
theorem Scene.checked_alike {s t : Scene μ} (lim : Limits) (scale : Scale)
    (frames : s.windows.map (fun w => (w.title,w.key,w.options)) = t.windows.map fun w => (w.title,w.key,w.options))
    (views : s.windows.map (fun w => w.content.one.validate lim) = t.windows.map fun w => w.content.one.validate lim) :
    (∃ e, s.checked lim scale = .error e ∧ t.checked lim scale = .error e) ∨
      ∃ a b, s.checked lim scale = .ok a ∧ t.checked lim scale = .ok b ∧ a.windows = s.windows ∧ b.windows = t.windows := by
  have count : s.additional.size = t.additional.size := by
    have := congrArg List.length frames
    simpa [Scene.windows] using this
  have keys : s.windows.map WindowSpec.key = t.windows.map WindowSpec.key := by
    have := congrArg (List.map fun x : String × WindowKey × WindowOptions => x.2.1) frames
    rw [List.map_map,List.map_map] at this
    exact this
  unfold Scene.checked
  rw [count]
  cases lim.check .children (t.additional.size + 1) with
  | error e => exact .inl ⟨e,rfl,rfl⟩
  | ok =>
    dsimp only [bind,Except.bind]
    rw [loop_eq (fun w : WindowSpec μ => (w.title,w.key,w.options)) _ (fun x y eq => by
      obtain ⟨title,_,key,options⟩ := x
      obtain ⟨title',_,key',options'⟩ := y
      cases eq
      rfl) frames]
    generalize (forIn t.windows _ _ : Result PUnit) = heads
    cases heads with
    | error e => exact .inl ⟨e,rfl,rfl⟩
    | ok =>
      dsimp only
      have loops := loop_eq (β := PUnit) (fun w : WindowSpec μ => w.content.one.validate lim)
        (fun w _ => do let _ ← w.content.checked lim; pure (.yield ⟨⟩)) (fun x y eq => by
          funext _
          simp only [ViewM.checked,eq,bind,Except.bind]
          cases y.content.one.validate lim <;> rfl) views ⟨⟩
      dsimp only [bind,Except.bind] at loops
      rw [loops]
      generalize (forIn t.windows _ _ : Result PUnit) = bodies
      have twice := congrArg (repeated ∅) keys
      cases bodies with
      | error e =>
        dsimp only
        split
        · rename_i key here
          split
          · rename_i key' there
            cases here.symm.trans (twice.trans there)
            exact .inl ⟨_,rfl,rfl⟩
          · rename_i there
            cases here.symm.trans (twice.trans there)
        · rename_i here
          split
          · rename_i there
            cases here.symm.trans (twice.trans there)
          · exact .inl ⟨e,rfl,rfl⟩
      | ok =>
        dsimp only
        split
        · rename_i key here
          split
          · rename_i key' there
            cases here.symm.trans (twice.trans there)
            exact .inl ⟨_,rfl,rfl⟩
          · rename_i there
            cases here.symm.trans (twice.trans there)
        · rename_i here
          split
          · rename_i there
            cases here.symm.trans (twice.trans there)
          · exact .inr ⟨_,_,rfl,rfl,rfl,rfl⟩

end LeanGtk
