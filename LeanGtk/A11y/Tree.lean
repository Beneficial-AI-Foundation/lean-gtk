import LeanGtk.A11y.Roles
import LeanGtk.Tree.ToLayout

/-! # Accessibility for one installed layout (Plan.md §3.2, §4.9 X-1, X-3, X-4)

The ordered node table and the child links describe the same tree. Every
occurrence, including a hidden or disabled node, keeps its presentation index.
There is no cached model, action closure or independently updated geometry.
-/

namespace LeanGtk.A11y

variable {μ : Type} {lim : Limits}

/-- Bridge-facing state and topology. Bounds are window coordinates. Clipping
controls visibility without changing the original frame. -/
structure Entry where
  id : NodeId
  children : Array NodeId
  role : Role
  name : String
  value : Option String
  bounds : Rect
  visibleBounds : Rect
  hidden : Bool
  disabled : Bool
  focused : Bool
  checked : Option Bool
  expanded : Option Bool
  actions : List ActionKind
  deriving DecidableEq, Repr

/-- Complete accessible presentation, linked by retained identity. -/
structure Tree where
  root : NodeId
  entries : List Entry
  deriving DecidableEq, Repr

/-- Parent followed by each child's subtree in sibling order. -/
def preorder (t : LaidOut μ lim) : List (LaidOut μ lim) :=
  t :: t.children.attach.toList.flatMap (fun child => preorder child.val)
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases t
  simp at h ⊢
  omega

private def collect (t : LaidOut μ lim) (acc : List (LaidOut μ lim)) : List (LaidOut μ lim) :=
  t.children.attach.toList.foldl (fun xs child => collect child.val xs) (t :: acc)
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases t
  simp at h ⊢
  omega

/-- All nodes before the keyboard focus eligibility filter, in traversal order. -/
def nodes (t : LaidOut μ lim) : List (LaidOut μ lim) := (collect t []).reverse

private theorem collect_eq (t : LaidOut μ lim) (acc : List (LaidOut μ lim)) :
    collect t acc = (preorder t).reverse ++ acc := by
  rw [collect,preorder,List.reverse_cons,List.append_assoc,List.singleton_append]
  generalize (t :: acc) = start
  generalize t.children.attach.toList = children
  induction children generalizing start with
  | nil => rfl
  | cons child rest ih =>
    rw [List.foldl_cons,ih,collect_eq child.val,List.flatMap_cons,List.reverse_append,
      List.append_assoc]
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases t
  simp at h ⊢
  omega

/-- The executable focus traversal agrees with recursive document order. -/
theorem nodes_eq (t : LaidOut μ lim) : nodes t = preorder t := by
  simp [nodes,collect_eq]

/-- Inherited hidden and disabled states apply to the entire subtree. -/
def hidden (t : LaidOut μ lim) : Bool :=
  t.style.hidden || t.source.props.hidden || t.source.props.opacity == 0 ||
    decide t.visibleFrame.IsEmpty

/-- The final disabled state, including an inherited restriction. -/
def disabled (t : LaidOut μ lim) : Bool := t.style.disabled || t.source.props.disabled

/-- Focus can be requested independently of protected activation. No disabled
or hidden target offers an action. -/
def supports (t : LaidOut μ lim) (policy : Policy μ) (action : ActionKind) : Bool :=
  !hidden t && !disabled t && match action with
    | .focus => policy.focusable t.source
    | .increment => !policy.secure t.id &&
        (t.source.handlers.onAdjust.bind (· .increment)).isSome
    | .decrement => !policy.secure t.id &&
        (t.source.handlers.onAdjust.bind (· .decrement)).isSome
    | .minimum => !policy.secure t.id &&
        (t.source.handlers.onAdjust.bind (· .minimum)).isSome
    | .maximum => !policy.secure t.id &&
        (t.source.handlers.onAdjust.bind (· .maximum)).isSome
    | .pageUp => !policy.secure t.id &&
        (t.source.handlers.onAdjust.bind (· .pageUp)).isSome
    | .pageDown => !policy.secure t.id &&
        (t.source.handlers.onAdjust.bind (· .pageDown)).isSome
    -- Continuous requests are parameterized. A particular sample may
    -- saturate and be declined by the handler without emitting a message.
    | .point => !policy.secure t.id && roleOf t.source == .slider &&
        t.source.handlers.onAdjust.isSome
    | .wheel => !policy.secure t.id &&
        (roleOf t.source == .slider || roleOf t.source == .spinButton) &&
        t.source.handlers.onAdjust.isSome
    | .activate => !policy.secure t.id && t.source.handlers.onTap.isSome
    -- A new value for a secret would show whether it is the old one: only then does the editor stay as it is.
    | .setValue => !policy.secure t.id && t.source.handlers.secretInput.isNone &&
        t.source.handlers.onChange.isSome

/-- Describe exactly the state and geometry of one presented occurrence. -/
def describe (focus : Option NodeId) (policy : Policy μ) (t : LaidOut μ lim) : Entry :=
  { id := t.id, children := t.children.map LaidOut.id
    role := roleOf t.source, name := nameOf t.source, value := valueOf t.source
    bounds := t.frame, visibleBounds := t.visibleFrame
    hidden := hidden t, disabled := disabled t, focused := focus == some t.id
    checked := t.source.props.checked, expanded := t.source.props.expanded
    actions := [.activate,.setValue,.focus,.increment,.decrement,
                .minimum,.maximum,.pageUp,.pageDown,.point,.wheel].filter (supports t policy) }

/-- Derive the tree solely from the current presentation and window focus. -/
def derive (root : LaidOut μ lim) (focus : Option NodeId := none) (policy : Policy μ := {}) :
    Tree :=
  ⟨root.id,(nodes root).map (describe focus policy)⟩

/-- The same indices exist in both trees. No role or state filters a node out. -/
theorem order (root : LaidOut μ lim) (focus : Option NodeId) (policy : Policy μ) :
    let tree := derive root focus policy
    tree.root = root.id ∧ tree.entries.length = (nodes root).length ∧
    tree.entries.map Entry.id = (preorder root).map LaidOut.id ∧
    ∀ i : Nat, tree.entries[i]? = (nodes root)[i]?.map (describe focus policy) := by
  refine ⟨rfl,List.length_map _,?_,fun i => List.getElem?_map⟩
  simp only [derive,nodes_eq,List.map_map]
  rfl

/-- Query a unique identity. A malformed duplicate is ambiguous, even when
only one of its occurrences is currently enabled. -/
def Tree.lookup (tree : Tree) (id : NodeId) : Option Entry :=
  match tree.entries.filter (fun e => e.id == id) with
  | [e] => some e
  | _ => none

/-! ## No entry depends on the composition of the picture -/

/-- A composition at the root changes no other view of the traversal. -/
theorem nodes_drawn (t : LaidOut μ lim) (c : Option Composition) :
    ∃ rest, nodes t = t :: rest ∧ nodes {t with composition := c} = {t with composition := c} :: rest := by
  refine ⟨_,by rw [nodes_eq,preorder],?_⟩
  rw [nodes_eq,preorder]

/-- The accessible tree of a picture that is drawn is that of its layout. -/
theorem derive_drawn (t : LaidOut μ lim) (c : Option Composition) (focus : Option NodeId) (policy : Policy μ) :
    derive {t with composition := c} focus policy = derive t focus policy := by
  obtain ⟨rest,one,two⟩ := nodes_drawn t c
  rw [derive,derive,one,two]
  rfl

/-! ## No entry depends on a private text (review/PLAN.md §4b) -/

private theorem preorder_cover (g : String → String) (t : LaidOut μ lim) :
    preorder (t.cover g) = (preorder t).map (LaidOut.cover g) := by
  induction t using Nested.induct with | step t ih =>
  have walk (t : LaidOut μ lim) : preorder t = t :: t.children.toList.flatMap preorder := by
    have plain : t.children.toList = t.children.attach.toList.map Subtype.val := by simp
    rw [preorder,plain,List.flatMap_map]
  rw [walk,walk t,LaidOut.cover_children,Array.toList_map,List.flatMap_map,List.map_cons,List.map_flatMap]
  refine congrArg (_ :: ·) ?_
  rw [List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun c m => ih c m)

/-- The views of a covered tree are the covered views, in the same order. -/
theorem nodes_cover (g : String → String) (t : LaidOut μ lim) :
    nodes (t.cover g) = (nodes t).map (LaidOut.cover g) := by rw [nodes_eq,nodes_eq,preorder_cover]

/-- The policy does not look at the private text of a view. The function of the host for the focus could. -/
def Policy.Blind (g : String → String) (p : Policy μ) : Prop := ∀ r, p.focusable (r.cover g) = p.focusable r

/-- The ordinary policy does not. -/
theorem Policy.blind (g : String → String) : ({} : Policy μ).Blind g := fun r => by
  simp only [Retained.cover_kind,Retained.cover_handlers,Handlers.cover_onTap,Handlers.cover_onChange,
    Handlers.cover_onAdjust]

/-- Which actions a view offers does not depend on a private text. -/
theorem supports_cover (g : String → String) (policy : Policy μ) (blind : policy.Blind g) (t : LaidOut μ lim) (a : ActionKind) :
    supports (t.cover g) policy a = supports t policy a := by
  have role : roleOf (t.source.cover g) = roleOf t.source := by
    simp only [roleOf,Retained.cover_kind,Retained.cover_props,Retained.cover_handlers,Handlers.cover_onTap,
      Handlers.cover_onChange]
  simp only [supports,hidden,disabled,LaidOut.cover_style,LaidOut.cover_source,LaidOut.cover_visibleFrame,
    LaidOut.cover_id,Retained.cover_props,Retained.cover_handlers,role,blind t.source,
    Handlers.cover_onTap,Handlers.cover_onChange,Handlers.cover_onAdjust,Handlers.cover_isNone]

/-- What a screen reader hears of one view does not depend on its private text. -/
theorem describe_cover (g : String → String) (focus : Option NodeId) (policy : Policy μ)
    (blind : policy.Blind g) (t : LaidOut μ lim) : describe focus policy (t.cover g) = describe focus policy t := by
  have role : roleOf (t.source.cover g) = roleOf t.source := by
    simp only [roleOf,Retained.cover_kind,Retained.cover_props,Retained.cover_handlers,Handlers.cover_onTap,
      Handlers.cover_onChange]
  have able (a : ActionKind) : supports (t.cover g) policy a = supports t policy a := supports_cover g policy blind t a
  have kids : (t.children.map (LaidOut.cover g)).map LaidOut.id = t.children.map LaidOut.id := by
    simp [Function.comp_def]
  simp only [describe,hidden,disabled,nameOf,valueOf,LaidOut.cover_style,LaidOut.cover_source,LaidOut.cover_frame,
    LaidOut.cover_visibleFrame,LaidOut.cover_id,LaidOut.cover_children,Retained.cover_kind,Retained.cover_props,
    role,kids,funext able]

/-- **A screen reader gets the same tree whatever the private texts are.** -/
theorem derive_cover (g : String → String) (root : LaidOut μ lim) (focus : Option NodeId) (policy : Policy μ)
    (blind : policy.Blind g) : derive (root.cover g) focus policy = derive root focus policy := by
  simp only [derive,nodes_cover,LaidOut.cover_id,List.map_map]
  exact congrArg _ (List.map_congr_left fun t _ => describe_cover g focus policy blind t)

end LeanGtk.A11y
