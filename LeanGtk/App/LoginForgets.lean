import LeanGtk.App.LoginLogout
import LeanGtk.App.LoginTurn.Sole

/-! # What the runtime holds after a logout (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4c)

No running code uses this module. -/

namespace LeanGtk

variable {μ α : Type} {lim : Limits}

/-! ## The identities in a tree -/

/-- What holds of every identity of a tree holds of every view that is alive in it. -/
theorem Lifecycle.alive_every {Q : NodeId → Prop} {r : Retained μ} (h : Nested.Every (fun u : Retained μ => Q u.id) r) {i : NodeId}
    (alive_ : alive (roster (some r)) i = true) : Q i := by
  have rows (r : Retained μ) (h : Nested.Every (fun u : Retained μ => Q u.id) r) (acc : Array (NodeId × Handlers μ))
      (before : ∀ x ∈ acc, Q x.1) : ∀ x ∈ gather r acc, Q x.1 := by
    induction r using Nested.induct generalizing acc with | step r ih =>
    rw [gather,← Array.foldl_toList]
    have start : ∀ x ∈ acc.push (r.id,r.handlers), Q x.1 := by
      intro x mem
      rcases Array.mem_push.mp mem with mem | rfl
      · exact before x mem
      · exact h.own
    generalize acc.push (r.id,r.handlers) = b at start
    generalize r.children.attach.toList = cs
    induction cs generalizing b with
    | nil => exact start
    | cons c cs more =>
      have mem : c.val ∈ Nested.kids r := Array.mem_toList_iff.mpr c.property
      exact more _ (ih c.val mem (h.kid mem) _ start)
  unfold alive roster at alive_
  simp only [Std.HashMap.contains_ofList,List.contains_iff_mem,List.mem_map] at alive_
  obtain ⟨x,mem,rfl⟩ := alive_
  exact rows r h #[] (by simp) x (Array.mem_toList_iff.mp mem)

/-- An identity comes from the declaration and the place. `Q` is asked for each place that the children may get. -/
theorem Reconcile.atPath_ids {Q : NodeId → Prop} (resolve : Resolver μ) (old : Option (Retained μ)) {n : Node μ} {path : IdPath}
    (own : Q (n.idAt path))
    (kids : ∀ (i : Nat) v, n.children[i]? = some v → ∀ old', Nested.Every (fun u : Retained μ => Q u.id)
      (atPath resolve old' v (path.child i (resolve (Retained.previous old) n.children i v).key))) :
    Nested.Every (fun u : Retained μ => Q u.id) (atPath resolve old n path) := by
  refine .node (P := fun u : Retained μ => Q u.id) (by rw [atPath_id]; exact own) fun c mem => ?_
  obtain ⟨i,at'⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp mem)
  rw [atPath_child] at at'
  obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp at'
  exact kids i v found _

/-- The declaration says whether a field is secret. -/
private theorem atPath_secret (resolve : Reconcile.Resolver μ) (old : Option (Retained μ)) (n : Node μ) (path : IdPath) :
    (Reconcile.atPath resolve old n path).isSecret = (n.handlers.secretInput.isSome || n.props.accessibilityRole == some .secureField) := by
  rw [Reconcile.atPath]; rfl

/-- A secret field is a part of the tree. -/
theorem Retained.secrets_part {i : NodeId} {r : Retained μ} : i ∈ r.secrets ↔ ∃ u, Nested.Part r u ∧ u.isSecret = true ∧ u.id = i := by
  induction r using Nested.induct with | step r ih =>
  rw [Retained.mem_secrets]
  constructor
  · rintro (⟨yes,same⟩ | ⟨c,mem,inner⟩)
    · exact ⟨r,.self,yes,same⟩
    · obtain ⟨u,part,rest⟩ := (ih c (Array.mem_toList_iff.mpr mem)).mp inner
      exact ⟨u,part.up (Array.mem_toList_iff.mpr mem),rest⟩
  · rintro ⟨u,part,yes,same⟩
    rcases part.cases with rfl | ⟨c,mem,inner⟩
    · exact .inl ⟨yes,same⟩
    · exact .inr ⟨c,Array.mem_toList_iff.mp mem,(ih c mem).mpr ⟨u,inner,yes,same⟩⟩

/-! ## A text field without a text -/

namespace Route

/-- **This editor holds no text**: not now, not to undo or redo, and no unfinished one of an input method or a Compose sequence. -/
def Editor.Blank (ed : Editor lim) : Prop :=
  ed.compose = .idle ∧ ed.input.composition = none ∧
    ∀ b ∈ ed.input.history.current :: ed.input.history.past ++ ed.input.history.future, b.text = ""

private theorem focusAt_shows (s : State μ lim α) (f : Focus.State) (m k : Bool) :
    (focusAt s f m none k).state.root = s.root ∧ (focusAt s f m none k).state.session = s.session := by
  dsimp only [focusAt]
  split <;> exact ⟨rfl,rfl⟩

/-- **What the editor may be, seen from the one before**: it is for a text field that is alive. If the views have no private text, it
is the one from before or an empty one. -/
def Leaves (s next : State μ lim α) : Prop := ∀ ed, next.editor = some ed → next.Place ed.owner ∧
  ((∀ root, next.root = some root → root.Each (Nature.Tells "")) →
    ed.Blank ∨ ∃ old, s.editor = some old ∧ old.owner = ed.owner ∧ old.input = ed.input ∧ old.compose = ed.compose)

theorem State.Place.alive {s : State μ lim α} {o : Lifecycle.Owner} (h : s.Place o) : Lifecycle.alive s.session.current o.id = true := by
  have life := h.2
  unfold Lifecycle.owner? at life
  split at life
  · assumption
  · cases life

/-- A change of the focus gives such an editor. -/
theorem focusAt_leaves (s : State μ lim α) (f : Focus.State) (m k : Bool) : Leaves s (focusAt s f m none k).state := by
  intro ed new
  unfold State.Place
  rw [(focusAt_shows ..).1,(focusAt_shows ..).2]
  dsimp only [focusAt] at new
  split at new
  rotate_left
  · cases new
  rename_i e ok
  cases new
  unfold syncEditor at ok
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  rotate_left
  · cases ok
  rename_i t found
  split at ok
  · cases ok
  rename_i kind
  have kind : t.node.source.kind = .textField := by simpa using kind
  split at ok
  rotate_left
  · cases ok
  rename_i o life
  have mine : o.id = t.id := owner_id life
  have place : s.Place o := ⟨by rw [mine]; exact kind,by rw [mine]; exact life⟩
  have text (told : ∀ root, s.root = some root → root.Each (Nature.Tells "")) : Field.singleLine ((t.node.source.handlers.secretInput.map (· ())).getD t.node.source.props.text) = "" := by
    have mem : ∃ r, s.root = some r ∧ t ∈ HitTarget.frontToBack r := by
      unfold focused at found
      obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨r,tree,found⟩ := Option.bind_eq_some_iff.mp found
      exact ⟨r,tree,List.mem_of_find?_eq_some found⟩
    obtain ⟨r,tree,mem⟩ := mem
    exact (fieldText_told (told r tree) mem (.inl kind)).trans Lined.empty.singleLine
  generalize kept : Option.filter _ _ = current at ok
  cases current with
  | some old =>
    obtain ⟨there,same⟩ := Option.filter_eq_some_iff.mp kept
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    cases ok
    exact ⟨place,fun _ => .inr ⟨old,there,same.1.1,rfl,rfl⟩⟩
  | none =>
    dsimp only at ok
    split at ok
    · rename_i b made
      cases ok
      have holds := TextBuffer.ofString_text made
      exact ⟨place,fun told => .inl ⟨rfl,rfl,by simpa [TextInput.start,EditHistory.start] using holds.trans (text told)⟩⟩
    · cases ok

/-- A request for the focus after it changes nothing here. -/
theorem Leaves.request {s t : State μ lim α} (before : t.editor = s.editor ∨ Leaves s t) (cfg : Config μ lim α) (id : NodeId) :
    Leaves s (requestFocus cfg t id).state := by
  intro ed new
  obtain ⟨place,rest⟩ := focusAt_leaves _ _ _ _ ed new
  refine ⟨place,fun told => ?_⟩
  rcases rest told with blank | ⟨old,here,owner,input,compose⟩
  · exact .inl blank
  · rcases before with same | before
    · exact .inr ⟨old,same ▸ here,owner,input,compose⟩
    · rw [show (requestFocus cfg t id).state.root = t.root from (focusAt_shows ..).1] at told
      rcases (before old here).2 told with ⟨a,b,c⟩ | ⟨first,there,owner',input',compose'⟩
      · exact .inl ⟨compose ▸ a,input ▸ b,input ▸ c⟩
      · exact .inr ⟨first,there,owner'.trans owner,input'.trans input,compose'.trans compose⟩

end Route

/-- **The text field after a published view.** -/
private theorem Runtime.Installed.leaves {σ : Type} {s next : Runtime.State σ μ lim} (h : Runtime.Installed s next) :
    Route.Leaves s.host.route next.host.route := by
  obtain ⟨_,cfg,cfg',r,before,now,x,after⟩ := h
  have same : r.editor = s.host.route.editor := by
    rcases before with rfl | ⟨cfg,k,rfl⟩
    · rfl
    · exact (Route.rescale_stands cfg (s.host.route.arm s.stagedDrag) k).1
  obtain ⟨c,editor,_,tree,session,_,_,line,_⟩ := Route.present_focus_at cfg r now x (s.renewal == .due)
  have first : Route.Leaves s.host.route (Route.present cfg r now x (s.renewal == .due)).state := by
    intro ed new
    rw [line] at new
    obtain ⟨place,rest⟩ := Route.focusAt_leaves _ _ _ _ ed new
    refine ⟨?_,fun told => (rest ?_).imp_right fun ⟨old,here,rest⟩ => ⟨old,?_,rest⟩⟩
    · unfold Route.State.Place at place ⊢; rw [session]; exact place
    · rw [tree] at told; exact told
    · rw [← same,← editor]; exact here
  rcases after with eq | ⟨id,eq⟩ <;> rw [eq]
  · exact first
  · exact .request (.inr first) cfg' id

/-- **A published window has the tree of its declaration**, and what is alive in it is a part of this tree. -/
private theorem Runtime.publishWindow_ids {mode : Mode μ} {s : State Unit μ lim} {w : WindowSpec μ} {subs : List (Sub μ)}
    (yes : (publishWindow mode s w subs).published = true) :
    ∃ t, mode.prepare lim s.tree w.content = .ok t ∧ (publishWindow mode s w subs).state.tree = some t ∧
      ∀ Q : NodeId → Prop, Nested.Every (fun u : Retained μ => Q u.id) t → ∀ i,
        Lifecycle.alive (publishWindow mode s w subs).state.host.route.session.current i = true → Q i := by
  obtain ⟨_,f,a,built,made,_,session,tree⟩ := publishWindow_installed _ _ _ _ yes
  refine ⟨f.tree,(Snapshot.buildWith_ok _ _ _ _ _ _ built).2.2.1,tree,fun Q all i lives => ?_⟩
  rw [session] at lives
  have source : (s.bounded w (a.frame (s.framed w)).layout.root).source = (a.frame (s.framed w)).layout.root.source := by
    unfold State.bounded; split <;> rfl
  have parts := State.prepare_fits made
  have whole := (build_fits built).2.1
  have own : (a.frame (s.framed w)).layout.root.source.id = f.tree.id := by
    obtain ⟨_,_,_,_,_,project⟩ := WindowAnimation.State.publish_ok _ _ _ _ _ (State.prepare_ok _ f a made).1
    obtain ⟨_,_,_,_,rest⟩ := WindowAnimation.State.project_ok _ _ _ _ _ project
    have live := a.layers.live_id (a.source (s.framed w).cfg.context) (s.framed w).animation.clock.animation
      (s.framed w).animation.forceReduce []
    have base : a.base.frame.layout.root.id = f.layout.root.id := by
      split at rest
      · rw [rest]
      · rw [rest.1]; exact Option.some.inj (LaidOut.present_id _ _ _ [])
    rw [← whole]
    exact (Option.some.inj live).trans base
  refine Lifecycle.alive_every (r := (s.bounded w (a.frame (s.framed w)).layout.root).source) ?_ lives
  rw [source]
  refine .node (P := fun u : Retained μ => Q u.id) (own ▸ all.own) fun c mem => all.kid ?_
  change c ∈ f.tree.children.toList
  rw [← whole,← parts.2.2.2]; exact mem

namespace Login
open WindowRoster Windows Windows.History

/-! ## The tree of the sign-in program -/

/-- The identity of the password field with this number. -/
def fieldId (k : Nat) : NodeId := ⟨((IdPath.root.child 0).child 0).child 1 (some (Storable.encode k)),.textField,none⟩

theorem fieldId_inj {j k : Nat} (h : fieldId j = fieldId k) : j = k := by
  unfold fieldId IdPath.child at h
  injection h with h
  injection h with h
  injection h with h
  injection h with h
  have := congrArg (Storable.decode (α := Nat)) h
  rw [Storable.decode_encode,Storable.decode_encode] at this
  exact Option.some.inj this

/-- Neither a text field nor a view for a secret. -/
def NoField (u : Nature Msg) : Prop := u.kind ≠ .textField ∧ (u.handlers.secretInput.isSome || u.role == some .secureField) = false

theorem NoField.tells {u : Nature Msg} (h : NoField u) (text : String) : u.Tells text := by
  rintro (no | no)
  · exact absurd no h.1
  · rw [h.2] at no; cases no

/-- A block without two equal keys keeps the key of each child. -/
private theorem resolve_key {old : Array (Retained Msg)} {xs : Array (Node Msg)} (apart : Keyed.duplicate? xs = none) (i : Nat)
    (v : Node Msg) : (Keyed.resolve old xs i v).key = v.key := by
  unfold Keyed.resolve
  rw [apart]
  dsimp only
  cases v.key <;> rfl

/-- The only view of the program that takes text, or that is secret, is the password field of the main window. -/
private theorem field_part (account : String) (m : Model) :
    (∀ n ∈ (main account m).nodes.toList, n.Each fun u => (u.handlers.secretInput.isSome || u.role == some .secureField) = true →
      u.kind = .textField) ∧
    (∀ n ∈ (status m.shown).nodes.toList, n.Each NoField) ∧
    (m.shown.phase = .signedIn → ∀ n ∈ (main account m).nodes.toList, n.Each NoField) := by
  obtain ⟨⟨phase,failed,number⟩,s⟩ := m
  refine ⟨?_,?_,fun inside => ?_⟩
  · cases phase
    all_goals
      repeat' first
        | exact List.forall_mem_nil _
        | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
        | refine Nested.Every.node (α := Node Msg) ?_ ?_
    all_goals first
      | exact fun _ => rfl
      | exact fun no => by cases no
  · repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
      | refine Nested.Every.node (α := Node Msg) ?_ ?_
    all_goals exact ⟨nofun,rfl⟩
  · cases inside
    repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
      | refine Nested.Every.node (α := Node Msg) ?_ ?_
    all_goals exact ⟨nofun,rfl⟩

/-- The tree of the main window while nobody is signed in. -/
private theorem signedOut_tree (account : String) (failed : Bool) (k : Nat) (s : Secret) (old : Option (Retained Msg)) :
    let t := Reconcile.withResolver Keyed.resolve old (main account ⟨⟨.signedOut,failed,k⟩,s⟩).one
    Nested.Every (fun u : Retained Msg => u.id.kind = .textField → u.id = fieldId k) t ∧ fieldId k ∈ t.secrets := by
  let field : Node Msg := (s.field "Password" (Msg.typed k)).one.keyed k
  let row : Node Msg := (HStack (spacing := 8) do
    Button "Sign in" Msg.submit
    Button "Cancel" (Msg.act .cancel)).one
  let said : Node Msg := (Text (if failed then "Wrong password." else "Enter your password.")).one
  let column : Node Msg := {kind := .vstack,props := {spacing := 10,alignment := {horizontal := .center}}
                            children := #[(Text s!"Account: {account}").one,field,said,row]}
  have shape : (main account ⟨⟨.signedOut,failed,k⟩,s⟩).one =
      {kind := .padding,props := {padding := .uniform 16},children := #[column]} := rfl
  have apart : Keyed.duplicate? column.children = none := by
    rw [Keyed.duplicate_none]
    show [Storable.encode k].Nodup
    simp
  intro t
  have ids : ∀ {n : Node Msg} {old : Option (Retained Msg)} {path : IdPath}, n.Each (fun u => u.kind ≠ .textField) →
      Nested.Every (fun u : Retained Msg => u.id.kind = .textField → u.id = fieldId k) (Reconcile.atPath Keyed.resolve old n path) :=
    fun all => Nested.Every.mono (fun _ no yes => absurd yes no) (Reconcile.atPath_each _ _ _ all)
  have plain : (Text s!"Account: {account}").one.Each (fun u : Nature Msg => u.kind ≠ .textField) ∧
      said.Each (fun u => u.kind ≠ .textField) ∧ row.Each fun u => u.kind ≠ .textField := by
    refine ⟨?_,?_,?_⟩
    all_goals
      repeat' first
        | exact List.forall_mem_nil _
        | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
        | refine Nested.Every.node (α := Node Msg) ?_ ?_
    all_goals exact nofun
  have only {n : Node Msg} {one : Node Msg} (kids : n.children = #[one]) (i : Nat) (v : Node Msg)
      (found : n.children[i]? = some v) : i = 0 ∧ v = one := by
    rw [kids] at found
    cases i with
    | zero => exact ⟨rfl,(Option.some.inj found).symm⟩
    | succ i => simp at found
  -- The keys of the places on the way to the field.
  have top (old : Array (Retained Msg)) : (Keyed.resolve old #[column] 0 column).key = none := by
    rw [resolve_key]
    · rw [Keyed.duplicate_none]; show ([] : List Value).Nodup; simp
  have mid (old : Array (Retained Msg)) : (Keyed.resolve old column.children 1 field).key = some (Storable.encode k) := by
    rw [resolve_key apart]; rfl
  unfold t Reconcile.withResolver
  rw [shape]
  constructor
  · refine Reconcile.atPath_ids (Q := fun i => i.kind = .textField → i = fieldId k) _ _ (fun no => by cases no) fun i v found old' => ?_
    obtain ⟨rfl,rfl⟩ := only rfl i v found
    refine Reconcile.atPath_ids (Q := fun i => i.kind = .textField → i = fieldId k) _ _ (fun no => by cases no) fun i v found old' => ?_
    match i,found with
    | 0,found => cases found; exact ids plain.1
    | 1,found =>
      obtain rfl : v = field := (Option.some.inj found).symm
      rw [mid]
      refine Reconcile.atPath_ids (Q := fun i => i.kind = .textField → i = fieldId k) _ _ (fun _ => ?_) fun i v found => by cases found
      dsimp only
      rw [top]
      rfl
    | 2,found => cases found; exact ids plain.2.1
    | 3,found => cases found; exact ids plain.2.2
    | _+4,found => cases found
  · refine (Retained.mem_secrets _ _).mpr (.inr ⟨_,Array.mem_of_getElem? (i := 0) (by rw [Reconcile.atPath_child]; rfl),?_⟩)
    refine (Retained.mem_secrets _ _).mpr (.inr ⟨_,Array.mem_of_getElem? (i := 1) (by rw [Reconcile.atPath_child]; rfl),?_⟩)
    refine (Retained.mem_secrets _ _).mpr (.inl ⟨atPath_secret .. |>.trans rfl,?_⟩)
    rw [Reconcile.atPath_id]
    dsimp only
    erw [mid,top]
    rfl

private theorem one_congr {v w : View Msg} (same : v.nodes = w.nodes) : v.one = w.one := by
  exact congrArg (fun ns : Array (Node Msg) => if h : ns.size = 1 then ns[0] else Node.group ns) same

/-- **The tree of a declared window**: its only text field and its only secret is the password field of that model, if it has one. -/
theorem declared_tree {account : String} {m : Model} {o : Owner} {x : WindowSpec Msg} (made : Declares account m o x)
    {old : Option (Retained Msg)} {t : Retained Msg} (ok : Runtime.Mode.ordinary.prepare lim old x.content = .ok t) :
    Nested.Every (fun u : Retained Msg => u.id.kind = .textField → u.id = fieldId m.shown.field) t ∧
      ((∀ n ∈ x.content.nodes, n.Each NoField) ∨ fieldId m.shown.field ∈ t.secrets) ∧
      ∀ i ∈ t.secrets, i = fieldId m.shown.field := by
  have tree : t = Reconcile.withResolver Keyed.resolve old x.content.one := by
    simp only [Runtime.Mode.prepare,Snapshot.keyed,ViewM.checked,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i done
    split at done <;> cases done
    exact (Except.ok.inj ok).symm
  have kinds {xs : Array (Node Msg)} (eq : x.content.nodes = xs) (field : ∀ n ∈ xs.toList, n.Each fun u : Nature Msg =>
      (u.handlers.secretInput.isSome || u.role == some .secureField) = true → u.kind = .textField)
      (ids : Nested.Every (fun u : Retained Msg => u.id.kind = .textField → u.id = fieldId m.shown.field) t) :
      ∀ i ∈ t.secrets, i = fieldId m.shown.field := by
    intro i mem
    obtain ⟨u,part,yes,rfl⟩ := Retained.secrets_part.mp mem
    have all : t.Each fun u : Nature Msg => (u.handlers.secretInput.isSome || u.role == some .secureField) = true → u.kind = .textField := by
      rw [tree]
      refine Reconcile.atPath_each _ _ _ (ViewM.one_each (fun no => by cases no) fun n mem => field n ?_)
      exact Array.mem_toList_iff.mpr (eq ▸ mem)
    exact ids u part (all u part yes)
  have parts := field_part account m
  have empty {xs : Array (Node Msg)} (eq : x.content.nodes = xs) (none_ : ∀ n ∈ xs.toList, n.Each NoField) :
      Nested.Every (fun u : Retained Msg => u.id.kind = .textField → u.id = fieldId m.shown.field) t ∧
      ((∀ n ∈ x.content.nodes, n.Each NoField) ∨ fieldId m.shown.field ∈ t.secrets) ∧
      ∀ i ∈ t.secrets, i = fieldId m.shown.field := by
    have ids : Nested.Every (fun u : Retained Msg => u.id.kind = .textField → u.id = fieldId m.shown.field) t := by
      have all : t.Each NoField := by
        rw [tree]
        exact Reconcile.atPath_each _ _ _ (ViewM.one_each ⟨nofun,rfl⟩ fun n mem => none_ n (Array.mem_toList_iff.mpr (eq ▸ mem)))
      exact all.mono fun _ h yes => absurd yes h.1
    exact ⟨ids,.inl fun n mem => none_ n (Array.mem_toList_iff.mpr (eq ▸ mem)),
      kinds eq (fun n mem => (none_ n mem).mono fun u h yes => by rw [h.2] at yes; cases yes) ids⟩
  rcases made with ⟨_,eq⟩ | eq
  · cases phase : m.shown.phase with
    | signedIn => exact empty eq (parts.2.2 phase)
    | signedOut =>
      have := signedOut_tree account m.shown.failed m.shown.field m.secret old
      have same : (⟨⟨.signedOut,m.shown.failed,m.shown.field⟩,m.secret⟩ : Model) = m := by
        obtain ⟨⟨_,_,_⟩,_⟩ := m; cases phase; rfl
      rw [same,← one_congr eq,← tree] at this
      exact ⟨this.1,.inr this.2,kinds eq parts.1 this.1⟩
  · exact empty eq parts.2.1

/-- A declaration that was accepted has views that can be prepared. -/
theorem checked_valid {s : Scene Msg} {scale : Scale} {ws : WindowSet Msg} (ok : s.checked lim scale = .ok ws) :
    ∀ w ∈ ws.windows, ∃ n, w.content.checked lim = .ok n := by
  have loop : ∀ (xs : List (WindowSpec Msg)) (b : PUnit), (forIn xs b fun (w : WindowSpec Msg) _ => do
      let _ ← w.content.checked lim
      pure (ForInStep.yield PUnit.unit) : Result PUnit) = .ok b → ∀ w ∈ xs, ∃ n, w.content.checked lim = .ok n := by
    intro xs
    induction xs with
    | nil => exact fun _ _ w no => by cases no
    | cons x xs ih =>
      intro b done w mem
      rw [List.forIn_cons] at done
      cases one : x.content.checked lim with
      | error e => simp only [one,bind,Except.bind] at done; cases done
      | ok n =>
        simp only [one,bind,Except.bind,pure,Except.pure] at done
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨n,one⟩
        · exact ih _ done w mem
  rw [Scene.checked_windows ok]
  simp only [Scene.checked,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | skip
  rename_i done
  exact loop _ _ done

/-! ## One window -/

/-- **This window holds no text of a password**: not in its views, and not in the editor of a field. -/
structure Clean (w : WindowState Msg lim) : Prop where
  root : ∀ r, w.host.route.root = some r → r.Each (Nature.Tells "")
  tree : ∀ t, w.tree = some t → t.Each (Nature.Tells "")
  editor : ∀ ed, w.host.route.editor = some ed → ed.Blank

/-- **The views of this window are from fields up to this number**, or it has none. Either they have no field, or the tree has one
that a view for a later field has not. -/
def Upto (k : Nat) (w : WindowState Msg lim) : Prop :=
  w.host.route.root = none ∧ w.tree = none ∨
    (∀ i, Lifecycle.alive w.host.route.session.current i = true → i.kind = .textField → ∃ j, j ≤ k ∧ i = fieldId j) ∧
      (∀ ed, w.host.route.editor = some ed → ∃ j, j ≤ k ∧ ed.owner.id = fieldId j) ∧
      (((∀ r, w.host.route.root = some r → r.Each NoField) ∧ ∀ t, w.tree = some t → t.Each NoField) ∨
        ∃ t j, w.tree = some t ∧ j ≤ k ∧ fieldId j ∈ t.secrets)

theorem Upto.mono {j k : Nat} (le : j ≤ k) {w : WindowState Msg lim} (h : Upto j w) : Upto k w :=
  have up {i : NodeId} : (∃ n, n ≤ j ∧ i = fieldId n) → ∃ n, n ≤ k ∧ i = fieldId n := fun ⟨n,small,eq⟩ => ⟨n,Nat.le_trans small le,eq⟩
  h.imp_right fun h => ⟨fun i lives kind => up (h.1 i lives kind),fun ed here => up (h.2.1 ed here),
    h.2.2.imp_right fun ⟨t,i,x,small,y⟩ => ⟨t,i,x,Nat.le_trans small le,y⟩⟩

/-- Two retained trees with the same secrets and natures, or none. -/
def Redrawn (v w : Option (Retained Msg)) : Prop :=
  v = none ∧ w = none ∨ ∃ s t, v = some s ∧ w = some t ∧ (∀ i ∈ s.secrets, i ∈ t.secrets) ∧ ∀ R : Nature Msg → Prop, s.Each R → t.Each R

theorem Redrawn.refl (v : Option (Retained Msg)) : Redrawn v v := by
  cases v with
  | none => exact .inl ⟨rfl,rfl⟩
  | some t => exact .inr ⟨t,t,rfl,rfl,fun _ h => h,fun _ h => h⟩

theorem Redrawn.each {v w : Option (Retained Msg)} (h : Redrawn v w) {R : Nature Msg → Prop} (all : ∀ t, v = some t → t.Each R) :
    ∀ t, w = some t → t.Each R := by
  rcases h with ⟨_,none_⟩ | ⟨s,t,old,new,_,each⟩
  · exact fun _ h => (nomatch none_.symm.trans h)
  · intro _ h; cases new.symm.trans h; exact each R (all s old)

/-- New scroll positions make such a tree. -/
theorem Redrawn.scroll (out : ScrollMotion.Output) (session : Lifecycle.Session Msg) (v : Option (Retained Msg)) :
    Redrawn v (v.map (out.applyTo session)) := by
  cases v with
  | none => exact .inl ⟨rfl,rfl⟩
  | some s =>
    refine .inr ⟨s,_,rfl,rfl,fun i mem => Classical.byContradiction fun no => ?_,fun R => (out.applyTo_looks (P := fun _ => R) session s).mpr⟩
    have none_ : Nested.Every (fun u : Retained Msg => (u.handlers.secretInput.isSome || u.nature.role == some .secureField) = true → u.id ≠ i)
        (out.applyTo session s) := fun u part yes eq => no (Retained.secrets_part.mpr ⟨u,part,yes,eq⟩)
    obtain ⟨u,part,yes,eq⟩ := Retained.secrets_part.mp mem
    exact (out.applyTo_looks (P := fun q (n : Nature Msg) => (n.handlers.secretInput.isSome || n.role == some .secureField) = true → q ≠ i)
      session s).mp none_ u part yes eq

/-- Only the views count, and for whom the editor is. -/
theorem Upto.keep {k : Nat} {v w : WindowState Msg lim} (h : Upto k v) (root : w.host.route.root = v.host.route.root)
    (tree : Redrawn v.tree w.tree) (session : w.host.route.session = v.host.route.session)
    (editor : ∀ ed, w.host.route.editor = some ed →
      (∃ old, v.host.route.editor = some old ∧ old.owner = ed.owner) ∨ v.host.route.Place ed.owner) : Upto k w := by
  unfold Upto; rw [root,session]
  refine h.imp (fun h => ⟨h.1,?_⟩) fun h => ⟨h.1,fun ed here => ?_,h.2.2.imp (fun h => ⟨h.1,tree.each h.2⟩) fun ⟨t,j,here,small,mem⟩ => ?_⟩
  · rcases tree with ⟨_,none_⟩ | ⟨_,_,old,_⟩
    · exact none_
    · exact nomatch h.2.symm.trans old
  · rcases editor ed here with ⟨old,there,owner⟩ | place
    · exact owner ▸ h.2.1 old there
    · exact h.1 _ place.alive place.1
  · rcases tree with ⟨none_,_⟩ | ⟨s,t',old,new,same,_⟩
    · exact nomatch none_.symm.trans here
    · cases here.symm.trans old; exact ⟨t',j,new,small,same _ mem⟩

/-- A window without a text field has no editor. -/
private theorem no_editor {s : Route.State Msg lim SecureAction.State} (seat : s.Seated)
    (none_ : ∀ r, s.root = some r → r.Each NoField) : s.editor = none := by
  cases here : s.editor with
  | none => rfl
  | some ed =>
  exfalso
  obtain ⟨t,found,kind,_⟩ := seat.1 (by rw [here]; rfl)
  unfold Route.focused at found
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨r,tree,found⟩ := Option.bind_eq_some_iff.mp found
  exact (t.nature_of_mem (none_ r tree) (List.mem_of_find?_eq_some found)).1 kind

/-- So nothing there is a text of a password. -/
theorem Clean.fieldless {w : WindowState Msg lim} (seat : w.host.route.Seated) (root : ∀ r, w.host.route.root = some r → r.Each NoField)
    (tree : ∀ t, w.tree = some t → t.Each NoField) : Clean w :=
  ⟨fun r here u part => Nested.Every.mono (fun _ h => NoField.tells h _) (root r here u part),
    fun t here => Nested.Every.mono (fun _ h => NoField.tells h _) (tree t here),
    fun _ here => by rw [no_editor seat root] at here; cases here⟩

variable {account : String} {check : String → Outcome} {profile : Option Restricted.Profile}

/-- What a published window has: the views of its declaration. -/
private theorem slot_drawn {t : Machine lim} {x : Slot Msg × WindowState Msg lim}
    (pub : (post .ordinary (program account check) t x).published = true) :
    let q := (post .ordinary (program account check) t x).state
    Route.Leaves x.2.host.route q.host.route ∧ ∃ f, Runtime.Mode.ordinary.prepare lim x.2.tree x.1.window.content = .ok f ∧ q.tree = some f ∧
      (∀ Q : NodeId → Prop, Nested.Every (fun u : Retained Msg => Q u.id) f → ∀ i,
        Lifecycle.alive q.host.route.session.current i = true → Q i) ∧
      ∀ R : Nature Msg → Prop, R {kind := .group} → (∀ n ∈ x.1.window.content.nodes, n.Each R) →
        (∀ r, q.host.route.root = some r → r.Each R) ∧ f.Each R := by
  intro q
  have eq : post .ordinary (program account check) t x = _ := paint_published _ _ _ _ x pub
  rw [eq] at pub
  unfold q
  rw [eq]
  obtain ⟨_,f,a,built,made,shown,_⟩ := Runtime.publishWindow_installed _ _ _ _ pub
  obtain ⟨g,ready,tree,ids⟩ := Runtime.publishWindow_ids pub
  refine ⟨(Runtime.publishWindow_routed _ _ _ _ pub).leaves,g,ready,tree,ids,fun R group given => ⟨fun r root => ?_,?_⟩⟩
  · rw [root] at shown
    cases shown
    have same := (offeredWindow (remodelled (program account check) t) x.2).framed_tree x.1.window
    rw [← same.1,← same.2] at built
    exact Runtime.DrawsWindow.natures (x := ⟨_,_,_⟩) ⟨_,⟨f,a,built,made,rfl⟩,rfl⟩ group given
  · simp only [Runtime.Mode.prepare,Snapshot.keyed,bind,Except.bind,pure,Except.pure] at ready
    split at ready <;> try contradiction
    rename_i n done
    simp only [ViewM.checked,bind,Except.bind,pure,Except.pure] at done
    split at done <;> cases done
    rw [← Except.ok.inj ready]
    exact Reconcile.atPath_each _ _ _ (ViewM.one_each group given)

/-- What a window without a new view has: what it had, or nothing. -/
private theorem slot_kept {t : Machine lim} {x : Slot Msg × WindowState Msg lim}
    (pub : (post .ordinary (program account check) t x).published = false) :
    let q := (post .ordinary (program account check) t x).state
    (q.host.route.root = none ∧ q.tree = none ∧ (∀ i, Lifecycle.alive q.host.route.session.current i = false) ∧
        q.host.route.editor = none ∨
      q.host.route.root = x.2.host.route.root ∧ q.tree = x.2.tree ∧ q.host.route.session = x.2.host.route.session ∧
        (q.host.route.editor = none ∨ q.host.route.editor = x.2.host.route.editor ∨ ∃ cfg id, q.host.route = (Route.requestFocus cfg x.2.host.route id).state) ∧
        (refused (program account check) t = false → remodelled (program account check) t = true → x.2.host.queue.items = #[] →
          (offeredWindow true x.2).outlived .ordinary
            (Runtime.windowProgram x.1.window (heard (program account check) t x.1.window.key)) = false)) := by
  intro q
  have eq : post .ordinary (program account check) t x = if refused (program account check) t then
        let kept := x.2.keepView
        {kept with state.focus := none,state.renewal := .failed,state.host.route.behind := true}
      else if remodelled (program account check) t || x.2.dirty || x.2.cfg.target.force || x.2.focus.isSome then
        Runtime.publishWindow .ordinary (offeredWindow (remodelled (program account check) t) x.2) x.1.window
          (heard (program account check) t x.1.window.key)
      else {state := x.2} := rfl
  unfold q
  rw [eq] at pub ⊢
  split
  · rename_i bad; exact .inr ⟨rfl,rfl,rfl,.inr (.inl rfl),fun fine => by rw [bad] at fine; cases fine⟩
  rename_i good
  rw [ite_eq_right good] at pub
  split
  rotate_left
  · rename_i still
    exact .inr ⟨rfl,rfl,rfl,.inr (.inl rfl),fun _ new => absurd (by rw [new]; rfl) still⟩
  rename_i draw
  rw [ite_eq_left draw] at pub
  have line := Runtime.publishWindow_line _ _ _ _ pub
  have kept := Runtime.publishWindow_kept _ _ _ _ pub
  have gone := Runtime.publishWindow_withdrawn .ordinary (offeredWindow (remodelled (program account check) t) x.2) x.1.window
    (heard (program account check) t x.1.window.key)
  rw [pub] at gone
  dsimp only at line
  rcases line with ⟨line,⟨tree,root,editor,session⟩ | ⟨tree,stays,open_⟩⟩
  · refine .inl ⟨root,tree,fun i => ?_,editor⟩
    rw [session]
    refine Bool.eq_false_iff.mpr fun lives => ?_
    simp [Lifecycle.step,Lifecycle.advance,Lifecycle.alive,Lifecycle.roster] at lives
  · rw [stays] at kept gone
    have ending : (offeredWindow (remodelled (program account check) t) x.2).ending = false := by
      unfold Runtime.State.ending
      cases empty : (offeredWindow (remodelled (program account check) t) x.2).host.queue.items.isEmpty with
      | false => rfl
      | true => exact open_ empty
    rw [ending] at kept
    refine .inr ⟨kept.1.1,tree,kept.1.2,line,fun _ new idle => ?_⟩
    rw [new] at gone open_
    have empty : (offeredWindow true x.2).host.queue.items.isEmpty = true := by
      change x.2.host.queue.items.isEmpty = true
      rw [idle]; rfl
    rw [empty,open_ empty] at gone
    have gone := gone.symm
    simp only [Bool.not_false,Bool.true_and,Bool.and_eq_false_iff] at gone
    exact gone.resolve_left (by simp [offeredWindow])

/-- A new view for a field up to `k`. -/
theorem slot_upto {t : Machine lim} {x : Slot Msg × WindowState Msg lim} {k : Nat} {old : Model}
    (pub : (post .ordinary (program account check) t x).published = true)
    (made : Declares account old x.1.owner x.1.window) (le : old.shown.field ≤ k) :
    Upto k (post .ordinary (program account check) t x).state := by
  obtain ⟨leaves,f,ready,tree,alive,looks⟩ := slot_drawn pub
  obtain ⟨ids,views,_⟩ := declared_tree made ready
  have ids := alive (fun i => i.kind = .textField → i = fieldId old.shown.field) ids
  refine .inr ⟨fun i lives kind => ⟨_,le,ids i lives kind⟩,fun ed here => ⟨_,le,ids _ (leaves ed here).1.alive (leaves ed here).1.1⟩,
    views.imp (fun none_ => ?_) fun mem => ⟨f,_,tree,le,mem⟩⟩
  obtain ⟨root,all⟩ := looks NoField ⟨nofun,rfl⟩ none_
  exact ⟨root,fun t here => by rw [tree] at here; cases here; exact all⟩

/-- **A new view without a text of a password, for a field that is later than the old view**, or after a view without one. The
editor of the old field cannot go on, because its field is gone. -/
theorem slot_new {t : Machine lim} {x : Slot Msg × WindowState Msg lim} {k : Nat} {old : Model}
    (pub : (post .ordinary (program account check) t x).published = true) (made : Declares account old x.1.owner x.1.window)
    (before : Upto k x.2 ∧ x.2.host.route.Seated ∧ k < old.shown.field ∨ Clean x.2)
    (given : ∀ n ∈ x.1.window.content.nodes, n.Each (Nature.Tells "")) : Clean (post .ordinary (program account check) t x).state := by
  obtain ⟨leaves,f,ready,tree,alive,looks⟩ := slot_drawn pub
  obtain ⟨root,told⟩ := looks (Nature.Tells "") (fun yes => by simp at yes) given
  refine ⟨root,fun t here => by rw [tree] at here; cases here; exact told,fun ed here => ?_⟩
  obtain ⟨place,rest⟩ := leaves ed here
  rcases rest root with blank | ⟨last,there,owner,input,compose⟩
  · exact blank
  have kept (clean : last.Blank) : ed.Blank := ⟨compose ▸ clean.1,input ▸ clean.2.1,input ▸ clean.2.2⟩
  rcases before with ⟨⟨none_,_⟩ | ⟨_,edits,_⟩,seat,later⟩ | clean
  · rw [no_editor seat fun _ h => (nomatch none_.symm.trans h)] at there; cases there
  · exfalso
    have now := alive (fun i => i.kind = .textField → i = fieldId old.shown.field) (declared_tree made ready).1 _ place.alive place.1
    obtain ⟨n,few,eq⟩ := edits last there
    have := fieldId_inj ((owner ▸ eq).symm.trans now)
    omega
  · exact kept (clean.editor last there)

/-- A window without a new view stays what it was. -/
theorem slot_same {t : Machine lim} {x : Slot Msg × WindowState Msg lim} (pub : (post .ordinary (program account check) t x).published = false) :
    (∀ k, Upto k x.2 → Upto k (post .ordinary (program account check) t x).state) ∧
      (Clean x.2 → Clean (post .ordinary (program account check) t x).state) := by
  rcases slot_kept pub with ⟨root,tree,_,editor⟩ | ⟨root,tree,session,editor,_⟩
  · exact ⟨fun _ _ => .inl ⟨root,tree⟩,fun _ => ⟨fun _ h => (nomatch root.symm.trans h),fun _ h => (nomatch tree.symm.trans h),
      fun _ h => (nomatch editor.symm.trans h)⟩⟩
  · refine ⟨fun k before => before.keep root (tree ▸ .refl _) session fun ed here => ?_,fun before =>
      ⟨fun r h => before.root r (root ▸ h),fun r h => before.tree r (tree ▸ h),fun ed here => ?_⟩⟩
    · rcases editor with none_ | same | ⟨cfg,id,eq⟩
      · rw [none_] at here; cases here
      · exact .inl ⟨ed,same ▸ here,rfl⟩
      · have place := (Route.Leaves.request (.inl rfl) cfg id ed (eq ▸ here)).1
        unfold Route.State.Place at place
        rw [← eq,session] at place
        exact .inr place
    · rcases editor with none_ | same | ⟨cfg,id,eq⟩
      · rw [none_] at here; cases here
      · exact before.editor ed (same ▸ here)
      · rw [eq] at root here
        rcases (Route.Leaves.request (.inl rfl) cfg id ed here).2 fun r h => before.root r (root ▸ h) with blank | ⟨old,there,_,input,compose⟩
        · exact blank
        · have := before.editor old there
          exact ⟨compose ▸ this.1,input ▸ this.2.1,input ▸ this.2.2⟩

/-- **After a new declaration for a later field without a text, no window has a text of a password.** It got the new view, or its old
one went because the old field is gone. -/
theorem slot_forgets {t : Machine lim} {x : Slot Msg × WindowState Msg lim} {k : Nat} {old : Model} (before : Upto k x.2 ∨ Clean x.2)
    (seat : x.2.host.route.Seated) (idle : x.2.host.queue.items = #[]) (fine : refused (program account check) t = false)
    (new : remodelled (program account check) t = true) (made : Declares account old x.1.owner x.1.window)
    (valid : ∃ n, x.1.window.content.checked lim = .ok n) (later : k < old.shown.field)
    (given : ∀ n ∈ x.1.window.content.nodes, n.Each (Nature.Tells "")) : Clean (post .ordinary (program account check) t x).state := by
  cases pub : (post .ordinary (program account check) t x).published with
  | true => exact slot_new pub made (before.imp_left fun upto => ⟨upto,seat,later⟩) given
  | false =>
    rcases before with (⟨root,tree⟩ | ⟨_,_,⟨root,tree⟩ | ⟨f,j,tree,small,mem⟩⟩) | clean
    · exact (slot_same pub).2 (.fieldless seat (fun _ h => (nomatch root.symm.trans h)) fun _ h => (nomatch tree.symm.trans h))
    · exact (slot_same pub).2 (.fieldless seat root tree)
    · rcases slot_kept pub with ⟨root,tree,_,editor⟩ | ⟨_,_,_,_,stays⟩
      · exact ⟨fun _ h => (nomatch root.symm.trans h),fun _ h => (nomatch tree.symm.trans h),fun _ h => (nomatch editor.symm.trans h)⟩
      · exfalso
        obtain ⟨n,ok⟩ := valid
        have ready : Runtime.Mode.ordinary.prepare lim x.2.tree x.1.window.content = .ok (Reconcile.withResolver Keyed.resolve x.2.tree n) := by
          simp only [Runtime.Mode.prepare,Snapshot.keyed,ok,bind,Except.bind,pure,Except.pure]
        have gone := stays fine new idle
        rw [Bool.eq_false_iff] at gone
        refine gone ((Runtime.State.outlived_iff ..).mpr ⟨nofun,f,_,tree,ready,_,mem,fun again => ?_⟩)
        have := fieldId_inj ((declared_tree made ready).2.2 _ again)
        omega
    · exact (slot_same pub).2 clean

end Login
end LeanGtk
