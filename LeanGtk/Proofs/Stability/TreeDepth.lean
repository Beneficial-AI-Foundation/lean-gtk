import LeanGtk.Proofs.Security.PresentedInput
import LeanGtk.Proofs.Stability.AppKeptBounds
import LeanGtk.Spec.Stability.TreeDepth

/-! # Levels of every tree (Plan.md §4.1 S-4, review/PLAN.md §7c) -/

namespace LeanGtk.Proofs
open Presented

/-- By `Node.validate_depth`, `Node.validate_error` and `Node.validate_cut`. -/
theorem deep_tree_refused : Spec.deep_tree_refused := by
  intro μ lim n
  refine ⟨Node.validate_depth,fun deep => ?_,n.validate_cut lim,n.cut_depth _⟩
  cases bad : n.validate lim with
  | ok => exact absurd (Node.validate_depth bad) deep
  | error e =>
    obtain ⟨k,actual,most,rfl⟩ := Node.validate_error bad
    refine ⟨k,actual,most,rfl,fun old => ?_⟩
    simp only [Snapshot.keyed,ViewM.checked,ViewM.one_emit,bad,bind,Except.bind]

/-- By `Reconcile.atPath_depth`, `LocalState.render_depth` and `LocalState.write_depth`. -/
theorem reconcile_depth : Spec.reconcile_depth := by
  intro μ lim
  refine ⟨fun old view r ok => ?_,fun _ _ _ ok => LocalState.render_depth ok,
    fun _ _ _ _ ok => LocalState.write_depth ok⟩
  simp only [Snapshot.keyed,ViewM.checked,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i accepted
  split at accepted <;> cases accepted
  rename_i valid
  cases ok
  have same := Reconcile.atPath_depth Keyed.resolve old view.one (IdPath.root.child 0 view.one.key)
  exact ⟨(Node.validate_depth valid).congr same,same.1⟩

/-- By `Retained.toLayout_depth`, `MeasuredTree.place_depth` and `LaidOut.present_depth`. -/
theorem layout_depth : Spec.layout_depth := by
  intro μ lim r fonts env m measured
  obtain ⟨fits,_,depth,nodes,pass⟩ := Retained.toLayout_depth measured
  refine ⟨fits,depth,pass,fun c origin clip out placed => ?_⟩
  have h := (MeasuredTree.place_depth placed).2
  exact ⟨depth ▸ h.1,nodes ▸ h.2,fun s a => out.root.present_depth s a⟩

/-- By `LaidOut.paint_depth`, `PaintedTree.displayList_depth` and `Transitions.State.paint_fits`. -/
theorem paint_depth : Spec.paint_depth := by
  intro μ lim
  refine ⟨fun t scale input samples out painted => ?_,fun s src time viewport reduce out valid painted =>
    (s.paint_fits valid painted).depth_le⟩
  obtain ⟨two,depth,nodes,levels,count⟩ := LaidOut.paint_depth painted
  exact ⟨depth,nodes,two,levels,count,depth ▸ out.displayList_depth.2⟩

/-- By `HitTarget.paintOrder_depth`. -/
theorem hit_depth : Spec.hit_depth := by
  intro μ lim t
  refine ⟨(HitTarget.paintOrder_depth t []).1,fun p accept n hit => ?_⟩
  obtain ⟨_,before,after,order,_⟩ := (HitTarget.hit_iff t p accept n).mp hit
  have := (HitTarget.paintOrder_depth t []).2 n (by rw [order]; simp)
  simpa using this

private def PictureFits {μ : Type} {lim : Limits} (x : Picture μ lim) : Prop :=
  2 * Nested.depth x.root ≤ lim.treeDepth ∧ Nested.nodes x.root ≤ lim.nodes ∧
    Nested.Fits lim x.root.source

private theorem draws {σ μ ε ρ : Type} {lim : Limits} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {s : Runtime.State σ μ lim} {x : Picture μ lim} (h : Runtime.Draws mode p s x) : PictureFits x := by
  obtain ⟨f,a,built,made,rfl⟩ := h
  obtain ⟨tree,source,root,two⟩ := Runtime.build_fits built
  obtain ⟨_,depth,nodes,kids⟩ := Runtime.State.prepare_fits made
  refine ⟨depth ▸ two,nodes ▸ root.2,?_⟩
  have kids := congrArg Array.toList (kids.trans (congrArg Retained.children source))
  exact tree.congr ⟨Nested.depth_congr (congrArg _ kids),Nested.nodes_congr (congrArg _ kids)⟩

private theorem draws_window {μ : Type} {lim : Limits} {mode : Runtime.Mode μ}
    {s : Runtime.State Unit μ lim} {w : WindowSpec μ} {subs : List (Sub μ)} {x : Picture μ lim}
    (h : Runtime.DrawsWindow mode s w subs x) : PictureFits x := by
  obtain ⟨content,made,rfl⟩ := h
  have fits := draws made
  unfold PictureFits Runtime.State.bounded
  dsimp only
  split
  · exact ⟨Nested.depth_congr (t := content.root) (u := Runtime.guardRoot s.chrome content.root _) rfl ▸ fits.1,
      Nested.nodes_congr (t := content.root) (u := Runtime.guardRoot s.chrome content.root _) rfl ▸ fits.2.1,
      fits.2.2⟩
  · exact fits

private theorem held {μ α : Type} {lim : Limits} {screen : Screen μ lim} {r : Route.State μ lim α}
    (holds : screen.Holds r) (fits : ∀ v, screen.last? = some v → PictureFits v.toPicture) :
    ∀ root, r.root = some root → 2 * Nested.depth root ≤ lim.treeDepth ∧ Nested.nodes root ≤ lim.nodes ∧
      Nested.Fits lim root.source := by
  intro root same
  rw [holds.1] at same
  obtain ⟨v,shown,rfl⟩ := Option.map_eq_some_iff.mp same
  exact fits v shown

private theorem single {σ μ ε ρ : Type} {lim : Limits} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {entries : List (Runtime.History.Entry σ μ ε ρ lim)} {screen : Screen μ lim}
    (last : Runtime.History.Last mode p entries screen) :
    ∀ v, screen.last? = some v → PictureFits v.toPicture := by
  intro v shown
  obtain ⟨_,_,_,_,_,_,did,_⟩ := last.last shown
  unfold Runtime.History.Did at did
  cases did with
  | drawn _ made => exact draws made

private theorem several {σ μ ε ρ : Type} {lim : Limits} {profile : Option Windows.Restricted.Profile}
    {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool} {o}
    {entries : List (Windows.History.Entry σ μ ε ρ lim)} {screen : Screen μ lim}
    (last : Windows.History.Last profile mode p cfg serialize o entries screen) :
    ∀ v, screen.last? = some v → PictureFits v.toPicture := by
  intro v shown
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,made,_⟩ :=
    (last_publication_witness profile p cfg mode serialize o entries screen last).2 v shown
  exact draws_window made

/-- Every drawn picture was laid out and painted, and the router holds one of them
(`Run.presented`). The retained tree is followed step by step. -/
theorem accepted_tree_depth : Spec.accepted_tree_depth := by
  intro σ μ ε ρ lim p cfg mode
  refine ⟨fun model initial s out entries run => ⟨?_,?_⟩,?_⟩
  · obtain ⟨screen,last,holds⟩ := run.presented
    exact held holds (single last)
  · induction run with
    | start ok =>
      have h := Runtime.stepWith_fits (ρ := ρ) mode p (Runtime.History.seed cfg model) .pump initial
        (fun _ none => (nomatch none))
      rw [show Runtime.stepWith mode p (Runtime.History.seed cfg model) .pump initial = _ from ok] at h
      exact h
    | @step before last _ i _ _ _ _ ok ih =>
      have h := Runtime.stepWith_fits mode p before i last.retryCommands ih
      rw [ok] at h
      exact h
  · intro profile serialize m entries run o w stored
    obtain ⟨screen,last,holds⟩ := route_last_publication profile p cfg mode serialize m entries run o w stored
    exact held holds (several last)

/-- Each host carries an initialized run (`route_last_publication_hosts`). -/
theorem accepted_tree_depth_hosts : Spec.accepted_tree_depth_hosts := by
  intro σ μ ε ρ lim p cfg mode
  obtain ⟨_,embed,headless,multi,x11,windows⟩ := route_last_publication_hosts p cfg mode
  refine ⟨fun model initial s log calls => ?_,fun m calls => ?_,fun script r ok o w stored => ?_,
    fun config s reports rt calls stored => ?_,fun profile negotiated m entries recorded o w stored => ?_⟩
  · obtain ⟨_,_,_,_,last,holds⟩ := embed model initial s log calls
    exact held holds (single last)
  · obtain ⟨_,_,_,_,last,holds⟩ := headless m calls
    exact held holds (single last)
  · obtain ⟨_,_,each⟩ := multi script r ok
    obtain ⟨_,last,holds⟩ := each o w stored
    exact held holds (several last)
  · obtain ⟨_,_,_,_,_,_,last,holds⟩ := x11 config s reports rt calls stored
    exact held holds (single last)
  · obtain ⟨_,_,_,_,each⟩ := windows profile negotiated m entries recorded
    obtain ⟨_,last,holds⟩ := each o w stored
    exact held holds (several last)

section Connections
open X11.Multi

/-- What a start gives: the callbacks of a program without grants, or those of a scoped session, and no window. -/
private def Begun {σ μ ε ρ : Type} {lim : Limits} (s : X11.Multi.State σ μ ε ρ lim) : Prop :=
  (∃ profile p cfg mode now ime out, Discovering profile p cfg mode now ime s out) ∨
    ∃ k, ScopedSlot.Tied k s [] ∧ ScopedTrail.Kept k s []

private theorem begun {σ μ ε ρ : Type} {lim : Limits} {s : X11.Multi.State σ μ ε ρ lim}
    (h : X11.Multi.Kept.Opened s) : Begun s := by
  induction h with
  | ordinary ok => exact .inl ⟨_,_,_,_,_,_,_,multi_callbacks_fixed (.ordinary ok)⟩
  | inputMethod ok => exact .inl ⟨_,_,_,_,_,_,_,multi_callbacks_fixed (.inputMethod ok)⟩
  | @profile profile access p cfg name data mode now s out ok =>
    cases access with
    | classOnly => exact .inl ⟨_,_,_,_,_,_,_,multi_callbacks_fixed (.restricted ok)⟩
    | «scoped» config =>
      let k : ScopedSlot.Launch σ μ ε ρ := ⟨profile,p,config,mode⟩
      obtain ⟨start,_,_,_,empty⟩ := ScopedSlot.started (k := k) ok false false false
      have deaf := ScopedSlot.started_deaf (k := k) ok false false false
      exact .inr ⟨k,⟨start.1,start.2,start.3⟩,.fresh start.bindings empty deaf⟩
  | switches _ shared paced latched ih =>
    rcases ih with ⟨_,_,_,_,_,_,_,h⟩ | ⟨k,tied,kept⟩
    · exact .inl ⟨_,_,_,_,_,_,_,h.switches shared paced latched⟩
    · exact .inr ⟨k,⟨tied.1,tied.2,tied.3⟩,⟨kept.1,kept.2,kept.3,kept.4⟩⟩

/-- The tree on the screen of a window was laid out and painted by an update of a window, whatever the start. -/
theorem window_on_screen {σ μ ε ρ : Type} {lim : Limits} {m : Windows.Machine σ μ ε ρ lim}
    (h : Spec.KeptWindows m) {o : WindowRoster.Owner} {w : Windows.WindowState μ lim}
    (stored : m.state.windows[o]? = some w) {root : LaidOut μ lim} (same : w.host.route.root = some root) :
    ∃ (mode : Runtime.Mode μ) (s : Runtime.State Unit μ lim) (spec : WindowSpec μ) (subs : List (Sub μ))
      (x : Picture μ lim), Runtime.DrawsWindow mode s spec subs x ∧ x.root = root := by
  have ordinary {profile p cfg mode serialize entries}
      (run : Windows.History.Run profile p cfg mode serialize m entries) :
      ∃ (mode : Runtime.Mode μ) (s : Runtime.State Unit μ lim) (spec : WindowSpec μ) (subs : List (Sub μ))
        (x : Picture μ lim), Runtime.DrawsWindow mode s spec subs x ∧ x.root = root := by
    obtain ⟨screen,last,holds⟩ := route_last_publication profile p cfg mode serialize m entries run o w stored
    rw [holds.1] at same
    obtain ⟨v,shown,eq⟩ := Option.map_eq_some_iff.mp same
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,made,_⟩ :=
      (last_publication_witness profile p cfg mode serialize o entries screen last).2 v shown
    exact ⟨_,_,_,_,_,made,eq⟩
  cases h with
  | run run => exact ordinary run
  | x11 opened turns window =>
    rcases begun opened with ⟨_,_,_,_,_,_,_,start⟩ | ⟨k,tied,kept⟩
    · obtain ⟨_,_,_,path⟩ := Iteration.multi_run_history start turns
      have recorded := path.history
      rw [window] at recorded
      cases recorded with
      | running run => exact ordinary run
    · obtain ⟨_,kept,_⟩ := ScopedTrail.turns tied kept turns
      obtain ⟨_,trail,_⟩ := kept.ran m window
      obtain ⟨screen,last,holds,_⟩ := scoped_last_publication _ _ _ _ _ m _ trail o w stored
      rw [holds.1] at same
      obtain ⟨v,shown,eq⟩ := Option.map_eq_some_iff.mp same
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,made,_⟩ := (scoped_publication_witness _ _ _ _ o _ screen last).2 v shown
      exact ⟨_,_,_,_,_,made,eq⟩

end Connections

/-- The same for the one window of the loops for Wayland, Win32 and AppKit. -/
theorem native_on_screen {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {running : Bool}
    {rt : Runtime.State σ μ lim} {waiting left} (h : Spec.NativeWindow p running rt waiting left)
    {root : LaidOut μ lim} (same : rt.host.route.root = some root) :
    ∃ (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) (x : Picture μ lim),
      Runtime.Draws mode p s x ∧ x.root = root := by
  have all {mode cfg saved entries} (run : Runtime.Native.Run mode p cfg rt saved entries) :
      ∃ (mode : Runtime.Mode μ) (s : Runtime.State σ μ lim) (x : Picture μ lim),
        Runtime.Draws mode p s x ∧ x.root = root := by
    obtain ⟨a,watched,holds,_⟩ := run.watched
    rw [holds.1.1] at same
    obtain ⟨v,shown,eq⟩ := Option.map_eq_some_iff.mp same
    obtain ⟨_,_,_,_,_,_,did,_⟩ := watched.last.1.last shown
    unfold Runtime.Native.Did at did
    cases did with
    | drawn _ made => exact ⟨_,_,_,made,eq⟩
  cases h with
  | wayland run started =>
    obtain ⟨_,_,_,_,_,_,_,_,native⟩ := run.native started
    exact all native
  | win run opened =>
    obtain ⟨_,active⟩ := win_session opened
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,native⟩ := run.native active
    exact all native
  | mac run opened =>
    obtain ⟨_,active⟩ := mac_session opened
    obtain ⟨_,_,_,_,_,_,_,_,native⟩ := run.native active
    exact all native

/-- By `window_on_screen` and `native_on_screen`. The stored tree is in `Runtime.State.Stored`. -/
theorem kept_tree_depth : Spec.kept_tree_depth := by
  constructor
  · intro σ μ ε ρ lim m h o w stored
    refine ⟨fun root same => ?_,((windows_kept_bounded _ _ _ _ _ m h).2.2.1 o w stored).tree⟩
    obtain ⟨_,_,_,_,_,made,rfl⟩ := window_on_screen h stored same
    exact draws_window made
  · intro σ μ ε ρ lim p running rt waiting left h
    refine ⟨fun root same => ?_,(native_window_kept_bounded _ _ _ _ _ _ _ _ _ _ h).tree⟩
    obtain ⟨_,_,_,made,rfl⟩ := native_on_screen h same
    exact draws made

end LeanGtk.Proofs
