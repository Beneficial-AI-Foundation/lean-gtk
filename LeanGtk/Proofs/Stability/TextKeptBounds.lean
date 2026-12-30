import LeanGtk.Proofs.Security.PresentedInput
import LeanGtk.Proofs.Stability.AppKeptBounds
import LeanGtk.Spec.Stability.TextKeptBounds

/-! # What the text of a window keeps (Plan.md §4.1 S-4, S-6, §4.4 T-3, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs
open Presented Spec

private theorem sum_le {α : Type} (xs : List α) (f : α → Nat) (n : Nat) (h : ∀ x ∈ xs, f x ≤ n) :
    (xs.map f).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x (.head _)
    have := ih fun x mem => h x (.tail _ mem)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem bytes_append (xs ys : List String) :
    stringBytes (xs ++ ys) = stringBytes xs + stringBytes ys := by simp [stringBytes]

private theorem bytes_flatMap {α : Type} (xs : List α) (f : α → List String) :
    stringBytes (xs.flatMap f) = (xs.map fun x => stringBytes (f x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,bytes_append,ih,List.map_cons,List.sum_cons]

private theorem bytes_join (xs : List String) : stringBytes xs = (String.join xs).utf8ByteSize := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [String.join_cons,String.utf8ByteSize_append,← ih]
    simp [stringBytes]

private theorem buffer_bytes {lim : Limits} (b : TextBuffer lim) :
    stringBytes (bufferStrings b) = 2 * b.text.utf8ByteSize := by
  have again : stringBytes b.clusters.toList = b.text.utf8ByteSize := by
    rw [bytes_join,b.segmented,(Grapheme.partition b.text).1]
  have : stringBytes (bufferStrings b) = b.text.utf8ByteSize + stringBytes b.clusters.toList := by
    simp [bufferStrings,stringBytes]
  omega

private theorem member_bytes {xs : List String} {x : String} (h : x ∈ xs) : x.utf8ByteSize ≤ stringBytes xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    have : stringBytes (y :: ys) = y.utf8ByteSize + stringBytes ys := by simp [stringBytes]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

private theorem editor_small {lim : Limits} (buffers : List (TextBuffer lim)) (preedit : Option (Preedit lim))
    (few : buffers.length ≤ lim.undo + 1) :
    (∀ x ∈ editorStrings buffers preedit, x.utf8ByteSize ≤ lim.paragraphBytes) ∧
      stringBytes (editorStrings buffers preedit) ≤ (2 * lim.undo + 3) * lim.paragraphBytes := by
  constructor
  · intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact b.bytes_le
      · refine Nat.le_trans (member_bytes mem) (Nat.le_trans (Nat.le_of_eq ?_) b.bytes_le)
        rw [bytes_join,b.segmented,(Grapheme.partition b.text).1]
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
      exact p.bounded
  · have own : stringBytes (buffers.flatMap bufferStrings) ≤ buffers.length * (2 * lim.paragraphBytes) := by
      rw [bytes_flatMap]
      refine sum_le _ _ _ fun b _ => ?_
      rw [buffer_bytes]
      exact Nat.mul_le_mul_left _ b.bytes_le
    have other : stringBytes (preedit.toList.map (·.text)) ≤ lim.paragraphBytes := by
      cases preedit with
      | none => exact Nat.zero_le _
      | some p => simpa [stringBytes] using p.bounded
    have more := Nat.mul_le_mul_right (2 * lim.paragraphBytes) few
    have split : (2 * lim.undo + 3) * lim.paragraphBytes =
        (lim.undo + 1) * (2 * lim.paragraphBytes) + lim.paragraphBytes := by
      rw [← Nat.mul_assoc,← Nat.succ_mul]
      congr 1
      omega
    rw [editorStrings,bytes_append,split]
    omega

private theorem line_small {lim : Limits} (ed : Route.Editor lim) :
    (∀ x ∈ lineStrings ed, x.utf8ByteSize ≤ lim.paragraphBytes) ∧
      stringBytes (lineStrings ed) ≤ (2 * lim.undo + 3) * lim.paragraphBytes := editor_small
  (ed.input.history.current :: (ed.input.history.past ++ ed.input.history.future)) ed.input.composition
  (by have := ed.input.history.bounded; simp only [List.length_cons,List.length_append]; omega)

private theorem area_small {lim : Limits} (ed : EditorInput.State lim) :
    (∀ x ∈ areaStrings ed, x.utf8ByteSize ≤ lim.paragraphBytes) ∧
      stringBytes (areaStrings ed) ≤ (2 * lim.undo + 3) * lim.paragraphBytes := editor_small
  ((ed.edits.history.current :: (ed.edits.history.past ++ ed.edits.history.future)).map EditCommands.Snapshot.buffer) ed.preedit
  (by have := ed.edits.history.bounded; simp only [List.length_map,List.length_cons,List.length_append]; omega)

/-- By the fields of `TextBuffer`, `EditHistory`, `EditCommands.History`, `Preedit` and `Route.Editors`. -/
theorem field_texts_bounded : Spec.field_texts_bounded := by
  intro μ α lim s
  refine ⟨s.multiline.few,?_,?_⟩
  · intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨ed,_,mem⟩ := List.mem_flatMap.mp mem
      exact (line_small ed).1 x mem
    · obtain ⟨ed,_,mem⟩ := List.mem_flatMap.mp mem
      exact (area_small ed.2).1 x mem
  · rw [fieldStrings,bytes_append,bytes_flatMap,bytes_flatMap]
    have one := sum_le s.editor.toList (fun ed => stringBytes (lineStrings ed)) _ fun ed _ => (line_small ed).2
    have several := sum_le s.multiline.entries (fun x => stringBytes (areaStrings x.2)) _ fun ed _ => (area_small ed.2).2
    have single : s.editor.toList.length ≤ 1 := by cases s.editor <;> simp
    have one := Nat.le_trans one (Nat.mul_le_mul_right _ single)
    have several := Nat.le_trans several (Nat.mul_le_mul_right _ s.multiline.few)
    rw [Nat.succ_mul]
    rw [Nat.one_mul] at one
    exact Nat.le_trans (Nat.add_le_add one several) (by omega)

/-- By `Route.Editors.set_whole`. -/
theorem field_editors_kept : Spec.field_editors_kept :=
  fun m owner ed views here fits => m.set_whole owner ed views here fits

private def Bounded {μ : Type} {lim : Limits} (root : LaidOut μ lim) : Prop :=
  root.Worded ∧ glyphRecords root ≤ lim.nodes * lim.paragraphBytes ∧ Nested.nodes root ≤ lim.nodes

private theorem records_le {μ : Type} {lim : Limits} {root : LaidOut μ lim} (few : root.Worded)
    (nodes : Nested.nodes root ≤ lim.nodes) : Bounded root := by
  refine ⟨few,?_,nodes⟩
  have parts {t : LaidOut μ lim} {as} (h : HitTarget.Route root t as) : Nested.Part root t := by
    induction h with
    | self => exact .self
    | child _ mem ih => exact .kid ih (Array.mem_toList_iff.mpr mem)
  have := sum_le (HitTarget.paintOrder root)
    (fun n => (n.node.paragraph.map (·.run.glyphs.length)).getD 0) lim.paragraphBytes fun n mem => by
      have part := parts (HitTarget.route_mem (n := n) (by rw [HitTarget.frontToBack_eq]; exact List.mem_reverse.mpr mem))
      cases eq : n.node.paragraph with
      | none => exact Nat.zero_le _
      | some p => exact (few _ part p eq).run.1
  rw [(HitTarget.paintOrder_depth root []).1] at this
  exact Nat.le_trans this (Nat.mul_le_mul_right _ nodes)

private theorem draws {σ μ ε ρ : Type} {lim : Limits} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {s : Runtime.State σ μ lim} {x : Picture μ lim} (h : Runtime.Draws mode p s x) : Bounded x.root := by
  obtain ⟨f,a,built,made,rfl⟩ := h
  exact records_le (Runtime.State.prepare_worded made (Runtime.build_worded built))
    ((Runtime.State.prepare_fits made).2.2.1 ▸ (Runtime.build_fits built).2.2.1.2)

private theorem draws_window {μ : Type} {lim : Limits} {mode : Runtime.Mode μ}
    {s : Runtime.State Unit μ lim} {w : WindowSpec μ} {subs : List (Sub μ)} {x : Picture μ lim}
    (h : Runtime.DrawsWindow mode s w subs x) : Bounded x.root := by
  obtain ⟨content,made,rfl⟩ := h
  obtain ⟨f,a,built,made,rfl⟩ := made
  have few := Runtime.State.prepare_worded made (Runtime.build_worded built)
  have nodes := (Runtime.State.prepare_fits made).2.2.1 ▸ (Runtime.build_fits built).2.2.1.2
  unfold Runtime.State.bounded
  dsimp only
  split
  · exact records_le (Runtime.guardRoot_worded _ few) (by
      rw [Nested.nodes_congr (t := Runtime.guardRoot s.chrome (a.frame (s.framed w)).layout.root)
        (u := (a.frame (s.framed w)).layout.root) rfl]
      exact nodes)
  · exact records_le few nodes

private theorem held {μ α : Type} {lim : Limits} {screen : Screen μ lim} {r : Route.State μ lim α}
    (holds : screen.Holds r) (fits : ∀ v, screen.last? = some v → Bounded v.root) :
    ∀ root, r.root = some root → Bounded root := by
  intro root same
  rw [holds.1] at same
  obtain ⟨v,shown,rfl⟩ := Option.map_eq_some_iff.mp same
  exact fits v shown

private theorem single {σ μ ε ρ : Type} {lim : Limits} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
    {entries : List (Runtime.History.Entry σ μ ε ρ lim)} {screen : Screen μ lim}
    (last : Runtime.History.Last mode p entries screen) :
    ∀ v, screen.last? = some v → Bounded v.root := by
  intro v shown
  obtain ⟨_,_,_,_,_,_,did,_⟩ := last.last shown
  unfold Runtime.History.Did at did
  cases did with
  | drawn _ made => exact draws made

private theorem several {σ μ ε ρ : Type} {lim : Limits} {profile : Option Windows.Restricted.Profile}
    {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool} {o}
    {entries : List (Windows.History.Entry σ μ ε ρ lim)} {screen : Screen μ lim}
    (last : Windows.History.Last profile mode p cfg serialize o entries screen) :
    ∀ v, screen.last? = some v → Bounded v.root := by
  intro v shown
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,made,_⟩ :=
    (last_publication_witness profile p cfg mode serialize o entries screen last).2 v shown
  exact draws_window made

/-- Every drawn picture was laid out, and the router holds one of them (`Run.presented`). -/
theorem screen_text_bounded : Spec.screen_text_bounded := by
  intro σ μ ε ρ lim p cfg mode
  refine ⟨fun model initial s out entries run => ?_,?_⟩
  · obtain ⟨screen,last,holds⟩ := run.presented
    exact held holds (single last)
  · intro profile serialize m entries run o w stored
    obtain ⟨screen,last,holds⟩ := route_last_publication profile p cfg mode serialize m entries run o w stored
    exact held holds (several last)

/-- Each host carries an initialized run (`route_last_publication_hosts`). -/
theorem screen_text_bounded_hosts : Spec.screen_text_bounded_hosts := by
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
  · obtain ⟨_,_,_,_,_,last,holds⟩ := x11 config s reports rt calls stored
    exact held holds (single last)
  · obtain ⟨_,_,_,_,each⟩ := windows profile negotiated m entries recorded
    obtain ⟨_,last,holds⟩ := each o w stored
    exact held holds (several last)

private theorem granted {σ μ ε ρ : Type} {lim : Limits} {profile : Windows.Restricted.Profile}
    {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {o}
    {entries : List (Windows.History.Entry σ μ ε ρ lim)} {screen : Screen μ lim}
    (last : Windows.Restricted.Scoped.Trail.Last profile mode p cfg o entries screen) :
    ∀ v, screen.last? = some v → Bounded v.root := by
  intro v shown
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,made,_⟩ :=
    (scoped_publication_witness profile p cfg mode o entries screen last).2 v shown
  exact draws_window made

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

/-- Every start leads to one of the two histories, and both have the last picture of each window. -/
theorem kept_screen_bounded : Spec.kept_screen_bounded := by
  constructor
  · intro σ μ ε ρ lim m h o w stored
    cases h with
    | run run => exact (screen_text_bounded _ _ _).2 _ _ m _ run o w stored
    | x11 opened turns window =>
      rcases begun opened with ⟨_,_,_,_,_,_,_,start⟩ | ⟨k,tied,kept⟩
      · obtain ⟨_,_,_,path⟩ := Iteration.multi_run_history start turns
        have recorded := path.history
        rw [window] at recorded
        cases recorded with
        | running run => exact (screen_text_bounded _ _ _).2 _ _ m _ run o w stored
      · obtain ⟨_,kept,_⟩ := ScopedTrail.turns tied kept turns
        obtain ⟨_,trail,_⟩ := kept.ran m window
        obtain ⟨screen,last,holds,_⟩ := scoped_last_publication _ _ _ _ _ m _ trail o w stored
        exact held holds (granted last)
  · intro σ μ ε ρ lim p running rt waiting left h
    have all {mode cfg saved entries} (run : Runtime.Native.Run mode p cfg rt saved entries) : TextBounded rt.host := by
      obtain ⟨a,watched,holds,_⟩ := run.watched
      refine held holds.1 fun v shown => ?_
      obtain ⟨_,_,_,_,_,_,did,_⟩ := watched.last.1.last shown
      unfold Runtime.Native.Did at did
      cases did with
      | drawn _ made => exact draws made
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

end Connections

end LeanGtk.Proofs
