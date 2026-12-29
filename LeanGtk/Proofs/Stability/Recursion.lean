import LeanGtk.Proofs.Stability.TreeDepth
import LeanGtk.Spec.Stability.Recursion

/-! # Proofs of the bounds on other recursion (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c) -/

namespace LeanGtk.Proofs

/-! ## What an application does with a view before it is checked -/

/-- The check reads only what the map keeps. -/
theorem mapped_view_refused : Spec.mapped_view_refused := by
  intro μ ν f n
  have shape := n.mapMessages_shape f
  refine ⟨shape.1,shape.2,fun lim => ⟨n.mapMessages_validate f lim,fun over => ?_⟩⟩
  have over : ¬Nested.Fits lim (n.mapMessages f) := by
    simpa only [Nested.Fits,shape.1,shape.2] using over
  obtain ⟨k,actual,most,_,refused⟩ := (deep_tree_refused lim (n.mapMessages f)).2.1 over
  refine ⟨k,actual,most,fun old => ?_⟩
  rw [show View.map f (.emit n) = .emit (n.mapMessages f) by simp [View.map,ViewM.emit,ViewM.nodes]]
  exact refused old

/-- Each loop is proved next to its definition. -/
theorem unchecked_walks : Spec.unchecked_walks :=
  ⟨fun s make a => Walk.run_eq s make a,fun _ _ => by rw [Node.mapMessages_eq_mapWalk],
    fun _ _ => by rw [Node.propagate_eq_propagateWalk],
    fun _ _ _ _ _ => by rw [OutlineGroup.rows_eq_rowsWalk]⟩

/-- Each entry is visited at most once. -/
theorem outline_rows_bounded : Spec.outline_rows_bounded := OutlineGroup.rows_size

/-- The instances run the state monad on the array of nodes. -/
theorem builder_loops : Spec.builder_loops := ⟨ViewM.forIn_list,ViewM.forIn_array,ViewM.forIn_range⟩

/-! ## Values inside a key -/

/-- `Value.same_iff` and `Value.toText_eq_toTextWalk`. -/
theorem value_walks : Spec.value_walks :=
  ⟨Value.same_iff,fun v => (congrFun Value.toText_eq_toTextWalk v).symm⟩

/-- `Fold.sum_eq` and `Fold.zip_eq`. -/
theorem library_loops : Spec.library_loops :=
  ⟨fun xs => by rw [Fold.sum_eq],fun xs ys => by rw [Fold.zip_eq]⟩

/-! ## What a window stores between two frames -/

/-- Each part of a step keeps the bound: `Runtime.update_stored`, `Runtime.publish_stored`,
`Windows.accept_stored`, `Windows.stage_stored`, `Windows.History.flush_stored`,
`Windows.History.publication_stored`. -/
theorem stored_frames_bounded : Spec.stored_frames_bounded :=
  fun _ _ _ => ⟨fun _ _ _ _ _ run => run.stored,fun _ _ _ _ run => run.stored⟩

/-- Each host carries an initialized run. -/
theorem stored_frames_bounded_hosts : Spec.stored_frames_bounded_hosts := by
  intro σ μ ε ρ lim p cfg mode
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro model initial s log calls
    obtain ⟨_,_,run,_⟩ := Embed.embed_history calls
    exact run.stored
  · intro m calls
    obtain ⟨_,ready,_⟩ := calls.history
    obtain ⟨_,_,_,run,_⟩ := ready
    exact run.stored
  · intro script r ok
    obtain ⟨_,run,_⟩ := Headless.Multi.replay_history ok
    exact run.stored
  · intro config s reports rt calls stored
    rcases X11.Backend.single_x11_history calls with ⟨none,_⟩ | ⟨cfg,_,_,_,same,run,_⟩
    · rw [stored] at none
      contradiction
    · cases Option.some.inj (stored.symm.trans same)
      exact run.stored
  · intro profile negotiated m entries recorded
    cases recorded with
    | running run => exact run.stored

/-- By `Transitions.update_bounded`. Pruning only removes. -/
theorem transitions_bounded : Spec.transitions_bounded :=
  ⟨fun _ => ⟨rfl,rfl,rfl,rfl⟩,fun _ _ _ _ _ _ _ ok =>
    have h := Transitions.update_bounded ok
    ⟨h,fun later stop => Transitions.State.advance_bounded h later stop⟩⟩

/-! ## Loops of the rasterizer -/

/-- By `Raster.Stroke.dash_fuel`: a line crosses at most `⌊length / period⌋ + 1` whole periods. -/
theorem dash_rounds_suffice : Spec.dash_rounds_suffice :=
  fun line dm pen metric pts arr _ ph extra es h =>
    ⟨Raster.Stroke.dashStart_fuel arr ph extra arr.size 0 0 (Nat.le_add_left ..),
      Raster.Stroke.dash_fuel line dm pen metric pts h extra es⟩

/-- Each loop has its lemma in `Graphics/Fuel`. -/
theorem raster_rounds_suffice : Spec.raster_rounds_suffice :=
  ⟨fun es bot idx extra act => Raster.activate_fuel es bot extra es.size idx act (Nat.le_add_left ..),
    fun es extra a b c d => Raster.edgeBBox_fuel es extra es.size 0 a b c d (Nat.le_add_left ..),
    Raster.Stroke.cubicPts_end,Raster.segCount_spec,Raster.Stroke.arcCount_spec⟩

/-! ## Units of a text -/

private theorem join_size (gs : List String) (h : ∀ g ∈ gs, g ≠ "") :
    gs.length ≤ (String.join gs).utf8ByteSize := by
  induction gs with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    have pos : g.utf8ByteSize ≠ 0 := fun e => h g List.mem_cons_self (String.utf8ByteSize_eq_zero_iff.mp e)
    have := ih fun x hx => h x (List.mem_cons_of_mem g hx)
    rw [String.join_cons,String.utf8ByteSize_append,List.length_cons]
    omega

/-- Clusters are not empty and make up the text. Pieces are not empty either. -/
theorem text_units_bounded : Spec.text_units_bounded := by
  refine ⟨fun b => ⟨?_,b.bytes_le⟩,fun t => ⟨?_,t.fits⟩⟩
  · have p := Grapheme.partition b.text
    have := join_size _ fun g hg => p.2 g (Array.mem_toList_iff.mp hg)
    rw [p.1] at this
    rw [TextBuffer.length,b.segmented]
    simpa using this
  · rw [← t.count]
    exact Rope.pieces_length _

/-- The bounds are fields of the results. -/
theorem text_results_bounded : Spec.text_results_bounded := by
  refine ⟨fun lim source opt r h => ⟨?_,r.bytes,r.count⟩,fun lim source opt h => ?_,fun r => ⟨r.hitBound,r.work⟩⟩
  · unfold Markdown.parse at h
    cases c : lim.check .paragraphBytes source.utf8ByteSize with
    | ok u => cases u; exact (lim.check_eq_ok_iff _ _).mp c
    | error e => rw [c] at h; cases h
  · have c : lim.check .paragraphBytes source.utf8ByteSize =
        .error (.limitExceeded .paragraphBytes source.utf8ByteSize lim.paragraphBytes) := by
      simp [Limits.check,Limits.get,Nat.not_le.mpr h]
    unfold Markdown.parse
    rw [c]
    rfl

/-! ## Fonts -/

/-- `outlineAux_levels` and `outlineAux_mono`, step by step. -/
theorem outline_levels_suffice : Spec.outline_levels_suffice := by
  refine fun lim n f gid => ⟨fun d h => ?_,fun d more e h => ?_,fun _ _ => rfl⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih (by omega)]
      exact Sfnt.Glyf.outlineAux_levels f _ [] {} gid (by omega) (by simp only; omega)
  · induction more with
    | zero => exact h
    | succ more ih => exact Sfnt.Glyf.outlineAux_mono f _ [] {} gid e ih

/-- `seg4Find_enough` from the first segment. -/
theorem cmap_rounds_suffice : Spec.cmap_rounds_suffice :=
  fun _ _ _ _ more => Sfnt.seg4Find_enough _ _ _ _ _ 0 more (by omega)

/-! ## Compressed pictures -/

/-- `Inflate.decodeGo_enough` from the first bit of a code, and `Deflate.flush_enough`. -/
theorem codec_rounds_suffice : Spec.codec_rounds_suffice :=
  ⟨fun _ _ h ok input pos more r =>
    Inflate.decodeGo_enough input h more 15 1 0 0 0 pos r (by rw [Inflate.build_counts ok]; decide) (Nat.le_refl _),
    fun more done bits count => Deflate.flush_enough more done bits count⟩

/-- `Png.parseChunks_size`. -/
theorem png_chunks_bounded : Spec.png_chunks_bounded := fun _ _ _ => Png.parseChunks_size

end LeanGtk.Proofs
