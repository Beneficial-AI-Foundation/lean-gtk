import LeanGtk.Proofs.Correctness.LateEffects
import LeanGtk.Proofs.Stability.AudioKeptBounds
import LeanGtk.Proofs.Stability.AudioSession
import LeanGtk.Proofs.Stability.DisplayBounds
import LeanGtk.Proofs.Stability.ListBounds
import LeanGtk.Proofs.Stability.PulseClient
import LeanGtk.Proofs.Stability.PulseLoop
import LeanGtk.Proofs.Stability.ServiceKeptBounds
import LeanGtk.Proofs.Stability.TextKeptBounds
import LeanGtk.Proofs.Stability.WaylandDisplayBounds
import LeanGtk.Proofs.Stability.WaylandSeatBounds
import LeanGtk.Proofs.Stability.X11KeptBounds
import LeanGtk.Proofs.Stability.X11Waiting
import LeanGtk.Spec.Stability.Total

/-! # Proofs of `Spec/Stability/Total` (Plan.md §4.1 S-4, S-6, S-7, review/PLAN.md §7b)

Each part has its own statement in another group. Here a list of parts is compared with the list of the bounds,
name by name (`Within`), and the comparison is added up. -/

namespace LeanGtk.Proofs
open Spec Spec.Total

/-! ## Lists of parts -/

/-- The same names and units in the same order, and no part is larger than its bound. -/
private inductive Within : List Part → List Part → Prop where
  | nil : Within [] []
  | cons {unit name x y parts most} (one : x ≤ y) (rest : Within parts most) :
      Within (⟨unit,name,x⟩ :: parts) (⟨unit,name,y⟩ :: most)

private theorem total_cons (u : Quantity) (p : Part) (ps : List Part) :
    total u (p :: ps) = (if p.unit = u then p.size else 0) + total u ps := by simp [total]

private theorem total_append (u : Quantity) (ps qs : List Part) : total u (ps ++ qs) = total u ps + total u qs := by
  simp [total]

private theorem Within.atMost {ps qs : List Part} (h : Within ps qs) : AtMost ps qs := by
  intro u
  induction h with
  | nil => exact Nat.le_refl _
  | cons one _ ih =>
    rw [total_cons,total_cons]
    dsimp only
    split <;> omega

private theorem Within.append {ps qs ps' qs' : List Part} (h : Within ps qs) (k : Within ps' qs') :
    Within (ps ++ ps') (qs ++ qs') := by
  induction h with
  | nil => exact k
  | cons one _ ih => exact .cons one ih

private theorem atMost_append {ps qs ps' qs' : List Part} (h : AtMost ps qs) (k : AtMost ps' qs') :
    AtMost (ps ++ ps') (qs ++ qs') := by
  intro u
  rw [total_append,total_append]
  exact Nat.add_le_add (h u) (k u)

private theorem atMost_empty (qs : List Part) : AtMost [] qs := fun _ => Nat.zero_le _

private theorem total_times (u : Quantity) (n : Nat) (ps : List Part) : total u (times n ps) = n * total u ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [show times n (p :: ps) = {p with size := n * p.size} :: times n ps from rfl,total_cons,total_cons,ih,
      Nat.mul_add]
    dsimp only
    split <;> simp

/-- As many lists as allowed, each within the same bounds. -/
private theorem atMost_flatMap {α : Type} (xs : List α) (f : α → List Part) {most : List Part} {n : Nat}
    (few : xs.length ≤ n) (each : ∀ x ∈ xs, AtMost (f x) most) : AtMost (xs.flatMap f) (times n most) := by
  intro u
  rw [total_times]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ few)
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.flatMap_cons,total_append,List.length_cons,Nat.succ_mul]
    have one := each x (.head _) u
    have more := ih (Nat.le_of_succ_le few) fun y mem => each y (.tail _ mem)
    omega

private theorem getD_le {α : Type} {x : Option α} {f : α → Nat} {n : Nat} (h : ∀ y, x = some y → f y ≤ n) :
    (x.map f).getD 0 ≤ n := by
  cases x with
  | none => exact Nat.zero_le _
  | some y => exact h y rfl

private theorem sum_le {α : Type} (xs : List α) (f : α → Nat) (n : Nat) (h : ∀ x ∈ xs, f x ≤ n) :
    (xs.map f).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x (.head _)
    have := ih fun x mem => h x (.tail _ mem)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-! ## One window -/

private theorem window_within {σ μ : Type} {lim : Limits} {s : Runtime.State σ μ lim} (kept : s.Stored)
    (screen : TextBounded s.host) (activations : s.host.route.activation.size ≤ lim.activations)
    (subscriptions : Sub.total s.subscriptions ≤ lim.nodes) : Within (windowParts s) (windowMost lim) := by
  have layers : Layers.bytes ((s.front.map Runtime.Cache.layerCache).getD []) ≤ fullSurface lim ∧
      ((s.front.map Runtime.Cache.layerCache).getD []).length ≤ lim.nodes := by
    cases shown : s.front with
    | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | some c =>
      have h := kept.layers c shown
      exact ⟨Nat.le_trans h.1 (Nat.le_of_eq (Nat.mul_assoc ..)),h.2⟩
  have picture : (s.front.map (·.surface.bytes.size)).getD 0 ≤ fullSurface lim := getD_le fun c _ => by
    rw [c.surface.size_eq,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul c.bounded.1 c.bounded.2)
  exact .cons s.host.queue.bounded <| .cons s.host.commands.timers.bounded <|
    .cons s.host.commands.jobsBound <| .cons s.host.commands.effectsBound <|
    .cons activations <| .cons subscriptions <| .cons kept.transitions.tracks <|
    .cons (getD_le kept.animation.targets) <| .cons kept.animation.tracks <| .cons kept.animation.controls <|
    .cons kept.animation.live <| .cons kept.animation.scroll <| .cons kept.corrections <| .cons layers.2 <|
    .cons (getD_le fun r h => (kept.tree r h).2) <| .cons (getD_le fun r h => (screen r h).2.2) <|
    .cons (getD_le fun c h => (kept.front c h).2) <| .cons (getD_le fun c h => (kept.capture c h).1.2) <|
    .cons (getD_le fun c h => (kept.capture c h).2.2) <| .cons kept.transitions.nodes <|
    .cons (getD_le fun r h => (screen r h).2.1) <| .cons (field_texts_bounded s.host.route).2.2 <|
    .cons picture <| .cons layers.1 .nil

/-! ## A set of windows -/

private theorem shared_within {σ μ ε ρ : Type} {lim : Limits} {m : Windows.Machine σ μ ε ρ lim} (fits : m.Fits)
    (tidy : m.Tidy) : Within (sharedParts m) (sharedMost lim) :=
  .cons tidy.listed.windows <| .cons tidy.listed.declared <| .cons tidy.listed.roster <| .cons tidy.listed.todo <|
    .cons tidy.listed.added <| .cons tidy.listed.reopen <| .cons tidy.listed.pointed <| .cons tidy.room.1 <|
    .cons fits.messages <| .cons fits.subscriptions.1 <| .cons m.state.global.queue.bounded <|
    .cons m.state.global.commands.timers.bounded <| .cons m.state.global.commands.jobsBound <|
    .cons m.state.global.commands.effectsBound <| .cons fits.count <| .cons fits.bytes <|
    .cons (by cases m.clipboard <;> simp) <| .cons (getD_le tidy.slot) .nil

private theorem application_atMost {σ μ ε ρ : Type} {lim : Limits} {m : Windows.Machine σ μ ε ρ lim}
    (kept : KeptWindows m) (fits : m.Fits) (tidy : m.Tidy) : AtMost (applicationParts m) (applicationMost lim) := by
  refine atMost_append (shared_within fits tidy).atMost (atMost_flatMap _ _ ?_ ?_)
  · rw [Std.HashMap.length_toList]
    exact tidy.listed.windows
  · intro x mem
    have stored := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mpr ⟨x.1,BEq.rfl,mem⟩
    exact (window_within (tidy.stored _ _ stored) (kept_screen_bounded.1 _ _ _ _ _ m kept _ _ stored)
      (fits.activations _ _ stored) (fits.subscriptions.2 _ _ stored)).atMost

/-! ## The connection to X11 -/

private theorem mapped_le {lim : Limits} (wire : X11.MultiSession.State lim) :
    mappedBytes wire ≤ wire.shares.length * fullSurface lim :=
  sum_le _ _ _ fun _ _ => getD_le fun p _ => Nat.le_trans p.budget.1 (Nat.le_of_eq (Nat.mul_assoc ..))

private theorem session_within {lim : Limits} {wire : X11.MultiSession.State lim} (small : X11.Multi.Ended.Small wire)
    (segments : wire.segments.length ≤ 2 * (2 * lim.children)) : Within (sessionParts wire) (sessionMost lim) := by
  obtain ⟨contents,_,texts⟩ := x11_contents_bounded lim wire
  obtain ⟨files,targets⟩ := x11_drop_windows_bounded lim wire
  have mapped := Nat.le_trans (mapped_le wire)
    (Nat.mul_le_mul_right (fullSurface lim) (Nat.le_trans small.carried.2.2.1 small.carried.2.1))
  exact .cons small.queues.1 <| .cons small.queues.2.1 <| .cons small.queues.2.2 <| .cons small.carried.2.1 <|
    .cons small.tables.2.2.2.2 <| .cons segments <| .cons contents <| .cons files <| .cons targets <|
    .cons wire.client.ids.bounded <| .cons (Nat.lt_succ_iff.mp wire.client.seq.bound) <|
    .cons (Nat.two_mul _ ▸ Nat.add_le_add wire.client.atoms.entryBound wire.client.atoms.queryBound) <|
    .cons wire.client.atoms.bytesBound <| .cons small.carried.1 <| .cons small.tables.1 <| .cons small.tables.2.1 <| .cons small.tables.2.2.1 <|
    .cons texts <| .cons small.carried.2.2.2 <| .cons mapped .nil

private theorem opened_empty {σ μ ε ρ : Type} {lim : Limits} {s : X11.Multi.State σ μ ε ρ lim}
    (h : X11.Multi.Kept.Opened s) : s.waiting = [] := by
  induction h with
  | ordinary ok => exact X11.Multi.start_empty ok
  | inputMethod ok => exact X11.Multi.start_ime_empty ok
  | profile ok =>
    unfold X11.Multi.startProfile X11.Multi.startScoped X11.Multi.startRestricted at ok
    simp only [bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (rename_i launched; have k := X11.Multi.start_empty launched; cases ok; exact k)
  | switches _ _ _ _ ih => exact ih

/-- Each group of parts has its statements, and `Kept.run_within` gives those that need a connection in use. -/
theorem x11_total_bounded : Spec.x11_total_bounded := by
  intro σ μ ε ρ lim s t reports opened run live
  have halted : t.halted = false := by
    simp only [X11.Multi.State.inUse,Bool.and_eq_true,Bool.not_eq_true'] at live
    exact live.1
  obtain ⟨_,shapes,views⟩ := x11_cursors_bounded _ _ _ _ _ _ _ _ opened run
  obtain ⟨frames,copy,_⟩ := x11_frame_pixels_bounded _ _ _ _ _ _ _ _ opened run
  have waiting : t.waiting.length ≤ lim.eventQueue := by
    clear live halted frames copy shapes views ‹(t.pointer.cursors.map (·.1)).Nodup› ‹t.halted = true → _›
    induction run with
    | refl => rw [opened_empty opened]; exact Nat.zero_le _
    | step _ ok ih => exact X11.Multi.step_input_bounded ok ih
  refine atMost_append (atMost_append (Within.atMost ?_) ?_) ?_
  · exact .cons waiting <| .cons (display_changes_bounded _ _ _ _ _ _ _ _ opened run).1 <| .cons shapes <|
      .cons views <| .cons (getD_le fun ime h => (x11_input_method_bounded _ _ _ _ _ t ime h).1) <|
      .cons (getD_le fun ime h => (x11_input_method_bounded _ _ _ _ _ t ime h).2) <|
      .cons (x11_unread_bounded _ _ _ _ _ _ _ _ opened run).2 <| .cons frames <| .cons copy .nil
  · cases session : t.session with
    | none => exact atMost_empty _
    | some wire =>
      have small := X11.Multi.Ended.run_small opened run wire session
      have start : X11.RandR.Link.Consistent s := fun _ w found => by
        rw [(X11.Multi.Staging.blank opened).2] at found
        contradiction
      have segments := (X11.RandR.Link.turns_consistent start run halted wire session).1.segments
      exact (session_within small (Nat.le_trans segments (Nat.mul_le_mul_left _
        (Nat.le_trans (List.length_filter_le _ _) small.carried.2.1)))).atMost
  · cases window : t.runtime with
    | none => exact atMost_empty _
    | some m =>
      exact application_atMost (.x11 opened run window) ((X11.Multi.Kept.run_within opened run).fits live window)
        (X11.Multi.Neat.run_whole opened run m window)

private theorem started_silent {σ μ ε ρ : Type} {s : X11.Multi.State σ μ ε ρ .default} {out : X11.Multi.Output μ ε}
    (h : (∃ (p : Program σ μ ε ρ), ∃ cfg name data mode now,
        X11.Multi.start p cfg name data mode now = .ok (s,out)) ∨
      (∃ (p : Program σ μ ε ρ), ∃ cfg address uid name data mode now timeout,
        X11.Multi.startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) ∨
      (∃ profile access, ∃ (p : Program σ μ ε ρ), ∃ cfg name data mode now,
        X11.Multi.startProfile profile access p cfg name data mode now = .ok (s,out))) :
    X11.Multi.Kept.Opened s ∧ out.outputs = #[] ∧ out.display.size ≤ Limits.default.displayReply := by
  have plain {p : Program σ μ ε ρ} {cfg name data mode now} {s : X11.Multi.State σ μ ε ρ .default} {out}
      (ok : X11.Multi.start p cfg name data mode now = .ok (s,out)) : out.outputs = #[] :=
    (X11.Multi.multi_callbacks_fixed (.ordinary ok)).reports
  rcases h with ⟨_,_,_,_,_,_,ok⟩ | ⟨_,_,_,_,_,_,_,_,_,ok⟩ | ⟨_,_,_,_,_,_,_,_,ok⟩
  · exact ⟨.ordinary ok,plain ok,X11.Multi.Sending.start_output ok⟩
  · exact ⟨.inputMethod ok,(X11.Multi.multi_callbacks_fixed (.inputMethod ok)).reports,
      X11.Multi.Sending.start_input_output ok⟩
  · refine ⟨.profile ok,?_,X11.Multi.Sending.start_profile_output ok⟩
    unfold X11.Multi.startProfile X11.Multi.startScoped X11.Multi.startRestricted at ok
    simp only [bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (rename_i launched; have k := plain launched; cases ok; exact k)

/-- The turns of the display are among those of the driver. -/
theorem x11_driver_input_bounded : Spec.x11_driver_input_bounded := by
  intro β σ μ ε ρ stop initial current started path
  obtain ⟨⟨s,⟨shared,paced,latched,display⟩,how⟩,_,_,buf,staged,replies,_⟩ := started
  obtain ⟨opened,silent,_⟩ := started_silent how
  have opened : X11.Multi.Kept.Opened initial.display := display ▸ .switches opened shared paced latched
  obtain ⟨room,typed,few,_⟩ := path.fed opened silent
    (by unfold Driver.Loop.State.waiting; rw [buf,staged,replies]; rfl)
    (by unfold Driver.Loop.State.Slight Driver.Loop.State.typed; rw [staged,replies]
        exact ⟨Nat.zero_le _,Nat.zero_le _,fun _ no => nomatch no⟩)
  have one : current.loop.staged.toList.length ≤ 1 := by cases current.loop.staged <;> simp
  exact ⟨room,typed,Nat.add_le_add one few⟩

theorem x11_driver_total_bounded : Spec.x11_driver_total_bounded := by
  intro β σ μ ε ρ stop initial current started path live within
  obtain ⟨read,typed,ready⟩ := x11_driver_input_bounded _ _ _ _ _ stop initial current started path
  obtain ⟨⟨s,⟨shared,paced,latched,display⟩,how⟩,fresh,notices,_,_,_,service⟩ := started
  obtain ⟨opened,silent,_⟩ := started_silent how
  have opened : X11.Multi.Kept.Opened initial.display := display ▸ .switches opened shared paced latched
  obtain ⟨_,_,driven⟩ := Driver.XHost.Batch.Reached.driven path
  have output := (partial_write_bounded _ _ _ _ _ stop initial current ⟨s,how⟩ fresh path).1
  have room := path.room (by unfold Driver.Loop.State.Room; rw [notices]; exact Nat.zero_le _)
  have queue := (service_queue_bounded _ _ _ _ _ stop initial current service path).1 current.loop
  refine atMost_append (x11_total_bounded _ _ _ _ _ _ _ _ opened (driven.turns silent) live) (Within.atMost ?_)
  exact .cons output <| .cons (Nat.le_trans (Nat.le_add_right ..) read) <| .cons typed <| .cons ready <|
    .cons room <|
    .cons (getD_le fun b h => ((queue b (.pending (.refl _)) h).1 (within b h)).1) <|
    .cons (getD_le fun b h => ((queue b (.pending (.refl _)) h).1 (within b h)).2) .nil

/-! ## The hosts of one window -/

/-- `Runtime.Fits` holds after each turn of a window in use, `Stored` and the bounds of the text always. -/
theorem native_total_bounded : Spec.native_total_bounded := by
  intro σ μ ε ρ lim p rt waiting left h
  have fits := native_fits h rfl
  exact ((window_within (native_window_kept_bounded _ _ _ _ _ _ _ _ _ _ h)
    (kept_screen_bounded.2 _ _ _ _ _ _ _ _ _ _ h) fits.activations fits.subscriptions).append
      (.cons fits.messages <| .cons fits.count <| .cons fits.bytes .nil)).atMost

section Read
open Wayland Wayland.Loop
open Wayland.Backend.History (Call)

variable {σ μ ε ρ τ δ : Type} {lim : Limits} {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}

private theorem step_small (r : Transfer.Incoming lim) (now : Nat) (e : Transfer.Incoming.Event) :
    ∀ text, r.step now e = .done text → text.size ≤ lim.clipboard := by
  obtain ⟨bytes,latest,bounded⟩ := r
  intro text same
  unfold Transfer.Incoming.step at same
  dsimp only at same
  repeat' split at same
  all_goals first | contradiction | (cases same; exact bounded)

private theorem call_small (r : Reading lim) (op : Call μ ρ) (absent : Bool) (h : readBytes r ≤ lim.clipboard) :
    readBytes (r.installed op absent) ≤ lim.clipboard := by
  unfold Reading.installed
  split
  · exact Nat.zero_le _
  · cases op <;> first | exact h | exact Nat.zero_le _

/-- A read grows only by `Transfer.Incoming.step`, and its text stays until the program has it. -/
private theorem read_small {calls : List (Call μ ρ)} {s : State σ μ ε ρ τ δ lim} {d : Desk}
    (run : Follow p cfg mode calls s d) : readBytes s.transfers.reading ≤ lim.clipboard := by
  induction run with
  | start ok =>
    obtain ⟨_,_,_,prepared,_⟩ := loop_start_history ok
    rcases Assembly.pipes prepared.2.2.2 with ⟨_,_,eq⟩ | ⟨_,_,_,_,_,_,eq⟩ <;> rw [eq] <;> exact Nat.zero_le _
  | step _ sample ok answer _ _ _ read ih =>
    cases read with
    | retained _ view => rw [(Prod.mk.inj view).2]; exact ih
    | cut _ _ view => rw [(Prod.mk.inj view).2]; exact ih
    | expire _ view =>
      rw [(Prod.mk.inj view).2]
      unfold Reading.expire
      split
      · split
        · exact Nat.zero_le _
        · exact ih
      · exact ih
    | sent _ _ view =>
      rw [(Prod.mk.inj view).2]
      unfold Reading.sent
      repeat' split
      all_goals first | exact ih | exact Nat.zero_le _
    | read reply =>
      obtain ⟨data,_,_,_,_,_,result⟩ := ReadDelta.reply ok reply
      split at result
      · rename_i next _
        rw [result.1]; exact next.bounded
      · rename_i text same
        rw [result.1]; exact step_small _ _ _ text same
      · rw [result.1]; exact Nat.zero_le _
    | invoke pair view closing source actual =>
      have change := ReadDelta.invoke (a := ‹Planned σ μ ε ρ τ δ lim›) pair view closing source actual
      obtain ⟨_,_,_,⟨_,_,same⟩ | ⟨_,_,_,_,_,_,same⟩⟩ := change.installed
      · rw [same]; exact call_small _ _ _ ih
      · rw [same]; exact Nat.zero_le _

end Read

/-- The statements about Wayland, and `read_small` for the text of the read. -/
theorem wayland_total_bounded : Spec.wayland_total_bounded := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run live rt window
  have own := native_total_bounded _ _ _ _ _ _ _ _ _ (live ▸ NativeWindow.wayland run window)
  obtain ⟨_,follow⟩ := Wayland.Loop.History.follow run
  have text := read_small follow
  obtain ⟨changes,pixels⟩ := wayland_changes_bounded _ _ _ _ _ _ _ _ _ _ _ _ run
  have output := (wayland_output_bounded _ _ _ _ _ _ _ _ _ _ _ _ run).1
  obtain ⟨arrived,reading,unread,_,_,samples,undelivered⟩ := wayland_input_bounded _ _ _ _ _ _ _ _ _ _ _ _ run
  obtain ⟨_,pools,memory⟩ := wayland_memory_bounded _ _ _ _ _ _ _ _ _ _ _ _ run
  have held := (wayland_descriptors_bounded _ _ _ _ _ _ _ _ _ _ _ _ run).2.2.2
  have seat := wayland_seat_bounded _ _ _ _ _ _ _ _ _ _ _ _ run
  have image := wayland_image_bounded _ _ _ _ _ _ _ _ _ _ _ _ run
  obtain ⟨objects,spare,globals,names⟩ := wayland_objects_bounded lim s.program.session.client.registry
  have keys (map) (h : s.program.session.seat.bind (·.keymap) = some map) : map.size ≤ 4096 ∧ map.cells ≤ 32768 := by
    obtain ⟨own,here,found⟩ := Option.bind_eq_some_iff.mp h
    exact (seat own here).2.2.2 map found
  have writes : (s.transfers.writes.entries.map (·.2.payload.bytes.size)).sum ≤ 8 * lim.clipboard :=
    Nat.le_trans (sum_le _ _ _ fun x _ => x.2.payload.bounded)
      (Nat.mul_le_mul_right _ s.transfers.writes.bounded)
  refine atMost_append own (Within.atMost ?_)
  exact .cons changes <| .cons samples <| .cons undelivered <| .cons pools <| .cons held <| .cons objects <|
    .cons spare <| .cons globals <| .cons (getD_le fun x h => (seat x h).1) <|
    .cons (getD_le fun x h => (seat x h).2.2.1) <| .cons (getD_le fun x h => (keys x h).1) <|
    .cons (getD_le fun x h => (keys x h).2) <| .cons s.transfers.writes.bounded <|
    .cons s.program.waiting.bounded <| .cons output <| .cons arrived <| .cons (getD_le reading) <|
    .cons unread <| .cons names <| .cons text <| .cons writes <| .cons (getD_le fun x _ => x.payload.bounded) <|
    .cons pixels <| .cons (getD_le fun x h => (image x h).1) <| .cons memory .nil

theorem win_total_bounded : Spec.win_total_bounded := by
  intro σ μ ε ρ τ ω lim p cfg mode driver initial past s w b run window live
  exact atMost_append (native_total_bounded _ _ _ _ _ _ _ _ _ (live ▸ NativeWindow.win run window))
    (Within.cons (win_messages_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run) .nil).atMost

/-- By `menu_rows_bounded`, for each of the five menus. -/
theorem mac_total_bounded : Spec.mac_total_bounded := by
  intro σ μ ε ρ τ lim p cfg mode services s b menu run window live
  obtain ⟨count,small,messages⟩ := menu_rows_bounded μ lim menu
  have all (f : Array Mac.Menu.Group → Nat) (n : Nat) (h : ∀ g ∈ menu.menus, f g ≤ n) :
      (menu.menus.map f).sum ≤ 5 * n := Nat.le_trans (sum_le _ _ _ h) (Nat.mul_le_mul_right _ count)
  have places : menu.messages ≤ lim.nodes := by
    rw [messages]; exact (small _ (.head _)).2.1
  exact atMost_append (native_total_bounded _ _ _ _ _ _ _ _ _ (live ▸ NativeWindow.mac run window))
    (Within.cons count <| .cons (all _ _ fun g mem => (small g mem).1) <|
      .cons (all _ _ fun g mem => (small g mem).2.1) <| .cons places <|
      .cons (all _ _ fun g mem => (small g mem).2.2) .nil).atMost

/-! ## Work, connections and sound -/

theorem work_total_bounded : Spec.work_total_bounded := by
  intro κ μ ε ρ τ _ _ lim handle steps late
  exact (Within.cons (task_registry_bounded κ μ ε ρ τ lim handle steps) <|
    .cons (late_effect_bounded κ μ ε ρ τ lim handle steps).2.2 <|
    .cons (late_queue_bounded ρ lim late).2.1 .nil).atMost

private theorem exports_small {lim : Limits} {table methods} (h : Exports lim table methods) :
    methods.length ≤ lim.nodes ∧ (methods.map DBus.Export.Method.bytes).sum ≤ lim.displayReply := by
  rcases h with ⟨_,rfl⟩ | made
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact DBus.Export.build_bounds made

private theorem bus_atMost {σ α μ : Type} {lim : Limits} {cfg : DBus.Pump.Config σ α μ} {uid : UInt32}
    {s : DBus.Pump.State σ α μ lim} {parts} (h : BusKept cfg uid s parts) : AtMost parts (busMost lim) := by
  cases h with
  | parts reached session storage exports =>
    obtain ⟨wire,stored⟩ := bus_connection_bounded cfg uid s reached
    obtain ⟨input,calls,own,rules,paths,_⟩ := wire _ session
    obtain ⟨batch,staged⟩ := stored _ _ _ _ storage
    have methods := exports_small exports
    exact (Within.cons calls <| .cons own <| .cons rules <| .cons methods.1 <| .cons input <| .cons batch <|
      .cons staged <| .cons paths <| .cons methods.2 .nil).atMost

private theorem streams_within {lim : Limits} (s : Audio.Session lim) :
    Within (streamParts s) ((soundMost lim).take 3) :=
  have h := audio_session_is_bounded lim s
  .cons h.1 <| .cons (Nat.le_trans (Nat.le_add_left ..) h.2.2.1) <| .cons (audio_queues_bounded lim s) .nil

theorem sound_total_bounded : Spec.sound_total_bounded := by
  intro lim parts h
  cases h with
  | none => exact atMost_empty _
  | device s =>
    have := (streams_within s).atMost
    intro u
    exact Nat.le_trans (this u) (by
      rw [show soundMost lim = _ ++ List.drop 3 (soundMost lim) from (List.take_append_drop 3 _).symm,total_append]
      exact Nat.le_add_right _ _)
  | @server h reached =>
    obtain ⟨_,_,tags,buffer⟩ := pulse_client_bounded lim _ h.state.play.client
    exact ((streams_within h.state.play.session).append <| .cons tags <|
      .cons (pulse_loop_queue_bounded lim h reached).2.1 <| .cons (Nat.lt_succ_iff.mp buffer) .nil).atMost

private theorem service_atMost {uid : UInt32} {parts} (h : ServiceKept uid parts) :
    AtMost parts (busMost .default) := by
  cases h with
  | none => exact atMost_empty _
  | opened kept => exact bus_atMost kept

private theorem reached {σ α μ : Type} {lim : Limits} {cfg : DBus.Pump.Config σ α μ} {uid : UInt32}
    {s : DBus.Pump.State σ α μ lim} {parts} (h : BusKept cfg uid s parts) : DBus.Pump.History.Reachable cfg uid s := by
  cases h with
  | parts reached => exact reached

private theorem accessible_atMost {uid : UInt32} {parts} (h : AccessKept uid parts) :
    AtMost parts (busMost .default ++ accessibleMost .default) := by
  cases h with
  | none => exact atMost_empty _
  | @opened _ _ cfg _ s kept =>
    have small := accessibility_table_bounded cfg uid s (reached kept)
    exact atMost_append (bus_atMost kept) (Within.cons (getD_le fun t h => (small t h).objects) <|
      .cons (getD_le fun t h => (small t h).identities) <| .cons (getD_le fun t h => (small t h).links) <|
      .cons (getD_le fun t h => (small t h).texts) .nil).atMost

private theorem settings_atMost {uid : UInt32} {parts} (h : SettingsKept uid parts) :
    AtMost parts (busMost .default ++ settingsMost .default) := by
  cases h with
  | none => exact atMost_empty _
  | @opened address known defaults _ s kept =>
    obtain ⟨count,bytes⟩ := portal_settings_bounded address known defaults uid s (reached kept)
    exact atMost_append (bus_atMost kept) (Within.cons count <| .cons bytes .nil).atMost

theorem bus_total_bounded : Spec.bus_total_bounded := by
  refine ⟨fun _ _ _ _ _ _ _ _ kept => bus_atMost kept,?_,?_⟩
  · intro σ α μ lim cfg uid s run wire session bytes offset staged ending storage
    have made : ∃ methods, Exports lim wire.exports methods := by
      rcases ((bus_connection_bounded cfg uid s run).1 wire session).2.2.2.2.2 with none | ⟨methods,ok,_⟩
      · exact ⟨[],.inl ⟨none,rfl⟩⟩
      · exact ⟨methods,.inr ok⟩
    obtain ⟨methods,exports⟩ := made
    exact ⟨methods,exports,.parts run session storage exports⟩
  · intro uid parts h
    cases h with
    | parts a b c d => exact atMost_append (atMost_append (atMost_append (accessible_atMost a) (settings_atMost b))
        (service_atMost c)) (service_atMost d)

/-! ## A whole program -/

private theorem display_atMost {parts most} (h : DisplayKept parts most) : AtMost parts most := by
  cases h with
  | x11 started reached live within => exact x11_driver_total_bounded _ _ _ _ _ _ _ _ started reached live within
  | wayland run live window => exact wayland_total_bounded _ _ _ _ _ _ _ _ _ _ _ _ run live _ window
  | win run window live => exact win_total_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run window live
  | mac menu run window live => exact mac_total_bounded _ _ _ _ _ _ _ _ _ _ _ _ menu run window live

theorem program_total_bounded : Spec.program_total_bounded := by
  intro display most buses sound uid shown opened heard κ μ ε ρ τ _ _ handle steps late
  exact atMost_append (atMost_append (atMost_append (display_atMost shown)
    (work_total_bounded κ μ ε ρ τ .default handle steps late)) (bus_total_bounded.2.2 uid buses opened))
    (sound_total_bounded .default sound heard)

/-- Both sides are computed. -/
theorem default_totals : Spec.default_totals := by
  unfold Spec.default_totals
  decide +kernel

end LeanGtk.Proofs
