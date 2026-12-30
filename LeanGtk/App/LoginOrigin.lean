import LeanGtk.App.LoginFrame
import LeanGtk.App.Natures
import LeanGtk.App.Origin

/-! # Only the password field speaks about the password (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.inv)

`Login.Related` compares two machines. It does not say that either of them is one that the sign-in program can
reach. Plant a subscription in both, one that sends an edit of the password for some key. The two machines stay
related (`Related.plant`), but the next key shows which password it was: the edit suits one editor and not the other. A
test runs this. So a turn keeps the relation only for machines that a run reaches, and the proof needs to know what those
keep.

`keeps` says it, for one run alone. In each window, of all views only the password field sends an edit of the
password, and only in the main window. All messages that wait for the program are edits of a field that the program has
made, or no edits. No subscription and no timer sends one.

It asks two things. The host brings no edit for a field or a window that never had one (`Entry.Brings Sent`). And its
settings are `Quiet`: they have no channel of their own for what is typed. This is the full list of what the host must
leave out.

No running code uses this module.
-/

namespace LeanGtk.Login

open WindowRoster

variable {lim : Limits}

/-! ## What is kept -/

/-- No edit of the password. -/
def Msg.Plain (msg : Msg) : Prop := ∀ field s, msg ≠ .typed field s

/-- The messages that window `o` may have sent when the fields up to number `k` have existed. Only the main window
has a password field. -/
def Sent (k : Nat) (o : Owner) (msg : Msg) : Prop := ∀ field s, msg = .typed field s → o.key = .main ∧ field ≤ k

/-- The handlers of the password field with this number and this text. -/
def fieldHandlers (field : Nat) (s : Secret) : Handlers Msg := (s.field "Password" (.typed field)).one.handlers

/-- The handlers that a view in window `o` may have when the fields up to number `k` have existed. Either it
has no private text, takes no text and never sends an edit of the password, or it is the password field. -/
def Held (k : Nat) (o : Owner) (h : Handlers Msg) : Prop :=
  (h.secretInput = none ∧ h.onChange = none ∧ h.Gives Msg.Plain) ∨ o.key = .main ∧ ∃ field s, field ≤ k ∧ h = fieldHandlers field s

theorem Msg.Plain.sent {msg : Msg} (h : msg.Plain) (k : Nat) (o : Owner) : Sent k o msg :=
  fun field s eq => absurd eq (h field s)

theorem Sent.mono {k l : Nat} (le : k ≤ l) {o : Owner} {msg : Msg} (h : Sent k o msg) : Sent l o msg :=
  fun field s eq => (h field s eq).imp_right fun small => Nat.le_trans small le

theorem Held.mono {k l : Nat} (le : k ≤ l) {o : Owner} {h : Handlers Msg} (held : Held k o h) : Held l o h :=
  held.imp_right fun ⟨main,field,s,small,eq⟩ => ⟨main,field,s,Nat.le_trans small le,eq⟩

theorem Held.gives {k : Nat} {o : Owner} {h : Handlers Msg} (held : Held k o h) : h.Gives (Sent k o) := by
  rcases held with ⟨_,_,plain⟩ | ⟨main,field,s,small,rfl⟩
  · exact plain.mono fun _ h => h.sent k o
  · constructor
    case onChange =>
      intro f text eq
      cases eq
      intro _ _ eq
      cases eq
      exact ⟨main,small⟩
    all_goals intros; contradiction

/-! ## The program -/

private theorem silent (k : Nat) (o : Owner) : Held k o {} := .inl ⟨rfl,rfl,.silent _⟩

private theorem tap (k : Nat) (o : Owner) {msg : Msg} (plain : msg.Plain) : Held k o {onTap := some msg} := by
  refine .inl ⟨rfl,rfl,?_⟩
  constructor <;> intros <;> first | contradiction | (rename_i eq; cases eq; exact plain)

/-- The views of the main window. -/
theorem main_held (account : String) (m : Model) {o : Owner} (key : o.key = .main) :
    ∀ n ∈ (main account m).nodes.toList, n.Every (Held m.shown.field o) := by
  obtain ⟨⟨phase,failed,number⟩,s⟩ := m
  cases phase
  all_goals
    repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
      | refine Nested.Every.node (α := Node Msg) ?_ ?_
  all_goals first
    | exact silent _ _
    | exact tap _ _ (fun _ _ h => by cases h)
    | exact .inr ⟨key,number,s,Nat.le_refl _,rfl⟩

/-- The views of the second window. -/
theorem status_held (s : Public) (k : Nat) (o : Owner) : ∀ n ∈ (status s).nodes.toList, n.Every (Held k o) := by
  repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    | refine Nested.Every.node (α := Node Msg) ?_ ?_
  all_goals first
    | exact silent _ _
    | exact tap _ _ (fun _ _ h => by cases h)

/-- What each view of the program is: none edits a text of several lines, and a field has no handler for taps. -/
def Simple (u : Nature Msg) : Prop := u.editor = none ∧ (u.kind = .textField → u.handlers.onTap = none)

/-- The views of both windows. -/
theorem simple (account : String) (m : Model) :
    (∀ n ∈ (main account m).nodes.toList, n.Each Simple) ∧ ∀ n ∈ (status m.shown).nodes.toList, n.Each Simple := by
  obtain ⟨⟨phase,failed,number⟩,s⟩ := m
  constructor <;> cases phase
  all_goals
    repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
      | refine Nested.Every.node (α := Node Msg) ?_ ?_
  all_goals exact ⟨rfl,fun h => by first | rfl | cases h⟩

/-- **Every view on the screen is simple**, in each window of each machine that a run of the program reaches. -/
theorem simple_run {account : String} {check : String → Outcome} {profile : Option Windows.Restricted.Profile}
    {cfg : Runtime.Config Msg lim} {serialize : Bool} {m : Machine lim}
    {entries : List (Windows.History.Entry Model Msg Empty Unit lim)}
    (run : Windows.History.Run profile (program account check) cfg .ordinary serialize m entries) {o : Owner}
    {w : Windows.WindowState Msg lim} (here : m.state.windows[o]? = some w) {r : LaidOut Msg lim}
    (root : w.host.route.root = some r) : r.Each Simple := by
  refine run.natures ⟨rfl,fun h => by cases h⟩ (fun s scale ws ok w mem n here => ?_) here root
  rw [Scene.checked_windows ok] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (simple account s).1 n (Array.mem_toList_iff.mpr here)
  · cases List.mem_singleton.mp mem
    exact (simple account s).2 n (Array.mem_toList_iff.mpr here)

/-- The number of the field never gets smaller. -/
theorem field_grows (check : String → Outcome) (msg : Msg) (m : Model) : m.shown.field ≤ (step check msg m).shown.field := by
  obtain ⟨⟨phase,failed,number⟩,s⟩ := m
  cases msg with
  | typed f t => simp only [step]; split <;> exact Nat.le_refl _
  | submit =>
    cases phase
    · simp only [step]
      cases s.release check <;> exact Nat.le_succ _
    · exact Nat.le_refl _
  | act a => cases a <;> cases phase <;> simp [step,Public.next]

/-- What the views, the subscriptions and the answers of the program can say. -/
theorem tells (account : String) (check : String → Outcome) :
    (program account check).Tells (fun m => Held m.shown.field) (fun m => Sent m.shown.field) where
  silent _ _ := silent _ _
  handlers _ _ _ h := h.gives
  answers _ := ⟨fun _ _ _ _ _ mem => (by cases mem),fun _ _ _ _ eq => (by cases eq)⟩
  shows_ m := by
    refine ⟨fun lim scale ws ok w mem o key n here => ?_,fun _ mem => by cases mem⟩
    rw [Scene.checked_windows ok] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact main_held account m key n (Array.mem_toList_iff.mpr here)
    · cases List.mem_singleton.mp mem
      exact status_held m.shown _ o n (Array.mem_toList_iff.mpr here)
  views m _ msg _ _ _ h := h.mono (field_grows check msg m)
  says m _ msg _ _ _ h := h.mono (field_grows check msg m)

/-! ## The host -/

/-- The key types a character or a space, and Control, Alt and Meta are not held. -/
def Typing (c : Shortcut.Chord) : Prop :=
  c.control = false ∧ c.alt = false ∧ c.meta = false ∧
    match c.key with | .character _ | .space => True | _ => False

/-- **What the host must leave out**, all of it. Its settings have no channel of their own for what is typed. A
setting that looks at a view gets the same answer when there are bullets in the place of the private text
(`Discreet`, `recognizers`, `onGesture`). The functions that get keys and new texts are the ordinary ones. No
shortcut is on a key that types, and neither a shortcut nor a gesture sends an edit of the password. Listening to
keys is the work of the program, which does not do it. -/
structure Quiet (lim : Limits) (cfg : Host.Config Msg lim) : Prop extends Discreet lim cfg where
  handler : cfg.routing.handler = EventDispatch.controls
  keyReply : cfg.routing.keyReply = EventDispatch.widgetReply
  recognizers : ∀ t : HitTarget Msg lim, cfg.routing.recognizers t.veil = cfg.routing.recognizers t
  onGesture : ∀ (t : HitTarget Msg lim) a, cfg.routing.onGesture t.veil a = cfg.routing.onGesture t a
  gestures : ∀ (t : HitTarget Msg lim) a msg, cfg.routing.onGesture t a = some msg → msg.Plain
  chords : ∀ b ∈ cfg.routing.shortcuts.bindings, ¬Typing b.chord
  commands : CommandSet.Gives Msg.Plain ⟨cfg.routing.shortcuts,cfg.routing.activated⟩
  subscriptions : cfg.routing.subscriptions = []

/-- The ordinary settings are quiet. -/
theorem Quiet.default : Quiet lim {} where
  toDiscreet := .default
  handler := rfl
  keyReply := rfl
  recognizers _ := rfl
  onGesture _ _ := rfl
  gestures _ _ _ eq := by cases eq
  chords := by simp [Shortcut.build]
  commands := ⟨by simp [Shortcut.build],by simp,by simp⟩
  subscriptions := rfl

/-- Quiet settings send no edit of the password but that of the field. -/
theorem Quiet.gives {cfg : Host.Config Msg lim} (h : Quiet lim cfg) (k : Nat) (o : Owner) :
    cfg.routing.Gives (Sent k o) where
  subscriptions := by rw [h.subscriptions]; simp
  commands := ⟨fun b mem => (h.commands.shortcuts b mem).sent k o,fun f t mem => (h.commands.keys f t mem).sent k o,
    fun r f t mem => (h.commands.rows r f t mem).sent k o⟩
  handler target sig slot m own said := by
    rw [h.handler] at said
    exact (Route.Config.Gives.default (lim := lim) (α := Unit) (Sent k o)).handler target sig slot m own said
  onGesture t a m _ said := (h.gestures t a m said).sent k o
  keyReply t key r m own answer said := by
    rw [h.keyReply] at answer
    exact (Route.Config.Gives.default (lim := lim) (α := Unit) (Sent k o)).keyReply t key r m own answer said

/-! ## A whole run -/

open Windows in
/-- **Every machine that a run of the sign-in program reaches** keeps only such handlers and messages, for the fields
that have existed until then. -/
theorem keeps [Unicode.LineEndsAlone] {account : String} {check : String → Outcome} {profile : Option Restricted.Profile}
    {cfg : Runtime.Config Msg lim} {serialize : Bool} {m : Machine lim} {entries : List (History.Entry Model Msg Empty Unit lim)}
    (host : Quiet lim cfg.host) (run : History.Run profile (program account check) cfg .ordinary serialize m entries)
    (brings : ∀ e ∈ entries, e.Brings fun m => Sent m.shown.field) :
    m.Every (Held m.state.model.shown.field) (Sent m.state.model.shown.field) :=
  run.every (tells account check) (fun _ mem => by cases mem) (fun _ _ => host.gives _ _) brings

/-! ## A machine that no run reaches -/

/-- The same machine, but every window hears these subscriptions. -/
def plant (subs : List (Sub Msg)) (m : Machine lim) : Machine lim :=
  {m with state.windows := m.state.windows.map fun _ w => {w with subscriptions := subs}}

/-- **The relation does not see it.** -/
theorem Related.plant {m n : Machine lim} (h : Related m n) (subs : List (Sub Msg)) :
    Related (Login.plant subs m) (Login.plant subs n) := by
  have at' (m : Machine lim) (o : Owner) : (Login.plant subs m).state.windows[o]? =
      m.state.windows[o]?.map fun w => {w with subscriptions := subs} := by simp [Login.plant]
  have one {v w : Windows.WindowState Msg lim} (same : WindowAlike v w) :
      WindowAlike {v with subscriptions := subs} {w with subscriptions := subs} :=
    ⟨same.host,same.tree,congrArg (fun x : Windows.WindowState Msg lim => {x with subscriptions := subs}) same.rest⟩
  have windows (o : Owner) : Option.Rel WindowAlike (Login.plant subs m).state.windows[o]?
      (Login.plant subs n).state.windows[o]? := by
    rw [at',at']
    have w := h.windows o
    cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at w <;> cases w
    · exact .none
    · rename_i same; exact .some (one same)
  refine ⟨h.shown,h.secret,h.declared,h.global,windows,?_,⟨h.todo.1,fun i x y a b => ?_⟩,fun o v w a b => ?_,
    fun declared => ?_⟩
  · simpa [Login.plant] using h.size
  · obtain ⟨key,same⟩ := h.todo.2 i x y a b
    refine ⟨key,?_⟩
    rw [at',at']
    revert same
    generalize x.2 = p,y.2 = q
    intro same
    cases same with
    | same _ other => exact .same _ fun open_ => other (by simpa using open_)
    | retry messages => exact .retry messages
    | @native _ _ v w left right event =>
      exact .native (a := {v with subscriptions := subs}) (b := {w with subscriptions := subs})
        (congrArg (Option.map _) left) (congrArg (Option.map _) right) event
    | @pasted ticket _ _ v w left right paste =>
      exact .pasted ticket (a := {v with subscriptions := subs}) (b := {w with subscriptions := subs})
        (congrArg (Option.map _) left) (congrArg (Option.map _) right) paste
  · rw [at'] at a b
    obtain ⟨v,left,rfl⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨w,right,rfl⟩ := Option.map_eq_some_iff.mp b
    exact h.settled o v w left right
  · exact h.rest declared

/-- `keeps` does: with an open window, planted subscriptions that can send an edit of the password for the second window
are no work of the program. -/
theorem plant_unreachable {subs : List (Sub Msg)} {x : Sub Msg} {m : Machine lim} {o : Owner} {k : Nat} (mem : x ∈ subs)
    (loud : ¬x.Gives (Sent k o)) (there : m.state.windows[o]?.isSome) :
    ¬(Login.plant subs m).Every (Held k) (Sent k) := by
  intro h
  obtain ⟨w,at'⟩ := Option.isSome_iff_exists.mp there
  exact loud ((h.windows o {w with subscriptions := subs} (by simp [Login.plant,at'])).2.2.1 x mem)

end LeanGtk.Login
