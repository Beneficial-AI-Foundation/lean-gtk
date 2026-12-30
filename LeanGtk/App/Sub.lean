import LeanGtk.App.Activation
import LeanGtk.App.Scene
import LeanGtk.Event.Shortcut

/-! # Pure subscriptions (Plan.md §3.3, §5.7–5.8)

`Sub.inWindow` limits a subscription to one window. The runtime resolves it once, where it reads
the program's list (`Sub.resolve`), so everything behind that point works with the other cases.
-/

namespace LeanGtk

/-- The clock of `Sub.frames`. It counts only while frames run, so it is not the time of day and not
the time since the program started. -/
structure FrameInfo where
  /-- Animation time in nanoseconds: the sum of all deltas so far. It never goes back. -/
  time : Instant
  /-- Nanoseconds since the frame before. Zero on the first frame of a subscription, and at most
  `Host.Config.frameCap` (100 ms by default) after a pause. -/
  delta : Duration
  deriving Repr, DecidableEq, Inhabited

/-- Appearance inputs supplied by a host or the headless driver. -/
structure Appearance where
  /-- The desktop prefers a dark color scheme. -/
  dark : Bool := false
  /-- The desktop asks for increased contrast. -/
  highContrast : Bool := false
  /-- The desktop asks for less motion. Transitions and animations then finish at once. -/
  reduceMotion : Bool := false
  /-- Factor for all text sizes. Zero and negative values count as 1. -/
  textScale : Rat := 1
  deriving Repr, DecidableEq, Inhabited

/-- The functions `MenuCommands.Command.activated` of a table of commands, for the router. Make it with
`MenuCommands.Table.install` or `MenuCommands.Table.subscription`. -/
structure ChosenCommands (μ : Type) where
  /-- One entry for each binding of the shortcut table, in the same order. -/
  keys : List (Option (UserActivation → μ)) := []
  /-- One entry for each command, at its `CommandRef.index`. -/
  rows : List (CommandRef × Option (UserActivation → μ)) := []

/-- The commands of a window: its shortcuts, and what a choice by the user sends. -/
structure CommandSet (μ : Type) where
  /-- The shortcuts that work in the window. -/
  shortcuts : Shortcut.Table μ
  /-- The messages that take the token of the user's action. -/
  activated : ChosenCommands μ := {}

/-- A pure description of messages requested while the subscription is active. -/
inductive Sub (μ : Type) where
  /-- Send a message for every animation frame. The program does not rest while this is in the
  list. -/
  | frames (f : FrameInfo → μ)
  /-- Send `msg` every `interval` nanoseconds, first after one whole interval. After a delay it is
  sent once, not once per missed interval. -/
  | every (interval : Duration) (msg : μ)
  /-- Send every key press and release of the focused window, also those that a control or a
  shortcut has used. -/
  | rawKeys (f : KeyEvent → μ)
  /-- Send the window events of all windows. With this subscription a window stays open on
  `.closeRequested` until the program closes it. `.inWindow` limits both to one window. -/
  | windowEvents (f : WindowEvent → μ)
  /-- Send the desktop's appearance settings when the host reports them. -/
  | appearance (f : Appearance → μ)
  /-- Send every key press, button press and button release by the user, with the token that
  commands such as `Cmd.openURI` need. Key repeats do not count. -/
  | activated (f : Event → UserActivation → μ)
  /-- Send the scale of each window, in device pixels per logical pixel. A window tells it with the
  first view that it shows and then with every view whose scale is another one. It is always the
  scale with which that view was drawn, so a program that prepares images, for `TiledCanvas` above
  all, can make them in the right size. `.inWindow` says which window it is.

  The view comes first and the message right after it, before any new input. So the first view, and
  the first one after a change, still shows what the model had for the old scale. If the scale can be
  known earlier, give it to the model at the start.

  **Order.** At the start the scale comes before the first `.resized`. A driver can also report a new
  size and a new scale in one input, as macOS, Windows and Wayland do. Then `.resized` comes first and
  the scale after it: the scale is only told once a view was shown with it, and such a view has to
  contain the new size. On X11 a change of the scale alone keeps the size in device pixels. The
  size in logical pixels is then another one, and `.resized` tells it, also before the scale. If no view
  can be made with the new scale, `.resized` tells the old size again.

  A program that adds this to its list later gets the present scale with the next view, and so does a
  window that a changed `.inWindow` names for the first time or again. Of several in the list, one
  that is added while another is there hears from the next change on. -/
  | scale (f : Scale → μ)
  /-- Send whether a window is in full screen, `true` after entering and `false` after leaving, also
  when the user did it with a control of the system. `.inWindow` limits it to one window. Of the
  native drivers only that of macOS sends it so far; tests send it with `Headless.fullScreen` and `UITest.App.fullScreen`. -/
  | fullScreen (f : Bool → μ)
  /-- The commands of the window for this model. `MenuCommands.Table.subscription` makes it. Their
  shortcuts take the place of `Route.Config.shortcuts`, and `MenuCommands.Command.activated` gets its
  token for a shortcut and for a row of a menu inside the window. It sends nothing by itself. If a list
  has several for a window, the first one counts. -/
  | commands (set : CommandSet μ)
  /-- Hear `sub` only from the window with this key: `.inWindow (.named "about") (.rawKeys f)` sends
  the keys of the window "about" and of no other. `Window` gives its window the key `.main`. The
  drivers with a single window (macOS, Wayland, Windows and the headless ones) call that window
  `.main`, whatever its key is.

  A window whose `.windowEvents` nobody hears closes when the user asks for it. So with
  `.inWindow .main (.windowEvents f)` only the main window stays open on `.closeRequested`.

  `.frames`, `.every` and `.appearance` belong to the application and not to a window. Inside
  `.inWindow` they do the same as without it, whether or not the window exists. In nested wrappers
  all keys must name the same window, otherwise nothing is heard. -/
  | inWindow (key : WindowKey) (sub : Sub μ)

namespace Sub

variable {μ : Type}

/-- The subscription without its `.inWindow` wrappers. -/
def bare : Sub μ → Sub μ
  | .inWindow _ sub => sub.bare
  | sub => sub

/-- Whether this is an `.inWindow`. -/
def wrapped : Sub μ → Bool
  | .inWindow .. => true
  | _ => false

/-- Whether a source belongs to the application and to no window: frames, periods, appearance. -/
def shared : Sub μ → Bool
  | .frames _ | .every .. | .appearance _ => true
  | _ => false

/-- Whether every wrapper names a window that `here` accepts. True without a wrapper. -/
def heard (here : WindowKey → Bool) : Sub μ → Bool
  | .inWindow key sub => here key && sub.heard here
  | _ => true

/-- The subscription as the windows that `here` accepts hear it. One for another window stays an
`.inWindow`, which no reader of a resolved list reacts to. -/
def within (here : WindowKey → Bool) (sub : Sub μ) : Sub μ :=
  if sub.bare.shared || sub.heard here then sub.bare else sub

/-- Resolve a program's list for the windows that `here` accepts: `subs.map (within here)`
(`resolve_eq`). Every entry keeps its place, because a periodic subscription is known by its place
in the list. A list without `.inWindow` is returned after one pass, without a copy. -/
def resolve (here : WindowKey → Bool) (subs : List (Sub μ)) : List (Sub μ) :=
  if subs.any wrapped then subs.map (within here) else subs

/-- A subscription without a wrapper is its own bare form. -/
theorem bare_plain {sub : Sub μ} (h : sub.wrapped = false) : sub.bare = sub := by
  cases sub <;> first | rfl | contradiction

/-- Nothing is left of the wrappers. -/
theorem bare_wrapped (sub : Sub μ) : sub.bare.wrapped = false := by
  induction sub with
  | inWindow _ _ ih => exact ih
  | _ => rfl

/-- A subscription without a wrapper is the same in every window. -/
theorem within_plain (here : WindowKey → Bool) {sub : Sub μ} (h : sub.wrapped = false) :
    sub.within here = sub := by
  unfold within
  split
  · exact bare_plain h
  · rfl

/-- The shortcut for lists without `.inWindow` changes nothing. -/
theorem resolve_eq (here : WindowKey → Bool) (subs : List (Sub μ)) :
    resolve here subs = subs.map (within here) := by
  unfold resolve
  split
  · rfl
  · rename_i plain
    have plain : ∀ s ∈ subs, s.wrapped = false := by simpa using plain
    exact ((List.map_congr_left fun s mem => within_plain here (plain s mem)).trans
      (List.map_id _)).symm

/-- A list without `.inWindow` resolves to itself. -/
theorem resolve_plain (here : WindowKey → Bool) {subs : List (Sub μ)}
    (h : ∀ s ∈ subs, s.wrapped = false) : resolve here subs = subs := by
  unfold resolve
  rw [ite_eq_right]
  simpa using h

/-- Resolving for no window first loses nothing that a later resolution needs. -/
theorem within_within (here : WindowKey → Bool) (sub : Sub μ) :
    (sub.within fun _ => false).within here = sub.within here := by
  have twice : sub.bare.bare = sub.bare := bare_plain sub.bare_wrapped
  by_cases s : sub.bare.shared = true
  · simp [within,s,twice]
  · cases sub <;> simp_all [within,heard,bare]

/-- `n` and what a subscription counts for `Limits.nodes`: one, one for each `.inWindow` around it, and for the
commands of a window one for each entry of their lists. -/
def weigh (n : Nat) : Sub μ → Nat
  | .inWindow _ sub => sub.weigh (n+1)
  | .commands set => n + 1 + set.shortcuts.bindings.length + set.shortcuts.conflicts.length +
      set.activated.keys.length + set.activated.rows.length
  | _ => n+1

/-- What a list of subscriptions counts for `Limits.nodes`. -/
def total (subs : List (Sub μ)) : Nat := subs.foldl weigh 0

private theorem weigh_eq (n : Nat) (sub : Sub μ) : sub.weigh n = n + sub.weigh 0 := by
  induction sub generalizing n with
  | inWindow _ sub ih => rw [weigh,weigh,ih,ih (0+1)]; omega
  | commands => simp only [weigh]; omega
  | _ => rfl

/-- The total is a sum over the list. -/
theorem total_eq (subs : List (Sub μ)) : total subs = (subs.map (weigh 0)).sum := by
  have go (n : Nat) : subs.foldl weigh n = n + (subs.map (weigh 0)).sum := by
    induction subs generalizing n with
    | nil => rfl
    | cons s subs ih => rw [List.foldl_cons,ih,weigh_eq,List.map_cons,List.sum_cons,Nat.add_assoc]
  exact (go 0).trans (Nat.zero_add _)

/-- So a list is no longer than its total. -/
theorem length_total (subs : List (Sub μ)) : subs.length ≤ total subs := by
  have one (sub : Sub μ) : 1 ≤ sub.weigh 0 := by
    cases sub with
    | inWindow _ sub => rw [weigh,weigh_eq]; omega
    | commands => simp only [weigh]; omega
    | _ => exact Nat.le_refl _
  rw [total_eq]
  induction subs with
  | nil => exact Nat.le_refl _
  | cons s subs ih => have := one s; simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

/-- And the lists of the commands of a window are not longer either. -/
theorem commands_total {subs : List (Sub μ)} {set : CommandSet μ} (mem : .commands set ∈ subs) :
    set.shortcuts.bindings.length + set.shortcuts.conflicts.length + set.activated.keys.length +
      set.activated.rows.length < total subs := by
  rw [total_eq]
  induction subs with
  | nil => simp at mem
  | cons s subs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [weigh]; omega
    · have := ih mem; omega

end Sub

/-! ## What subscriptions can say (review/PLAN.md §4b.inv) -/

/-- Every message of these commands satisfies `Q`, with the token of the user's action or without it. -/
structure CommandSet.Gives {μ : Type} (Q : μ → Prop) (set : CommandSet μ) : Prop where
  shortcuts : ∀ b ∈ set.shortcuts.bindings, Q b.message
  keys : ∀ f token, some f ∈ set.activated.keys → Q (f token)
  rows : ∀ ref f token, (ref,some f) ∈ set.activated.rows → Q (f token)

namespace Sub
variable {μ : Type} {Q : μ → Prop}

/-- Every message of this subscription satisfies `Q`. -/
def Gives (Q : μ → Prop) : Sub μ → Prop
  | .frames f => ∀ x, Q (f x)
  | .every _ msg => Q msg
  | .rawKeys f => ∀ x, Q (f x)
  | .windowEvents f => ∀ x, Q (f x)
  | .appearance f => ∀ x, Q (f x)
  | .activated f => ∀ e token, Q (f e token)
  | .scale f => ∀ x, Q (f x)
  | .fullScreen f => ∀ on, Q (f on)
  | .commands set => set.Gives Q
  | .inWindow _ sub => sub.Gives Q

/-- A weaker property. -/
theorem Gives.mono {R : μ → Prop} (says : ∀ m, Q m → R m) {sub : Sub μ} (h : sub.Gives Q) : sub.Gives R := by
  induction sub with
  | every => exact says _ h
  | activated => exact fun e token => says _ (h e token)
  | commands => exact ⟨fun b mem => says _ (h.shortcuts b mem),fun f t mem => says _ (h.keys f t mem),
      fun r f t mem => says _ (h.rows r f t mem)⟩
  | inWindow _ _ ih => exact ih h
  | _ => exact fun x => says _ (h x)

theorem Gives.bare {sub : Sub μ} (h : sub.Gives Q) : sub.bare.Gives Q := by
  induction sub with
  | inWindow _ _ ih => exact ih h
  | _ => exact h

/-- What one window hears of a list has only messages of the list. -/
theorem resolve_gives {subs : List (Sub μ)} (h : ∀ s ∈ subs, s.Gives Q) (here : WindowKey → Bool) :
    ∀ s ∈ resolve here subs, s.Gives Q := by
  rw [resolve_eq]
  intro s mem
  obtain ⟨t,here',rfl⟩ := List.mem_map.mp mem
  unfold within
  split
  · exact (h t here').bare
  · exact h t here'

end Sub

end LeanGtk
