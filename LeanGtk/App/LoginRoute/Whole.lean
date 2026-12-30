import LeanGtk.App.LoginRoute.Batch
import LeanGtk.App.LoginRoute.Paste
import LeanGtk.App.LoginRoute.Time

/-! # The whole router in two runs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.route)

The host changes a route by a few functions of `App/Route.lean`. `Call` is the list of them and `call` does one.
`call_alike` puts the lemmas of this folder together: from alike routes, calls that may take each other's place
(`CallAlike`) make alike outputs. What the lemmas ask of a route (`State.Ready`) holds again after each call (`call_ready`),
so the host can make several calls one after the other.

No running code uses this module. -/

namespace LeanGtk.Route

variable {μ α : Type} {lim : Limits}

/-- One call of the router by its host. `native cfg s now e` is `batch cfg s now [e]`. -/
inductive Call (μ : Type) (lim : Limits) where
  /-- Native events, one or several (`Route.batch`, `Route.native`). -/
  | batch (now : Instant) (raw : List RawEvent)
  /-- The pointing device is gone (`Route.cancelPointer`). -/
  | lost (now : Instant)
  /-- The clipboard answers (`Route.pasted`). -/
  | pasted (ticket : Nat) (text : String)
  /-- The clock is read (`Route.clock`). -/
  | clock (now : Instant)
  /-- A view of the program (`Route.present`). It is `fresh` if the program has made it after its last message. -/
  | present (now : Instant) (tree : LaidOut μ lim) (fresh : Bool)
  /-- The clipboard refuses a cut (`Route.refusedCut`). Without a text to cut nothing happens. -/
  | refused (now : Instant) (k : KeyEvent)
  /-- The program or an assistive tool asks for the focus (`Route.requestFocus`). -/
  | focus (id : NodeId)
  /-- The program starts a drag of a text (`Route.State.arm`). -/
  | drag (pending : DragDrop.State lim)
  /-- The window gets another scale (`Route.rescale`). -/
  | rescale (ratio : Rat)
  /-- The window ends (`Route.close`). -/
  | close

/-- The router does it. -/
def call (cfg : Config μ lim α) (s : State μ lim α) : Call μ lim → Output μ lim α
  | .batch now raw => Route.batch cfg s now raw
  | .lost now => cancelPointer cfg s now
  | .pasted ticket text => Route.pasted cfg s ticket text
  | .clock now => Route.clock cfg s now
  | .present now tree fresh => Route.present cfg s now tree fresh
  | .refused now k => match hit : cutTarget? s k with
    | some f => refusedCut cfg s now k f hit
    | none => {state := s}
  | .focus id => requestFocus cfg s id
  | .drag pending => {state := s.arm pending}
  | .rescale ratio => Route.rescale cfg s ratio
  | .close => Route.close cfg s

/-- **Two calls that nobody can tell apart.** Only three can differ: the events, by what the password field makes of them, an
answer of the clipboard, and the private text of a new view. -/
inductive CallAlike (cfg : Config μ lim α) (s t : State μ lim α) : Call μ lim → Call μ lim → Prop where
  | batch (now : Instant) {es fs : List RawEvent} (events : BatchAlike cfg s t now es fs) :
      CallAlike cfg s t (.batch now es) (.batch now fs)
  | lost (now : Instant) : CallAlike cfg s t (.lost now) (.lost now)
  | pasted (ticket : Nat) {x y : String} (paste : PasteAlike s t ticket x y) :
      CallAlike cfg s t (.pasted ticket x) (.pasted ticket y)
  | clock (now : Instant) : CallAlike cfg s t (.clock now) (.clock now)
  /-- The editor of the password stays in both or in neither (`State.keepsText`). -/
  | present (now : Instant) {x y : LaidOut μ lim} (trees : x.veil = y.veil) (fresh : Bool)
      (keeps : fresh = true → s.keepsText x = t.keepsText y) :
      CallAlike cfg s t (.present now x fresh) (.present now y fresh)
  | refused (now : Instant) (k : KeyEvent) : CallAlike cfg s t (.refused now k) (.refused now k)
  | focus (id : NodeId) : CallAlike cfg s t (.focus id) (.focus id)
  | drag (pending : DragDrop.State lim) : CallAlike cfg s t (.drag pending) (.drag pending)
  | rescale (ratio : Rat) : CallAlike cfg s t (.rescale ratio) (.rescale ratio)
  | close : CallAlike cfg s t .close .close

/-- **One native event** is a group of one. -/
theorem CallAlike.native {cfg : Config μ lim α} {s t : State μ lim α} (now : Instant) {e f : RawEvent}
    (event : EventAlike s t e f) : CallAlike cfg s t (.batch now [e]) (.batch now [f]) := by
  refine .batch now ⟨rfl,fun i x y left right => ?_⟩
  cases i with
  | zero =>
    cases left; cases right
    exact event.at_ s.stream t.stream (s.activation.tick lim now) (t.activation.tick lim now)
  | succ => cases left

/-- Every call is alike to itself in one and the same route. -/
theorem CallAlike.refl (cfg : Config μ lim α) (s : State μ lim α) : ∀ a, CallAlike cfg s s a a
  | .batch now es => .batch now (.refl cfg s now es)
  | .lost now => .lost now
  | .pasted ticket x => .pasted ticket (.refl s ticket x)
  | .clock now => .clock now
  | .present now _ fresh => .present now rfl fresh fun _ => rfl
  | .refused now k => .refused now k
  | .focus id => .focus id
  | .drag pending => .drag pending
  | .rescale ratio => .rescale ratio
  | .close => .close

/-- **What a route has to be**, for handlers with the property `P`: all its views have such handlers and the texts of its
editor have no line end, an editor of one line is there only while a text field has the keyboard, and each view is plain. -/
structure State.Ready (P : Handlers μ → Prop) (s : State μ lim α) : Prop where
  every : s.Every P
  seated : s.Seated
  plain : s.Plain

/-- A new view has handlers with the property, and is plain. -/
def Call.Fits (P : Handlers μ → Prop) : Call μ lim → Prop
  | .present _ tree _ => tree.Every P ∧ tree.Plain
  | _ => True

variable {r : μ → μ → Prop} {cfg : Config μ lim α} {s t : State μ lim α}

theorem State.Alike.arm (same : s.Alike t) (pending : DragDrop.State lim) : (s.arm pending).Alike (t.arm pending) := by
  have contest : (if pending.isSome then none else s.contest).map (fun h => {h with recipient := h.recipient.veil}) =
      (if pending.isSome then none else t.contest).map fun h => {h with recipient := h.recipient.veil} := by
    split
    · rfl
    · exact same.contest
  exact {same with
    contest := contest
    rest := congrArg (fun u : State μ lim α => {u with
      transfer := pending <|> u.transfer
      dragClaim := pending.map DragDrop.Pending.source <|> u.dragClaim
      barDrag := if pending.isSome then none else u.barDrag}) same.rest}

/-- **One call of the router.** -/
theorem call_alike [Unicode.LineEndsAlone] (refl : ∀ m, r m m) (blind : cfg.Blind) (unread : cfg.Unread)
    (focus : cfg.FocusBlind) (deaf : cfg.Deaf) (same : s.Alike t) (left : s.Ready (Speaks lim r))
    (right : t.Every (Speaks lim r)) {a b : Call μ lim} (calls : CallAlike cfg s t a b) :
    (call cfg s a).Alike r (call cfg t b) := by
  cases calls with
  | batch now events => exact batch_alike refl blind unread deaf same left.every right left.seated left.plain now events
  | lost now => exact cancelPointer_alike refl blind unread same now
  | pasted ticket paste => exact pasted_alike refl blind same left.every right paste
  | clock now => exact clock_alike refl unread blind.tells same now
  | present now trees fresh keeps => exact present_alike refl blind unread focus same now trees fresh keeps
  | refused now k =>
    have both := cutTarget_alike same k
    unfold call
    dsimp only
    split <;> rename_i x <;> split <;> rename_i y
    · exact refusedCut_alike refl cfg same now k x y
    · rw [x,y] at both; cases both
    · rw [x,y] at both; cases both
    · exact .quiet same
  | focus id => exact requestFocus_alike cfg same id
  | drag pending => exact .quiet (same.arm pending)
  | rescale ratio => exact rescale_alike refl unread blind.tells same ratio
  | close => exact close_alike refl unread blind.tells same

/-- **After a call the route is ready for the next one.** -/
theorem call_ready [Unicode.LineEndsAlone] {P : Handlers μ → Prop} (ready : s.Ready P) (a : Call μ lim) (fits : a.Fits P) :
    (call cfg s a).state.Ready P := by
  have given := gives_any cfg
  have gives (h : Handlers μ) (_ : P h) := handlers_any h
  have shown {u : State μ lim α} (same : u.root = s.root) : u.Plain := fun root at_ => ready.plain root (same ▸ at_)
  cases a with
  | batch now raw => exact ⟨(batch_says given gives ready.every now raw).1,batch_seated cfg s now raw ready.seated,
      shown (batch_shows cfg s now raw).1⟩
  | lost now => exact ⟨(cancelPointer_says given gives ready.every now).1,cancelPointer_seated cfg s now ready.seated,
      shown (cancelPointer_shows cfg s now).1⟩
  | pasted ticket text => exact ⟨(pasted_says given gives ready.every ticket text).1,
      pasted_seated cfg s ticket text ready.seated,shown (pasted_shows cfg s ticket text).1.1⟩
  | clock now => exact ⟨(clock_says given gives ready.every now).1,clock_seated cfg s now ready.seated,
      shown (clock_shows cfg s now).1.1⟩
  | present now tree fresh =>
    refine ⟨(present_says given gives ready.every now fits.1).1,present_seated cfg s now tree,fun root at_ => ?_⟩
    have : (Route.present cfg s now tree fresh).state.root = some tree := (present_anchored cfg s now tree).1
    cases this.symm.trans at_
    exact fits.2
  | refused now k =>
    unfold call
    dsimp only
    split
    · rename_i f hit
      exact ⟨(refusedCut_says given ready.every now k f hit).1,ready.seated,shown rfl⟩
    · exact ready
  | focus id => exact ⟨(requestFocus_says (cfg := cfg) (Q := fun _ => True) ready.every id).1,requestFocus_seated cfg s id,
      shown (requestFocus_root cfg s id)⟩
  | drag pending => exact ⟨ready.every.arm pending,ready.seated,shown rfl⟩
  | rescale ratio => exact ⟨(rescale_says given gives ready.every ratio).1,rescale_seated cfg s ratio ready.seated,
      shown (rescale_shows cfg s ratio).1⟩
  | close => exact ⟨(close_says given gives ready.every).1,close_seated cfg s,fun root at_ => by cases at_⟩

end LeanGtk.Route
