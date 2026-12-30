import LeanGtk.App.LoginOrigin
import LeanGtk.App.LoginRoute.Paste
import LeanGtk.App.LoginRoute.Text
import LeanGtk.App.LoginRoute.Focus
import LeanGtk.App.LoginRoute.Keys
import LeanGtk.App.LoginRoute.Time
import LeanGtk.App.LoginRoute.Present
import LeanGtk.App.LoginRoute.Pointer
import LeanGtk.App.LoginRoute.Batch
import LeanGtk.App.LoginRoute.Whole
import LeanGtk.App.LoginRoute.Dispatch
import LeanGtk.App.LoginRoute.End

/-! # The router in two runs of the sign-in program (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.route)

The lemmas about the router are in `App/LoginRoute/`, one file for each class of events, and are about any program. Here
the sign-in program gives them what they ask for. No running code uses this module. -/

namespace LeanGtk.Route

variable {lim : Limits}

/-- The settings of the sign-in program are blind. -/
theorem _root_.LeanGtk.Login.Quiet.blind {cfg : Host.Config Login.Msg lim} (quiet : Login.Quiet lim cfg)
    (subs : List (Sub Login.Msg)) : (Host.routing cfg subs).Blind where
  handler := quiet.handler
  keyReply := quiet.keyReply
  clear root id := by
    rw [LaidOut.veil_cover]
    exact SecureAction.clear_cover _ root id
  accept := quiet.accept

/-- They decide about the pointer without a look at the password, and so does the monitor of protected actions. -/
theorem _root_.LeanGtk.Login.Quiet.unread {cfg : Host.Config Login.Msg lim} (quiet : Login.Quiet lim cfg)
    (subs : List (Sub Login.Msg)) : (Host.routing cfg subs).Unread where
  handler id sig v := by
    change cfg.routing.handler _ _ _ = cfg.routing.handler _ _ _
    rw [quiet.handler,LaidOut.veil_cover]
    exact EventDispatch.controls_cover _ id sig v
  accept := quiet.accept
  recognizers := quiet.recognizers
  onGesture := quiet.onGesture
  observe gate c d now p same := by
    have root := same.root
    rw [LaidOut.veil_cover,LaidOut.veil_cover] at root
    change SecureAction.observe gate c now p = SecureAction.observe gate d now p
    unfold SecureAction.observe
    rw [SecureAction.candidate_same root same.session (same.left.trans same.right.symm) (fun v => by
      rw [same.right,← Retained.veil_cover]
      exact quiet.accept v) p]
  permit gate c d now u v p same views := by
    have root := same.root
    rw [LaidOut.veil_cover,LaidOut.veil_cover] at root
    rw [HitTarget.veil_cover,HitTarget.veil_cover] at views
    exact SecureAction.permit_same root same.session (same.left.trans same.right.symm) (fun v => by
      rw [same.right,← Retained.veil_cover]
      exact quiet.accept v) gate now p views

/-- They say which view may have the keyboard without a look at the password. -/
theorem _root_.LeanGtk.Login.Quiet.focusBlind {cfg : Host.Config Login.Msg lim} (quiet : Login.Quiet lim cfg)
    (subs : List (Sub Login.Msg)) : (Host.routing cfg subs).FocusBlind := quiet.focusable

/-- **Nothing hears a key that types**: the settings have no shortcut on one, and the program listens to nothing. -/
theorem _root_.LeanGtk.Login.Quiet.deaf {cfg : Host.Config Login.Msg lim} (quiet : Login.Quiet lim cfg) :
    (Host.routing cfg []).Deaf where
  subscriptions e token := by unfold subscribed; split <;> rfl
  chords b mem k typed eq := by
    refine quiet.chords b mem ?_
    simp only [types,Bool.and_eq_true,Bool.not_eq_true'] at typed
    obtain ⟨⟨⟨control,alt⟩,noMeta⟩,char⟩ := typed
    generalize b.chord = chord at eq
    obtain ⟨key,shift,c,a,m⟩ := chord
    unfold Login.Typing
    cases key <;> cases l : k.logical <;>
      simp_all [Shortcut.Chord.ofKey,Shortcut.Chord.normalized]

/-- **In every run each view edits one text at most, and a text field has no handler for taps.** -/
theorem _root_.LeanGtk.Login.plain {account : String} {check : String → Login.Outcome}
    {profile : Option Windows.Restricted.Profile} {cfg : Runtime.Config Login.Msg lim} {serialize : Bool}
    {m : Login.Machine lim} {entries : List (Windows.History.Entry Login.Model Login.Msg Empty Unit lim)}
    (run : Windows.History.Run profile (Login.program account check) cfg .ordinary serialize m entries)
    {o : WindowRoster.Owner} {w : Windows.WindowState Login.Msg lim} (here : m.state.windows[o]? = some w) :
    w.host.route.Plain := fun _ root t mem => t.nature_of_mem (Login.simple_run run here root) mem

/-- **In every run the view with the keyboard edits one text, and the password field has no handler for taps.** -/
theorem _root_.LeanGtk.Login.fielded [Unicode.LineEndsAlone] {account : String} {check : String → Login.Outcome}
    {profile : Option Windows.Restricted.Profile} {cfg : Runtime.Config Login.Msg lim} {serialize : Bool}
    {m : Login.Machine lim} {entries : List (Windows.History.Entry Login.Model Login.Msg Empty Unit lim)}
    (run : Windows.History.Run profile (Login.program account check) cfg .ordinary serialize m entries)
    {o : WindowRoster.Owner} {w : Windows.WindowState Login.Msg lim} (here : m.state.windows[o]? = some w) :
    w.host.route.Fielded := (Login.plain run here).fielded (run.seated here)

/-- **What the password field says depends on the number of characters alone**, and no other view takes text. -/
theorem _root_.LeanGtk.Login.Held.speaks [Unicode.LineEndsAlone] {k : Nat} {o : WindowRoster.Owner} {h : Handlers Login.Msg}
    (held : Login.Held k o h) : Speaks lim (Login.Msg.Alike lim) h := by
  rcases held with ⟨_,none,_⟩ | ⟨_,field,s,_,rfl⟩
  · intro f has
    rw [none] at has
    cases has
  · intro f has x y n left right
    cases has
    have line (x : String) : Field.singleLine (Field.singleLine x) = Field.singleLine x := (Lined.of_singleLine x).singleLine
    have bullets {x : String} (one : opened lim x = some n) : (Grapheme.clusters (Field.singleLine x)).size = n := by
      unfold opened at one
      cases made : TextBuffer.ofString lim (Field.singleLine x) with
      | error e => rw [made] at one; cases one
      | ok b =>
        rw [made] at one
        cases one
        change _ = b.clusters.size
        rw [b.segmented,TextBuffer.ofString_text made]
    refine .typed field ?_
    unfold Login.Secret.Alike Login.Secret.shown
    rw [Node.veil_cover,Node.veil_cover]
    refine Login.secure_alike (veiled lim) "" ⟨Field.singleLine x,fun _ => ()⟩ ⟨Field.singleLine y,fun _ => ()⟩ rfl ?_ ?_
    · simp only [A11y.masked,bullets left,bullets right]
    · simp only [veiled,opened,line]
      change (match opened lim x with | some n => _ | none => _) = match opened lim y with | some n => _ | none => _
      rw [left,right]

end LeanGtk.Route
