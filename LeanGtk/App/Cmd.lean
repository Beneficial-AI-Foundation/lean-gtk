import LeanGtk.App.Activation
import LeanGtk.Tree.Node

/-! # Closed application commands and their activation gate (Plan.md §3.3, §4.11 C-1, C-2, §5.7)

Commands carry requests, never access to the driver. Execute the gate when the
request reaches the runtime, including when a timer or task delayed it. The
history below allows arbitrary commands at any time, independently of any update.
-/

namespace LeanGtk

/-- A host-assigned reference for routing the response to an application effect. -/
abbrev EffectId := Nat

/-- A runtime reference for a background computation. -/
abbrev TaskId := Nat

/-- A pure deferred computation whose result is a message. -/
structure Task (μ : Type) where
  /-- The computation. The native drivers run it on another thread, so it does not block the
  window. -/
  run : Unit → μ

/-- Requested file dialog operation. No path grants are implied by this request. -/
inductive DialogMode where
  /-- Choose one existing file. -/
  | openFile
  /-- Choose a name for a file to write. -/
  | saveFile
  /-- Choose a folder. -/
  | directory
  deriving DecidableEq, Repr

/-- A dialog request with an application reference for routing later responses. -/
structure DialogRequest where
  /-- A number chosen by the application. The answer carries the whole request, so it tells dialogs
  apart. -/
  id : Nat
  /-- What the user is asked to choose. -/
  mode : DialogMode
  /-- The heading. `FileChooser.State.view` replaces a blank title by a standard one for the
  mode. -/
  title : String := ""
  /-- The types of files to offer, as file name extensions without the dot: `["png","jpg","jpeg"]`.
  Empty offers every file. At most 16, each of 1 to 16 ASCII letters or digits; a request with any other
  list is refused and counted, and no dialog opens (`checkTypes`). Upper and lower case are the same, and
  a type may be there twice. Only the part after the last dot counts, so `tar.gz` cannot be asked for: use
  `gz`. List every spelling, because a file with an extension that is not in the list is not granted, also
  where the system thinks that `jpeg` and `jpg` are one type. A dialog for a folder ignores the list.

  The panel of macOS, the dialog of Windows and `FileChooser` offer these types and grant no others. In the
  dialog of Windows the user can still type another name; the answer is then `.failed`. The name says nothing
  about the content, so check what you read. -/
  types : List String := []
  deriving DecidableEq, Repr

namespace DialogRequest

/-- Whether this can be asked for as a type of file: 1 to 16 ASCII letters or digits. -/
def fileType (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ 16 && s.all Char.isAlphanum

/-- Whether the list of types can be used: at most 16, and each is a `fileType`. -/
def validTypes (d : DialogRequest) : Bool := d.types.length ≤ 16 && d.types.all fileType

/-- Refuse a request whose list of types cannot be used. -/
def checkTypes (d : DialogRequest) : Result Unit :=
  if d.validTypes then .ok () else .error (.invalidArgument "file types of a dialog")

/-- Whether the request offers a file with this name or path: it ends with a dot and one of the types, in
upper or lower case. Everything is offered without types and in a dialog for a folder. -/
def allows (d : DialogRequest) (name : String) : Bool :=
  d.mode == .directory || d.types.isEmpty ||
    d.types.any fun t => name.toLower.endsWith ("." ++ t.toLower)

/-- What `allows` promises about a name, if there are types and files are asked for. -/
theorem allows_extension (d : DialogRequest) (name : String) (h : d.allows name = true)
    (mode : d.mode ≠ .directory) (types : d.types ≠ []) :
    ∃ t ∈ d.types, ∃ stem, name.toLower = stem ++ "." ++ t.toLower := by
  simp only [allows,Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff,mode,types,false_or,List.any_eq_true] at h
  obtain ⟨t,mem,suffix⟩ := h
  obtain ⟨stem,eq⟩ := String.Slice.endsWith_string_iff.mp
    ((String.endsWith_eq_endsWith_toSlice ..).symm.trans suffix)
  rw [String.copy_toSlice] at eq
  exact ⟨t,mem,String.ofList stem,by
    apply String.toList_inj.mp
    simp [← eq]⟩

end DialogRequest

/-- Requested urgency for a plain-text desktop notification. -/
inductive NotificationPriority where
  /-- Sent to the desktop as `low`. -/
  | low
  /-- Sent as `normal`, the default of a request. -/
  | normal
  /-- Sent as `high`. -/
  | high
  /-- Sent as `urgent`. -/
  | urgent
  deriving DecidableEq, Repr

/-- Add or replace a notification by its application-local identifier.
The portal validates all text before constructing a desktop request. -/
structure NotificationRequest where
  /-- Name within the application, 1 to 255 bytes without control characters. A second request with
  the same name replaces the first notification. -/
  id : String
  /-- One line of 1 to 1024 bytes, without control characters. -/
  title : String
  /-- Plain text of at most 16 KiB. Line feeds and tabs are allowed. No markup. -/
  body : String := ""
  /-- How urgent the desktop should consider it. -/
  priority : NotificationPriority := .normal
  deriving DecidableEq, Repr

/-- The closed set of requests that require user activation. -/
inductive Privileged where
  | clipboardWrite (text : String)
  | openURI (uri : String)
  | notify (request : NotificationRequest)
  | removeNotification (id : String)
  | openDialog (request : DialogRequest)
  | startDrag (text : String)
  deriving DecidableEq, Repr

/-- Toolkit operations which do not consume a user activation. -/
inductive Builtin (μ : Type) where
  | task (job : Task μ)
  | after (delay : Duration) (message : μ)
  | clipboardRead (reply : String → μ)
  | focus (id : NodeId)
  /-- Position an installed viewport in logical units. Omit animation to jump.
  Resolution uses the currently presented lifetime. A request before first
  layout, including in the initial command list, reports a missing owner. -/
  | scrollTo (id : NodeId) (offset : Len) (animation : Option Animation := none)
  | announce (text : String)
  | closeWindow
  | quit

/-- App effects, ordinary commands and guarded requests have disjoint destinations. -/
inductive Dispatch (μ ε : Type) where
  | app (effect : ε)
  | builtin (op : Builtin μ)
  | privileged (token : UserActivation) (op : Privileged)

/-- Application requests. Only the host can interpret a value of type ε.
A command that is refused, or that a native driver cannot carry out, has no effect and does not end
the program. The program gets no message about it. The drivers count such commands in the `refused`
field of their statistics. -/
inductive Cmd (μ ε : Type) where
  /-- Give an application-defined effect to the host. Its reply comes back through
  `Program.onEffect`. -/
  | app (effect : ε)
  /-- Run a pure computation in the background and send its result as a message. After the window is
  closed the message no longer arrives, but the computation goes on, because nothing can stop it. A
  `main` that returns waits for it. One that ends with `IO.Process.exit` does not. -/
  | task (job : Task μ)
  /-- Send a message once, `delay` nanoseconds from now. -/
  | after (delay : Duration) (message : μ)
  /-- Put text on the clipboard. Needs a recent user action. -/
  | clipboardWrite (act : UserActivation) (text : String)
  /-- Read text from the clipboard and send it as a message. A read that fails sends nothing. -/
  | clipboardRead (reply : String → μ)
  /-- Ask the desktop to open an address. Needs a recent user action. On X11 only
  `Driver.runWithPortals` carries it out. -/
  | openURI (act : UserActivation) (uri : String)
  /-- Show or replace a desktop notification. Needs a recent user action. On X11 only
  `Driver.runWithPortals` carries it out. -/
  | notify (act : UserActivation) (request : NotificationRequest)
  /-- Withdraw a notification by its `NotificationRequest.id`. Needs a recent user action, and the
  same driver as `notify`. -/
  | removeNotification (act : UserActivation) (id : String)
  /-- Ask the host for a file dialog. Needs a recent user action. The macOS driver shows one if its
  service configuration has a `panel` handler, and the Windows driver if its configuration has a
  `dialog` handler. On X11, `Driver.runWithPortals` shows the one of the desktop portal. The other drivers
  show none and count the command as refused. A request whose `types` cannot be used is refused. -/
  | openDialog (act : UserActivation) (request : DialogRequest)
  /-- Start to drag text. Needs a recent user action and a primary button that is still held. -/
  | startDrag (act : UserActivation) (text : String)
  /-- Move the keyboard focus to a node. If that node cannot take the focus, nothing changes. -/
  | focus (id : NodeId)
  /-- Position an installed viewport in logical units. Omit animation to jump. -/
  | scrollTo (id : NodeId) (offset : Len) (animation : Option Animation := none)
  /-- Text for a screen reader. An embedding host receives it as `Embed.Op.announce`; no native
  driver passes it on yet. -/
  | announce (text : String)
  /-- Close the window whose message issued the command. Other windows stay open. -/
  | closeWindow
  /-- Close all windows and end the application. -/
  | quit

variable {μ ε : Type}

namespace Cmd

/-- Refusal is an explicit value and produces no dispatch. -/
def denied : Error := .invalidArgument "unknown or expired user activation"

/-- Resolve a command against the runtime's current records. No app-defined
effect is inspected or interpreted here. -/
def execute (lim : Limits) (s : Activation.State) (cmd : Cmd μ ε) :
    Result (Dispatch μ ε) :=
  let gate := fun token op =>
    if s.accepts lim token then Except.ok (Dispatch.privileged token op) else Except.error denied
  match cmd with
  | .app e => .ok (.app e)
  | .task t => .ok (.builtin (.task t))
  | .after d msg => .ok (.builtin (.after d msg))
  | .clipboardWrite token text => gate token (.clipboardWrite text)
  | .clipboardRead k => .ok (.builtin (.clipboardRead k))
  | .openURI token uri => gate token (.openURI uri)
  | .notify token req => gate token (.notify req)
  | .removeNotification token id => gate token (.removeNotification id)
  | .openDialog token req => gate token (.openDialog req)
  | .startDrag token text => gate token (.startDrag text)
  | .focus id => .ok (.builtin (.focus id))
  | .scrollTo id x a => .ok (.builtin (.scrollTo id x a))
  | .announce text => .ok (.builtin (.announce text))
  | .closeWindow => .ok (.builtin .closeWindow)
  | .quit => .ok (.builtin .quit)

/-- Build any protected command from its payload. -/
def guarded (token : UserActivation) : Privileged → Cmd μ ε
  | .clipboardWrite text => .clipboardWrite token text
  | .openURI uri => .openURI token uri
  | .notify req => .notify token req
  | .removeNotification id => .removeNotification token id
  | .openDialog req => .openDialog token req
  | .startDrag text => .startDrag token text

/-- What a command must satisfy besides its activation: a dialog needs a list of types that can be used.
The runtime checks it before a host sees the request, on every system. -/
def check : Cmd μ ε → Result Unit
  | .openDialog _ request => request.checkTypes
  | _ => .ok ()

/-- Only the file types of a dialog can be refused here, and the reason is not a limit. -/
theorem check_error {cmd : Cmd μ ε} {e : Error} (h : cmd.check = .error e) :
    e = .invalidArgument "file types of a dialog" ∧
      ∃ token d, cmd = .openDialog token d ∧ d.validTypes = false := by
  cases cmd <;> simp only [check,DialogRequest.checkTypes] at h <;> try contradiction
  split at h <;> cases h
  exact ⟨rfl,_,_,rfl,by simp_all⟩

/-- A dialog that passes has a list of types that can be used. -/
theorem check_dialog {token : UserActivation} {d : DialogRequest}
    (h : (.openDialog token d : Cmd μ ε).check = .ok ()) : d.validTypes = true := by
  simp only [check,DialogRequest.checkTypes] at h
  split at h <;> first | assumption | contradiction

/-- All protected requests use the same execution-time gate, preserving the exact payload. -/
theorem execute_guarded (lim : Limits) (s : Activation.State)
    (token : UserActivation) (op : Privileged) :
    execute lim s (guarded token op : Cmd μ ε) =
      if s.accepts lim token then .ok (.privileged token op) else .error denied := by
  cases op <;> rfl

/-- Every successful privileged dispatch passed the runtime's check. -/
theorem execute_checked (lim : Limits) (s : Activation.State) (cmd : Cmd μ ε)
    (token : UserActivation) (op : Privileged)
    (h : execute lim s cmd = .ok (.privileged token op)) :
    cmd = guarded token op ∧ s.accepts lim token = true := by
  cases cmd <;> simp [execute] at h
  all_goals split at h <;> first | contradiction | cases h; exact ⟨rfl, by assumption⟩

/-- A host effect is dispatched exactly when the app requested this same effect. -/
theorem execute_app (lim : Limits) (s : Activation.State) (cmd : Cmd μ ε) (e : ε) :
    execute lim s cmd = .ok (.app e) ↔ cmd = .app e := by
  cases cmd <;> simp [execute] <;> split <;> simp

end Cmd

namespace Activation

/-- Events and clock samples are external inputs. Commands can contain arbitrary
values supplied by the application but cannot advance time or mint records. -/
inductive Action (μ ε : Type) where
  | clock (time : Instant)
  | input (event : Event)
  | command (cmd : Cmd μ ε)

/-- State projection of a runtime trace. Checking a command leaves the ledger intact. -/
def advance (lim : Limits) (s : State) : Action μ ε → State
  | .clock time => s.tick lim time
  | .input event => (s.observe event).1
  | .command _ => s

/-- Runtime authorization state just before executing the next command. -/
def replay (lim : Limits) (history : List (Action μ ε)) : State :=
  history.foldl (advance lim) State.initial

/-- Every transition preserves or advances the clock, even on regressive host input. -/
theorem now_mono (lim : Limits) (s : State) (a : Action μ ε) :
    s.now ≤ (advance lim s a).now := by
  cases a with
  | clock time => exact Nat.le_max_left _ _
  | command _ => exact Nat.le_refl _
  | input e =>
    simp only [advance, State.observe]
    split <;> exact Nat.le_refl _

/-- A past clock sample cannot be undone by any later input or app command. -/
theorem clock_le (lim : Limits) (history : List (Action μ ε)) (time : Instant)
    (h : .clock time ∈ history) : time ≤ (replay lim history).now := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem h
  clear h
  simp only [replay, List.foldl_append, List.foldl_cons]
  have aux (s : State) (hs : time ≤ s.now) :
      time ≤ (post.foldl (advance lim) s).now := by
    induction post generalizing s with
    | nil => exact hs
    | cons a rest ih => exact ih _ (Nat.le_trans hs (now_mono lim s a))
  exact aux _ (Nat.le_max_right _ _)

/-- A matching mint in the strict past of the command, in the same runtime. -/
def Issued (lim : Limits) (history : List (Action μ ε)) (token : UserActivation)
    (time : Instant) : Prop :=
  ∃ pre event post, history = pre ++ .input event :: post ∧
    genuine event = true ∧ ((replay lim pre).observe event).2 = some token ∧
    (replay lim pre).now = time

private theorem Issued.snoc {lim : Limits} {history : List (Action μ ε)}
    {token : UserActivation} {time : Instant} (h : Issued lim history token time)
    (a : Action μ ε) : Issued lim (history ++ [a]) token time := by
  obtain ⟨pre,e,post,rfl,h⟩ := h
  exact ⟨pre,e,post ++ [a], by simp,h⟩

/-- Every surviving record can be traced back to a specific earlier input event. -/
theorem recorded_issued (lim : Limits) (history : List (Action μ ε))
    (token : UserActivation) (time : Instant)
    (h : (replay lim history).Recorded token time) : Issued lim history token time := by
  suffices aux : ∀ rev : List (Action μ ε), (replay lim rev.reverse).Recorded token time →
      Issued lim rev.reverse token time by
    simpa using aux history.reverse (by simpa using h)
  intro rev
  induction rev with
  | nil => exact fun hh => absurd hh (State.initial_empty token time)
  | cons a rev ih =>
    rw [List.reverse_cons]
    intro hr
    have hstep : (advance lim (replay lim rev.reverse) a).Recorded token time := by
      simpa only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil] using hr
    cases a with
    | clock t => exact (ih (State.tick_recorded _ lim t hstep)).snoc _
    | command cmd => exact (ih hstep).snoc _
    | input event =>
      rcases State.observe_recorded _ event hstep with old | ⟨hg,hm,ht⟩
      · exact (ih old).snoc _
      · exact ⟨rev.reverse,event,[],rfl,hg,hm,ht.symm⟩

/-- C-1 over arbitrary histories. Even a fabricated or replayed identifier can only
succeed if there was a matching gesture in this trace within the allowed interval. -/
theorem dispatch_recent (lim : Limits) (history : List (Action μ ε)) (cmd : Cmd μ ε)
    (token : UserActivation) (op : Privileged)
    (h : cmd.execute lim (replay lim history) = .ok (.privileged token op)) :
    ∃ time, Issued lim history token time ∧ time ≤ (replay lim history).now ∧
      (replay lim history).now ≤ time + lim.activationWindow := by
  obtain ⟨time,hr,hage⟩ := (State.accepts_iff _ _ _).mp
    (Cmd.execute_checked lim _ cmd token op h).2
  exact ⟨time, recorded_issued lim history token time hr, hage⟩

end Activation
end LeanGtk
