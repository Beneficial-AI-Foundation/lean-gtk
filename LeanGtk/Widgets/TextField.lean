import LeanGtk.Event.TextInput
import LeanGtk.Tree.Field
import LeanGtk.View.Primitives

/-! # Plain single-line editing and clipboard hooks (Plan.md §4.4 T-3, §4.11 C-1, §5.5)

The primitive TextField is the retained control. These functions expose its editor
to applications implementing explicit copy, cut and paste actions. Hooks produce
requests only. App.Field supplies the standard command constructors.
-/

namespace LeanGtk.TextField

variable {μ cmd : Type} {lim : Limits}

/-- Normalize the initial value and every emitted replacement, including
programmatic changes delivered via the retained change handler. -/
def singleLine (label : String) (text : Binding String μ) : View μ :=
  TextField (Field.singleLine label)
    ⟨Field.singleLine text.get, fun s => text.set (Field.singleLine s)⟩

/-- The handler sends the new value through the original binding. -/
theorem singleLine_change (label : String) (text : Binding String μ) :
    (singleLine label text).one.handlers.onChange =
      some (fun s => text.set (Field.singleLine s)) := rfl

/-- The three explicit clipboard actions of a plain editable field. -/
inductive Action where
  | copy | cut | paste
  deriving DecidableEq, Repr

/-- Recognize the primary-modifier shortcuts. Copy and cut need a press of their own, because a repeat of a held key is
no user action (`Activation.genuine`). A paste only reads, so a held key pastes again. -/
def shortcut (k : KeyEvent) : Option Action := do
  let m := k.modifiers
  guard (k.down && !m.alt && !m.shift && (m.control || m.meta))
  let .character c := k.logical | none
  match c.toLower with
  | 'c' => if k.repeat then none else some .copy
  | 'x' => if k.repeat then none else some .cut
  | 'v' => some .paste
  | _ => none

/-- A collapsed selection leaves the clipboard untouched. -/
def copy (input : TextInput lim) (write : String → cmd) : Option cmd :=
  let b := input.buffer
  if input.secret || b.anchor == b.caret then none else some (write b.selected)

/-- Prepare the write and a proposed edited state together. The caller should
accept the edit only on a successful write to avoid losing text on refusal. -/
def cut (input : TextInput lim) (write : String → cmd) :
    Result (Option (cmd × TextInput lim)) := do
  let some request := copy input write | return none
  return some (request, ← input.edit (.insert ""))

/-- Normalize a clipboard response before it reaches the application.
The reply should identify the editor lifetime to guard against stale results. -/
def paste (read : (String → μ) → cmd) (reply : String → μ) : cmd :=
  read (fun text => reply (Field.singleLine text))

/-- Apply the response to the current selection, respecting buffer and undo
limits. Using a fresh editor here prevents a delayed reply restoring old text. -/
def insert (input : TextInput lim) (text : String) : Result (TextInput lim) :=
  input.edit (.insert (Field.singleLine text))

/-- Any successful paste performs exactly one grapheme-aligned splice. -/
theorem insert_text {input out : TextInput lim} {text : String}
    (h : insert input text = .ok out) :
    out.buffer.text = input.buffer.slice 0 input.buffer.start ++ Field.singleLine text ++
      input.buffer.slice input.buffer.stop input.buffer.length :=
  TextInput.commit_text (text := Field.singleLine text) h

/-- No clipboard request can be built from a protected editor. -/
theorem copy_secret (input : TextInput lim) (write : String → cmd)
    (h : input.secret = true) : copy input write = none := by
  simp [copy,h]

/-- A cut neither writes the secret nor proposes a deletion. -/
theorem cut_secret (input : TextInput lim) (write : String → cmd)
    (h : input.secret = true) : cut input write = .ok none := by
  simp [cut,copy_secret input write h]; rfl

/-- No command is issued for a zero-width selection. -/
theorem copy_empty (input : TextInput lim) (write : String → cmd)
    (h : input.buffer.anchor = input.buffer.caret) : copy input write = none := by
  simp [copy,h]

end LeanGtk.TextField
