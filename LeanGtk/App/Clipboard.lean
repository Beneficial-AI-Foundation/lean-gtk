import LeanGtk.App.Commands
import LeanGtk.Text.Unicode.Utf8

/-! # Clipboard text and guarded runtime requests (Plan.md §4.10 B-7, §4.11 C-1, §5.7)

A host can pass only a checked payload to a paste continuation. The write
boundary rechecks the token against the live ledger even if the command was
accepted before a delay. Only the explicit command selects the clipboard.
-/

namespace LeanGtk.Clipboard

/-- The conventional clipboard and the independent primary selection. -/
inductive Channel where
  | clipboard | primary
  deriving DecidableEq, Repr

/-- Exact peer bytes. A malformed encoding never turns into replacement text. -/
structure Payload (lim : Limits) where
  bytes : ByteArray
  bounded : bytes.size ≤ lim.clipboard
  valid : Utf8.validate bytes = true

variable {lim : Limits} {μ ε : Type}

/-- Validate after reassembling the entire bounded selection. A scalar
may cross several incremental property boundaries. -/
def decode (lim : Limits) (bytes : ByteArray) : Result (Payload lim) :=
  if h : bytes.size ≤ lim.clipboard then
    if v : Utf8.validate bytes then .ok ⟨bytes,h,v⟩
    else .error (.malformed "clipboard" 0 "invalid UTF-8")
  else .error (.limitExceeded .clipboard bytes.size lim.clipboard)

/-- The only text passed to the application callback. -/
def Payload.text (p : Payload lim) : String := Utf8.decode p.bytes

/-- The accepted text re-encodes to exactly the original bytes. -/
theorem Payload.exact (p : Payload lim) : Utf8.encode p.text = p.bytes :=
  (Utf8.validate_iff p.bytes).mp p.valid

/-- Successful decoding keeps every byte of the supplied buffer. -/
theorem decode_bytes (bytes : ByteArray) (p : Payload lim) (h : decode lim bytes = .ok p) :
    p.bytes = bytes := by
  unfold decode at h
  split at h <;> try contradiction
  split at h <;> cases h
  rfl

/-- Check authorization at handoff and refuse oversize text before encoding. -/
def write (lim : Limits) (state : Activation.State) (act : UserActivation) (text : String) :
    Result (Payload lim) := do
  if !state.accepts lim act then throw Cmd.denied
  lim.check .clipboard text.utf8ByteSize
  decode lim (Utf8.encode text)

/-- An approved copy has a current token and retains exactly the requested text. -/
theorem write_ok (state : Activation.State) (act : UserActivation) (text : String)
    (p : Payload lim) (ok : write lim state act text = .ok p) :
    state.accepts lim act = true ∧ p.text = text := by
  simp only [write,bind,Except.bind] at ok
  split at ok
  · contradiction
  next authorized =>
    split at ok
    · contradiction
    · have bytes := decode_bytes _ _ ok
      exact ⟨by simpa using authorized,by rw [Payload.text,bytes,Utf8.decode_encode]⟩

/-- Why nothing was pasted into a text field, although the user asked for it. It is one reason for every
failure of the read: no text, too much of it, a text that is no UTF-8 or came too late. The reason of the
read itself can have the size of the text, and with the number of characters that is something about a
password. -/
def noText : Error := .unsupported "a paste without text on the clipboard, or with too much of it"

/-- The reason that is reported when the read for this request failed for the reason `why`. -/
def told (r : Commands.Request μ ε) (why : Error) : Error := if r.ticket?.isSome then noText else why

/-- A read or a write of the program is told what went wrong. -/
theorem told_program {r : Commands.Request μ ε} (own : r.ticket? = none) (why : Error) : told r why = why := by
  simp [told,own]

/-- For a text field the reason is always the same. -/
theorem told_field {r : Commands.Request μ ε} {ticket : Nat} (field : r.ticket? = some ticket) (why : Error) :
    told r why = noText := by
  simp [told,field]

/-- A copy, a continuation accepting validated selection text, or a read for a text field. The text of
the last one goes back to the field with its ticket (`HostInput.pasted`), never to the program. -/
inductive Request (μ : Type) (lim : Limits) where
  | copy (p : Payload lim)
  | paste (deliver : Payload lim → μ)
  | fieldPaste (ticket : Nat)

/-- Project only clipboard decisions from the ordered runtime command stream. -/
def request (lim : Limits) (state : Activation.State) :
    Commands.Request μ ε → Result (Option (Request μ lim))
  | .privileged act (.clipboardWrite s) => do return some (.copy (← write lim state act s))
  | .clipboardRead k => .ok (some (.paste (fun p => k p.text)))
  | .fieldPaste ticket => .ok (some (.fieldPaste ticket))
  | _ => .ok none

/-- Identify producer commands that need the single native clipboard slot. -/
def command : Cmd μ ε → Bool
  | .clipboardWrite .. | .clipboardRead .. => true
  | _ => false

/-- Only accepted requests occupy a slot. Refusals stay in the transcript. -/
def accepted : Commands.Request μ ε → Bool
  | .privileged _ (.clipboardWrite _) | .clipboardRead _ | .fieldPaste _ => true
  | _ => false

end LeanGtk.Clipboard
