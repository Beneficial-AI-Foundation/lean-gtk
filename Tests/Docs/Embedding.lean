import LeanGtk.App.Clipboard
-- doc: dispatch
import LeanGtk.App.Embed

open LeanGtk

/-- Send an application effect to the monitor and everything else to the desktop. -/
def dispatch {M : Type → Type} {Msg Fx : Type}
    (submit : EffectId → Fx → M Unit)
    (desktop : Embed.Op Msg Fx → M Unit)
    (op : Embed.Op Msg Fx) : M Unit :=
  match op with
  | .app id fx => submit id fx
  | other => desktop other
-- doc: end

/-! # Examples of the embedding guide (Plan.md §4.11 C-0, §9)

`docs/embedding.md` prints the parts between the marks. Suite `app.embed` compares the two and uses
`clipboardAnswer`. -/

-- doc: paste
/-- The answer to an operation that reads the clipboard. `none` if the operation reads nothing, or
if the bytes are no valid UTF-8 or longer than `lim.clipboard`. -/
def clipboardAnswer {Msg Fx Reply : Type} (lim : Limits) (bytes : ByteArray)
    (op : Embed.Op Msg Fx) : Option (Embed.Input Msg Reply) :=
  match op, Clipboard.decode lim bytes with
  | .clipboardRead reply, .ok payload => some (.clipboardReply (reply payload.text))
  | .fieldPaste ticket, .ok payload => some (.pasteReply ticket payload.text)
  | _, _ => none
-- doc: end
