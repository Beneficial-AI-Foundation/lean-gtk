import LeanGtk.App.Embed

/-! # Paste into a text field of an embedded window (Plan.md §4.6 H-10, §4.11 C-0, C-1; docs/requests-plan-2.md §4.3)

What the key does in the field, and what the field does with the answer, is in
`Spec/Security/FieldPaste.lean`. Here is the way in between, through `App/Embed.lean`: the request goes out
as `Embed.Op.fieldPaste`, and the text comes back as `Embed.Input.pasteReply`.

**Not said.** That the host answers, and that the text it sends is that of the clipboard. An answer that is
late, doubled or too long is the subject of `field_paste_stale` and `field_paste_refused`.
-/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
C-0, H-10. An embedding host is asked for a paste into a text field exactly when the runtime asks for one.
The tickets of these operations are those of the requests, in the same order and equally often. Each
operation stands in the place of its request: after the operations of all earlier requests and before those
of all later ones. No other request becomes such an operation. -/
def embed_field_paste_asks : Prop :=
  ∀ (μ ε : Type),
    (∀ (r : Commands.Request μ ε) (ticket : Nat),
      Embed.operation r = some (.fieldPaste ticket) ↔ r = .fieldPaste ticket) ∧
    ∀ o : HostOutput μ ε,
      ((Embed.batch o).ops.filterMap fun
        | .fieldPaste ticket => some ticket
        | _ => none) = o.records.filterMap (·.request.ticket?) ∧
      ∀ (before : List (Commands.Receipt μ ε)) r after ticket, o.records = before ++ r :: after → r.request = .fieldPaste ticket →
        (Embed.batch o).ops = before.filterMap (Embed.operation ·.request) ++
          .fieldPaste ticket :: after.filterMap (Embed.operation ·.request)

/-- PRIMARY SPEC
C-0, H-10. The answer of an embedding host reaches the runtime as `HostInput.pasted` with the same ticket and
the same text, and the step is that of the runtime with this input, or the refusal of the limits. No other
fresh input becomes a paste.
While the session has unfinished work the answer is rejected like every fresh input, so the host still has
the old session and can send it again. -/
def embed_field_paste_reply : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : Embed.Session σ μ ε ρ lim) (ticket : Nat) (text : String),
    (s.more = false →
      (∀ input, s.select input = .ok (.pasted ticket text) ↔ input = .pasteReply ticket text) ∧
      match s.verdict (.pasted ticket text) with
      | .error e => s.step (.pasteReply ticket text) = .error e
      | .ok () => ∃ turn, s.step (.pasteReply ticket text) = .ok turn ∧
        let native := Runtime.step s.program s.state (.pasted ticket text) s.deferred
        turn.1.state = native.1 ∧ turn.2 = Embed.batch native.2) ∧
    (s.more = true → ∃ e, s.step (.pasteReply ticket text) = .error e)

end LeanGtk.Spec
