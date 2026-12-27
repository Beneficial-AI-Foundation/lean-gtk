import LeanGtk.App.Runtime

/-! # Copy and cut in a live text field (Plan.md §4.6 H-10, §4.9 X-6, §4.11 C-1)

`TextField`, `SecureField` and `TextEditor.editable` keep the selection to themselves, so the router
answers Control+C and Control+X (or ⌘C and ⌘X) in the field that has the keyboard. The statements are
about `Route.native`, one input, and `Route.batch`, several. The window runtime uses the same router
for each window, and `window_runtime_order` says where the writes go in the order of its commands.

The names used here are in `App/Route.lean`:

* `Route.fieldChord k`: the clipboard action of a key press. A key of a Compose sequence has none, and
  a repeat of a held key only the one for a paste.
* `State.liveField`: the field that has the keyboard, with its text, or nothing.
* `Output.clips`: what the router asks of the clipboard, writes and reads.
* `Route.unheard`: what a key press leaves behind if only the passive observers of the program hear it.
* `Route.ordinary`: the router without the clipboard keys of a field.

**Not said.** That a write reaches another program: that is up to the display server and its driver.
Control+V is the subject of `Spec/Security/FieldPaste.lean`.
-/

namespace LeanGtk.Spec

open LeanGtk.Route

/-- PRIMARY SPEC
C-1. Every write that the router asks for has the token which the ledger issued for one genuine event
of the same batch, and `Cmd.execute` lets it through at that moment. For one input the runtime then
carries out every write in the same step: the receipt has exactly its token and its text. -/
def field_copy_gate : Prop :=
  (∀ (μ α ε : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (raw : List RawEvent) (token : UserActivation) (text : String),
    .write token text ∈ (batch cfg s now raw).clips →
    ∃ before e after, (batch cfg s now raw).events = before ++ e :: after ∧
      let ledger := before.foldl (fun l e => (l.observe e).1) (s.activation.tick lim now)
      Activation.genuine e = true ∧ (ledger.observe e).2 = some token ∧
        Cmd.execute lim (ledger.observe e).1 (.clipboardWrite token text : Cmd μ ε) =
          .ok (.privileged token (.clipboardWrite text))) ∧
  ∀ (σ μ ε ρ : Type) (lim : Limits) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (s : Runtime.State σ μ lim) (raw : RawEvent) (token : UserActivation) (text : String),
    .write token text ∈ (Runtime.receiveInput p s (.native raw)).clips →
    ⟨.clipboardWrite token text,.privileged token (.clipboardWrite text)⟩ ∈
      (Runtime.stepWith mode p s (.native raw)).2.records

/-- PRIMARY SPEC
X-6. While a secret field has the keyboard, no input makes the router ask for a write. A view is secret
if it is a `SecureField` or has that accessible role. The keys for copy and cut do nothing in it: a
cut deletes nothing. The key for paste may ask to read the clipboard, and that is all that can be asked. -/
def field_copy_secret : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant),
    (∀ t raw, focused s = some t → concealed t = true →
      ∀ c ∈ (native cfg s now raw).clips, ∃ ticket, c = .read ticket) ∧
    ∀ f, s.liveField = some f → f.secret = true →
      (∀ raw, ∀ c ∈ (native cfg s now raw).clips, ∃ ticket, c = .read ticket) ∧
      ∀ k action, fieldChord k = some action → action ≠ .paste → f.text.composing = false →
        native cfg s now (.key k) = unheard cfg s now k

/-- PRIMARY SPEC
H-10. If nothing is selected, the keys for copy and cut in a field ask for nothing and change nothing. -/
def field_copy_empty : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (f : LiveField μ lim) (k : KeyEvent) (action : TextField.Action),
    s.liveField = some f → fieldChord k = some action → action ≠ .paste → f.text.composing = false →
    f.text.collapsed = true → native cfg s now (.key k) = unheard cfg s now k

/-- PRIMARY SPEC
H-10. Copy asks for one write of exactly the selected text, with the token of its key press, and
changes nothing else. -/
def field_copy_once : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (f : LiveField μ lim) (k : KeyEvent),
    s.liveField = some f → fieldChord k = some .copy → f.text.composing = false →
    f.secret = false → f.text.collapsed = false →
    ∃ token, ((s.activation.tick lim now).observe ⟨.key k,false⟩).2 = some token ∧
      native cfg s now (.key k) = {unheard cfg s now k with clips := [.write token f.text.selected]}

/-- PRIMARY SPEC
H-10. Cut asks for one write of exactly the selected text, with the token of its key press. The text of
the field is then the old text without the selection, and nothing is selected. This never fails. If the
history has room for a step, one undo gives the old text with the old selection. The program is told the
new text once, before its passive observers hear the key. -/
def field_cut_once : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (f : LiveField μ lim) (k : KeyEvent),
    s.liveField = some f → fieldChord k = some .cut → f.text.composing = false →
    f.secret = false → f.text.collapsed = false →
    let out := native cfg s now (.key k)
    let old := f.text.buffer
    ∃ token next, ((s.activation.tick lim now).observe ⟨.key k,false⟩).2 = some token ∧
      out.clips = [.write token f.text.selected] ∧ out.errors = [] ∧
      out.state.liveField = some {f with text := next} ∧
      next.buffer.text = old.slice 0 old.start ++ old.slice old.stop old.length ∧
      next.collapsed = true ∧ (0 < lim.undo → next.undone = old) ∧
      out.emissions = EventDispatch.emissions
        (EventDispatch.run f.target (.changed next.buffer.text) (cfg.during (some token)).handler) ++
        (unheard cfg s now k).emissions

/-- SECONDARY SPEC
H-10. During a composition the clipboard keys ask for nothing, tell the program nothing and leave the
committed text and its selection alone. The text of an input method stays too. Only a Compose sequence
ends, as with every other plain key. -/
def field_copy_composing : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (f : LiveField μ lim) (k : KeyEvent) (action : TextField.Action),
    s.liveField = some f → fieldChord k = some action → f.text.composing = true →
    let out := native cfg s now (.key k)
    out.clips = [] ∧ out.errors = [] ∧ out.emissions = (unheard cfg s now k).emissions ∧
      (f.text.dead = false → out = unheard cfg s now k) ∧
      ∃ g, out.state.liveField = some g ∧ g.owner = f.owner ∧ g.text.buffer = f.text.buffer

/-- PRIMARY SPEC
H-7, H-10. Nothing else changed. The router asks for the clipboard only if the input is a clipboard key
and a field has the keyboard. For every other input, and for every batch without a clipboard key, its
whole output is that of the router without these keys. So the shortcut of a program on Control+C still
works while no field has the keyboard. The same holds for every input of the runtime that is no such
key. -/
def field_keys_same : Prop :=
  (∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s : State μ lim α) (now : Instant),
    (∀ raw, (∀ k, raw = .key k → fieldChord k = none ∨ s.liveField = none) →
      native cfg s now raw = ordinary cfg s now [raw]) ∧
    (∀ raw, (∀ e ∈ (batch cfg s now raw).events, ∀ k, e = ⟨.key k,false⟩ → fieldChord k = none) →
      batch cfg s now raw = ordinary cfg s now raw) ∧
    ∀ raw, (ordinary cfg s now raw).clips = []) ∧
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim)
    (e : HostInput μ ρ),
    (∀ k, e = .native (.key k) → fieldChord k = none ∨ s.host.route.liveField = none) →
    (Runtime.receiveInput p s e).clips = []

end LeanGtk.Spec
