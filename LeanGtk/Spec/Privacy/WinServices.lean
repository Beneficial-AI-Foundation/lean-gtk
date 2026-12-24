import LeanGtk.Backend.Win.Loop

/-! # Desktop services on Windows (Plan.md §4.10 B-7, §4.11 C-1, C-5; docs/windows.md)

The statements end at the shim. It checks the deadline again while it holds the clipboard, and
that check is trusted, as is the clipboard itself.
-/

namespace LeanGtk.Spec
open Win.Loop

/-- PRIMARY SPEC
C-1, C-5. The Win32 loop writes the clipboard only for a command of the program that the runtime
accepted, and only while a real user input that the command names is recent at that moment. What is
written is the text of the command, and the shim gets the last moment at which the input counts.
The loop reads the clipboard only for an accepted command that asks for it. -/
def win_clipboard_asked : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim),
    (∀ (b : Win.Backend.State σ μ ε ρ lim) (o : Backend.Output μ ε) (out : HostOutput μ ε) n,
      o.outputs = #[out] → s.install (b, o) = .ok n →
      n.transfers = out.records.filter fun r => Clipboard.accepted r.request) ∧
    ∀ t,
      (∀ units deadline resume, s.plan t = .ok (.copy units deadline resume) →
        ∃ b r rest act value, ∃ c : Mac.Transfer.Clock lim,
          s.backend? = some b ∧ s.transfers = r :: rest ∧
          r.request = .privileged act (.clipboardWrite value) ∧ units = Win.Clipboard.bytes value ∧
          b.permission (max s.time t) = .ok c ∧
          ∃ time, c.ledger.Recorded act time ∧ time ≤ c.ledger.now ∧
            c.ledger.now ≤ time + lim.activationWindow ∧
            deadline.toNat = c.epoch + (time + lim.activationWindow)) ∧
      ∀ most resume, s.plan t = .ok (.paste most resume) →
        ∃ r rest k, s.transfers = r :: rest ∧ r.request = .clipboardRead k ∧
          most = Win.Clipboard.most lim

/-- PRIMARY SPEC
B-7. A text without carriage returns that was copied to the Windows clipboard comes back unchanged
when it is pasted, for every such text within the clipboard limit. In between it has the line ends
of Windows. -/
def win_clipboard_roundtrip : Prop :=
  ∀ (lim : Limits) (text : String), '\r' ∉ text.toList →
    text.utf8ByteSize ≤ min lim.clipboard Limits.default.clipboard →
    Win.Clipboard.paste lim (Win.Clipboard.bytes text) = .ok text

/-- PRIMARY SPEC
B-7. Whatever another program puts on the clipboard, a paste either gives a text within the
clipboard limits or an error. -/
def win_clipboard_bounded : Prop :=
  ∀ (lim : Limits) (b : ByteArray) (text : String), Win.Clipboard.paste lim b = .ok text →
    text.utf8ByteSize ≤ min lim.clipboard Limits.default.clipboard ∧ b.size ≤ Win.Clipboard.most lim

/-- PRIMARY SPEC
C-4. A file drop on a Win32 window gives the program exactly the files that Windows names, in their
order, or nothing at all: each is on a drive with a letter, and `nameOn true` is its name with
slashes. No name is cut, repaired or replaced. -/
def win_drop_exact : Prop :=
  ∀ (lim : Limits) (b : ByteArray) (p : FileDrop.Payload lim), Win.Drop.files lim b = .ok p →
    ∃ names, Win.Drop.split (Win.Clipboard.units b).text.toList = some names ∧
      (Win.Clipboard.units b).dropped = 0 ∧ (Win.Clipboard.units b).high = none ∧
      (∀ n ∈ names, Win.Drop.onDrive n = true) ∧
      p.files.toList.map (·.nameOn true) = names.map Win.Drop.slashes

/-- PRIMARY SPEC
C-4. The message for a file drop comes from the handler of the view that is in front at the place of
the drop, and only if this view takes files. -/
def win_drop_target : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : Win.Backend.State σ μ ε ρ lim) (n : Win.Drop.Notice)
    (p : FileDrop.Payload lim) (msg : μ), Win.Drop.message s n p = some msg →
    let place : Point :=
      ⟨Win.Event.length s.decoder.scale n.x, Win.Event.length s.decoder.scale n.y⟩
    ∃ targets owner handler,
      Route.fileTargets (Host.routing s.runtime.cfg.host s.runtime.subscriptions)
        s.runtime.host.route = some targets ∧
      DragDrop.front targets.tree place = some owner ∧ targets.accepts owner .files = true ∧
      targets.handler owner = some handler ∧ msg = handler ⟨owner.id, place, p.files⟩

end LeanGtk.Spec
