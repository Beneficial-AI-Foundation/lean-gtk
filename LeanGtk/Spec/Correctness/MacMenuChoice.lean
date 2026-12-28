import LeanGtk.Backend.Mac.Menu

/-! # Choices of an older macOS menu (Plan.md §4.6 H-7, §4.10 S-7, §4.11 C-1; docs/menu-choice-plan.md §5.3)

The revision of the system menu stands for the rows that the shim shows and not for a frame. These
statements say when it stays, which older menus are remembered, and which row a choice of such a menu
reaches. They are about `Mac.Menu.Snapshot` alone: that the backend calls `update` and `late` is outside
them. A snapshot with the revision 0 is the one before any menu was published. -/

namespace LeanGtk.Spec
open Mac.Menu

/-- PRIMARY SPEC
S-7, H-7. `update` makes the checks of `publish` and fails with the same errors. If `publish` succeeds,
so does `update`, with the same rows, and each tag gives under the revision of `update` the message
that it gives under the revision of `publish`. If a menu was published before and has the same rows,
the revision stays, there is no packet for the shim, and the rows known for each revision are those of
before. In every other case `update` gives exactly the snapshot and the packet of `publish`. -/
def menu_same_rows : Prop :=
  ∀ (μ : Type) (lim : Limits) (s : Snapshot μ lim) (table : MenuCommands.Table μ)
    (title : String → String),
    (∀ e, s.publish table title = .error e → s.update table title = .error e) ∧
    ∀ next packet, s.publish table title = .ok (next,packet) →
      ∃ out sent, s.update table title = .ok (out,sent) ∧ out.groups = next.groups ∧
        (∀ tag, out.target out.revision tag = next.target next.revision tag) ∧
        (s.revision ≠ 0 → next.groups = s.groups →
          out.revision = s.revision ∧ sent = none ∧ ∀ revision, out.shown revision = s.shown revision) ∧
        (s.revision = 0 ∨ next.groups ≠ s.groups → out = next ∧ sent = some packet)

/-- PRIMARY SPEC
S-7. After `publish` or `update`, at most `Mac.Menu.remembered` revisions other than the current one have
rows in `shown`. `publish` raises the revision by one. Whenever the revision changed, the menu that was
replaced is among the remembered ones, with its rows, unless it is the empty one from before the first
publication. The rows known for any older revision are those that were known for it before. -/
def menu_older_bounded : Prop :=
  ∀ (μ : Type) (lim : Limits) (s next : Snapshot μ lim) (table : MenuCommands.Table μ)
    (title : String → String),
    (∀ packet, s.publish table title = .ok (next,packet) →
      next.revision.toNat = s.revision.toNat + 1) ∧
    ((∃ packet, s.publish table title = .ok (next,packet)) ∨
      (∃ sent, s.update table title = .ok (next,sent)) →
      (∃ older : List UInt64, older.length ≤ remembered ∧
        ∀ revision groups, revision ≠ next.revision → next.shown revision = some groups →
          revision ∈ older) ∧
      (next.revision ≠ s.revision → s.revision ≠ 0 → next.shown s.revision = some s.groups) ∧
      ∀ revision groups, revision ≠ next.revision → next.shown revision = some groups →
        s.shown revision = some groups)

/-- PRIMARY SPEC
S-7, C-1, H-7. For the current revision `late` is `choose`. For another revision `late` gives a result
only if `shown` knows that revision, the row with this tag there was enabled, and the menu of now has,
in a group with the same key, an enabled row with the same key, title and hint. The result is then
that of `choose` for the row of now, so its message and the conditions for a token are those of now.
Conversely, if there are such rows, `late` always gives a result, and it is that of the first of them. -/
def menu_choice_late : Prop :=
  ∀ (μ : Type) (lim : Limits) (s : Snapshot μ lim) (ledger : Activation.State) (revision : UInt64)
    (tag : UInt32) (cause : Activation.Cause),
    (revision = s.revision →
      s.late ledger revision tag cause = s.choose ledger s.revision tag cause) ∧
    (revision ≠ s.revision →
      (∀ out, s.late ledger revision tag cause = some out →
        ∃ groups, s.shown revision = some groups ∧
          ∃ g ∈ groups, ∃ old ∈ g.items, old.tag = tag ∧ old.enabled = true ∧
            ∃ now ∈ s.groups, now.key = g.key ∧
              ∃ row ∈ now.items, row.key = old.key ∧ row.title = old.title ∧ row.hint = old.hint ∧
                row.enabled = true ∧ s.choose ledger s.revision row.tag cause = some out) ∧
      ∀ groups, s.shown revision = some groups →
        ∀ g ∈ groups, ∀ old ∈ g.items, old.tag = tag → old.enabled = true →
          let rows := s.groups.toList.flatMap fun now =>
            if now.key = g.key then now.items.toList.filter fun row =>
              row.key = old.key ∧ row.title = old.title ∧ row.hint = old.hint ∧ row.enabled = true
            else []
          ∀ first, rows.head? = some first →
            (s.late ledger revision tag cause).isSome = true ∧
            s.late ledger revision tag cause = s.choose ledger s.revision first.tag cause)

end LeanGtk.Spec
