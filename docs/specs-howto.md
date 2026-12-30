# How to add a spec

A guarantee of lean-gtk is a **spec**: a proposition stated in plain language and Lean in
`LeanGtk/Spec/`, with exactly one proof in `LeanGtk/Proofs/` (Plan.md §6.1). The tools that
keep the two and `specs.csv` in step are ported from nes-lean `SRC/TOOLS` (commit
`359e024d70121465856aab42316147600bb4aa9d`, MIT).

## Naming convention

| What | Name | File |
|---|---|---|
| Spec | `LeanGtk.Spec.<name>` — a `def` of type `Prop`, no arguments | `LeanGtk/Spec/<Category>/<Group>.lean` |
| Proof | `LeanGtk.Proofs.<name>` — a `theorem` whose type is exactly `LeanGtk.Spec.<name>` | `LeanGtk/Proofs/<Category>/<Group>.lean` (same Category and Group) |
| Helper proposition | `LeanGtk.Spec.Parts.<…>` — not a spec, needs no proof | any Spec file |

* `<Category>` is one of `Security`, `Privacy`, `Stability`, `Correctness`; `<Group>` is an
  UpperCamelCase topic (`HitTesting` appears as "Hit testing" in `specs.csv`).
* Use flat names (`LeanGtk.Spec.fill_matches_coverage`), in `snake_case`, saying what is
  guaranteed. A dotted suffix is allowed (`LeanGtk.Spec.Fill.exact` is proved by
  `LeanGtk.Proofs.Fill.exact`), but flat names keep `specs.csv` readable.
* Names are global: the checker imports every Spec and Proofs module together, so two groups
  cannot use the same name.
* Prop-valued definitions **with** arguments (predicates such as `WellFormed : Tree → Prop`)
  are ordinary helpers and may live anywhere; only nullary `Prop` definitions under
  `LeanGtk.Spec` (outside `Parts`) are specs.

## Writing one

```lean
import LeanGtk.Graphics.Fill

/-! # Fill correctness (Plan.md §4.3, R-7) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Every pixel the scanline filler writes has exactly the coverage the reference
coverage specification gives it, for every path and fill rule (R-7). -/
def fill_matches_coverage : Prop :=
  ∀ (p : Path) (r : FillRule) (px : Px), fill p r px = Coverage.spec p r px

end LeanGtk.Spec
```

```lean
import LeanGtk.Spec.Correctness.Fill
import LeanGtk.Graphics.FillLemmas

/-! # Proofs of `LeanGtk.Spec.Correctness.Fill` -/

namespace LeanGtk.Proofs

/-- Restates `Graphics.fill_eq_spec`. -/
theorem fill_matches_coverage : LeanGtk.Spec.fill_matches_coverage :=
  @LeanGtk.Graphics.fill_eq_spec

end LeanGtk.Proofs
```

Rules the checker enforces:

1. The docstring starts with `PRIMARY SPEC` or `SECONDARY SPEC` (`/--PRIMARY SPEC` also works),
   then the description in plain language, and cites at least one property ID from Plan.md §4
   (`S-1`, `G-3`, `R-10`, …). PRIMARY specs are what a reader of `specs.csv` should see;
   SECONDARY specs are supporting facts (typically used by the proof of another spec).
2. The docstring is immediately followed by `def <name> : Prop` (no attributes or modifiers
   in between). The name may be written relative to the enclosing `namespace` or as
   `_root_.LeanGtk.Spec.<name>` (nes-lean style, to state the spec inside the namespace of the
   code it talks about).
3. Exactly one theorem under `LeanGtk.Proofs` has the spec as its type, it is called
   `LeanGtk.Proofs.<name>`, and it lives in the Proofs file mirroring the Spec file.
   The usual proof restates a lemma proved next to the code (Plan.md §6.1).
4. The proof depends on no axiom beyond `propext`, `Classical.choice`, `Quot.sound`
   (so no `native_decide` or `bv_decide`).

Code under `LeanGtk/<Layer>/` imports neither `Spec` nor `Proofs`.

## Tools

| Command | What it does |
|---|---|
| `python3 -I scripts/make_specs_csv.py` | Regenerates `specs.csv` from the `PRIMARY SPEC` docstrings (`--stdout` prints it, `--check` fails if the file is stale, `--list` prints the PRIMARY spec names). |
| `lake env lean --run scripts/specgraph.lean` | After `lake build`: imports every module under `LeanGtk/Spec` and `LeanGtk/Proofs` and checks rules 1–4 from the elaborated environment. Prints `PRIMARY`/`SECONDARY <spec>` lines; errors go to stderr. |
| `scripts/check-specs.sh` | The guard: `make_specs_csv.py --check`, then (if there are Spec or Proofs modules) `lake build --no-build` to refuse stale `.olean`s, then `specgraph.lean`, then compares the PRIMARY specs found by the source scan with those in the environment, then checks that `SPEC/Challenge` compiles and restates PRIMARY specs. Never builds. Passes on a tree with no specs. |
| `scripts/check-launches.sh` | A guard for reviews: `docs/launches.tsv` lists which ways to start an application each PRIMARY statement mentions (`scripts/launches.lean`), and the guard fails if the table differs from the statements. It shows what a statement mentions and not what it covers. After a change read the changed rows, then write the table with `--update`. Never builds. |

`specs.csv` columns: Folder (category), Topic (group), Specification description (the
docstring after `PRIMARY SPEC`, whitespace collapsed), Lean name (the proof,
`LeanGtk.Proofs.<name>`). A category row and a topic row precede their specs; categories come
in the order above, groups alphabetically, specs in file order. With no specs the file is the
header line alone. It is generated, never edited by hand; in a wave the orchestrator
regenerates it (CLAUDE.md, shared registries).

## The claims for VeriLib

VeriLib certifies the theorems in `SPEC/Challenge.lean` and the files that it imports,
`SPEC/Challenge/<Category>/<Topic>.lean`. Each is one PRIMARY spec:

```lean
/-- What a user is promised, in plain words, with its conditions and what is not covered. -/
theorem render_eq_denote : LeanGtk.Spec.render_eq_denote := sorry
```

It stands in `namespace LeanGtk.Proofs`, so that it has the name of the proved theorem. VeriLib checks
that both have the same statement and that the proof is complete. `:= sorry` only marks where the proof
goes. These files are in no Lake library, so no `sorry` reaches the toolkit or a program.

The text above a claim is shown with the certificate. It is written by hand for people who do not know
the project, so it differs from `specs.csv`. When a spec with a claim changes, read its claim again: the
guard compares the names and not the words. VeriLib allows only letters, digits and `_` in these file
names, so the category *Privacy & Security* is the folder `Privacy_and_Security`.

## Workflow for a task

1. Add the spec to the Spec group file your task owns, and its proof to the mirrored Proofs file.
2. `lake build`, then `scripts/check-specs.sh` (in a worktree), or report the new PRIMARY
   specs so the orchestrator regenerates `specs.csv` (shared checkout). For a statement about runs or starts also
   `scripts/check-launches.sh`.
3. Report the lines to add to `LeanGtk.lean` for any new module.

Not ported from nes-lean: the dependency graph (`uses`/`usedBy`) and the automatic
PRIMARY/SECONDARY classification from it, and the `ORDER` file for group order. The marker in
the docstring decides the kind.
