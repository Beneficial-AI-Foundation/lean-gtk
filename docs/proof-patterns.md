# Proof patterns

Audience: an engineer fluent in Lean 4 who must write the next specification, implementation
and equivalence theorem in lean-gtk. The patterns are adapted from safe-pdf's
`docs/proof-patterns.md` (MIT, same organisation), where they were proved on a lexer and an
object parser. They implement Plan.md §6.3 and mitigate the "proofs depend on one person"
risk. Toolchain: Lean v4.36.0, **no Mathlib, no Batteries**.

Status of this document: it describes patterns and conventions. The snippets are
**illustrative** (names such as `sumTo` or `Counted` are made up) and are not claimed to exist
in the lean-gtk tree; they are plain Lean 4 core. When a real lean-gtk example lands, replace
the illustration with a `path` reference. Where a pattern was proved in safe-pdf, the
safe-pdf file is named so the proof can be ported (record it in
[ported-code.md](ported-code.md)).

Rules that bind every section are in `CLAUDE.md` (integrity rules) and Plan.md §6.2.
Nothing here relaxes them.

## 0. Where things live

| Artefact | Where | Notes |
|---|---|---|
| Statement of a guarantee | `LeanGtk/Spec/<Category>/<Group>.lean` | `def <name> : Prop`, docstring starts `PRIMARY SPEC` or `SECONDARY SPEC`, cites its Plan.md §4 ID |
| Its proof | `LeanGtk/Proofs/<Category>/<Group>.lean` | exactly one `theorem <name> : Spec.<name>` |
| Reference (slow) and fast definitions, and their equality | next to the code, `LeanGtk/<Layer>/...` | code imports neither `Spec` nor `Proofs` |
| Shared error, limit, number types | `LeanGtk.Error`, `LeanGtk.Limits`, `Len` | see `CLAUDE.md` conventions |
| Folds and tail-recursive loops over payloads | `LeanGtk/Core/Fold.lean` | the only sanctioned way to iterate over pixels, bytes, glyphs, children |

Categories: `Security`, `Privacy`, `Stability`, `Correctness`. A theorem that uses
`bv_decide` or `native_decide` is not a spec (it adds a native axiom) and is forbidden under
`Proofs`.

## 1. The triple: spec, implementation, equivalence

"Spec first" (Plan.md §6.3): a simple definition is the specification; a faster one sits
beside it with a theorem `fast = ref`. **The slow definition is never deleted.** For each
layer there are three artefacts:

| Artefact | Style |
|---|---|
| Contract | shared types and signatures, no logic; fixes what "equal" means |
| Reference | structural recursion over lists or `Nat`, `Rat`/`Int` arithmetic; slow, obviously correct |
| Fast | `Array`/`ByteArray` plus index, tail recursion or folds, reversed accumulators |
| Equivalence | one theorem `fast = ref` (possibly through a translation) and its lemmas |

### 1.1 The contract first

Write the shared output type, the error type and the two signatures before either side
exists, so the theorem can be plain equality. Choices that kept safe-pdf's equivalence
proofs tractable:

* Process one unit at a time (one token, one record, one layout node), not "the whole
  input"; then lift to the whole input with an iteration lemma (§4.8).
* If the reference returns the *rest of the input* (a suffix) and the fast version returns an
  *index*, fix the relating formula once: `index = size - rest.length`.
* Errors are values (`LeanGtk.Error`) carrying whatever the caller needs. If the reference
  sees a sub-list and the fast version sees the whole array, state how error offsets shift.
* Derive `DecidableEq` on the shared types so `=` and `==` both work in the theorem and in
  differential tests.
* Prefer a hypothesis-free statement. A side condition such as `pos ≤ bytes.size` leaks into
  every caller; if the function is total, the theorem should be too.

### 1.2 Writing the reference

* Structural recursion where possible; otherwise `termination_by` with an explicit measure.
* Number the rules in the module doc and repeat the same numbers in the fast version's module
  doc, so a reviewer can diff two lists by eye.
* Where the grammar or relation is not a function (choice, nesting), state it twice: as an
  **inductive relation** (the specification proper) and as an **executable function**
  (what the equivalence is stated against), and prove `f x = r ↔ Rel x r`. Cheap induction
  on the relation then transfers to the implementation.
* Index the relation by the fuel so "succeeds with fuel `F`" and "depth ≤ `F`" are theorems
  (§3.1).

### 1.3 Writing the fast version

* Index with `if h : i < xs.size then xs[i] else ...` or `xs[i]?`. Never `xs[i]!`, `get!`,
  `head!` (hygiene guard).
* Measure `xs.size - i`, with every step advancing at least one position.
* Accumulate in a reversed list (`b :: acc`) finished with one `List.reverse`, or push to a
  pre-sized buffer. The equivalence lemma then reads `acc.reverse ++ ...`.
* Prove a **progress lemma** next to the definition (`next xs i = some (v, j) → i < j ∧ j ≤ xs.size`);
  whole-input drivers need it for termination.
* Write dispatch as a plain `if` chain with no `let`s in the way, in the *same order* as the
  reference, so `split` and `by_cases` proofs stay short.

```lean
def skipSpaces (xs : ByteArray) (i : Nat) : Nat :=
  if h : i < xs.size then
    if xs[i] == 32 then skipSpaces xs (i + 1) else i
  else i
termination_by xs.size - i
```

### 1.4 The equivalence theorem

Shape, with a translation `tr` only where the two sides disagree on representation:

```lean
theorem next_eq (xs : ByteArray) (i : Nat) :
    Fast.next xs i =
      match Ref.next (xs.data.toList.drop i) with
      | none => none
      | some (v, rest) => some (v, xs.size - rest.length)
```

For whole-input functions the statement is plain equality, `Fast.all xs = Ref.all xs.data.toList`.

When the fast version cannot see something the reference can (a lazy lexer that stops early,
say), decide *what is compared* in the contract, before proving: successes exactly, failures
only as "both fail". A statement that changes after the fact is a Decisions entry
(CLAUDE.md: never weaken silently).

## 2. Workflow

1. **Contract first**, by one author.
2. **Reference and fast version** from the same numbered rule list.
3. **Differential check before proving.** A test (Plan.md §9, "Differential tests") runs both
   sides on random and edge inputs, compares them through the same translation the theorem
   uses, and reports its seed. A disagreement is a bug in the spec, the implementation or the
   statement, found before it shows up as an unprovable goal. Keep it as a test afterwards:
   it also guards the translation. Executables are run by the orchestrator only (§6.3).
4. **Per-component lemmas**, one per scanner or helper of the fast version (§4.2).
5. **Dispatch lemma**: the `if` chain equals the reference's.
6. **Main theorem**: a few lines gluing 4 and 5.
7. **Iteration lemma** for whole-input drivers (§4.8).
8. Add `#guard` examples for each numbered rule, and register the guarantee (one `def` in
   `Spec`, one `theorem` in `Proofs`); the orchestrator regenerates `specs.csv`.

## 3. Termination and totality

No `partial` in the verified tree. The patterns:

| Situation | Pattern |
|---|---|
| Recursion on a list | structural |
| Recursion on an index | `termination_by xs.size - i`, each step advances |
| Reference loop needing a progress fact | `match h : f l with ...`, `have := f_consumes h`, `termination_by l.length` |
| Nested data (view trees, widget trees, nested regions) | fuel from `Limits`, lexicographic measure |
| Graph-like structures (cycles possible) | visited set carried in the recursion, measure = unvisited count; a revisit is an error value |
| Loops over payloads (pixels, bytes, glyphs, children) | a fold or tail call from `Core/Fold.lean`; never per-element non-tail recursion (stack overflow near 64 Mi elements) |

### 3.1 Fuel

Nesting depth is bounded by a fuel argument initialised from a field of `LeanGtk.Limits`.
Entering a container needs fuel `f + 1` and passes `f` to the members, so the measure is
lexicographic in `(fuel, size - i)`: nesting decreases the first component, moving along a
container decreases the second.

```lean
termination_by (fuel, xs.size - i)
decreasing_by
  all_goals
    have := next_pos xs i _ _ _h
    apply Prod.Lex.right
    omega
```

Plan.md §6.3 item 5 and CLAUDE.md require three things together:

1. fuel comes from `Limits`, never a magic number;
2. running out of fuel is an error value (`Error`, or a recorded diagnostic), never a
   truncation, a loop or a panic;
3. a **fuel-adequacy theorem**: if the input's depth (or size) is within the limit, the
   function does not run out. Put the fuel in the relation's index so "succeeds with fuel
   `F` ⇒ depth ≤ `F`" is a theorem, not a comment.

### 3.2 The unreachable guard

A loop must resume where a nested call returned, but that call's progress lemma is about the
very mutual block being defined. Proving it inside the definition forces nested-recursion
proofs. Instead, guard the recursive call with the progress fact and return an error in the
other branch:

```lean
        if _hr : pos < r then parseList fuel xs r (o :: acc)
        else .error (.internal "no progress")
```

The else branch is dead. A lemma stated *after* the block (`parseItem_pos : ... → pos < r`)
proves it, and the equivalence proof discharges it. In such a proof the guard is removed by
`simp only [hlt, ↓reduceDIte]` once `hlt` is in scope (§4.7).

Note the integrity rules: use an error value for the dead branch. Never `panic!`,
`unreachable!` or `sorry` there, and never `!` accessors.

### 3.3 Named matches

Nested `match bs with | c :: cs => match cs with ...` breaks structural recursion in v4.36.
Use `termination_by` and *named* matches (`match hbs : bs with`; `_hbs` if unused). The names
are also what `generalize` needs later (§4.4).

## 4. Proof techniques

All of these use only core tactics: `omega`, `grind`, `simp`, `decide`, `fun_induction`,
`cases`, `rcases`, `by_cases`, `generalize`, `conv`, `rotate_left`, and `Std.Do` (`mvcgen`)
for imperative kernels. There is no Mathlib.

### 4.1 The `restAt` bridge

One definition and a few lemmas translate every array access into list structure:

```lean
def restAt (xs : ByteArray) (p : Nat) : List UInt8 := xs.data.toList.drop p

theorem restAt_cons {xs : ByteArray} {p : Nat} (h : p < xs.size) :
    restAt xs p = xs[p] :: restAt xs (p + 1)
theorem restAt_nil {xs : ByteArray} {p : Nat} (h : xs.size ≤ p) : restAt xs p = []
theorem length_restAt (xs : ByteArray) (p : Nat) : (restAt xs p).length = xs.size - p
theorem getElem?_eq_head? (xs : ByteArray) (p : Nat) : xs[p]? = (restAt xs p).head?
```

State everything with `restAt xs pos` on the reference side and `xs.size - rest.length` on
the index side. Put the bridge in one shared module once a second user appears.

### 4.2 One lemma per scanner, by `fun_induction`

For each fast scanner `f`, prove "`f xs pos acc` equals the reference on `restAt xs pos`" by
`fun_induction f`, with every accumulator generalised. The shape is always: payload
`acc.reverse ++ refPayload`, index `xs.size - refRest.length`.

```lean
theorem readRun_eq (xs : ByteArray) (pos : Nat) (acc : List UInt8) (hp : pos ≤ xs.size) :
    Fast.readRun xs pos acc =
      (acc.reverse ++ (Ref.run (restAt xs pos)).1,
        xs.size - (Ref.run (restAt xs pos)).2.length)
```

Inside each case: rewrite with the IH, rewrite `restAt_cons h`, then let
`simp_all [b, <reference defs>, <class predicates>]` close it (include a `let`-bound `b` in
the simp set explicitly). IH names from `fun_induction` are unreliable: use `rename_i` when
`case` naming fails.

### 4.3 Unfold well-founded definitions one step at a time

`simp [f]` on a well-founded `f` either loops or does nothing. Rewrite with the equation
lemma on the left-hand side only:

```lean
theorem body_open (d : Nat) (l : List UInt8) :
    Ref.body d (40 :: l) = (Ref.body (d + 1) l).map (fun p => (40 :: p.1, p.2)) := by
  conv => lhs; rw [Ref.body.eq_def]
  simp
```

Prove one such step lemma per reference branch; the scanner proofs become one-line `rw`s.
Equation lemmas do not fire on functions with overlapping patterns; `rw [f.eq_def]` always
works.

### 4.4 `generalize` before dependent matches

The reference's `match hbs : bs with` blocks `simp` from rewriting the discriminant. Before
unfolding, replace the expression by a variable and keep the facts you need:

```lean
  generalize hc : xs[q] = c
  generalize hr1 : restAt xs (q + 1) = cs at g1 r2 ⊢
  conv => lhs; rw [Ref.body.eq_def]
```

Then `cases cs` and `simp [hr1, ...]`.

### 4.5 `decide` over all 256 bytes

Finite facts (byte classes, hex and octal arithmetic, "fast and reference predicate agree")
are stated with `∀ b : UInt8` and closed by `decide`. When the property has hypotheses,
`revert` them first. Keep the quantified form as the `decide` target and derive the pointwise
version from it. If both predicates are literally the same expression, `rfl` suffices.
`decide` does not see through `String.toUTF8`; use `#guard` or literal byte lists. `decide`
adds no axiom; `native_decide` and `bv_decide` do and are forbidden.

`decide` on `Rat` equalities gets stuck (well-founded `Nat.gcd`): use `grind` or `simp` with
the `Rat` lemmas.

### 4.6 Dispatch: `by_cases` on the first byte

State the dispatch lemma under a hypothesis that lines up offsets (`off + base = p`), rewrite
with the scanner lemmas, `generalize` the byte and the tail (§4.4), `by_cases` on each first
byte in the fast version's order, `subst`, and let `simp` evaluate both `if` chains. Keeping
the fast `if` order identical to the reference's makes this much shorter.

### 4.7 Reducing termination guards: `↓reduceDIte`

After `by_cases h : p < xs.size`, reduce the `if h :` with `simp only [h, ↓reduceDIte]`.
`↓reduceIte` is the non-dependent twin. This is how the unreachable guard (§3.2) disappears.

### 4.8 Iteration: suffixes, then `fun_induction` on the loop

A reference rest is a suffix of its input, hence `restAt` of its own index:

```lean
theorem restAt_of_suffix (xs : ByteArray) (pos : Nat) (r : List UInt8)
    (h : r <:+ restAt xs pos) : restAt xs (xs.size - r.length) = r
```

Prove `next_suffix` from per-component suffix lemmas. Then generalise the loop:
`all_go_eq` equates the fast loop with accumulator `acc` to the reference on `restAt xs pos`,
giving `acc.reverse ++ out`. Do not `split` on the reference loop's dependent `match h : next l`;
prove equation lemmas for its outcomes (error, end, one item) and `rw` with them. Then
`fun_induction Fast.all.go xs pos acc`, one case per outcome, and discharge impossible shapes
with `simp [tr] at hn`.

### 4.9 `DecidableEq` for nested inductives

`deriving DecidableEq` fails on a nested inductive (a field `List T`) in v4.36. Write a mutual
Boolean `beq`, prove soundness and reflexivity, and build the instance:

```lean
instance instDecidableEq : DecidableEq T := fun a b =>
  if h : beq a b = true then isTrue (eq_of_beq a b h)
  else isFalse (fun e => h (e ▸ beq_self a))
```

`deriving BEq` and `Repr` do work. Mutual `theorem` blocks need every member to be recursive,
otherwise "unused termination_by". This matters for view and widget trees.

### 4.10 `rotate_left` for side goals of `rw [f]`

`rw [f] at h` on a function with overlapping patterns leaves the pattern-exclusion side goal
after the main goal. Swap them with `rotate_left` (`swap` is Mathlib-only).

### 4.11 Mutual induction and inductive relations

Soundness (`f x = r → Rel x r`) goes by strong induction on size packaged as
`sound_aux (n : Nat) : ∀ x, size x ≤ n → ...`; completeness (`Rel x r → f x = r`) by a mutual
`theorem` block by structural recursion on the derivation, with a generalised invariant for
accumulator-like parameters, exactly as `readRun_eq` does for `acc`.

### 4.12 Fixed-width integers and `Len`

Use `Len` (1/64 logical pixel, `Int`) and `Rat` for reference geometry, `Int` for device
subpixels, `Nat` nanoseconds for time (Plan.md §3.5). Fixed-width integers (`UInt8`, `UInt32`,
`UInt64`, `Int64`) appear only in fast paths, **with range lemmas** that relate them to the
`Nat`/`Int` reference. Prove a one-line bridge by `decide` (over `UInt8`) or `omega` (over
`Nat`) rather than fighting `UInt8` arithmetic inside the big proofs. There is no `Float`
anywhere in the verified tree.

## 5. Work bounds: counted twins

To prove a work bound, write a *twin* that returns the result and a step count, and relate it
to the plain function:

```lean
def sumTo (n : Nat) : Nat := go n 0
where go : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => go k (acc + k + 1)

/-- Result and number of steps. -/
def sumToCounted (n : Nat) : Nat × Nat := go n 0 0
where go : Nat → Nat → Nat → Nat × Nat
  | 0, acc, steps => (acc, steps)
  | k + 1, acc, steps => go k (acc + k + 1) (steps + 1)

-- Statements only; the proofs go by `fun_induction` on the twin's `go`
-- with a generalised accumulator (`go k acc steps` has first component
-- `sumTo.go k acc` and second component `steps + k`).
--   theorem sumToCounted_fst (n : Nat) : (sumToCounted n).1 = sumTo n
--   theorem sumToCounted_snd (n : Nat) : (sumToCounted n).2 ≤ n
```

Real files carry the proofs; none is left open. The recipe: `fooCounted_fst : (fooCounted x).1 = foo x` and
`fooCounted_snd : (fooCounted x).2 ≤ bound x`, both by `fun_induction` on the counted twin with
the accumulators generalised. The plain `foo` is what ships; the twin is for the theorem and
for tests that check the counted bound on random input. The bound should come from `Limits`
where one exists (Plan.md §6.3 item 6).

## 6. Performance-preserving proofs

### 6.1 `@[csimp]`, never `implemented_by`

When the fast function is the one that should run, prove `fast = ref` and register it:

```lean
theorem fast_eq_ref : @fast = @ref := by
  funext x
  exact fast_ref_agree x

attribute [csimp] fast_eq_ref
```

The compiler now replaces `ref` by `fast` in compiled code, the kernel still sees `ref`, and
the equality is the proof. `@[implemented_by]` and `@[extern]` are forbidden in the verified
tree because they let the compiled code differ from the proved code with no theorem relating
them. Never delete `ref`: it is the specification.

### 6.2 In-place update pitfalls

`Array` and `ByteArray` updates are in place only when the buffer is uniquely referenced.
Any later use of a field of the old state, even in another `match` arm, makes the compiler
`inc` it before the call, so the buffer is shared and every write copies it (quadratic time).

* Bind the projections you need *before* the call that consumes the structure
  (`let moc := m.oc`, then use `moc` afterwards). The result is `rfl`-equal, so no proof changes.
* Return the buffer from the step in every outcome.
* Check with `set_option trace.compiler.ir.result true` (look for an `inc` of the state
  before the call) or `dbgTraceIfShared` in a throwaway test; a scaling run (time at `2n` at
  most 2.5 times time at `n`) catches the rest.
* Imperative kernels are tail-recursive with `uset`/`uget` and bound proofs, or `StateM`
  verified with `Std.Do` (Plan.md §6.3 item 8).

### 6.3 Boxing and big numbers

* `ByteArray.mk (Array.replicate n v)` and `ByteArray.data` box every byte (8 bytes each):
  pre-size with `ByteArray.emptyWithCapacity` and push, or use a fill loop. Keep
  `.data.toList` to specifications.
* Compiled `Nat <<<` and `Nat ^` go through GMP even for small values; multiply by constants
  or use a table. A `Nat` or `Int` literal at least 2^32 in a function body is re-parsed on
  every call; keep such constants in closed top-level terms.

## 7. Lean v4.36 pitfalls

One line each; when you hit a new one, append it to the ledger's Gotchas.

| Pitfall | Do this instead |
|---|---|
| `if_pos`, `if_neg`, `dif_pos`, `dif_neg` deprecated | `simp`, `dite_eq_left`, `dite_eq_right` |
| `if_false` deprecated | `ite_false` |
| `String.mk` deprecated | `String.ofList` |
| `List.forM'` missing | `forM` |
| `List.nodup_reverse` missing | `List.pairwise_reverse` |
| `split_ifs`, `conv_lhs`, `swap`, `on_goal`, `norm_num`, `linarith`, `ring` (Mathlib) | `by_cases` + `simp [h]`, `conv => lhs; ...`, `rotate_left`, `case neg => ...`, `omega`, `grind` |
| `show` is a keyword | do not name a helper `show` |
| `deriving DecidableEq` on nested inductives | §4.9 |
| `decide` stuck on `String.toUTF8` or on `Rat` equalities | `#guard`, literal lists, `decide` over `∀ b : UInt8`; `grind` for `Rat` |
| `split at h` fails behind a `let` | pass the scrutinee as a function parameter; plain `if` chain (§1.3) |
| `simp [f]` on a well-founded `f` | `rw [f.eq_def]`, `conv => lhs; rw [f.eq_def]` (§4.3) |
| Nested `match` breaks structural recursion | `termination_by` and named matches (§3.3) |
| `fun_induction` IH names unreliable | `rename_i`, or name cases positionally and check |
| `Except` has no `BEq` | compare via pattern match in tests |
| `ByteArray` has `DecidableEq` but no `Repr` | print `.data.toList` |
| `Name.components` | needs `import Lean`; do not import `Lean` in library code (it links the compiler library into the executable) |
| View DSL block parameter typed `View μ` | type it `ViewM μ PUnit` (see `docs/probes/ViewDsl.lean` and the ledger's Gotchas) |
| `bv_decide` / `native_decide` | add a native axiom; forbidden under `Proofs`. `omega`, `grind`, `decide` add none |

Habits:

* When a unification goal looks hopeless, the hypothesis is usually in the wrong *shape*, not
  missing: restate the lemma over `restAt` (§4.1) or generalise an accumulator.
* Search before proving a helper: `lean_local_search` and `exact?` through `lean_multi_attempt`.

## 8. Hygiene

### 8.1 Forbidden constructs

`scripts/check-hygiene.sh` strips comments and string literals, then scans. In the verified
tree (everything under `LeanGtk/` except `Driver/` and `Dev/`) it rejects `IO`, `partial`,
`unsafe`, `extern`, `implemented_by`, `axiom`, `sorry`, `panic!`, `unreachable!`, any `!`
accessor (`get!`, `xs[i]!`, `.get!`, `head!`), `native_decide`, `decide +native`, `Float`, and
iteration over a hash map whose order can reach an output. Under `LeanGtk/Proofs/` it also
rejects `bv_decide`. Everywhere it rejects `sorry` and `skipKernelTC`.

* The script is the authority; a plain grep trips on prose that mentions a forbidden word.
* `scripts/test-hygiene.sh` plants violations to prove the guard catches them.
* Index with `if h : i < xs.size then xs[i] else ...` or `xs[i]?`.

### 8.2 The axiom gate

Top-level theorems may depend only on `propext`, `Classical.choice`, `Quot.sound`. The
guard checks this; it also rejects `sorryAx`. Subagents do not edit shared registries
(`LeanGtk.lean`, `Tests/Registry.lean`, `specs.csv`, ...); they report the lines to add.

### 8.3 Checking a file while others build

* Concurrent builds in one checkout are not safe. Only the orchestrator runs `lake build`,
  `lake exe ...` or any executable in the main checkout. Everyone else runs the single-file
  check, `lake env lean <file>`, which reads the already built `.olean`s of the imports.
* It can import only modules already built; a new file importing another new, unbuilt file
  says so in its report, or is developed in a git worktree, where building is free.
* A module outside every `lean_lib` glob fails with "object file ... does not exist".
* Executables live under `apps/`; a module is never both a library module and an
  executable root.

## 9. When a proof is too big

1. **Never `sorry`, never an axiom, never a weaker statement under the old name.** The
   hygiene guard rejects the first two; review rejects the third.
2. **Prove everything that is complete.** Land every lemma that compiles, each with a
   docstring.
3. **Record the remaining statements** as exact Lean statements in the ledger (Gotchas or the
   task's row), with what was tried and what blocks it.
4. **Split the task** in the ledger (`N.m` into `N.ma` components and `N.mb` main theorem)
   so a later wave can finish it. If the statement itself must change, put the decision in
   the ledger's Decisions and say what is now compared.
5. **Re-check by the cheap route first.** Before spending a day on an unprovable goal, run
   the differential test (§2 step 3) on the failing shape; a counterexample means the spec,
   the implementation or the statement is wrong, not the proof.
6. Never describe a property as proved without a checked proof.
