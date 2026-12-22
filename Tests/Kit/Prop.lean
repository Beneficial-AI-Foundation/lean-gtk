import Tests.Kit.Gen

/-!
# Property checks with reported seeds

`Tests.Kit.check` runs a property on generated values and, on failure, shrinks the
counterexample and prints it with the seed that reproduces the run (Plan.md §9, task 0.5).

The seed comes from the `seed` argument, else from the environment variable `LGTK_SEED`
(decimal), else from `defaultSeed`. The run is a pure function of the seed (`runProp`), so
`LGTK_SEED=<seed> lake exe tests` replays a reported failure exactly.
-/

namespace Tests.Kit

/-- The seed used when neither the caller nor `LGTK_SEED` gives one (`"LGTK"` in ASCII). -/
def defaultSeed : Nat := 0x4c47544b

/-- Upper bound on successful shrink steps for one counterexample. -/
def shrinkFuel : Nat := 10000

/-- A failed property run. -/
structure Failure (α : Type) where
  /-- The seed of the run. -/
  seed : Nat
  /-- Index (from 0) of the first failing trial. -/
  trial : Nat
  /-- The generated counterexample. -/
  original : α
  /-- The counterexample after shrinking. -/
  shrunk : α
  /-- How many shrink steps were taken. -/
  steps : Nat

/-- Greedy shrinking: repeatedly replaces `x` by the first candidate that still fails `prop`,
at most `fuel` times. Returns the final value and the number of steps taken. -/
def shrinkLoop {α : Type} (shrink : α → List α) (prop : α → Bool) :
    Nat → α → Nat → α × Nat
  | 0, x, steps => (x, steps)
  | fuel + 1, x, steps =>
    match (shrink x).find? (fun c => !prop c) with
    | none => (x, steps)
    | some c => shrinkLoop shrink prop fuel c (steps + 1)

/-- Runs `trials` trials of `prop` on values from `gen` started at `seed`, without printing.
Returns the first failure, shrunk with `shrink`, or `none` when every trial passes. -/
def runProp {α : Type} (gen : Gen α) (prop : α → Bool) (shrink : α → List α)
    (trials seed : Nat) : Option (Failure α) :=
  let rec go : Nat → Nat → Rng → Option (Failure α)
    | 0, _, _ => none
    | k + 1, i, r =>
      let (x, r') := gen r
      if prop x then go k (i + 1) r'
      else
        let (s, steps) := shrinkLoop shrink prop shrinkFuel x 0
        some { seed, trial := i, original := x, shrunk := s, steps }
  go trials 0 (Rng.ofSeed seed)

/-- The seed to use: `LGTK_SEED` when set to a decimal number, else `defaultSeed`. A set but
unreadable value is reported and ignored. -/
def envSeed : IO Nat := do
  match (← IO.getEnv "LGTK_SEED") with
  | none => return defaultSeed
  | some s =>
    match s.toNat? with
    | some n => return n
    | none =>
      IO.eprintln s!"  warning: LGTK_SEED={s} is not a decimal number; using {defaultSeed}"
      return defaultSeed

/-- Checks a property with an explicit shrinker. Prints nothing on success and returns `0`;
on failure prints the seed, the trial and the shrunk counterexample and returns `1`. -/
def checkWith {α : Type} [ToString α] (name : String) (gen : Gen α) (shrink : α → List α)
    (prop : α → Bool) (trials : Nat := 100) (seed : Option Nat := none) : IO Nat := do
  let seed ← match seed with
    | some s => pure s
    | none => envSeed
  match runProp gen prop shrink trials seed with
  | none => return 0
  | some f =>
    IO.eprintln s!"  FAIL {name}: seed {f.seed} (rerun with LGTK_SEED={f.seed}), trial {f.trial}"
    IO.eprintln s!"    counterexample: {f.shrunk}"
    IO.eprintln s!"    shrunk in {f.steps} steps from: {f.original}"
    return 1

/-- Checks a property, shrinking with the type's `Shrink` instance. See `checkWith`. -/
def check {α : Type} [ToString α] [Shrink α] (name : String) (gen : Gen α)
    (prop : α → Bool) (trials : Nat := 100) (seed : Option Nat := none) : IO Nat :=
  checkWith name gen Shrink.shrink prop trials seed

end Tests.Kit
