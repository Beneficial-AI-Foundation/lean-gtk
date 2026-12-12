import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop
import Tests.Kit.Golden

/-!
# Test-kit self-tests

Checks the property-testing kit and golden files of task 0.5 (Plan.md §9): SplitMix64
known-answer values, determinism, generator ranges, shrinking to minimal counterexamples
(planted failures run through the non-printing `runProp`, so this suite itself passes), and a
golden-file round trip in a scratch directory under `.lake/`.
-/

namespace Tests.KitTests

open Tests.Kit

/-- A fixed seed for the planted failures. -/
def plantSeed : Nat := 20261212

/-- Pure checks of the generator, combinators and shrinking. -/
def pureChecks : IO Nat := do
  let mut fails := 0
  -- SplitMix64 reference outputs for seed 0.
  fails := fails + (← expect "splitmix64 seed 0 known answers"
    (Rng.take (Rng.ofSeed 0) 3 == [0xe220a8397b1dcdaf, 0x6e789e6aa1b965f4, 0x06c45d188009454f]))
  -- Determinism.
  let g := Gen.listOf 20 (Gen.pair (Gen.nat 1000) (Gen.int 50))
  fails := fails + (← expect "equal seeds give equal values" (g.sample 42 == g.sample 42))
  fails := fails + (← expect "different seeds give different streams"
    (Rng.take (Rng.ofSeed 42) 4 != Rng.take (Rng.ofSeed 43) 4))
  let (r1, r2) := (Rng.ofSeed 7).split
  fails := fails + (← expect "split halves differ" (Rng.take r1 4 != Rng.take r2 4))
  -- Ranges: every value in bounds, both ends reached.
  let ns := (Gen.vector 2000 (Gen.natRange 10 20)).sample 1
  fails := fails + (← expect "natRange in bounds" (ns.all (fun n => 10 ≤ n && n ≤ 20)))
  fails := fails + (← expect "natRange reaches both ends" (ns.contains 10 && ns.contains 20))
  let is := (Gen.vector 2000 (Gen.intRange (-5) 5)).sample 2
  fails := fails + (← expect "intRange in bounds" (is.all (fun i => -5 ≤ i && i ≤ 5)))
  fails := fails + (← expect "intRange reaches both ends" (is.contains (-5) && is.contains 5))
  fails := fails + (← expect "natRange with hi < lo gives lo" ((Gen.natRange 9 3).sample 5 == 9))
  let ls := (Gen.vector 500 (Gen.listOf 7 Gen.bool)).sample 3
  fails := fails + (← expect "listOf length bounded" (ls.all (·.length ≤ 7)))
  fails := fails + (← expect "listOf reaches max length" (ls.any (·.length == 7)))
  let bs := (Gen.vector 200 Gen.bool).sample 4
  fails := fails + (← expect "bool gives both values" (bs.contains true && bs.contains false))
  let fs := (Gen.vector 200 (Gen.frequency (Gen.pure 0) [(0, Gen.pure 1), (3, Gen.pure 2)])).sample 5
  fails := fails + (← expect "frequency skips weight 0" (fs.all (· == 2)))
  let os := (Gen.vector 300 (Gen.oneOf (Gen.pure 0) [Gen.pure 1, Gen.pure 2])).sample 6
  fails := fails + (← expect "oneOf picks every option" (os.contains 0 && os.contains 1 && os.contains 2))
  -- Shrink candidates are strictly smaller.
  fails := fails + (← expect "shrinkNat candidates smaller"
    ((List.range 300).all (fun n => (shrinkNat n).all (· < n))))
  fails := fails + (← expect "shrinkNat 100 halving sequence"
    (shrinkNat 100 == [0, 50, 75, 88, 94, 97, 99]))
  -- Planted failures shrink to the minimal counterexample.
  let natFail := runProp (Gen.nat 1000000) (fun n => n < 50) shrinkNat 100 plantSeed
  fails := fails + (← expect "nat: n < 50 shrinks to 50" ((natFail.map (·.shrunk)) == some 50))
  let intFail := runProp (Gen.int 1000000) (fun i => i > -50) shrinkInt 100 plantSeed
  fails := fails + (← expect "int: i > -50 shrinks to -50" ((intFail.map (·.shrunk)) == some (-50)))
  let listFail := runProp (Gen.listOf 30 (Gen.nat 1000)) (fun xs => xs.length < 3)
    Shrink.shrink 100 plantSeed
  fails := fails + (← expect "list: length < 3 shrinks to [0, 0, 0]"
    ((listFail.map (·.shrunk)) == some [0, 0, 0]))
  let pairFail := runProp (Gen.pair (Gen.nat 1000) (Gen.nat 1000)) (fun (a, b) => a + b < 100)
    Shrink.shrink 100 plantSeed
  fails := fails + (← expect "pair: a + b < 100 shrinks to a sum of exactly 100"
    ((pairFail.map (fun f => f.shrunk.1 + f.shrunk.2)) == some 100))
  fails := fails + (← expect "failure records its seed" ((natFail.map (·.seed)) == some plantSeed))
  fails := fails + (← expect "passing property gives no failure"
    (runProp (Gen.nat 100) (fun n => n ≤ 100) shrinkNat 500 plantSeed).isNone)
  -- `check` on true properties prints nothing and returns 0.
  fails := fails + (← check "natRange property" (Gen.natRange 3 8) (fun n => 3 ≤ n && n ≤ 8))
  fails := fails + (← check "list reverse involutive" (Gen.listOf 20 (Gen.int 100))
    (fun xs => xs.reverse.reverse == xs))
  -- firstDiff.
  let b := ByteArray.mk #[1, 2, 3, 4]
  fails := fails + (← expect "firstDiff equal" (firstDiff b b == none))
  fails := fails + (← expect "firstDiff middle" (firstDiff b (ByteArray.mk #[1, 2, 9, 4]) == some 2))
  fails := fails + (← expect "firstDiff prefix" (firstDiff b (ByteArray.mk #[1, 2, 3]) == some 3))
  fails := fails + (← expect "firstDiff empty" (firstDiff ByteArray.empty b == some 0))
  return fails

/-- Golden round trip in `.lake/tmp-kit-tests` (removed before and after). -/
def goldenChecks : IO Nat := do
  let root : System.FilePath := ".lake" / "tmp-kit-tests"
  if ← root.pathExists then IO.FS.removeDirAll root
  let path : System.FilePath := "sub" / "a.bin"
  let v1 := ByteArray.mk #[1, 2, 3, 4]
  let v2 := ByteArray.mk #[1, 2, 7, 4]
  let mut fails := 0
  fails := fails + (← expect "golden: missing fails without update"
    ((← goldenCheck root path v1 false) == .missing))
  fails := fails + (← expect "golden: missing not created without update"
    !(← (root / path).pathExists))
  fails := fails + (← expect "golden: update writes" ((← goldenCheck root path v1 true) == .written))
  fails := fails + (← expect "golden: written file matches" ((← goldenCheck root path v1 false) == .same))
  fails := fails + (← expect "golden: difference reported at byte 2"
    ((← goldenCheck root path v2 false) == .differs 2 4 4))
  fails := fails + (← expect "golden: shorter output reported at byte 3"
    ((← goldenCheck root path (ByteArray.mk #[1, 2, 3]) false) == .differs 3 4 3))
  fails := fails + (← expect "golden: update rewrites" ((← goldenCheck root path v2 true) == .written))
  fails := fails + (← expect "golden: rewritten file matches" ((← goldenCheck root path v2 false) == .same))
  fails := fails + (← expect "golden: update of equal file is a no-op"
    ((← goldenCheck root path v2 true) == .same))
  IO.FS.removeDirAll root
  return fails

/-- The test kit's self-tests. -/
def suite : Suite where
  name := "kit"
  run := do
    return (← pureChecks) + (← goldenChecks)

end Tests.KitTests
