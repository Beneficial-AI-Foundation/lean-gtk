import LeanGtk.Text.Fast.Boundaries
import Tests.Kit.Suite

/-! # Hard-line scans and contextual fallback (Plan.md §4.4 T-4, §8.3 S5, §8.4 P-1) -/

namespace Tests.Text.FastBoundaries
open LeanGtk.Unicode.LineBreak

@[noinline] private def reference (s : String) := boundaries s

section
attribute [local csimp] boundaries_eq_fast

@[noinline] private def selected (s : String) := boundaries s
end

private def ascii : Bool := Id.run do
  for i in [:128] do
    for j in [:128] do
      let text := String.ofList ['a',Char.ofNat i,Char.ofNat j,'\n','X']
      unless selected text == reference text do return false
  return true

private def typing : Bool := Id.run do
  let text := String.intercalate "\n" (List.replicate 10000 "a") ++ "xyxyxy"
  let flags := selected text
  unless flags == reference text && flags.size == 20006 do return false
  for i in [:flags.size] do
    let expected := i == 20005 || (i > 0 && i < 19999 && i % 2 == 0)
    unless flags[i]? == some expected do return false
  return true

/-- Exercise the compiled selector at both lookahead edges, across all ASCII
pairs and on non-ASCII cases that require the original contextual scan. -/
def suite : Suite where
  name := "text.fastBoundaries"
  run := do
    let mut n ← expect "start and terminal flags" (selected "" == #[true] &&
      selected "\n" == #[false,true] && selected "\n\nX" == #[false,true,true,true] &&
      selected "AbC" == #[false,false,false,true])
    n := n + (← expect "all ASCII pairs with context" ascii)
    n := n + (← expect "Unicode fallback" (["a\r\nb","a\u0301b","👩‍💻\nabc","🇨🇦🇺🇸","字。字","אב12"]
      |>.all fun s => selected s == reference s))
    n := n + (← expect "S5 hard lines followed by typed text" typing)
    return n

end Tests.Text.FastBoundaries
