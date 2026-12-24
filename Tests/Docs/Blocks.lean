import Tests.Kit.Suite

/-! # Code blocks of the documentation (Plan.md §9)

A page of `docs/` shows code that this repository compiles. In the page, a comment names the
source of the `lean` block that follows it:

    <!-- code: Tests/Tutorial/Input.lean#input -->

In the source, the same lines stand between `-- doc: input` and `-- tutorial: end`.
`check` compares the two and rejects a `lean` block without a source, so a page cannot show
code that no longer compiles. A block after `<!-- project: NAME -->` is a file of the project
that `scripts/check-tutorial.sh` builds. -/

namespace Tests.Docs

/-- A fenced `lean` block, or any block with a source comment. -/
structure Block where
  /-- Line of the opening fence, from 1. -/
  line : Nat
  /-- The comment before the block, without the markers. -/
  source? : Option String
  /-- Contents, one entry for each line. -/
  text : List String

/-- The blocks of a Markdown page. A source comment belongs to the next block only. -/
def blocks (page : String) : List Block := Id.run do
  let mut out := []
  let mut source? : Option String := none
  let mut inside : Option (Block × Bool) := none
  let mut n := 0
  for line in page.splitOn "\n" do
    n := n + 1
    match inside with
    | some (b,keep) =>
      if line.startsWith "```" then
        if keep then out := {b with text := b.text.reverse} :: out
        inside := none
      else inside := some ({b with text := line :: b.text},keep)
    | none =>
      if line.startsWith "```" then
        inside := some (⟨n,source?,[]⟩,line.startsWith "```lean" || source?.isSome)
        source? := none
      else if line.startsWith "<!-- " && line.endsWith " -->" then
        source? := some ((line.drop 5).dropEnd 4).toString
      else if !line.trimAscii.isEmpty then source? := none
  return out.reverse

/-- The lines of a source file between the marks for `name`. -/
def region (file name : String) : Option (List String) := do
  let rest := (file.splitOn "\n").dropWhile (· != s!"-- doc: {name}")
  guard (!rest.isEmpty)
  let body := (rest.drop 1).takeWhile (· != "-- doc: end")
  guard (body.length + 1 < rest.length)
  return body

/-- Count the blocks of a page that differ from their source or have none. -/
def check (page : System.FilePath) : IO Nat := do
  let mut failures := 0
  let bs := blocks (← IO.FS.readFile page)
  failures := failures + (← expect s!"{page}: no code blocks" (!bs.isEmpty))
  for b in bs do
    let at_ := s!"{page}:{b.line}"
    match b.source?.map (·.splitOn ": ") with
    | some ["project",_] => pure ()
    | some ["code",place] =>
      let [path,name] := place.splitOn "#"
        | failures := failures + (← expect s!"{at_}: bad source {place}" false); continue
      if !(← System.FilePath.pathExists path) then
        failures := failures + (← expect s!"{at_}: no file {path}" false)
      else
        let found := region (← IO.FS.readFile path) name
        failures := failures + (← expect s!"{at_}: differs from {place}" (found == some b.text))
    | _ => failures := failures + (← expect s!"{at_}: a lean block without a source" false)
  return failures

end Tests.Docs
