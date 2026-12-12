import Lean
/-!
# Probe: `do` blocks as the view builder (Plan.md §5.2)

Checked with `lake env lean docs/probes/ViewDsl.lean` (or plain `lean`) on Lean 4.36.0.
It is a feasibility probe, not library code: task 5.1 and 5.2 build the real `Node`, `ViewM`
and containers from it. What it establishes:

* a view block is `ViewM μ PUnit`; `View μ` abbreviates it; every view function returns it,
  so ordinary `do` notation needs no coercion and handler lambdas see their message type;
* `if` without `else`, `if … else`, `match`, `for` and nested containers work as statements;
* block parameters must be declared as `ViewM μ PUnit` (not `View μ`) and come first among
  the positional parameters, so `VStack (spacing := 12) do …` parses;
* a bare block needs a container (`Group do …`);
* a trailing `|>.modifier` binds to the last statement of an unparenthesised block, so the
  container is parenthesised before a trailing modifier;
* `bind% s.a.b` builds a two-way binding from a field path.
-/
namespace Probe
inductive Font | body | title deriving Repr
/-- Retained description of one node. -/
inductive Node (μ : Type) : Type where
  | text (s : String) (font : Font)
  | button (label : String) (action : μ)
  | stack (vertical : Bool) (spacing : Nat) (children : Array (Node μ))
  | padding (n : Nat) (child : Node μ)
  | disabled (b : Bool) (child : Node μ)
  | field (label : String) (text : String) (onChange : String → μ)
  | group (children : Array (Node μ))
deriving Inhabited

/-- A view block: an action that appends nodes. `View μ := ViewM μ PUnit`. -/
structure ViewM (μ : Type) (α : Type) where
  run : Array (Node μ) → α × Array (Node μ)
instance : Monad (ViewM μ) where
  pure a := ⟨fun acc => (a, acc)⟩
  bind x f := ⟨fun acc => let (a, acc) := x.run acc; (f a).run acc⟩
abbrev View (μ : Type) := ViewM μ PUnit
def ViewM.nodes (b : ViewM μ PUnit) : Array (Node μ) := (b.run #[]).2
def ViewM.emit (n : Node μ) : ViewM μ PUnit := ⟨fun acc => (⟨⟩, acc.push n)⟩
/-- Apply a wrapper to every node of a block. -/
def ViewM.mapNodes (f : Node μ → Node μ) (b : ViewM μ PUnit) : ViewM μ PUnit := ⟨fun acc => (⟨⟩, acc ++ b.nodes.map f)⟩
def ViewM.one (b : ViewM μ PUnit) : Node μ := if h : b.nodes.size = 1 then b.nodes[0] else .group b.nodes

def Text (s : String) : ViewM μ PUnit := .emit (.text s .body)
def Button (label : String) (action : μ) : ViewM μ PUnit := .emit (.button label action)
def VStack (content : ViewM μ PUnit) (spacing : Nat := 8) : ViewM μ PUnit := .emit (.stack true spacing content.nodes)
def HStack (content : ViewM μ PUnit) (spacing : Nat := 8) : ViewM μ PUnit := .emit (.stack false spacing content.nodes)
def ViewM.font (v : ViewM μ PUnit) (f : Font) : ViewM μ PUnit := v.mapNodes fun | .text s _ => .text s f | n => n
def ViewM.padding (v : ViewM μ PUnit) (n : Nat) : ViewM μ PUnit := .emit (.padding n v.one)
def ViewM.disabled (v : ViewM μ PUnit) (b : Bool := true) : ViewM μ PUnit := v.mapNodes (.disabled b)

structure Binding (α μ : Type) where
  get : α
  set : α → μ
def TextField (label : String) (b : Binding String μ) : ViewM μ PUnit := .emit (.field label b.get b.set)

structure Profile where
  first : String := "Ada"
structure Counter where
  count : Nat := 0
  profile : Profile := {}
  items : List String := ["a", "b"]
abbrev Update (σ : Type) := σ → σ

syntax "bind% " term : term
open Lean in
macro_rules
  | `(bind% $x:ident) => do
    match x.getId.components with
    | root :: rest@(_ :: _) =>
      let rootId := mkIdentFrom x root
      let path := mkIdentFrom x (rest.foldl (fun acc n => acc ++ n) Name.anonymous)
      `(Binding.mk $x (fun v => fun $rootId => { $rootId with $path:ident := v }))
    | _ => Macro.throwError "bind% expects a field path such as `s.name`"


-- (1) user-facing return type is the abbreviation; body is an application
def counterView (s : Counter) : View (Update Counter) :=
  (VStack (spacing := 12) do
    Text s!"Hello, {s.profile.first}!" |>.font .title
    TextField "First name" (bind% s.profile.first)
    HStack do
      Button "-" (fun s => { s with count := s.count - 1 }) |>.disabled (s.count == 0)
      Text (toString s.count)
      Button "+" (fun s => { s with count := s.count + 1 })
    if s.count > 10 then
      Text "That's a lot"
    for item in s.items do
      Text item)
  |>.padding 20

-- (2) body is directly a `do` block (a group of views)
def Group (content : ViewM μ PUnit) : View μ := content
def rows (s : Counter) : View (Update Counter) := Group do
  Text "first"
  if s.count > 0 then Text "positive" else Text "zero"

-- (3) match as a statement
def m1 (s : Counter) : View (Update Counter) := Group do
  match s.count with
  | 0 => Text "zero"
  | n + 1 => Text s!"succ of {n}"

-- (4) match followed by more statements, inside a container
def m2 (s : Counter) : View (Update Counter) :=
  VStack do
    match s.items with
    | [] => Text "empty"
    | x :: _ => Text x
    rows s

-- (5) a user-defined container taking a block
def Card (title : String) (content : ViewM μ PUnit) : View μ :=
  (VStack do
    Text title |>.font .title
    content)
  |>.padding 8
def useCard (s : Counter) : View (Update Counter) :=
  Card "Counter" do
    Text (toString s.count)
    Button "+" (fun s => { s with count := s.count + 1 })

def kids : Node μ → String
  | .padding n (.stack _ _ cs) => s!"padding {n} around stack of {cs.size}"
  | .stack _ _ cs => s!"bare stack of {cs.size}"
  | .group cs => s!"group of {cs.size}"
  | _ => "other"
#eval kids (counterView {}).one
#eval kids (counterView { count := 11 }).one
#eval kids (rows {}).one
#eval kids (m1 {}).one
#eval kids (m2 {}).one
#eval kids (useCard {}).one
example (s : Counter) :
    ((bind% s.profile.first : Binding String (Update Counter)).set "Bo" s).profile.first = "Bo" := rfl
end Probe
