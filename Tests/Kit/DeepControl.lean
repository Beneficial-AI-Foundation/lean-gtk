/-! # Planted functions for the reader of compiled calls (`Tests/Kit/DeepCalls.lean`)

One of each kind that the reader has to tell apart. Nothing else uses them. -/

namespace Tests.Kit.DeepControl

/-- The addition waits for the call. -/
def adds : List Nat → Nat
  | [] => 0
  | x :: xs => x + adds xs

/-- The call is the last action. -/
def loops : List Nat → Nat → Nat
  | [],n => n
  | x :: xs,n => loops xs (n + x)

/-- A tree. -/
inductive Tree where
  /-- A node with its children. -/
  | node (below : List Tree)

mutual
/-- The loop over the children waits for each child. -/
def Tree.count : Tree → Nat
  | .node below => 1 + Tree.countAll below
/-- The loop over the children. -/
def Tree.countAll : List Tree → Nat
  | [] => 0
  | t :: ts => t.count + Tree.countAll ts
end

/-- The library's loop is a tail call and stays one here. -/
def folds (xs : List Nat) : Nat := xs.foldl (· + ·) 0

/-- The call is hidden in a loop of the library that was specialized for this function. -/
def sums (xs : List Nat) : Nat := xs.sum

/-- The library compiled its own pairing of lists, and that one is no loop. -/
def pairs (xs : List Nat) : List (Nat × Nat) := xs.zip xs

end Tests.Kit.DeepControl
