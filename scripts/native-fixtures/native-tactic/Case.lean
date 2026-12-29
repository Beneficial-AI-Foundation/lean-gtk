import LeanGtk.Driver.Posix

/-! Lean 4.36 checks that a constructor is private in the notations and in the name, but not in the tactic
`constructor` and not when a structure extends the type. So this file compiles, and only
`scripts/envscan.lean` refuses it. `lawful` is the control: it uses the same types and is not reported. -/

open LeanGtk.X11.Native LeanGtk.Driver

def forgedConnect : DisplayConnect := by constructor; exact 7
def forgedRead : AuthorityRead := by
  constructor
  case path => exact "/etc/passwd"
  case required => exact true
  case number => exact 0
  case most => exact 0
def forgedPlan (c : DisplayConnect) : Plan := by
  constructor
  case authority => exact none
  case connect => exact c
  case screen => exact 0
def forgedSocket (closed : Std.Mutex Bool) : Posix.Socket := by constructor <;> first | exact closed | exact 7

structure Numbered where
  number : UInt32
structure Extended extends DisplayConnect where
  more : Nat := 0
def forgedParent : Extended := {number := 7}
/-- Both parents have the field, so Lean writes a function that builds the second one. -/
structure Merged extends Numbered, DisplayConnect

def lawful (p : Plan) : DisplayConnect := p.connect
