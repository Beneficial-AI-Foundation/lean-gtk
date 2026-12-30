import LeanGtk.Core.Depth
import LeanGtk.Backend.DBus.Client
import Std.Data.TreeMap.Lemmas

/-! # Pure D-Bus object exports (Plan.md §4.9, §4.10)

[D-Bus method calls](https://dbus.freedesktop.org/doc/dbus-specification.html#type-system).
Install a snapshot of handlers. A handler can return an action identifier
alongside the response for the application to interpret with the original
arguments, including calls that suppress a reply. No mutable object state
is stored in the routing table.
-/

namespace LeanGtk.DBus.Export
open Wire

/-- Read a validated path, string or signature header. -/
def text (m : Message) (field : UInt8) : Option String :=
  match Message.lookup m.fields field with
  | some (.atom (.string s)) | some (.atom (.objectPath s)) | some (.atom (.signature s)) => some s
  | _ => none

/-- Omit the signature field when the body is empty. -/
def withSignature (tag : String) (fields : List Wire.Value) : List Wire.Value :=
  if tag.isEmpty then fields else Message.field 8 "g" (.atom (.signature tag)) :: fields

/-- A successful call returns the declared result type and may request
a local action. Errors carry a bus error name and diagnostic string. -/
inductive Answer where
  | returned (body : List Wire.Value) (action : Option UInt32 := none)
  | failed (name reason : String)

/-- Export one method from an immutable application snapshot. The sender
is the bus-validated identity of the caller. -/
structure Method where
  path : String
  interface : String
  member : String
  input : String := ""
  output : String := ""
  handle : String → List Wire.Value → Answer

private abbrev Interfaces := Std.TreeMap String Method
private abbrev Members := Std.TreeMap String Interfaces

/-- An exact path, member and interface index. -/
structure Table where
  private mk ::
  private paths : Std.TreeMap String Members

/-- An application with no exports still replies to unknown calls. -/
def empty : Table := ⟨∅⟩

/-- Reject duplicate routes, malformed names and invalid signatures before
publishing a new table. Count methods and their aggregate declaration bytes. -/
def build (lim : Limits) (methods : List Method) : Result Table := do
  lim.check .nodes methods.length
  let mut table := empty.paths
  let mut total := 0
  for m in methods do
    total := total + m.path.utf8ByteSize + m.interface.utf8ByteSize +
      m.member.utf8ByteSize + m.input.utf8ByteSize + m.output.utf8ByteSize
    lim.check .displayReply total
    if !validObjectPath m.path || !validInterface m.interface || !validMember m.member ||
        m.interface == "org.freedesktop.DBus.Local" || m.path == "/org/freedesktop/DBus/Local" then
      throw (.invalidArgument "invalid D-Bus export")
    let _ ← Signature.ofString m.input
    let _ ← Signature.ofString m.output
    let members := table[m.path]?.getD ∅
    let interfaces := members[m.member]?.getD ∅
    if interfaces.contains m.interface then throw (.invalidArgument "duplicate D-Bus export")
    table := table.insert m.path (members.insert m.member (interfaces.insert m.interface m))
  return ⟨table⟩

private def error (kind : String) : Answer :=
  .failed ("org.freedesktop.DBus.Error." ++ kind) kind

private def invoke (table : Table) (sender : String) (m : Message) : String × Answer := Id.run do
  let some members := table.paths[(text m 1).getD ""]? | return ("",error "UnknownObject")
  let some interfaces := members[(text m 3).getD ""]? | return ("",error "UnknownMethod")
  let method := match text m 2 with
    | some name => interfaces[name]?
    | none => if interfaces.size == 1 then interfaces.toList.head?.map Prod.snd else none
  let some handler := method | return ("",error "UnknownMethod")
  if (text m 8).getD "" != handler.input then return ("",error "InvalidArgs")
  return (handler.output,handler.handle sender m.body)

/-- Deliver the action independently of whether a reply is permitted. -/
structure Response where
  action : Option UInt32
  reply : Option Message

/-- Dispatch a validated call. Route returns and errors to SENDER with
the incoming serial in REPLY_SERIAL. Client.emit assigns the new serial. -/
def Table.route (table : Table) (sender : String) (m : Message) : Response :=
  let (tag,answer) := invoke table sender m
  let fields := [Message.field 5 "u" (.atom (.uint32 m.serial)),
    Message.field 6 "s" (.atom (.string sender))]
  let send := fun (kind : UInt8) fs body =>
    if m.flags &&& 1 == 1 then none
    else some (Message.mk m.endian kind 1 0 fs body)
  match answer with
  | .returned body action => ⟨action,send 2 (withSignature tag fields) body⟩
  | .failed name reason =>
    let fs := Message.field 4 "s" (.atom (.string name)) :: fields
    ⟨none,send 3 (withSignature "s" fs) [.atom (.string reason)]⟩

/-- The bytes that declare a method: its path, its names and its signatures. -/
def Method.bytes (m : Method) : Nat :=
  m.path.utf8ByteSize + m.interface.utf8ByteSize + m.member.utf8ByteSize + m.input.utf8ByteSize + m.output.utf8ByteSize

/-- The empty table, or one that was made of at most `nodes` methods, whose declarations have at most
`displayReply` bytes together (Plan.md §4.1 S-6). -/
def Table.Small (lim : Limits) (t : Table) : Prop :=
  t = empty ∨ ∃ methods, build lim methods = .ok t ∧ methods.length ≤ lim.nodes ∧
    (methods.map Method.bytes).sum ≤ lim.displayReply

/-- S-6. `build` accepts at most `nodes` methods, with declarations of at most `displayReply` bytes together. -/
theorem build_bounds {lim : Limits} {methods : List Method} {t : Table} (ok : build lim methods = .ok t) :
    methods.length ≤ lim.nodes ∧ (methods.map Method.bytes).sum ≤ lim.displayReply := by
  simp only [build,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i few
  split at ok <;> try contradiction
  rename_i loop
  refine ⟨(Limits.check_eq_ok_iff ..).mp few,?_⟩
  have h := Nested.loop_ok (fun (front : List Method) (a : Std.TreeMap String Members × Nat) =>
      a.2 = (front.map Method.bytes).sum ∧ a.2 ≤ lim.displayReply) (by exact ⟨rfl,Nat.zero_le _⟩) (by
    intro front m a s _ h step
    repeat' first | contradiction | split at step
    all_goals
      cases step
      refine ⟨_,rfl,?_,(Limits.check_eq_ok_iff ..).mp (by assumption)⟩
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
        Method.bytes,h.1]
      omega) loop
  exact h.1 ▸ h.2

/-- S-6. Every table that `build` makes. -/
theorem build_small {lim : Limits} {methods : List Method} {t : Table} (ok : build lim methods = .ok t) :
    t.Small lim := .inr ⟨methods,ok,build_bounds ok⟩

end LeanGtk.DBus.Export
