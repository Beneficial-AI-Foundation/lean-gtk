import LeanGtk.A11y.Tree
import LeanGtk.App.WindowRoster
import LeanGtk.Backend.DBus.Export
import LeanGtk.Core.Depth

/-! # AT-SPI accessible objects (Plan.md §3.7, §4.9, §4.10)

[Accessible.xml](https://github.com/GNOME/at-spi2-core/blob/main/xml/Accessible.xml),
[roles and states](https://github.com/GNOME/at-spi2-core/blob/main/atspi/atspi-constants.h).
The synthetic application root owns an ordered forest of window presentations.
Thread the previous snapshot through every publication on the same connection.
Only uninterrupted lifetimes retain their paths. Public paths and IDs never
contain model keys. Test-only identity export requires an explicit grant.
-/
namespace LeanGtk.AtSpi
open DBus A11y WindowRoster

/-- Required application path. -/
def root := "/org/a11y/atspi/accessible/root"

/-- AT-SPI Accessible interface version 1. -/
def accessible := "org.a11y.atspi.Accessible"

/-- Properties shared by every interface on a single path. -/
def properties := "org.freedesktop.DBus.Properties"

/-- AT-SPI object reference, including the connection's unique name. -/
def reference (bus path : String) : Wire.Value :=
  .record [.atom (.string bus),.atom (.objectPath path)]

/-- Wire role numbers and English names. Each toolkit role has a distinct code. -/
def role : Role → UInt32 × String
  | .group => (99,"grouping")
  | .staticText => (116,"static")
  | .image => (27,"image")
  | .button => (43,"button")
  | .link => (88,"link")
  | .textField => (79,"entry")
  | .secureField => (40,"password text")
  | .checkBox => (7,"check box")
  | .radioButton => (44,"radio button")
  | .switch => (130,"switch")
  | .slider => (51,"slider")
  | .progressBar => (42,"progress bar")
  | .separator => (50,"separator")
  | .scrollView => (49,"scroll pane")
  | .list => (31,"list")
  | .listItem => (32,"list item")
  | .disclosure => (62,"toggle button")
  | .tab => (37,"page tab")
  | .tabGroup => (38,"page tab list")
  | .menu => (33,"menu")
  | .menuItem => (35,"menu item")
  | .comboBox => (11,"combo box")
  | .spinButton => (52,"spin button")
  | .toolbar => (63,"tool bar")
  | .heading => (83,"heading")
  | .window => (69,"window")

/-- State set, low word first. CHECKABLE and EXPANDABLE distinguish
a false value from an absent property, including on hidden controls. A password
field is EDITABLE for its user, although no request can set its value. -/
def states (e : Entry) : UInt32 × UInt32 :=
  let bit := fun (on : Bool) (i : UInt32) => if on then (1 : UInt32) <<< i else 0
  let editable := e.actions.contains .setValue || e.role == .secureField && e.actions.contains .focus
  (bit (e.checked == some true) 4 ||| bit (e.expanded == some false) 5 |||
   bit editable 7 ||| bit (!e.disabled) 8 |||
   bit e.expanded.isSome 9 ||| bit (e.expanded == some true) 10 |||
   bit (e.actions.contains .focus) 11 ||| bit e.focused 12 ||| bit (!e.disabled) 24 |||
   bit (!e.hidden) 25 ||| bit (!e.hidden) 30, bit e.checked.isSome 9)

-- Length in UTF-8 bytes, colon, payload. The private test representation
-- rejects embedded NUL because AccessibleId is a D-Bus string.
private def field (s : String) := toString s.utf8ByteSize ++ ":" ++ s
private def count (n : Nat) := toString n ++ ":"

private def keyText : LeanGtk.Value → String
  | .unit => "u"
  | .bool b => if b then "t" else "f"
  | .int i => "i" ++ field (toString i)
  | .string s => "s" ++ field s
  | .bytes b => "b" ++ count b.size ++ b.data.foldl (fun s n => s ++ count n.toNat) ""
  | .variant t p => "v" ++ field t ++ keyText p
  | .list xs => xs.attach.foldl (fun s x => s ++ keyText x.val) ("l" ++ count xs.length)
  | .record xs => xs.attach.foldl (fun s ⟨(name,value),_mem⟩ => s ++ field name ++ keyText value)
      ("r" ++ count xs.length)
termination_by v => sizeOf v
decreasing_by
  · simp; omega
  · have h := List.sizeOf_lt_of_mem x.property; simp at *; omega
  · have h := List.sizeOf_lt_of_mem _mem; simp at *; omega

private def keyItems (xs : List LeanGtk.Value) (rest : List (String × LeanGtk.Value)) := xs.map (("",·)) ++ rest
private def keyFields (xs rest : List (String × LeanGtk.Value)) := xs.map (fun x => (field x.1,x.2)) ++ rest

private theorem items_size (xs : List LeanGtk.Value) : (xs.map fun y => 1 + sizeOf y).sum < sizeOf xs := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp; omega

private theorem fields_size (xs : List (String × LeanGtk.Value)) :
    (xs.map fun y => 1 + sizeOf y.2).sum < sizeOf xs := by
  induction xs with
  | nil => simp
  | cons y ys ih => obtain ⟨s,y⟩ := y; simp at *; omega

-- A key can have values inside values to any depth (review/PLAN.md §7c). `out` gets the text of each value with the
-- text before it, and the list keeps what is still to write.
private def keyEmit : List (String × LeanGtk.Value) → String → String
  | [],out => out
  | (before,v)::rest,out => match v with
    | .variant t p => keyEmit (("",p)::rest) (out ++ before ++ "v" ++ field t)
    | .list xs => keyEmit (keyItems xs rest) (out ++ before ++ "l" ++ count xs.length)
    | .record xs => keyEmit (keyFields xs rest) (out ++ before ++ "r" ++ count xs.length)
    | v => keyEmit rest (out ++ before ++ keyText v)
termination_by work => (work.map fun x => 1 + sizeOf x.2).sum
decreasing_by
  · simp; omega
  · have := items_size xs
    simp [keyItems,Function.comp_def]; omega
  · have := fields_size xs
    simp [keyFields,Function.comp_def]; omega
  · simp only [List.map_cons,List.sum_cons]; omega

private theorem fold_text {α : Type} (f : α → String) (xs : List α) (s : String) :
    xs.foldl (fun s x => s ++ f x) s = s ++ String.join (xs.map f) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,String.join_cons,String.append_assoc]

private theorem keyEmit_eq (work : List (String × LeanGtk.Value)) (out : String) :
    keyEmit work out = out ++ String.join (work.map fun x => x.1 ++ keyText x.2) := by
  induction work, out using keyEmit.induct with
  | case1 => simp [keyEmit]
  | case2 out before rest t p ih =>
    rw [keyEmit,ih]
    simp [keyText,String.append_assoc]
  | case3 out before rest xs ih =>
    rw [keyEmit,ih]
    simp [keyText,keyItems,fold_text,String.append_assoc,Function.comp_def]
  | case4 out before rest xs ih =>
    rw [keyEmit,ih]
    have : xs.attach.map (fun x => field x.1.1 ++ keyText x.1.2) = xs.map fun x => field x.1 ++ keyText x.2 := by
      rw [show (fun x : {x // x ∈ xs} => field x.1.1 ++ keyText x.1.2) =
        (fun x => field x.1 ++ keyText x.2) ∘ Subtype.val from rfl,← List.map_map,List.attach_map_subtype_val]
    simp [keyText,keyFields,fold_text,String.append_assoc,Function.comp_def,this]
  | case5 out before rest v _ _ _ ih =>
    rw [keyEmit.eq_def]
    split <;> simp_all [String.append_assoc]

private def keyTextLoop (v : LeanGtk.Value) : String := keyEmit [("",v)] ""

@[csimp] private theorem keyText_eq : @keyText = @keyTextLoop := by
  funext v
  simp [keyTextLoop,keyEmit_eq]

private def kindText : NodeKind → String
  | .custom t => "custom:" ++ t
  | .group => "group" | .text => "text" | .button => "button" | .textField => "textField"
  | .image => "image" | .spacer => "spacer" | .vstack => "vstack" | .hstack => "hstack"
  | .zstack => "zstack" | .grid => "grid" | .scrollView => "scrollView"
  | .padding => "padding" | .frame => "frame" | .background => "background"
  | .overlay => "overlay" | .stateful => "stateful" | .forEach => "forEach"
  | .environment => "environment"

/-- Private parity format: v1, counted kind, optional tag (- or + and counted
text), component count, then leaf-first position p/count or key k/typed value.
Counts end in a colon. Counted strings use UTF-8 byte lengths. Key type tags
are u/t/f, i/s with counted signed decimal or text, b/l/r with member count
and byte counts, values or counted names plus values, v with name and value. -/
def parityId (id : NodeId) : String :=
  let tag := id.stateTag.elim "-" (fun s => "+" ++ field s)
  let start := "v1" ++ field (kindText id.kind) ++ tag ++ count id.path.reversed.length
  id.path.reversed.foldl (fun s part => s ++ match part with
    | .position i => "p" ++ count i
    | .key v => "k" ++ keyText v) start

local instance : Hashable NodeId := ⟨fun id =>
  id.path.reversed.foldl (fun h part => mixHash h (match part with
    | .position i => hash i
    | .key (.string s) => hash s
    | .key (.int n) => hash n
    | .key v => hash v.toText)) (hash id.stateTag)⟩

/-- Link information used by all interfaces, in presentation order. The
application object has no window owner or associated entry. -/
structure Object where
  path : String
  target : Option (Owner × Entry)
  parent : Option String
  index : Int32
  children : Array String
  name : String
  accessibleId : String

/-- Reuse only across complete consecutive snapshots of one connection. -/
structure Snapshot where
  private mk ::
  bus : String
  objects : Array Object
  private paths : Std.HashMap (Owner × NodeId) (String × Nat)
  private next : Nat

/-- Resolve an identity only in its original window generation. -/
def Snapshot.path? (s : Snapshot) (owner : Owner) (id : NodeId) : Option String :=
  s.paths[(owner,id)]?.map Prod.fst

/-- Runtime birth frame, including changes hidden by snapshot coalescing. -/
def Snapshot.birth? (s : Snapshot) (owner : Owner) (id : NodeId) : Option Nat :=
  s.paths[(owner,id)]?.map Prod.snd

private def checkText (lim : Limits) (s : String) : Result Unit := do
  lim.check .paragraphBytes s.utf8ByteSize
  if s.contains '\x00' then throw (.invalidArgument "NUL in AT-SPI string")

private def checkChildren (lim : Limits) (n : Nat) : Result Unit := do
  lim.check .children n
  if n > 0x7fffffff then throw (.invalidArgument "AT-SPI child count exceeds int32")

private def checkEntry (lim : Limits) (e : Entry) : Result Unit := do
  checkText lim e.name
  if let some v := e.value then
    checkText lim v
    if e.role == .secureField && !v.toList.all (· == '•') then
      throw (.invalidArgument "unmasked AT-SPI password")
  if (e.hidden || e.disabled) && !e.actions.isEmpty || e.actions.eraseDups != e.actions then
    throw (.invalidArgument "invalid AT-SPI action set")

-- What the walk over the windows has collected.
private structure Walk where
  next : Nat
  paths : Std.HashMap (Owner × NodeId) (String × Nat) := ∅
  app : Object
  nodes : Array Object := #[]
  bytes : Nat
  edges : Nat

-- The nodes that a parent has announced and that have not come yet, each with the path of the parent, its place and
-- its level.
private abbrev Announced := List (NodeId × String × Nat × Nat)

private def visit (birth : Owner → NodeId → Nat) (lim : Limits) (previous : Option Snapshot) (privateIds : Bool)
    (owner : Owner) (e : Entry) : Walk × Announced → Result (Walk × Announced)
  | (_,[]) => throw (.invalidArgument "extra AT-SPI node")
  | (⟨next,paths,app,nodes,bytes,edges⟩,(id,parent,index,depth)::rest) => do
    if id != e.id || paths.contains (owner,id) then throw (.invalidArgument "AT-SPI identity")
    lim.check .treeDepth depth
    lim.check .treeDepth id.path.reversed.length
    checkChildren lim e.children.size
    let edges := edges + e.children.size
    lim.check .nodes (edges+1)
    checkEntry lim e
    let stamp := birth owner id
    let old := previous.bind fun prev =>
      if prev.birth? owner id == some stamp then prev.path? owner id else none
    let path := old.getD ("/org/a11y/atspi/accessible/n" ++ toString next)
    let aid := if privateIds then parityId id else path
    checkText lim aid
    let bytes := bytes + path.utf8ByteSize + e.name.utf8ByteSize + aid.utf8ByteSize +
      (e.value.getD "").utf8ByteSize
    lim.check .displayReply bytes
    return (⟨if old.isNone then next+1 else next,paths.insert (owner,id) (path,stamp),
        if depth == 1 then {app with children := app.children.push path} else app,
        nodes.push ⟨path,some (owner,e),some parent,index.toInt32,#[],e.name,aid⟩,bytes,edges⟩,
      e.children.toList.zipIdx.foldr (fun (child,i) xs => (child,path,i,depth+1)::xs) rest)

private def visitWindow (birth : Owner → NodeId → Nat) (lim : Limits) (previous : Option Snapshot)
    (privateIds : Bool) (window : Owner × Tree) (w : Walk) : Result Walk := do
  let mut state : Walk × Announced := (w,[(window.2.root,root,w.app.children.size,1)])
  for e in window.2.entries do state ← visit birth lim previous privateIds window.1 e state
  if !state.2.isEmpty then throw (.invalidArgument "missing AT-SPI child")
  return state.1

-- The paths of the children are known only at the end.
private def link (paths : Std.HashMap (Owner × NodeId) (String × Nat)) (o : Object) : Result Object := do
  let some (owner,e) := o.target | throw (.invalidArgument "missing AT-SPI owner")
  let children ← e.children.mapM fun child => do
    let some (path,_) := paths[(owner,child)]? | throw (.invalidArgument "unknown AT-SPI child")
    return path
  return {o with children}

/-- Validate preorder by consuming the exact next expected identity.
Reject dangling, repeated, cyclic and disconnected nodes. For parity tests
only, opt in to revealing retained keys as AccessibleId on a private bus. -/
def buildWithBirth (birth : Owner → NodeId → Nat) (lim : Limits) (bus name : String) (windows : List (Owner × Tree))
    (previous : Option Snapshot := none) (privateIds : Bool := false) : Result Snapshot := do
  if !Wire.validUniqueName bus || previous.any (·.bus != bus) then
    throw (.invalidArgument "AT-SPI connection identity")
  checkText lim name
  checkChildren lim windows.length
  lim.check .nodes (windows.length+1)
  let mut owners : Std.HashSet Owner := ∅
  let mut walk : Walk := {
    next := previous.map (·.next) |>.getD 0
    app := ⟨root,none,none,-1,#[],name,"application"⟩
    bytes := name.utf8ByteSize
    edges := windows.length }
  for window in windows do
    if owners.contains window.1 then throw (.invalidArgument "duplicate AT-SPI window")
    owners := owners.insert window.1
    walk ← visitWindow birth lim previous privateIds window walk
  let nodes ← walk.nodes.mapM (link walk.paths)
  return ⟨bus,#[walk.app] ++ nodes,walk.paths,walk.next⟩

/-- The text of an object: its path, its name, its public identity and its value. For the application only the name,
because its path and its identity are fixed. -/
def Object.bytes (o : Object) : Nat := match o.target with
  | none => o.name.utf8ByteSize
  | some (_,e) => o.path.utf8ByteSize + o.name.utf8ByteSize + o.accessibleId.utf8ByteSize +
    (e.value.getD "").utf8ByteSize

/-- How many identities a snapshot remembers. -/
def Snapshot.identities (s : Snapshot) : Nat := s.paths.size

/-- S-6. The table of the accessibility service has at most `nodes` objects and identities, at most twice as many links
to children, and texts of `displayReply` bytes beside the name of the application. -/
structure Snapshot.Small (lim : Limits) (s : Snapshot) : Prop where
  /-- The objects, with the application. -/
  objects : s.objects.size ≤ lim.nodes
  /-- The identities that the next snapshot can take over. -/
  identities : s.identities ≤ lim.nodes
  /-- The lists of children. -/
  links : (s.objects.toList.map fun o => o.children.size).sum ≤ 2 * lim.nodes
  /-- The texts. -/
  texts : (s.objects.toList.map Object.bytes).sum ≤ lim.displayReply + lim.paragraphBytes

private def linked (o : Object) : Nat := (o.target.map fun x => x.2.children.size).getD 0

-- The walk after `b` windows, where `a` nodes were announced and have not come yet, all roots included.
private structure Walk.Good (lim : Limits) (name : String) (w : Walk) (a b : Nat) : Prop where
  count : w.nodes.size + a = w.edges + b
  room : w.edges + 1 ≤ lim.nodes
  known : w.paths.size ≤ w.nodes.size
  links : (w.nodes.toList.map linked).sum ≤ w.edges
  text : w.bytes = name.utf8ByteSize + (w.nodes.toList.map Object.bytes).sum
  fits : w.bytes ≤ lim.displayReply + lim.paragraphBytes
  target : w.app.target = none
  named : w.app.name = name
  below : w.app.children.size ≤ w.nodes.size

private theorem list_ok {α β : Type} {f : α → Result β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) (g : β → Nat) (h : α → Nat) (one : ∀ x y, f x = .ok y → g y = h x) :
    ys.length = xs.length ∧ (ys.map g).sum = (xs.map h).sum := by
  induction xs generalizing ys with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    have rest := ih rest
    simp only [List.length_cons,List.map_cons,List.sum_cons,rest.1,rest.2,one _ _ first,and_self]

private theorem array_ok {α β : Type} {f : α → Result β} {xs : Array α} {ys : Array β}
    (ok : xs.mapM f = .ok ys) : xs.toList.mapM f = .ok ys.toList := by
  rw [← Array.toList_mapM,ok]
  rfl

private theorem visit_good {birth : Owner → NodeId → Nat} {lim : Limits} {previous : Option Snapshot}
    {privateIds : Bool} {owner : Owner} {e : Entry} {s t : Walk × Announced} {name : String} {n b : Nat}
    (h : s.1.Good lim name (s.2.length + n) b) (ok : visit birth lim previous privateIds owner e s = .ok t) :
    t.1.Good lim name (t.2.length + n) b := by
  obtain ⟨⟨next,paths,app,nodes,bytes,edges⟩,todo⟩ := s
  cases todo with
  | nil => cases ok
  | cons x rest =>
    simp only [visit,bind,Except.bind,pure,Except.pure] at ok
    -- The checks, in order. What is left of the conditions is in the result.
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    rename lim.check .nodes _ = _ => room
    rename lim.check .displayReply _ = _ => fits
    have room : _ ≤ lim.nodes := (Limits.check_eq_ok_iff ..).mp room
    have fits : _ ≤ lim.displayReply := (Limits.check_eq_ok_iff ..).mp fits
    have pushed (xs : List (NodeId × Nat)) (f : NodeId × Nat → NodeId × String × Nat × Nat) (ys : Announced) :
        (xs.foldr (fun x ys => f x :: ys) ys).length = xs.length + ys.length := by
      induction xs with
      | nil => exact (Nat.zero_add _).symm
      | cons x xs ih => rw [List.foldr_cons,List.length_cons,ih,List.length_cons]; omega
    have announced := pushed e.children.toList.zipIdx
    have count := h.count
    have known := h.known
    have links := h.links
    have text := h.text
    have below := h.below
    have grown (p : String × Nat) := Std.HashMap.size_insert_le (m := paths) (k := (owner,x.1)) (v := p)
    simp only [List.length_cons] at count known links text below
    refine ⟨?_,room,?_,?_,?_,Nat.le_trans fits (Nat.le_add_right ..),?_,?_,?_⟩
    · dsimp only
      rw [announced (fun x => (x.1,_,x.2,_)),List.length_zipIdx,Array.length_toList,Array.size_push]
      omega
    · rw [Array.size_push]
      exact Nat.le_trans (grown _) (Nat.succ_le_succ known)
    · simp only [Array.toList_push,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,linked,Option.map_some,Option.getD_some]
      exact Nat.add_le_add links (Nat.le_refl _)
    · simp only [Array.toList_push,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Object.bytes] at text ⊢
      omega
    · first | exact h.target | (dsimp only; split <;> exact h.target)
    · first | exact h.named | (dsimp only; split <;> exact h.named)
    · dsimp only
      rw [Array.size_push]
      first
        | omega
        | (rw [Array.size_push]; omega)
        | (split <;> first | omega | (rw [Array.size_push]; omega))

private theorem visitWindow_good {birth : Owner → NodeId → Nat} {lim : Limits} {previous : Option Snapshot}
    {privateIds : Bool} {window : Owner × Tree} {w v : Walk} {name : String} {n b : Nat}
    (h : w.Good lim name n b) (ok : visitWindow birth lim previous privateIds window w = .ok v) :
    v.Good lim name n (b+1) := by
  simp only [visitWindow,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i loop
  have done := Nested.loop_ok (fun _ (s : Walk × Announced) => s.1.Good lim name (s.2.length + n) (b+1))
    (by exact {h with count := by have := h.count; simp only [List.length_cons,List.length_nil]; omega}) (by
      intro _ _ _ _ _ h step
      split at step <;> cases step
      exact ⟨_,rfl,visit_good h (by assumption)⟩) loop
  split at ok <;> try contradiction
  rename_i none_
  cases ok
  have none_ := List.isEmpty_iff.mp (by simpa using none_)
  rw [none_] at done
  simpa only [List.length_nil,Nat.zero_add] using done

private theorem link_same {paths : Std.HashMap (Owner × NodeId) (String × Nat)} {o p : Object}
    (ok : link paths o = .ok p) : p.children.size = linked o ∧ p.bytes = o.bytes := by
  simp only [link,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i target _ _ children
  cases ok
  refine ⟨?_,rfl⟩
  rw [linked,target]
  exact (list_ok (array_ok children) (fun _ => 0) (fun _ => 0) fun _ _ _ => rfl).1

/-- S-6. Every table that is made of windows. -/
theorem buildWithBirth_small {birth : Owner → NodeId → Nat} {lim : Limits} {bus name : String}
    {windows : List (Owner × Tree)} {previous : Option Snapshot} {privateIds : Bool} {s : Snapshot}
    (ok : buildWithBirth birth lim bus name windows previous privateIds = .ok s) : s.Small lim := by
  simp only [buildWithBirth,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i text
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i room
  have room : _ ≤ lim.nodes := (Limits.check_eq_ok_iff ..).mp room
  have text : name.utf8ByteSize ≤ lim.paragraphBytes := by
    simp only [checkText,bind,Except.bind] at text
    split at text <;> try contradiction
    exact (Limits.check_eq_ok_iff ..).mp (by assumption)
  split at ok <;> try contradiction
  rename_i loop
  have done := Nested.loop_ok (fun front (s : Std.HashSet Owner × Walk) =>
      s.2.Good lim name windows.length front.length)
    (by exact ⟨by simp,room,by simp,by simp,by simp,Nat.le_trans text (Nat.le_add_left ..),rfl,rfl,by simp⟩) (by
      intro _ _ _ _ _ h step
      repeat' first | contradiction | split at step
      all_goals
        cases step
        refine ⟨_,rfl,?_⟩
        rw [List.length_append]
        exact visitWindow_good h (by assumption)) loop
  split at ok <;> try contradiction
  rename_i mapped
  cases ok
  have mapped := array_ok mapped
  obtain ⟨size,links⟩ := list_ok mapped (fun o => o.children.size) linked fun _ _ h => (link_same h).1
  have texts := (list_ok mapped Object.bytes Object.bytes fun _ _ h => (link_same h).2).2
  simp only [Array.length_toList] at size
  have count := done.count
  have room := done.room
  have known := done.known
  have below := done.below
  have every := done.links
  have text := done.text
  have fits := done.fits
  refine ⟨?_,?_,?_,?_⟩
  · rw [Array.size_append]
    simp only [List.size_toArray,List.length_cons,List.length_nil]
    omega
  · exact Nat.le_trans known (by omega)
  · simp only [Array.toList_append,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,links]
    omega
  · simp only [Array.toList_append,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,texts]
    rw [show Object.bytes _ = name.utf8ByteSize by unfold Object.bytes; rw [done.target,done.named]]
    omega

/-- For complete consecutive snapshots without skipped presentations. -/
def build (lim : Limits) (bus name : String) (windows : List (Owner × Tree))
    (previous : Option Snapshot := none) (privateIds : Bool := false) : Result Snapshot :=
  buildWithBirth (fun _ _ => 0) lim bus name windows previous privateIds

/-- One interface property. Supply the contained signature and unwrapped
value. The optional setter receives a verified caller and unwrapped value. -/
structure Property where
  name : String
  signature : String
  value : Wire.Value
  write : Option (String → Wire.Value → Export.Answer) := none

/-- Companion interfaces share a single Properties dispatcher per object.
Use this to add Application to the root and Component, Action, Text or
Value to appropriate entries. Methods must target this path and interface. -/
structure Interface where
  name : String
  props : List Property := []
  methods : List Export.Method := []

private def str (s : String) := Wire.Value.atom (.string s)
private def word (u : UInt32) := Wire.Value.atom (.uint32 u)
private def int (i : Int32) := Wire.Value.atom (.int32 i)
private def propValue (p : Property) := Wire.Value.variant p.signature p.value
private def err (name : String) : Export.Answer :=
  .failed ("org.freedesktop.DBus.Error." ++ name) name

private def propertyMethods (path : String) (interfaces : List Interface) : List Export.Method :=
  let find := fun (i : String) => interfaces.find? (·.name == i)
  let lookup := fun (i n : String) (use : Property → Export.Answer) => Id.run do
    let some iface := find i | return err "UnknownInterface"
    let some p := iface.props.find? (·.name == n) | return err "UnknownProperty"
    return use p
  [⟨path,properties,"Get","ss","v",fun _ args => match args with
      | [.atom (.string i),.atom (.string n)] =>
        lookup i n fun p => .returned [propValue p]
      | _ => err "InvalidArgs"⟩,
   ⟨path,properties,"GetAll","s","a{sv}",fun _ args => match args with
      | [.atom (.string i)] => match find i with
        | some iface => .returned [.dict (iface.props.map fun p => (.string p.name,propValue p))]
        | none => err "UnknownInterface"
      | _ => err "InvalidArgs"⟩,
   ⟨path,properties,"Set","ssv","",fun caller args => match args with
      | [.atom (.string i),.atom (.string n),.variant tag v] =>
        lookup i n fun p => match p.write with
          | none => err "PropertyReadOnly"
          | some set => if tag == p.signature then set caller v else err "InvalidArgs"
      | _ => err "InvalidArgs"⟩]

private def rectangle (r : Rect) :=
  s!"{r.x0.units},{r.y0.units},{r.x1.units},{r.y1.units}"

-- GetAttributes extensions: exact half-open edges in window coordinates
-- as comma-separated signed multiples of 1/64 logical pixel. Presence of
-- leangtk-value distinguishes an empty string from no string value.
private def attributes (o : Object) : Wire.Value :=
  match o.target with
  | none => .dict []
  | some (_,e) =>
    let pairs := [("leangtk-bounds-64",rectangle e.bounds),
                  ("leangtk-visible-bounds-64",rectangle e.visibleBounds)] ++
                 e.value.toList.map (fun v => ("leangtk-value",v))
    .dict (pairs.map fun (k,v) => (.string k,str v))

private def base (desktop : Option (String × String)) (s : Snapshot) (o : Object) (companions : List Interface) : Interface :=
  let ref := reference s.bus
  let top := desktop.elim (reference "" "/org/a11y/atspi/null") (fun (name,path) => reference name path)
  let parent := o.parent.elim top ref
  let (number,name) := o.target.elim (75,"application") (fun (_,e) => role e.role)
  let (lo,hi) := o.target.elim (0x43000100,0) (fun (_,e) => states e)
  let simple := fun member output value =>
    Export.Method.mk o.path accessible member "" output fun _ _ => .returned [value]
  let atIndex : Export.Method := ⟨o.path,accessible,"GetChildAtIndex","i","(so)",fun _ args =>
    match args with
    | [.atom (.int32 i)] =>
      if i < 0 then err "InvalidArgs" else
        match o.children[i.toInt.toNat]? with
        | some path => .returned [ref path]
        | none => err "InvalidArgs"
    | _ => err "InvalidArgs"⟩
  {name := accessible
   props := [
     ⟨"version","u",word 1,none⟩, ⟨"Name","s",str o.name,none⟩,
     ⟨"Description","s",str "",none⟩, ⟨"Parent","(so)",parent,none⟩,
     ⟨"ChildCount","i",int o.children.size.toInt32,none⟩,
     ⟨"Locale","s",str "C",none⟩, ⟨"AccessibleId","s",str o.accessibleId,none⟩,
     ⟨"HelpText","s",str "",none⟩]
   methods := [
     atIndex, simple "GetChildren" "a(so)" (.array (o.children.toList.map ref)),
     simple "GetIndexInParent" "i" (int o.index),
     simple "GetRelationSet" "a(ua(so))" (.array []),
     simple "GetRole" "u" (word number), simple "GetRoleName" "s" (str name),
     simple "GetLocalizedRoleName" "s" (str name),
     simple "GetState" "au" (.array [word lo,word hi]),
     simple "GetAttributes" "a{ss}" (attributes o),
     simple "GetApplication" "(so)" (ref root),
     simple "GetInterfaces" "as" (.array ((accessible :: companions.map Interface.name).map str))]}

/-- Compose the read-only Accessible interface with the other interfaces
implemented on each object. Install with Pump.Command.expose or Export.build.
The latter also checks total declaration bytes, signatures and route uniqueness. -/
def Snapshot.methodsWithParent (s : Snapshot) (desktop : Option (String × String)) (lim : Limits)
    (extra : Object → List Interface := fun _ => []) : Result (List Export.Method) := do
  lim.check .nodes (s.objects.size*14)
  let mut methods := #[]
  for o in s.objects do
    let companions := extra o
    let all := base desktop s o companions :: companions
    let names := all.map Interface.name
    if names.eraseDups != names || names.contains properties then
      throw (.invalidArgument "duplicate AT-SPI interface")
    for iface in all do
      let props := iface.props.map Property.name
      if !Wire.validInterface iface.name || props.eraseDups != props ||
          !props.all Wire.validMember ||
          iface.methods.any (fun m => m.path != o.path || m.interface != iface.name) then
        throw (.invalidArgument "invalid AT-SPI interface")
      lim.check .nodes (methods.size+iface.methods.length+3)
      methods := methods ++ iface.methods.toArray
    methods := methods ++ (propertyMethods o.path all).toArray
  return methods.toList

/-- Export an unembedded application root with no desktop parent. -/
def Snapshot.methods (s : Snapshot) (lim : Limits)
    (extra : Object → List Interface := fun _ => []) : Result (List Export.Method) :=
  s.methodsWithParent none lim extra

end LeanGtk.AtSpi
