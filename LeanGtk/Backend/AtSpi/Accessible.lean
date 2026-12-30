import LeanGtk.A11y.Tree
import LeanGtk.App.WindowRoster
import LeanGtk.Backend.DBus.Export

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

/-- Validate preorder by consuming the exact next expected identity.
Reject dangling, repeated, cyclic and disconnected nodes. For parity tests
only, opt in to revealing retained keys as AccessibleId on a private bus. -/
def buildWithBirth (birth : Owner → NodeId → Nat) (lim : Limits) (bus name : String) (windows : List (Owner × Tree))
    (previous : Option Snapshot := none) (privateIds : Bool := false) : Result Snapshot := do
  if !Wire.validUniqueName bus || previous.any (·.bus != bus) then
    throw (.invalidArgument "AT-SPI connection identity")
  checkText lim name
  checkChildren lim windows.length
  let mut next := previous.map (·.next) |>.getD 0
  let mut paths : Std.HashMap (Owner × NodeId) (String × Nat) := ∅
  let mut owners : Std.HashSet Owner := ∅
  let mut app : Object := ⟨root,none,none,-1,#[],name,"application"⟩
  let mut nodes : Array Object := #[]
  let mut bytes := name.utf8ByteSize
  let mut edges := windows.length
  lim.check .nodes (edges+1)
  for (owner,tree) in windows do
    if owners.contains owner then throw (.invalidArgument "duplicate AT-SPI window")
    owners := owners.insert owner
    let mut pending := [(tree.root,root,app.children.size,1)]
    for e in tree.entries do
      let (id,parent,index,depth)::rest := pending | throw (.invalidArgument "extra AT-SPI node")
      if id != e.id || paths.contains (owner,id) then throw (.invalidArgument "AT-SPI identity")
      lim.check .treeDepth depth
      lim.check .treeDepth id.path.reversed.length
      checkChildren lim e.children.size
      edges := edges + e.children.size
      lim.check .nodes (edges+1)
      checkText lim e.name
      if let some v := e.value then
        checkText lim v
        if e.role == .secureField && !v.toList.all (· == '•') then
          throw (.invalidArgument "unmasked AT-SPI password")
      if (e.hidden || e.disabled) && !e.actions.isEmpty || e.actions.eraseDups != e.actions then
        throw (.invalidArgument "invalid AT-SPI action set")
      let stamp := birth owner id
      let old := previous.bind fun prev =>
        if prev.birth? owner id == some stamp then prev.path? owner id else none
      let path := old.getD ("/org/a11y/atspi/accessible/n" ++ toString next)
      if old.isNone then next := next+1
      let aid := if privateIds then parityId id else path
      checkText lim aid
      bytes := bytes + path.utf8ByteSize + e.name.utf8ByteSize + aid.utf8ByteSize +
        (e.value.getD "").utf8ByteSize
      lim.check .displayReply bytes
      paths := paths.insert (owner,id) (path,stamp)
      if depth == 1 then app := {app with children := app.children.push path}
      nodes := nodes.push ⟨path,some (owner,e),some parent,index.toInt32,#[],e.name,aid⟩
      pending := e.children.toList.zipIdx.foldr
        (fun (child,i) xs => (child,path,i,depth+1)::xs) rest
    if !pending.isEmpty then throw (.invalidArgument "missing AT-SPI child")
  let mut objects := #[app]
  for o in nodes do
    let some (owner,e) := o.target | throw (.invalidArgument "missing AT-SPI owner")
    let mut children := #[]
    for child in e.children do
      let some (path,_) := paths[(owner,child)]? | throw (.invalidArgument "unknown AT-SPI child")
      children := children.push path
    objects := objects.push {o with children}
  return ⟨bus,objects,paths,next⟩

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
