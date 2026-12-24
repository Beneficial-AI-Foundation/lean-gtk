import LeanGtk.Backend.AtSpi.Accessible
import LeanGtk.A11y.Actions
import LeanGtk.Core.Decimal

/-! # AT-SPI presentation interfaces (Plan.md §4.9 X-1, X-3, X-4, X-6, X-8)

Signatures follow the upstream [interface XML](https://github.com/GNOME/at-spi2-core/tree/main/xml).
An action reply acknowledges admission to the host, not completion. Authorize
against the exporting snapshot and route the emitted event before replacing
that snapshot. Recheck the path and live presentation on execution. No action
creates a native event or user activation.

Entry supplies no global window position, opacity, glyph layout, editor
selection, or general numeric limits. Supply these from the same presentation
when known. Absent details are omitted or reported as unsupported. A missing
caret uses -1. Never infer text geometry from the length of its string.
-/
namespace LeanGtk.AtSpi
open A11y DBus WindowRoster
private abbrev V := Wire.Value
private abbrev Args := List V

/-- The four standard presentation interfaces plus text editing. -/
def component := "org.a11y.atspi.Component"
/-- Indexed action discovery and invocation. -/
def action := "org.a11y.atspi.Action"
/-- Character offsets in this interface count Unicode scalars. -/
def text := "org.a11y.atspi.Text"
/-- Numeric range properties. -/
def value := "org.a11y.atspi.Value"
/-- Text replacement when an entry explicitly supports it. -/
def editable := "org.a11y.atspi.EditableText"

/-- Optional editor data, expressed in the exported string's scalar offsets
and window-relative logical coordinates. The span hook takes granularity and
offset. A selection list of none means that selection data is unavailable. -/
structure TextInfo where
  caret : Option Nat := none
  selections : Option (Array (Nat × Nat)) := none
  span : UInt32 → Nat → Option (Nat × Nat) := fun _ _ => none
  bounds : Nat → Nat → Option Rect := fun _ _ => none
  offset : Point → Option Nat := fun _ => none

/-- Optional numeric model. The setter must translate a requested number
to a supported adjustment or edit. Never assume a slider's range is 0..1. -/
structure Numeric where
  current : Rat
  minimum : Option Rat := none
  maximum : Option Rat := none
  increment : Option Rat := none
  set : Option (Rat → Option Action) := none

/-- Immutable target selected by a validated call. No activation or native
event is present. The path also distinguishes removal and reinsertion. -/
structure Intent where
  path : String
  owner : Owner
  id : NodeId
  request : Action
  deriving DecidableEq, Repr

/-- Default access is read-only. Only a trusted host can authorize writes.
Screen origins are the logical screen coordinates of each window's origin. -/
structure Options where
  authorizeAction : String → Intent → Bool := fun _ _ => false
  origin : Owner → Option Point := fun _ => none
  numeric : Owner → Entry → Option Numeric := fun _ _ => none
  editor : Owner → Entry → TextInfo := fun _ _ => {}
  alpha : Owner → Entry → Option Rat := fun _ _ => none

private def malformed := Export.Answer.failed "org.freedesktop.DBus.Error.InvalidArgs" "Invalid arguments"
private def missing := Export.Answer.failed "org.freedesktop.DBus.Error.NotSupported" "Unavailable in this presentation"
private def denied := Export.Answer.failed "org.freedesktop.DBus.Error.AccessDenied" "Action denied"
private def strV (s : String) : V := .atom (.string s)
private def intV (x : Int32) : V := .atom (.int32 x)
private def result (b : Bool) := Export.Answer.returned [.atom (.boolean b)]
private def version : Property := ⟨"version","u",.atom (.uint32 1),none⟩
private def method (path iface name input output : String) (f : Args → Export.Answer) :=
  Export.Method.mk path iface name input output fun _ => f

-- Round a nonnegative rational to nearest, ties to even, at a given binary scale.
private def rounded (n d : Nat) (shift : Int) :=
  let a := n <<< shift.toNat
  let b := d <<< (-shift).toNat
  let q := a/b
  let twice := 2*(a%b)
  if twice > b || (twice == b && q%2 == 1) then q+1 else q

-- The first non-finite magnitude and the implicit leading bit of a
-- normal significand are shared by all binary64 conversions.
@[noinline] private def infinityBits : Nat := 2047 <<< 52
@[noinline] private def implicitBit : Nat := 2^52

/-- Finite binary64 bit encoding using exact integer arithmetic. -/
def doubleBits (r : Rat) : Option UInt64 := do
  let n := r.num.natAbs
  let d := r.den
  if n == 0 then return 0
  let k := (n.log2 : Int) - d.log2
  if k > 1024 then none
  let e := if n <<< (-k).toNat < d <<< k.toNat then k-1 else k
  let magnitude := if e < -1022 then rounded n d 1074
    else ((e+1022).toNat <<< 52) + rounded n d (52-e)
  guard (magnitude < infinityBits)
  return (magnitude + (if r < 0 then 2^63 else 0)).toUInt64

/-- Decode finite binary64 exactly. Both signed zeros represent zero. -/
def number (bits : UInt64) : Option Rat := do
  let exp := (bits.toNat >>> 52) % 2048
  guard (exp < 2047)
  let n := bits.toNat % implicitBit + (if exp == 0 then 0 else implicitBit)
  let d := max 1 exp
  let r := ((n <<< (d-1075) : Nat) : Rat) / (((1 : Nat) <<< (1075-d)) : Rat)
  return if bits.toNat ≥ 2^63 then -r else r

private def parseNumber (s : String) : Option Rat := do
  guard (s.utf8ByteSize ≤ 128)
  -- No number that fits the text is above this.
  let most := 10 ^ s.utf8ByteSize
  match s.splitOn "/" with
  | [x] => return (← Decimal.int? most x : Int)
  | [n,d] =>
    let den ← Decimal.nat? most d
    guard (den > 0)
    return ((← Decimal.int? most n : Int) : Rat) / (den : Rat)
  | _ => none

private def inferNumeric (e : Entry) : Option Numeric := do
  let s ← e.value
  guard (s.utf8ByteSize ≤ 128)
  if e.role == .progressBar && s.endsWith "%" then
    let current ← parseNumber (s.dropEnd 1).toString
    guard (current ≥ 0 && current ≤ 100)
    return {current,minimum := some 0,maximum := some 100}
  if let [n,d] := s.splitOn " / " then
    let current ← parseNumber n
    let hi ← parseNumber d
    guard (0 ≤ current && current ≤ hi)
    return {current,minimum := some 0,maximum := some hi}
  return {current := ← parseNumber s}

private def numeric? (opt : Options) (owner : Owner) (e : Entry) : Option Numeric := do
  guard ([Role.slider,.spinButton,.progressBar].contains e.role)
  let n ← opt.numeric owner e <|> inferNumeric e
  guard (!n.minimum.any (· > n.current) && !n.maximum.any (· < n.current) &&
    !n.increment.any (· ≤ 0))
  guard ((n.current :: n.minimum.toList ++ n.maximum.toList ++ n.increment.toList).all
    fun x => (doubleBits x).isSome)
  return n

/-- The same binary64 value advertised by the numeric interface, if any. -/
def currentValueBits (opt : Options) (owner : Owner) (entry : Entry) : Option UInt64 := do
  doubleBits (← numeric? opt owner entry).current

private def position (x : Int) : Option V := do
  guard (-2147483648 ≤ x && x ≤ 2147483647)
  return intV x.toInt32

private def geometry (r : Rect) (origin : Point) : Option Args := do
  let edge := fun (a b delta : Len) =>
    let start := (a.units - delta.units)/64
    let stop := (b.units - delta.units + 63)/64
    (start,if a < b then stop-start else 0)
  let (x,w) := edge r.x0 r.x1 origin.x
  let (y,h) := edge r.y0 r.y1 origin.y
  return [← position x,← position y,← position w,← position h]

/-- BoundsChanged uses the same checked outward rounding as GetExtents. -/
def windowExtents (r : Rect) : Option Wire.Value :=
  (geometry r ⟨0,0⟩).map Wire.Value.record

private abbrev Index := Std.TreeMap String (Nat × Object)
private structure Target where
  lim : Limits
  opt : Options
  snapshot : Snapshot
  index : Index
  obj : Object
  owner : Owner
  entry : Entry

private def Target.origin (t : Target) (coord : UInt32) : Option Point := do
  match coord with
  | 0 => return (⟨0,0⟩ : Point) - (← t.opt.origin t.owner)
  | 1 => return ⟨0,0⟩
  | 2 =>
    let (_,p) ← t.index[(← t.obj.parent)]?
    let some (_,e) := p.target | return ⟨0,0⟩
    return ⟨e.bounds.x0,e.bounds.y0⟩
  | _ => none

private def Target.point (t : Target) (x y : Int32) (coord : UInt32) : Option Point := do
  return (← t.origin coord) + ⟨.ofPx x.toInt,.ofPx y.toInt⟩

private def inside (e : Entry) (p : Point) : Bool :=
  !e.hidden && decide (e.visibleBounds.contains p) && decide (e.bounds.contains p)

-- A subtree occupies a contiguous preorder span. Last painted hit wins.
private def Target.hit (t : Target) (p : Point) : V := Id.run do
  let null := reference "" "/org/a11y/atspi/null"
  if !inside t.entry p then return null
  let some (i,_) := t.index[t.obj.path]? | return null
  let mut path := t.obj.path
  let mut todo := t.obj.children.size
  for j in [i+1:t.snapshot.objects.size] do
    if todo == 0 then break
    let some obj := t.snapshot.objects[j]? | break
    todo := todo-1 + obj.children.size
    if obj.target.any (fun (_,e) => inside e p) then path := obj.path
  return reference t.snapshot.bus path

/-- Stable machine names in the same order as the advertised action array. -/
def actionName : ActionKind → String
  | .activate => "activate" | .setValue => "setValue" | .focus => "focus"
  | .increment => "increment" | .decrement => "decrement"
  | .minimum => "minimum" | .maximum => "maximum"
  | .pageUp => "pageUp" | .pageDown => "pageDown"
  | .point => "point" | .wheel => "wheel"

private def simpleAction : ActionKind → Option Action
  | .activate => some .activate | .focus => some .focus
  | .increment => some .increment | .decrement => some .decrement
  | .minimum => some .minimum | .maximum => some .maximum
  | .pageUp => some .pageUp | .pageDown => some .pageDown
  | .point | .wheel | .setValue => none

private def validIndex {α : Type} (xs : List α) (i : Int32) : Option α := do
  guard (i ≥ 0)
  xs[i.toInt.toNat]?

private def sub (s : String) (a b : Nat) : String := (s.drop a |>.take (b-a)).toString

private def edit (lim : Limits) (s name : String) (args : Args) : Option String := do
  let newText ← match name,args with
    | "SetTextContents",[.atom (.string v)] => pure v
    | "DeleteText",[.atom (.int32 a),.atom (.int32 b)] => do
      guard (0 ≤ a && a ≤ b && b.toInt.toNat ≤ s.length)
      pure ((s.take a.toInt.toNat).toString ++ (s.drop b.toInt.toNat).toString)
    | "InsertText",[.atom (.int32 a),.atom (.string v),.atom (.int32 len)] => do
      guard (a ≥ 0 && a.toInt.toNat ≤ s.length && len ≥ 0)
      let part ← String.fromUTF8? (v.toUTF8.extract 0 (min v.utf8ByteSize len.toInt.toNat))
      guard (part.utf8ByteSize+s.utf8ByteSize ≤ lim.paragraphBytes)
      pure ((s.take a.toInt.toNat).toString ++ part ++ (s.drop a.toInt.toNat).toString)
    | _,_ => none
  guard (newText.utf8ByteSize ≤ lim.paragraphBytes)
  return newText

private def Target.request (t : Target) (iface name : String) (args : Args) : Option Action := do
  let e := t.entry
  guard (!e.hidden && !e.disabled)
  if iface == action && name == "DoAction" then
    let [.atom (.int32 i)] := args | none
    simpleAction (← validIndex e.actions i)
  else if iface == component && name == "GrabFocus" && args.isEmpty then
    return .focus
  else if iface == editable && e.role != .secureField then
    return .setValue (← edit t.lim (← e.value) name args)
  else if iface == properties && name == "Set" then
    let [.atom (.string "org.a11y.atspi.Value"),.atom (.string "CurrentValue"),
         .variant "d" (.atom (.double bits))] := args | none
    let n ← numeric? t.opt t.owner e
    let set ← n.set
    let raw ← number bits
    -- A range endpoint may itself be inexact in the public double format.
    let exact := (n.minimum.toList ++ n.maximum.toList).find? (fun x => doubleBits x == some bits)
    let x := exact.getD raw
    guard (!n.minimum.any (· > x) && !n.maximum.any (· < x))
    let req ← set x
    match req with
    | .setValue v => guard (v.utf8ByteSize ≤ t.lim.paragraphBytes)
    | .point p => guard (inside e p)
    | .activate | .focus => none
    | _ => pure ()
    return req
  else none

private def Target.approve (t : Target) (caller iface name : String) (args : Args) : Option Intent := do
  let req ← t.request iface name args
  guard (DBus.Wire.validUniqueName caller && t.entry.actions.contains req.kind)
  let r := Intent.mk t.obj.path t.owner t.entry.id req
  guard (t.opt.authorizeAction caller r)
  return r

private def token (r : Intent) := 0x41540000 + r.request.kind.ctorIdx.toUInt32

private def Target.submit (t : Target) (iface name sig : String) : Export.Method :=
  ⟨t.obj.path,iface,name,sig,"b",fun caller args =>
    match t.approve caller iface name args with
    | some r => .returned [.atom (.boolean true)] (some (token r))
    | none => result false⟩

private def Target.componentAPI (t : Target) : Interface :=
  let meth := method t.obj.path component
  let rect := fun (pick : Args → Args) (args : Args) => Id.run do
    let [.atom (.uint32 c)] := args | return malformed
    if c > 2 then return malformed
    let some p := t.origin c | return missing
    let some values := geometry t.entry.bounds p | return malformed
    return Export.Answer.returned (pick values)
  let query := fun (hit : Bool) (args : Args) => Id.run do
    let [.atom (.int32 x),.atom (.int32 y),.atom (.uint32 c)] := args | return malformed
    if c > 2 then return malformed
    let some point := t.point x y c | return missing
    return if hit then .returned [t.hit point] else result (inside t.entry point)
  let layer := if t.entry.role == .window then 7 else 3
  {name := component,props := [version],methods := [
    meth "Contains" "iiu" "b" (query false),
    meth "GetAccessibleAtPoint" "iiu" "(so)" (query true),
    meth "GetExtents" "u" "(iiii)" (rect fun vs => [.record vs]),
    meth "GetPosition" "u" "ii" (rect (·.take 2)),
    meth "GetSize" "" "ii" fun _ => rect (·.drop 2) [.atom (.uint32 1)],
    meth "GetLayer" "" "u" fun _ => .returned [.atom (.uint32 layer.toUInt32)],
    meth "GetMDIZOrder" "" "n" fun _ => .returned [.atom (.int16 (-1))],
    meth "GetAlpha" "" "d" fun _ => Id.run do
      let some a := t.opt.alpha t.owner t.entry | return missing
      if a < 0 || a > 1 then return malformed
      let some d := doubleBits a | return malformed
      return .returned [.atom (.double d)],
    t.submit component "GrabFocus" "",
    meth "SetExtents" "iiiiu" "b" fun _ => result false,
    meth "SetPosition" "iiu" "b" fun _ => result false,
    meth "SetSize" "ii" "b" fun _ => result false,
    meth "ScrollTo" "u" "b" fun _ => result false,
    meth "ScrollToPoint" "uii" "b" fun _ => result false]}

private def Target.actionAPI (t : Target) : Interface :=
  let meth := method t.obj.path action
  let actions := t.entry.actions
  let description := fun a => if (simpleAction a).isSome then actionName a
    else actionName a ++ " (requires an argument)"
  let get := fun (f : ActionKind → String) (args : Args) => Id.run do
    let [.atom (.int32 i)] := args | return malformed
    let some a := validIndex actions i | return malformed
    return Export.Answer.returned [strV (f a)]
  let row := fun a => Wire.Value.record [strV (actionName a),strV (description a),strV ""]
  {name := action,props := [version,⟨"NActions","i",intV actions.length.toInt32,none⟩]
   methods := [
    meth "GetDescription" "i" "s" (get description),
    meth "GetName" "i" "s" (get actionName),
    meth "GetLocalizedName" "i" "s" (get actionName),
    meth "GetKeyBinding" "i" "s" (get fun _ => ""),
    meth "GetActions" "" "a(sss)" fun _ => .returned [.array (actions.map row)],
    t.submit action "DoAction" "i"]}

private def Target.valueAPI (t : Target) (n : Numeric) : Interface :=
  let set := fun caller v => Id.run do
    let args := [strV value,strV "CurrentValue",.variant "d" v]
    let some req := t.approve caller properties "Set" args | return denied
    return Export.Answer.returned [] (some (token req))
  let writable := n.set.isSome && !t.entry.hidden && !t.entry.disabled && !t.entry.actions.isEmpty
  let fields := [("MinimumValue",n.minimum),("MaximumValue",n.maximum),
    ("MinimumIncrement",n.increment),("CurrentValue",some n.current)]
  let props := fields.filterMap fun (name,x) => do
    let bits ← doubleBits (← x)
    let writer := if writable && name == "CurrentValue" then some set else none
    return Property.mk name "d" (.atom (.double bits)) writer
  {name := value,props := version :: ⟨"Text","s",strV (t.entry.value.getD ""),none⟩ :: props}

private def interval (size : Nat) (a b : Int32) : Option (Nat × Nat) := do
  guard (0 ≤ a && -1 ≤ b)
  let stop := if b == -1 then size else b.toInt.toNat
  guard (a.toInt.toNat ≤ stop && stop ≤ size)
  return (a.toInt.toNat,stop)

private def Target.textAPI (t : Target) (s : String) : Interface :=
  let info := if t.entry.role == .secureField then ({} : TextInfo) else t.opt.editor t.owner t.entry
  let meth := method t.obj.path text
  let count := s.length
  let caret := (info.caret.filter (· ≤ count)).elim (-1) Nat.toInt32
  let range := fun (a b : Nat) => [intV a.toInt32,intV b.toInt32]
  let ext := fun (a b : Nat) (c : UInt32) => Id.run do
    if c > 2 || a > b || b > count then return malformed
    let some origin := t.origin c | return missing
    let some bounds := info.bounds a b | return missing
    let some vs := geometry bounds origin | return malformed
    return Export.Answer.returned vs
  let slice := fun (args : Args) => Id.run do
    let [.atom (.int32 i),.atom (.uint32 g)] := args | return malformed
    let offset := i.toInt.toNat
    if i < 0 || offset ≥ count || g > 4 then return malformed
    let some (a,b) := if g == 0 then some (offset,offset+1) else info.span g offset
      | return missing
    if a > offset || b ≤ offset || b > count then return malformed
    return Export.Answer.returned (strV (sub s a b) :: range a b)
  let adjacent := fun (delta : Int) (args : Args) => Id.run do
    let [.atom (.int32 i),.atom (.uint32 granularity)] := args | return malformed
    if granularity != 0 then return missing
    let atPos := i.toInt + delta
    if atPos < 0 || atPos ≥ count then return malformed
    return slice [intV atPos.toInt32,.atom (.uint32 0)]
  let attrs := fun (args : Args) => match args with
    | .atom (.int32 i)::_ => if i < 0 || i.toInt.toNat ≥ count then malformed
      else Export.Answer.returned (.dict [] :: range 0 count)
    | _ => malformed
  {name := text,props := [version,⟨"CharacterCount","i",intV count.toInt32,none⟩,
                           ⟨"CaretOffset","i",intV caret,none⟩]
   methods := [
    meth "GetText" "ii" "s" fun args => Id.run do
      let [.atom (.int32 a),.atom (.int32 b)] := args | return malformed
      let some (a,b) := interval count a b | return malformed
      return .returned [strV (sub s a b)],
    meth "GetCharacterAtOffset" "i" "i" fun args => Id.run do
      let [.atom (.int32 i)] := args | return malformed
      let some ch := validIndex s.toList i | return malformed
      return .returned [intV ch.toNat.toInt32],
    meth "GetStringAtOffset" "iu" "sii" slice,
    meth "GetTextAtOffset" "iu" "sii" (adjacent 0),
    meth "GetTextBeforeOffset" "iu" "sii" (adjacent (-1)),
    meth "GetTextAfterOffset" "iu" "sii" (adjacent 1),
    meth "GetAttributeValue" "is" "s" fun _ => missing,
    meth "GetAttributes" "i" "a{ss}ii" attrs,
    meth "GetAttributeRun" "ib" "a{ss}ii" attrs,
    meth "GetBoundedRanges" "iiiiuuu" "a(iisv)" fun _ => missing,
    meth "GetCharacterExtents" "iu" "iiii" fun args => match args with
      | [.atom (.int32 i),.atom (.uint32 c)] =>
        if i < 0 then malformed else ext i.toInt.toNat (i.toInt.toNat+1) c
      | _ => malformed,
    meth "GetRangeExtents" "iiu" "iiii" fun args => Id.run do
      let [.atom (.int32 i),.atom (.int32 j),.atom (.uint32 c)] := args | return malformed
      let some (a,b) := interval count i j | return malformed
      return ext a b c,
    meth "GetOffsetAtPoint" "iiu" "i" fun args => Id.run do
      let [.atom (.int32 x),.atom (.int32 y),.atom (.uint32 c)] := args | return malformed
      if c > 2 then return malformed
      let some p := t.point x y c | return missing
      let some i := info.offset p | return missing
      if i > count then return malformed
      return .returned [intV i.toInt32],
    meth "GetNSelections" "" "i" fun _ => Id.run do
      let some xs := info.selections | return missing
      if xs.size > 0x7fffffff then return malformed
      return .returned [intV xs.size.toInt32],
    meth "GetSelection" "i" "ii" fun args => Id.run do
      let [.atom (.int32 i)] := args | return malformed
      let some xs := info.selections | return missing
      let some (a,b) := xs[i.toInt.toNat]? | return malformed
      if i < 0 || a > b || b > count then return malformed
      return .returned (range a b),
    meth "GetDefaultAttributes" "" "a{ss}" fun _ => .returned [.dict []],
    meth "GetDefaultAttributeSet" "" "a{ss}" fun _ => .returned [.dict []],
    meth "SetCaretOffset" "i" "b" fun _ => result false,
    meth "AddSelection" "ii" "b" fun _ => result false,
    meth "RemoveSelection" "i" "b" fun _ => result false,
    meth "SetSelection" "iii" "b" fun _ => result false,
    meth "ScrollSubstringTo" "iiu" "b" fun _ => result false,
    meth "ScrollSubstringToPoint" "iiuii" "b" fun _ => result false]}

private def Target.editableAPI (t : Target) : Interface :=
  {name := editable,props := [version],methods := [
    t.submit editable "SetTextContents" "s",t.submit editable "InsertText" "isi",
    t.submit editable "DeleteText" "ii",
    method t.obj.path editable "CopyText" "ii" "" fun _ => missing,
    method t.obj.path editable "CutText" "ii" "b" fun _ => result false,
    method t.obj.path editable "PasteText" "i" "b" fun _ => result false]}

private def Snapshot.indexed (s : Snapshot) : Index := Id.run do
  let mut index : Index := ∅
  for obj in s.objects, i in [:s.objects.size] do index := index.insert obj.path (i,obj)
  return index

/-- Pass this closure to Snapshot.methods. The synthetic application root
receives no fabricated component geometry. Parameterized action names are
discoverable, but DoAction cannot invent a point, scroll delta or text. -/
def Snapshot.interfaces (s : Snapshot) (lim : Limits) (opt : Options := {}) :
    Object → List Interface :=
  let index := s.indexed
  fun o => Id.run do
    let some (owner,e) := o.target | return []
    let t : Target := ⟨lim,opt,s,index,o,owner,e⟩
    let mut out := [t.componentAPI]
    if !e.actions.isEmpty then out := t.actionAPI :: out
    if let some n := numeric? opt owner e then out := t.valueAPI n :: out
    if let some content := e.value then
      if content.length ≤ 0x7fffffff && [Role.staticText,.heading,.textField,.secureField].contains e.role then
        out := t.textAPI content :: out
      if e.role != .secureField && e.actions.contains .setValue then out := t.editableAPI :: out
    return out.reverse

/-- Decode the original action call in Session.Event.action against the
exporting snapshot, including the action kind token, caller and admission
predicate. Other events or an invalidated owner/path never yield a request. -/
def Snapshot.intent (s : Snapshot) (lim : Limits) (opt : Options) (code : UInt32)
    (sender : String) (m : Wire.Message) : Option Intent := do
  guard (m.kind == 1 && Export.text m 7 == some sender)
  let path ← Export.text m 1
  let obj ← s.objects.find? (·.path == path)
  let (owner,e) ← obj.target
  let t : Target := ⟨lim,opt,s,∅,obj,owner,e⟩
  let name ← Export.text m 3
  -- These members are unambiguous even if INTERFACE was omitted.
  let (iface,sig) ← match name with
    | "DoAction" => some (action,"i")
    | "GrabFocus" => some (component,"")
    | "SetTextContents" => some (editable,"s")
    | "InsertText" => some (editable,"isi")
    | "DeleteText" => some (editable,"ii")
    | "Set" => some (properties,"ssv")
    | _ => none
  guard ((Export.text m 2).all (· == iface) && (Export.text m 8).getD "" == sig)
  let r ← t.approve sender iface name m.body
  guard (token r == code)
  return r

/-- Final delivery gate. Pass the current owner and current layout to
A11y.perform, which rechecks visibility, policy and the live handler. -/
def Intent.perform {μ : Type} {lim : Limits} (r : Intent) (s : Snapshot) (owner : Owner)
    (layout : LaidOut μ lim) (policy : Policy μ := {}) : Result (A11y.Reply μ) := do
  if owner != r.owner || s.path? owner r.id != some r.path then
    throw (.notFound "retired AT-SPI object")
  A11y.perform layout r.id r.request policy

end LeanGtk.AtSpi
