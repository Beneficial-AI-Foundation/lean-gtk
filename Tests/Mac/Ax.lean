import LeanGtk.Backend.Mac.Loop
import LeanGtk.Backend.Mac.Ax
import LeanGtk.Backend.Headless
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.Slider
import Tests.Kit.Suite
import Tests.Fuzz.Common

/-! # AppKit AX wire and installed action tests (Plan.md §4.9 X-1–4, X-6, X-8, §4.10 B-9) -/
namespace Tests.Mac.Ax
open LeanGtk LeanGtk.Mac.Ax LeanGtk.Bytes

private def lim := Limits.default
private abbrev Cfg := Runtime.Config Nat lim
private abbrev State := Runtime.State Nat Nat lim
private abbrev Snap := LeanGtk.Mac.Ax.Snapshot lim
private def empty := LeanGtk.Mac.Ax.Snapshot.empty lim

private def app (start : Nat := 0) (secret : String := "abc") : Program Nat Nat Empty Unit where
  init := (start,[])
  update msg _ := (msg,[])
  scene n := Window "AppKit" (VStack do
    if n == 1 then Text "Gone" else
      ((Button "Run" (if n == 4 then 5 else 1)).disabled (n == 2)).hidden (n == 3)
    TextField "Name" ⟨"λ",String.length⟩
    (SecureField "Password" ⟨secret,String.length⟩).id secret
    Slider "Level" ⟨1/2,fun _ => 7⟩)

private def target (rt : State) (s : Snap) (role : A11y.Role) : Option (A11y.Entry × UInt64) := do
  let e ← (← rt.accessibility).entries.find? (·.role == role)
  return (e,← s.handle? e.id)

private def send (rt : State) (s : Snap) (h : UInt64) (a : A11y.Action) :
    Result (Delivery Nat) := do
  s.receive rt (← (Request.mk s.revision h a).encode lim)

private def readText (r : Reader) : Result (String × Reader) := do
  let (size,r) ← r.u32le
  let (bytes,r) ← r.bytesN size.toNat
  let some value := String.fromUTF8? bytes | throw (.invalidArgument "AX string")
  return (value,r)

-- Independent field reader. Compare the entire preorder, child counts,
-- both exact rectangles, state, capabilities and every public UTF-8 value.
private def readback (rt : State) (s : Snap) (bytes : ByteArray) : Result Bool := do
  let some tree := rt.accessibility | return false
  let (magic,r) ← (Reader.ofBytes bytes).bytesN 4
  let (rev,r) ← r.u32le
  let (hi,r) ← r.u32le
  let (n,r) ← r.u32le
  if magic != "LAX1".toUTF8 || rev != 1 || hi != 0 || n.toNat != tree.entries.length then return false
  let mut cursor := r
  let mut remaining := 1
  for e in tree.entries do
    let (h,r) ← cursor.u32le
    let (high,r) ← r.u32le
    let (role,r) ← r.u32le
    let (flags,r) ← r.u32le
    let (actions,r) ← r.u32le
    let (children,r) ← r.u32le
    if remaining == 0 || children.toNat != e.children.size || h == 0 || high != 0 ||
        some h.toUInt64 != s.handle? e.id || role != roleCode e.role then return false
    remaining := remaining - 1 + children.toNat
    let expected := [e.hidden,e.disabled,e.focused,e.checked.isSome,e.checked == some true,
      e.expanded.isSome,e.expanded == some true,e.value.isSome]
    if expected != (List.range 8).map (fun i => flags.toNat.testBit i) || flags > 255 then return false
    let permitted := if e.role == .secureField then e.actions.filter (· == .focus) else e.actions
    if actions != permitted.foldl (fun x a => x + actionBit a) 0 then return false
    cursor := r
    for rect in [e.bounds,e.visibleBounds] do
      for x in [rect.x0,rect.y0,rect.x1,rect.y1] do
        let (v,r) ← cursor.i32le
        if v.toInt != x.units then return false
        cursor := r
    let (name,r) ← readText cursor
    let (value,r) ← readText r
    if name != e.name || value != e.value.getD "" then return false
    cursor := r
  return remaining == 0 && cursor.atEnd

private def presentation (cfg : Cfg) : Bool := Id.run do
  let .ok a := Headless.start (app 0 "abc") cfg | return false
  let .ok b := Headless.start (app 0 "xyz") cfg | return false
  let .ok (s,bytes) := empty.publish a.state | return false
  let .ok (_,other) := empty.publish b.state | return false
  let some (e,h) := target a.state s .secureField | return false
  let .ok true := readback a.state s bytes | return false
  return bytes == other && e.value == some "•••" &&
    !(send a.state s h (.setValue "foreign")).isOk &&
    !(send a.state s h .activate).isOk && (send a.state s h .focus).isOk

private def actions (cfg : Cfg) : Bool := Id.run do
  let .ok m := Headless.start (app) cfg | return false
  let rt := m.state
  let .ok (s,_) := empty.publish rt | return false
  let some (field,h) := target rt s .textField | return false
  let .ok (.focus id) := send rt s h .focus | return false
  if id != field.id then return false
  let .ok focused := Headless.send (app) {m with state.focus := some id,state.dirty := true} .pump
    | return false
  if focused.state.host.route.focus != some id then return false
  let .ok (.message change) := send rt s h (.setValue "π🙂") | return false
  let some (slider,v) := target rt s .slider | return false
  let r := slider.visibleBounds
  let .ok (.message adjust) := send rt s v .increment | return false
  return change.message == 2 && change.owner == Lifecycle.owner? rt.host.route.session id &&
    adjust.message == 7 && (send rt s v (.point ⟨r.x0,r.y0⟩)).isOk &&
    !(send rt s v (.point ⟨r.x1,r.y1⟩)).isOk && !(send rt s v .activate).isOk &&
    !(send {rt with closing := true} s h .focus).isOk && !(send rt s 999 .activate).isOk

private def lifetimes (cfg : Cfg) : Bool := Id.run do
  let .ok m := Headless.start (app) cfg | return false
  let .ok (s,_) := empty.publish m.state | return false
  let some (e,h) := target m.state s .button | return false
  let .ok bytes := (Request.mk s.revision h .activate).encode lim | return false
  let .ok (.message press) := s.receive m.state bytes | return false
  if press.owner != Lifecycle.owner? m.state.host.route.session e.id then return false
  let .ok gone := Headless.send (app) m (.retry [press]) | return false
  if gone.state.model != 1 || gone.state.host.route.activation.issued != 0 then return false
  let .ok back := Headless.send (app) gone (.retry [⟨4,none,none⟩]) | return false
  -- Coalesce the removal. The ID and visible entry match, the lifetime does not.
  let .ok (again,_) := s.publish back.state | return false
  let some (now,h') := target back.state again .button | return false
  if now != e || h' == h || (s.receive back.state bytes).isOk || (again.receive back.state bytes).isOk ||
      (send back.state again h .activate).isOk then return false
  let .ok (.message fresh) := send back.state again h' .activate | return false
  let .ok (same,_) := again.publish back.state | return false
  let .ok (cleared,clearBytes) := same.clear | return false
  let .ok (new,_) := cleared.publish m.state | return false
  return fresh.message == 5 && same.handle? e.id == some h' && clearBytes.size == 16 &&
    cleared.handle? e.id == none && new.handle? e.id != some h && !(new.receive m.state bytes).isOk

private def unavailable (cfg : Cfg) : Bool := Id.run do
  let .ok m := Headless.start (app) cfg | return false
  let .ok (s,_) := empty.publish m.state | return false
  let some (_,h) := target m.state s .button | return false
  for n in [2,3] do
    let .ok now := Headless.start (app n) cfg | return false
    let .ok (next,_) := empty.publish now.state | return false
    let some (e,k) := target now.state next .button | return false
    if !(e.hidden || e.disabled) || (send now.state next k .activate).isOk ||
        (send now.state s h .activate).isOk then return false
  return true

private def codecs : Bool := Id.run do
  let methods : List A11y.Action := [.activate,.focus,.setValue "aπ🙂",.increment,.decrement,
    .minimum,.maximum,.pageUp,.pageDown,.point ⟨⟨-20⟩,⟨31⟩⟩,.wheel ⟨4,-3⟩]
  for a in methods do
    let q := Request.mk 0x123456789abcdef0 0xfedcba9876543210 a
    let .ok bytes := q.encode lim | return false
    let .ok decoded := Request.decode lim bytes | return false
    if decoded != q || (Request.decode lim (bytes.push 0)).isOk then return false
    for i in [:bytes.size] do
      if (Request.decode lim (bytes.extract 0 i)).isOk then return false
  return true

private def malformed : Bool := Id.run do
  let .ok data := (Request.mk 2 3 (.setValue "λ")).encode lim | return false
  let .ok wheel := (Request.mk 2 3 (.wheel ⟨4,0⟩)).encode lim | return false
  let header := data.extract 0 24
  let payload := fun n => ((Writer.mk header).u32le n).bytes
  let alter := fun (i : Nat) (v : UInt8) => (data.extract 0 i).push v ++ data.extract (i+1) data.size
  let invalid := [alter 0 0,alter 4 3,alter 8 0,alter 16 0,
    payload 0xffffffff,(payload 1).push 255,(payload 1).push 0]
  return invalid.all (fun b => !(Request.decode lim b).isOk) &&
    !(Request.decode {lim with displayReply := 29} data).isOk &&
    !(Request.decode {lim with paragraphBytes := 1} data).isOk &&
    !(Request.decode {lim with side := 3} wheel).isOk &&
    !((LeanGtk.Mac.Ax.Snapshot.empty {lim with displayReply := 15}).clear).isOk

private def geometry :=
  ((Writer.empty 128).u32le 1 |>.zeros 12 |>.u32le (200*64) |>.u32le (180*64)
    |>.zeros 8 |>.u32le 64 |>.zeros 92).bytes

private def host (cfg : Cfg) : Option Unit := do
  let config : Mac.Backend.Config Nat lim := {fonts := cfg.context.fonts,controlMotion := false}
  let (off,_) ← (Mac.Backend.start (app) config geometry).toOption
  let (s,out) ← (Mac.Backend.start (app) config geometry
    (services := {accessibility := true})).toOption
  let some ax := s.accessibility | none
  let (snap,bytes) ← (empty.publish s.runtime).toOption
  guard (off.accessibility.isNone && bytes == ax.bytes && ax.revision == 1 &&
    out.readLimit == lim.displayReply && ax.rows.size > 1)
  let mut rebuilt := Writer.mk (bytes.extract 0 16)
  for (header,name,value) in ax.rows do
    guard (header.size == 56)
    rebuilt := rebuilt.append header
    for text in [name,value] do
      rebuilt := (rebuilt.u32le text.utf8ByteSize.toUInt32).append text.toUTF8
  guard (rebuilt.bytes == bytes)
  let (_,button) ← target s.runtime snap .button
  let (field,text) ← target s.runtime snap .textField
  let press ← (Request.mk 1 button .activate).encode lim |>.toOption
  guard (!(Mac.Backend.step off (.display press)).isOk)
  let focus ← (Request.mk 1 text .focus).encode lim |>.toOption
  let (focused,_) ← (Mac.Backend.step s (.display focus)).toOption
  guard (focused.runtime.host.route.focus == some field.id &&
    focused.runtime.host.route.activation.issued == 0)
  -- The press names the tree before the frame of the focus change, and still arrives.
  let (late,_) ← (Mac.Backend.step focused (.display press)).toOption
  guard (late.runtime.model == 1 && late.refused.isEmpty &&
    late.runtime.host.route.activation.issued == 0 &&
    !(Mac.Backend.step focused (.display (press.push 0))).isOk)
  let action ← (Request.mk (focused.accessibility.map (·.revision) |>.getD 2) button .activate).encode lim |>.toOption
  let (pressed,_) ← (Mac.Backend.step focused (.display action)).toOption
  guard (pressed.runtime.model == 1 && pressed.runtime.host.route.activation.issued == 0)
  let removed ← (Request.mk (← pressed.accessibility).revision button .activate).encode lim |>.toOption
  guard (!(Mac.Backend.step pressed (.display removed)).isOk)
  let edit ← (Request.mk 1 text (.setValue (String.ofList (List.replicate 100 'x')))).encode lim |>.toOption
  guard (edit.size == 128)
  let (changed,_) ← (Mac.Backend.step s (.display edit)).toOption
  guard (changed.runtime.model == 100)

private abbrev Live := Mac.Backend.State Nat Nat Empty Unit lim

private def opened (p : Program Nat Nat Empty Unit) (cfg : Cfg) : Option Live := do
  let config : Mac.Backend.Config Nat lim := {fonts := cfg.context.fonts,controlMotion := false}
  return (← (Mac.Backend.start p config geometry (services := {accessibility := true})).toOption).1

/-- The record of an action on the view with this name in the tree of the last frame. -/
private def record (s : Live) (name : String) (a : A11y.Action) : Option ByteArray := do
  let ax ← s.accessibility
  let (header,_) ← ax.rows.find? (·.2.1 == name)
  let (h,_) ← (Reader.ofBytes header).u32le.toOption
  (Request.mk ax.revision h.toUInt64 a).encode lim |>.toOption

private def give (s : Live) (b : ByteArray) : Option Live :=
  (Mac.Backend.step s (.display b)).toOption.map (·.1)

/-- The program gets the length of the text as its message, and so another tree is shown. The last tree of
the window is the one of `seen`: a turn without a frame gives none. -/
private def edit (s : Live) (n : Nat) (seen : Live := s) : Option Live := do
  give s (← record seen "Name" (.setValue (String.ofList (List.replicate n 'x'))))

private def unoffered := Error.unsupported "unavailable AX action"
private def gone := Error.notFound "view of an accessibility action"

/-- Actions that name the first tree, read after a frame with another one. -/
private def older (cfg : Cfg) : Option Unit := do
  let s ← opened app cfg
  let press ← record s "Run" .activate
  let focus ← record s "Run" .focus
  let field ← record s "Name" .focus
  -- The button is there with another message: the one of now is sent, once.
  let t ← edit s 4
  let u ← give t press
  guard (u.runtime.model == 5 && u.refused.isEmpty)
  -- The button is gone, disabled or hidden. Nothing is sent, one refusal is counted, and the window goes on.
  for (model,why) in [(1,gone),(2,unoffered),(3,unoffered)] do
    let t ← edit s model
    guard (t.runtime.model == model && t.refused.isEmpty)
    for action in [press,focus] do
      let u ← give t action
      guard (u.runtime.model == model && u.refused == [why] &&
        u.runtime.host.route.focus == t.runtime.host.route.focus)
      let v ← edit u 4 t
      guard (v.runtime.model == 4 && v.refused.isEmpty)
      let w ← give v (← record v "Run" .activate)
      guard (w.runtime.model == 5 && w.refused.isEmpty)
    -- A request for the focus finds its field.
    let u ← give t field
    let some tree := u.runtime.accessibility | none
    guard (u.runtime.model == model && u.refused.isEmpty &&
      tree.entries.any fun e => e.role == .textField && e.focused)

/-- Actions that name the tree of now, or one that there is not yet, are treated as before: they end the run. -/
private def newer (cfg : Cfg) : Option Unit := do
  let s ← opened app cfg
  let disabled ← edit s 2
  let failure := fun (s : Live) (b : ByteArray) => match Mac.Backend.step s (.display b) with
    | .error e => some e
    | .ok _ => none
  let revision ← disabled.accessibility.map (·.revision)
  let future ← (Request.mk (revision+1) 1 .focus).encode lim |>.toOption
  let unknown ← (Request.mk revision 999 .focus).encode lim |>.toOption
  let old ← (Request.mk 1 999 .focus).encode lim |>.toOption
  guard (failure disabled (← record disabled "Run" .activate) == some unoffered &&
    failure disabled future == some (.protocol "AppKit AX" "obsolete presentation") &&
    failure disabled unknown == some (.protocol "AppKit AX" "unknown handle") &&
    (give disabled old).map (·.refused) == some [gone])

/-- A button whose name changes. `keyed` says whether its key changes with the name. -/
private def relabelled (keyed : Bool) : Program Nat Nat Empty Unit where
  init := (0,[])
  update msg _ := (msg,[])
  scene n := Window "AppKit" (VStack do
    let name := if n == 2 then "Walk" else "Run"
    if keyed then (Button name 9).id name else Button name 9
    TextField "Name" ⟨"λ",String.length⟩)

/-- With another key it is another view, and the press is refused. `Ax.Snapshot.late` does not compare names:
with the same identity it is the same view, and the press arrives. -/
private def renamed (cfg : Cfg) : Option Unit := do
  for (keyed,model,refused) in [(true,2,[gone]),(false,9,[])] do
    let s ← opened (relabelled keyed) cfg
    let press ← record s "Run" .activate
    let t ← edit s 2
    guard ((record t "Run" .activate).isNone && (record t "Walk" .activate).isSome)
    let u ← give t press
    guard (u.runtime.model == model && u.refused == refused)
    let v ← edit u 4 (if keyed then t else u)
    guard (v.runtime.model == 4 && v.refused.isEmpty)

private abbrev Worker := Mac.Loop.State Nat Nat Empty Unit Nat lim

-- The timer sends `timer`. The press that is staged then gives `model`, with this many refusals.
private def worker (cfg : Cfg) (timer model refused : Nat) : Option Unit := do
  let timed := {app with init := (0,[.after 1000 timer])}
  let s : Worker ← (Mac.Loop.start timed {
    backend := {fonts := cfg.context.fonts,controlMotion := false},size := ⟨200,180⟩,checkFrames := true}
    (services := {accessibility := true})).toOption
  let .openWindow _ _ _ (.ok s) ← (s.plan 1).toOption | none
  let .poll _ wake ← (s.plan 1).toOption | none
  let s ← (wake (some geometry) 1).toOption
  let .present f sent ← (s.plan 1).toOption | none
  let .readback _ checked ← ((← (sent 1).toOption).plan 1).toOption | none
  let .accessibility ax (.ok s) ← ((← (checked f.pixels).toOption).plan 1).toOption | none
  let some (header,_,_) := ax.rows.find? (fun row => row.2.1 == "Run") | none
  let (h,_) ← (Reader.ofBytes header).u32le.toOption
  let press ← (Request.mk ax.revision h.toUInt64 .activate).encode lim |>.toOption
  let .poll _ input ← (s.plan 1).toOption | none
  -- The timer replaces the handler, or removes the button, while the native action is staged.
  let s ← (input (some press) 1001).toOption
  -- A new handler changes no pixel, so only the frame without the button is presented.
  let s ← if refused == 0 then some s else do
    let .present f sent ← (s.plan 1001).toOption | none
    let .readback _ checked ← ((← (sent 1001).toOption).plan 1001).toOption | none
    (checked f.pixels).toOption
  let .accessibility ax (.ok s) ← (s.plan 1001).toOption | none
  guard (ax.revision == 2 && s.stats.frames + s.stats.unchanged == 2 &&
    s.stats.unchanged == if refused == 0 then 1 else 0)
  let .advance (.ok s) ← (s.plan 1001).toOption | none
  guard (s.program.map (·.runtime.model) == some model && s.stats.refused == refused)
  -- A press that arrived has a tree of its own. It changes no pixel either.
  let s ← if refused != 0 then some s else do
    let .accessibility ax (.ok s) ← (s.plan 1001).toOption | none
    guard (ax.revision == 3 && s.stats.frames == 1 && s.stats.unchanged == 2)
    some s
  let .poll _ close ← (s.plan 1001).toOption | none
  let s ← (close (some (((Writer.empty 128).u32le 4).zeros 124).bytes) 1002).toOption
  let .advance (.ok s) ← (s.plan 1002).toOption | none
  let .accessibility clear (.ok s) ← (s.plan 1002).toOption | none
  guard (clear.revision == (if refused == 0 then 4 else 3) && clear.rows.isEmpty && clear.bytes.size == 16)
  let .done stats ← (s.plan 1002).toOption | none
  guard (stats.refused == refused && stats.refusal == if refused == 0 then none else some gone)

/-! ## Actions, byte by byte (docs/readers-mac.md)

Written by hand: "LAA1", one bit for the action, the number of the tree and that of the view, and what the action
needs. -/

private def put (n x : Nat) : ByteArray := Tests.Fuzz.Common.put false n x

private def act (bit tree view : Nat) (rest : ByteArray := .empty) : ByteArray :=
  Tests.Fuzz.Common.bytesOf [0x4c,0x41,0x41,0x31] ++ put 4 bit ++ put 8 tree ++ put 8 view ++ rest

private def textOf (bytes : List UInt8) : ByteArray := put 4 bytes.length ++ bytes.toByteArray

private def says {α : Type} : Result α → Option Error
  | .ok _ => none
  | .error e => some e

private def odd (text : String) : Option Error := some (.protocol "AppKit AX" text)
private def short (place left : Nat) (need : Nat := 4) : Option Error :=
  some (.malformed "AppKit AX" place s!"need {need} byte(s), {left} left")

/-- The size of a word. A constant, so that it is made once and not at each call. -/
@[noinline] private def wordSize : Nat := 2^32

/-- The records that get another answer than they should. The tree and the view have two halves that are not zero. -/
private def actionBytes (tree view : Nat) : List String := Id.run do
  let decode := Request.decode lim
  let mut wrong := []
  let mut tests : List (String × ByteArray × Option Error) := []
  let minus := fun n => wordSize - n
  let all : List (Nat × ByteArray × A11y.Action) := [(1,.empty,.activate),(2,.empty,.focus),
    (4,textOf [0x61,0xc3,0xa9],.setValue "aé"),(4,textOf [],.setValue ""),(8,.empty,.increment),(16,.empty,.decrement),
    (32,.empty,.minimum),(64,.empty,.maximum),(128,.empty,.pageUp),(256,.empty,.pageDown),
    (512,put 4 (minus 20) ++ put 4 31,.point ⟨⟨-20⟩,⟨31⟩⟩),(1024,put 4 4 ++ put 4 (minus 3),.wheel ⟨⟨4⟩,⟨-3⟩⟩)]
  for (bit,rest,action) in all do
    let b := act bit tree view rest
    if (decode b).toOption != some ⟨tree.toUInt64,view.toUInt64,action⟩ then wrong := s!"action {bit}" :: wrong
    -- The fields are words. Only the text is read in one piece.
    for n in [:b.size] do
      let want := if bit == 4 && n ≥ 28 then short 28 (n-28) (b.size-28) else short (n/4*4) (n%4)
      tests := (s!"action {bit}, {n} bytes",b.extract 0 n,want) :: tests
    for more in [1,4,b.size] do
      tests := (s!"action {bit} and {more} bytes",b ++ (b.extract 0 more),
        some (.malformed "AppKit AX" b.size s!"{more} trailing byte(s)")) :: tests
  -- One bit that has a meaning.
  for bit in [0,3,6,2048,4096,0x80000000,0x80000001,0x1000000,0xffffffff] do
    tests := (s!"action {bit}",act bit tree view,odd "unknown action") :: tests
  for i in [:4] do
    let b := act 1 tree view
    tests := (s!"magic {i}",b.extract 0 i ++ ⟨#[0]⟩ ++ b.extract (i+1) b.size,odd "action header") :: tests
  tests := tests ++ [("tree 0",act 1 0 view,odd "zero identifier"),("view 0",act 1 tree 0,odd "zero identifier"),
    ("tree 2^32",act 1 wordSize view,none),("view 2^32",act 1 tree wordSize,none),("all ones",act 1 (2^64-1) (2^64-1),none)]
  -- The length of a text and what there is.
  let text := fun (n : Nat) bytes => act 4 tree view (put 4 n ++ bytesOf bytes)
  tests := tests ++ [("a byte less",text 2 [0x61,0x62,0x63],some (.malformed "AppKit AX" 30 "1 trailing byte(s)")),
    ("a byte more",text 4 [0x61,0x62,0x63],short 28 3 4),("2^31",text (2^31) [0x61],some (.limitExceeded .paragraphBytes (2^31) lim.paragraphBytes)),
    ("2^32 - 1",text (2^32-1) [0x61],some (.limitExceeded .paragraphBytes (2^32-1) lim.paragraphBytes)),
    ("in the other order",text 0x3000000 [0x61,0x62,0x63],some (.limitExceeded .paragraphBytes 0x3000000 lim.paragraphBytes))]
  for bytes in [[0xc0,0x80],[0xed,0xa0,0x80],[0xf4,0x90,0x80,0x80],[0xc3],[0x61,0xe2,0x82],[0xff,0xfe,0x61,0]] do
    tests := (s!"text {bytes}",text bytes.length bytes,odd "invalid UTF-8") :: tests
  for bytes in [[0],[0x61,0],[0,0x61]] do tests := (s!"text {bytes}",text bytes.length bytes,odd "embedded NUL") :: tests
  -- 1/64 of a point, up to `side` points in every direction.
  let most := 64*lim.side
  for (x,ok) in [(most,true),(most+1,false),(minus most,true),(minus (most+1),false),(2^31-1,false),(2^31,false)] do
    for (bit,rest) in [(512,put 4 x ++ put 4 0),(512,put 4 0 ++ put 4 x),(1024,put 4 x ++ put 4 0),(1024,put 4 0 ++ put 4 x)] do
      let size := if x < 2^31 then x else wordSize - x
      tests := (s!"action {bit} at {x}",act bit tree view rest,
        if ok then none else some (.limitExceeded .side ((size+63)/64) lim.side)) :: tests
  for (what,b,want) in tests do
    if says (decode b) != want then wrong := s!"{what}: {repr (says (decode b))}" :: wrong
  -- Limits at the size, and one below.
  let b := act 4 tree view (textOf [0x61,0xc3,0xa9])
  if !(Request.decode {lim with displayReply := 31,paragraphBytes := 3} b).isOk then wrong := "at the limits" :: wrong
  if says (Request.decode {lim with displayReply := 30} b) != some (.limitExceeded .displayReply 31 30) then
    wrong := "displayReply" :: wrong
  if says (Request.decode {lim with paragraphBytes := 2} b) != some (.limitExceeded .paragraphBytes 3 2) then
    wrong := "paragraphBytes" :: wrong
  return wrong
where bytesOf (xs : List UInt8) := xs.toByteArray

/-- A record that is no action ends the run, also when it names a tree of the past. With the right form such an action
is only counted, or it arrives. -/
private def malformedLate (cfg : Cfg) : Option Unit := do
  let s ← opened app cfg
  let some (header,_) := (← s.accessibility).rows.find? (·.2.1 == "Run") | none
  let view := Tests.Fuzz.Common.number false header 0 8
  let step := fun (s : Live) b => says (Mac.Backend.step s (.display b))
  let press := act 1 1 view
  let there ← edit s 4
  let gone_ ← edit s 1
  for t in [there,gone_] do
    guard ((← t.accessibility).revision == 2)
    guard (step t press == none && step t (press.push 0) == some (.malformed "AppKit AX" 24 "1 trailing byte(s)") &&
      step t (press.extract 0 23) == short 20 3 && step t (act 0 1 view) == odd "unknown action" &&
      step t (act 3 1 view) == odd "unknown action" && step t (act 1 0 view) == odd "zero identifier" &&
      step t (act 4 1 view (textOf [0xff])) == odd "invalid UTF-8")
  guard ((← give there press).runtime.model == 5 && (← give gone_ press).refused == [gone])
  -- The tree that comes next, and a view that never was.
  guard (step there (act 1 3 view) == odd "obsolete presentation" && step there (act 1 2 999) == odd "unknown handle" &&
    (← give there (act 1 1 999)).refused == [gone] && (← give there (act 1 2 view)).runtime.model == 5)

private abbrev Short := {Limits.default with displayReply := 20000}

/-- In the loop a record may be as long as the limit, and only an action has another size than 128 bytes. -/
private def lengths (fonts : LayoutFonts Short) (on : Bool) (longest : Nat) : Option Unit := do
  let s : Mac.Loop.State Nat Nat Empty Unit Nat Short ← (Mac.Loop.start {
      init := (0,[]),update := fun m _ => (m,[]),scene := fun _ => Window "AppKit" (TextField "Name" ⟨"λ",String.length⟩) }
    {backend := {fonts,controlMotion := false},size := ⟨200,180⟩} (services := {accessibility := on})).toOption
  let .openWindow _ _ _ (.ok s) ← (s.plan 1).toOption | none
  let .poll _ wake ← (s.plan 1).toOption | none
  let .present _ sent ← ((← (wake (some geometry) 1).toOption).plan 1).toOption | none
  let s ← (sent 1).toOption
  let mut s := s
  let mut view := 1
  if on then
    let .accessibility ax (.ok next) ← (s.plan 1).toOption | none
    let some (header,_) := ax.rows.find? (·.2.1 == "Name") | none
    view := Tests.Fuzz.Common.number false header 0 8
    s := next
  let .poll _ wake ← (s.plan 1).toOption | none
  let write := fun (n : Nat) => act 4 1 view (textOf (List.replicate (n-28) 0x61))
  let wrong := some (Error.protocol "AppKit" "wrong native event length")
  let hear := fun (b : ByteArray) => do
    let .advance next ← ((← (wake (some b) 1).toOption).plan 1).toOption | none
    return next
  if on then
    for n in [28,127,128,129,longest] do
      guard ((← (← hear (write n)).toOption).program.map (·.runtime.model) == some (n-28))
    guard (says (wake (some (write (longest+1))) 1) == wrong)
    -- It is an action by its first four bytes only.
    guard (says (wake (some ((write 60).extract 0 3)) 1) == wrong && says (← hear ((write 60).extract 0 59)) == short 28 31 32)
  else
    for n in [28,127,129] do guard (says (wake (some (write n)) 1) == wrong)
    guard (says (← hear (write 128)) == some (.protocol "AppKit" "unsolicited AX action"))

/-- Exercise the complete native packet and action delivery from real layouts. -/
def suite : Suite where
  name := "mac.ax"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "AX test font" false
    let cfg : Cfg := {
      context := {fonts := .single face,constraints := .tight ⟨200,180⟩},target := {w := 200,h := 180} }
    let a ← expect "public tree bytes and protected edit suppression" (presentation cfg)
    let b ← expect "focus, edit, slider and action bounds" (actions cfg)
    let c ← expect "stable handles, coalesced retirement and owner-scoped delivery" (lifetimes cfg)
    let d ← expect "disabled and hidden actions" (unavailable cfg)
    let e ← expect "eleven action round trips and every truncated prefix" codecs
    let f ← expect "corrupt action words, UTF-8, lengths and lowered budgets" malformed
    let g ← expect "AX host opt-in, typed rows, focus, press and exact 128-byte edit" (host cfg).isSome
    let h ← expect "AX worker readback, delayed action after timer and tree removal" (worker cfg 4 5 0).isSome
    let i ← expect "AX worker counts a press for a button that the timer removed" (worker cfg 1 1 1).isSome
    let j ← expect "actions of an older tree arrive or are counted, and the window goes on" (older cfg).isSome
    let k ← expect "actions of the tree of now and of the future as before" (newer cfg).isSome
    let l ← expect "a press for a button with another key, and with another name only" (renamed cfg).isSome
    let wrong := actionBytes 0x100000002 0x300000004
    let m ← expect s!"actions, byte by byte: {wrong}" wrong.isEmpty
    let n ← expect "a malformed action of an older tree ends the run" (malformedLate cfg).isSome
    let o ← match Face.parse Short bytes with
      | .error _ => expect "AX font with a short limit" false
      | .ok face => return a+b+c+d+e+f+g+h+i+j+k+l+m+n +
          (← expect "how long an action may be in the loop" (lengths (.single face) true 20000).isSome) +
          (← expect "an action that nobody asked for" (lengths (.single face) false 20000).isSome)
    return a+b+c+d+e+f+g+h+i+j+k+l+m+n+o

end Tests.Mac.Ax
