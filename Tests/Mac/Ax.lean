import LeanGtk.Backend.Mac.Loop
import LeanGtk.Backend.Mac.Ax
import LeanGtk.Backend.Headless
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.Slider
import Tests.Kit.Suite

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
  let (ignored,_) ← (Mac.Backend.step focused (.display press)).toOption
  guard (ignored.runtime.model == 0 && ignored.runtime.host.route.activation.issued == 0 &&
    !(Mac.Backend.step focused (.display (press.push 0))).isOk)
  let action ← (Request.mk (ignored.accessibility.map (·.revision) |>.getD 2) button .activate).encode lim |>.toOption
  let (pressed,_) ← (Mac.Backend.step ignored (.display action)).toOption
  guard (pressed.runtime.model == 1 && pressed.runtime.host.route.activation.issued == 0)
  let removed ← (Request.mk (← pressed.accessibility).revision button .activate).encode lim |>.toOption
  guard (!(Mac.Backend.step pressed (.display removed)).isOk)
  let edit ← (Request.mk 1 text (.setValue (String.ofList (List.replicate 100 'x')))).encode lim |>.toOption
  guard (edit.size == 128)
  let (changed,_) ← (Mac.Backend.step s (.display edit)).toOption
  guard (changed.runtime.model == 100)

private abbrev Worker := Mac.Loop.State Nat Nat Empty Unit Nat lim

private def worker (cfg : Cfg) : Option Unit := do
  let timed := {app with init := (0,[.after 1000 4])}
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
  -- The timer replaces the handler while the native action is staged.
  let s ← (input (some press) 1001).toOption
  let .present f sent ← (s.plan 1001).toOption | none
  let .readback _ checked ← ((← (sent 1001).toOption).plan 1001).toOption | none
  let .accessibility ax (.ok s) ← ((← (checked f.pixels).toOption).plan 1001).toOption | none
  guard (ax.revision == 2)
  let .advance (.ok s) ← (s.plan 1001).toOption | none
  let .poll _ close ← (s.plan 1001).toOption | none
  let s ← (close (some (((Writer.empty 128).u32le 4).zeros 124).bytes) 1002).toOption
  let .advance (.ok s) ← (s.plan 1002).toOption | none
  let .accessibility clear (.ok s) ← (s.plan 1002).toOption | none
  guard (clear.revision == 3 && clear.rows.isEmpty && clear.bytes.size == 16)
  let .done _ ← (s.plan 1002).toOption | none
  return ()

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
    let h ← expect "AX worker readback, delayed action after timer and tree removal" (worker cfg).isSome
    return a+b+c+d+e+f+g+h

end Tests.Mac.Ax
