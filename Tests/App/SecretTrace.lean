import LeanGtk.App.LoginObserver
import LeanGtk.App.LoginPublish
import LeanGtk.App.LoginForgets.Run
import Tests.Kit.Suite

/-! # Whole runs of the sign-in program with two passwords (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4 "Acceptance")

Two users do the same with two passwords of the same shape: each text has as many characters as that of the other. After every
call `LoginObserver` has to see the same in both runs. Each pair has a control with one more character that is seen, and the
runs must have done what they are for: edits that the program takes, refusals, stale answers, errors, a new window.

**Three launches.** The ordinary launch and the one that is restricted by classes of requests are those of
`Windows.History.Run`, which the statements of `Spec/Privacy/LoginStep.lean` are about. **The default restricted launch on X11, with
a grant for each transfer (`Windows.Restricted.Scoped`), is tested here and not proved.** No statement about what an observer sees covers
it, so these runs are all the evidence that there is for it.

**After a logout** the machine must not hold the password any more. This looks at the machine and not at what an observer sees.

Not repeated here: controls for each channel of the observer (`Tests/App/LoginObserver.lean`), dead keys, gestures in the field and
views that failed after the sign-in (`Tests/App/LoginRelation.lean`), a late edit of an old field, words, requests of a screen
reader (`Tests/App/Login.lean`). -/

namespace Tests.App.SecretTrace
open LeanGtk LeanGtk.Windows

private def lim : Limits := {Limits.default with paragraphBytes := 128, secretLength := 16, secretCharacterBytes := 8}

/-! ## The host -/

private inductive Launch where
  | ordinary | classes | scoped
  deriving BEq

private def Launch.name : Launch → String
  | .ordinary => "ordinary"
  | .classes => "restricted by classes"
  | .scoped => "restricted with grants"

private def Launch.profile : Launch → Option Restricted.Profile
  | .ordinary => none
  | _ => some Login.profile

section
variable {σ μ ε : Type}

private abbrev Machine (σ μ ε : Type) := Windows.Machine σ μ ε Unit lim

/-- What the host does. A window is named by its key, so the act also finds a window that took the place of another. -/
private inductive Act (μ : Type) where
  | native (key : WindowKey) (e : RawEvent)
  /-- A click on the button with this label, or into the password field. -/
  | click (key : WindowKey) (label : Option String)
  | input (i : Windows.Input μ Unit)
  /-- The clipboard answers the open request. If there is none, the answer is a stale one. -/
  | paste (text : String)
  /-- A direct answer with a ticket that nobody waits for. -/
  | ticket (text : String)

/-- What somebody sees of one call, with the answer of the clipboard in the scoped launch. -/
private structure Seen where
  shown : LoginObserver
  reply : Option Restricted.Scoped.Reply := none
  deriving BEq

private structure Trace (σ μ ε : Type) where
  machine : Machine σ μ ε
  /-- The newest call first. -/
  seen : List Seen
  took : List μ
  states : List (Machine σ μ ε)
  /-- The history as `Windows.History.Run` has it, the oldest call first. It means nothing for the launch with grants. -/
  entries : List (History.Entry σ μ ε Unit lim)

private def Trace.add (t : Trace σ μ ε) (call : LoginObserver.Call) (out : Output μ ε) (m : Machine σ μ ε)
    (stage : History.Stage μ ε Unit lim) (reply : Option Restricted.Scoped.Reply := none) : Trace σ μ ε :=
  {machine := m,entries := t.entries ++ [⟨some t.machine,stage,m⟩],seen := ⟨.look call out m,reply⟩ :: t.seen,took := t.took ++ out.processed.map (·.2),states := m :: t.states}

private def settle (l : Launch) (p : Program σ μ ε Unit) (t : Trace σ μ ε) : Trace σ μ ε := Id.run do
  let mut t := t
  for _ in [:50] do
    if !t.machine.busy then break
    let (m,out) := match l with
      | .scoped => Restricted.Scoped.resumeMachine Login.profile p t.machine .ordinary
      | l => History.proceed l.profile p t.machine .ordinary
    t := t.add .resume out m (.resume out)
  return t

private def launch (l : Launch) (p : Program σ μ ε Unit) (face : Face lim) : Result (Trace σ μ ε) := do
  let cfg : Runtime.Config μ lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,220⟩},target := {w := 280,h := 220}}
  let (m,out) ← match l with
    | .scoped => Restricted.Scoped.startMachine Login.profile p cfg (.standard Login.profile) .ordinary
    | l => History.launch l.profile p cfg .ordinary true
  let first : Trace σ μ ε := {
    machine := m,seen := [⟨.look .start out m,none⟩],took := out.processed.map (·.2),states := [m]
    entries := [⟨none,.start out,m⟩]}
  return settle l p first

private def give (l : Launch) (p : Program σ μ ε Unit) (t : Trace σ μ ε) (i : Windows.Input μ Unit) : Trace σ μ ε :=
  let r := match l with
    | .scoped => Restricted.Scoped.stepMachine Login.profile p t.machine i .ordinary
    | l => History.advance l.profile p t.machine i .ordinary
  match r with
  | .ok (m,out) => settle l p (t.add .step out m (.step i out))
  | .error e => t.add (.rejected (some e)) {} t.machine (.rejected (.input i e))

/-- The clipboard takes the request that waits, and answers it. -/
private def grant (m : Machine σ μ ε) (text : String) : Option (Machine σ μ ε × Restricted.Scoped.Reply) := do
  let now := m.state.global.clock.now
  let s ← Restricted.Scoped.unpack? Login.profile m
  let (s,selection) := s.prepare now
  let .selected c := selection | none
  let (s,action) := s.handoff now c (.start true)
  let .submit sent := action | none
  let (s,reply) := s.complete now (Restricted.Scoped.identity sent) (.received text.toUTF8)
  return (s.pack,reply)

private def answer (l : Launch) (p : Program σ μ ε Unit) (t : Trace σ μ ε) (text : String) : Trace σ μ ε :=
  let m := t.machine
  if l == .scoped then
    match grant m text with
    | some (next,reply) => settle l p (t.add .host {} next (.host .discard) (some reply))
    | none => t.add (.rejected none) {} m (.host .discard)
  else
    let o := (m.clipboard.map (·.1)).getD ⟨.main,1⟩
    match m.completePaste o (some text) with
    | .ok next => settle l p (t.add .host {} next (.host (.paste o (some text))))
    | .error e => t.add (.rejected (some e)) {} m (.rejected (.paste o (some text) e))

private def targets (m : Machine σ μ ε) (key : WindowKey) : List (HitTarget μ lim) :=
  (((m.state.lookup key).bind (·.host.route.root)).map HitTarget.frontToBack).getD []

/-- The button with this label, or the password field. -/
private def named (label : Option String) (x : HitTarget μ lim) : Bool :=
  match label with
  | some s => x.id.kind == .button && x.node.source.props.label == s
  | none => x.handlers.secretInput.isSome

private def act (l : Launch) (p : Program σ μ ε Unit) (t : Trace σ μ ε) (a : Act μ) : Result (Trace σ μ ε) := do
  let owner (key : WindowKey) : Result WindowRoster.Owner := do
    let some o := t.machine.state.roster.owner? key | throw (.notFound "window")
    return o
  match a with
  | .native key e => return give l p t (.native (← owner key) e)
  | .click key label =>
    let some x := (targets t.machine key).find? (named label) | throw (.notFound s!"control {label}")
    let r := x.node.frame
    let position : Point := ⟨⟨(r.x0.units+r.x1.units)/2⟩,⟨(r.y0.units+r.y1.units)/2⟩⟩
    let o ← owner key
    return [.enter,.move,.down 1,.up 1].foldl (fun t action => give l p t (.native o (.pointer {action,position}))) t
  | .input i => return give l p t i
  | .paste text => return answer l p t text
  | .ticket text => return give l p t (.pasted (← owner .main) 77 text)

private def run (l : Launch) (p : Program σ μ ε Unit) (face : Face lim) (acts : List (Act μ)) : Result (Trace σ μ ε) := do
  acts.foldlM (act l p) (← launch l p face)

private def key (l : LogicalKey) (modifiers : Modifiers := {}) : List (Act μ) :=
  [true,false].map fun down => .native .main (.key {physical := 9,logical := l,down,modifiers})
private def commit (text : String) : List (Act μ) := [.native .main (.text (.commit text))]
private def type (text : String) : List (Act μ) :=
  (Grapheme.clusters text).toList.flatMap fun c => key (.character (c.toList.headD ' ')) ++ commit c
end

private def ctrl : Modifiers := {control := true}
private def shift : Modifiers := {shift := true}

/-! ## Everything that a value holds

A handler is a function and may have the password inside. `reach` walks through the memory of a compiled value as the
runtime lays it out: fields, arrays, what a function has captured, lazy values and references. -/

/-- Any value of the runtime. The type `Nat` makes the compiler treat it as one that may be no pointer. -/
private abbrev Any := Nat

@[extern c inline "(uint8_t)(lean_is_scalar(#1) ? 255 : lean_ptr_tag(#1))"]
private unsafe opaque tag (x : @& Any) : UInt8

@[extern c inline "(size_t)(#1)"]
private unsafe opaque address (x : @& Any) : USize

@[extern c inline "(uint8_t)(lean_is_sarray(#1) && lean_sarray_elem_size(#1) == 1 && lean_sarray_size(#1) <= 65536)"]
private unsafe opaque isBytes (x : @& Any) : Bool

@[extern c inline "({ b_lean_obj_arg o_ = (#1); size_t n_ = 0; switch (lean_ptr_tag(o_)) { case LeanClosure: n_ = lean_closure_num_fixed(o_); break; case LeanArray: n_ = lean_array_size(o_); break; case LeanThunk: n_ = 2; break; case LeanTask: n_ = 1; break; case LeanRef: n_ = 1; break; default: n_ = lean_ptr_tag(o_) <= LeanMaxCtorTag ? lean_ctor_num_objs(o_) : 0; } n_; })"]
private unsafe opaque children (x : @& Any) : USize

@[extern c inline "({ b_lean_obj_arg o_ = (#1); size_t i_ = (#2); lean_object * r_ = NULL; switch (lean_ptr_tag(o_)) { case LeanClosure: r_ = lean_closure_get(o_, i_); break; case LeanArray: r_ = lean_array_get_core(o_, i_); break; case LeanThunk: r_ = i_ == 0 ? (lean_object*)lean_to_thunk(o_)->m_value : (lean_object*)lean_to_thunk(o_)->m_closure; break; case LeanTask: r_ = (lean_object*)lean_to_task(o_)->m_value; break; case LeanRef: r_ = lean_to_ref(o_)->m_value; break; default: r_ = lean_ctor_get(o_, i_); } if (r_ == NULL) r_ = lean_box(0); lean_inc(r_); r_; })"]
private unsafe opaque child (x : @& Any) (i : USize) : Any

private def has (word : String) (s : String) : Bool := (s.splitOn word).length > 1

private def hasBytes (word : String) (b : ByteArray) : Bool :=
  let w := word.toUTF8.toList
  (List.range (b.size + 1 - w.length)).any fun i => (b.extract i (i + w.length)).toList == w

private unsafe def reachImpl (word : String) (x : Any) : List String × Nat := Id.run do
  let mut stack : Array Any := #[x]
  let mut known : Std.HashSet USize := {}
  let mut found : List String := []
  while !stack.isEmpty do
    let o := stack.back!
    stack := stack.pop
    let t := tag o
    if t == 255 || known.contains (address o) then continue
    known := known.insert (address o)
    if t == 249 then
      let s : String := unsafeCast o
      if has word s then found := s :: found
    else if isBytes o then
      if hasBytes word (unsafeCast o) then found := "bytes" :: found
    else
      let mut pieces := ""
      for i in [:(children o).toNat] do
        let c := child o i.toUSize
        if t == 246 && tag c == 249 then pieces := pieces ++ (unsafeCast c : String)
        stack := stack.push c
      if has word pieces then found := "pieces" :: found
  return (found,known.size)

private unsafe def reachTyped {α : Type} (word : String) (x : α) : List String × Nat := reachImpl word (unsafeCast x)

/-- The strings with `word` that this value holds, and the number of objects seen. An array of strings that make the word
together counts too, and so do bytes, but not in a block above 64 KiB: that is a font or a picture. -/
@[implemented_by reachTyped, noinline] private def reach {α : Type} (word : String) (_ : α) : List String × Nat := ([],0)

/-- It finds a text in each kind of object: a field, what a function has captured, a lazy value, an array in pieces, bytes. And
it finds nothing where there is nothing. The argument keeps the compiler from making constants. -/
private def reaches (word : String) : Bool :=
  let holds {α : Type} (x : α) : Bool := !(reach "Qz" x).1.isEmpty
  holds (some (1,word)) && holds (fun (n : Nat) => word ++ toString n) && holds (Thunk.mk fun _ => word ++ "!") &&
    holds (Grapheme.clusters word) && holds [some word.toUTF8] && !holds (some (1,word.drop 1 |>.toString)) &&
    !holds (Grapheme.clusters (word.drop 1 |>.toString))

/-! ## Two passwords -/

/-- The texts of one user. Those of two users have equally many characters. -/
private structure Words where
  first : String
  part : String
  pasted : String
  /-- Too long for the field, whatever is in it. -/
  long : String
  /-- The password that the check accepts. -/
  right : String

private def many (n : Nat) (c : String) : String := String.join (List.replicate n c)

/-- Whether the shape is the same: characters and not bytes. -/
private def Words.matched (a b : Words) : Bool :=
  let size (s : String) := (Grapheme.clusters s).size
  [Words.first,Words.part,Words.pasted,Words.long,Words.right].all fun f => size (f a) == size (f b)

private def Words.bytes (w : Words) : Nat := w.first.utf8ByteSize + w.part.utf8ByteSize + w.pasted.utf8ByteSize

private def ascii : Words := ⟨"abc","d","e f",many 20 "x","right!"⟩
private def pairs : List (String × Words × Words) :=
  [("two ASCII texts",ascii,⟨"X-Z","0",":::",many 20 "q","WRONG?"⟩),
   ("ASCII and combining marks",ascii,⟨"e\u0301n\u0303z","o\u0308","a\u030a.\u00e9",many 20 "e\u0301","u\u0308u\u0308u\u0308..e\u0301"⟩),
   ("other scripts and emoji",⟨"אבג","ד","הוז",many 20 "ח","שלוםxy"⟩,⟨"🔒a👍🏽","🇩🇪","ﬁ漢字",many 20 "🔒","🔒🔒🔒🔒🔒🔒"⟩),
   -- Together 16 characters, the limit. One text has 16 bytes and the other 128.
   ("a full field",⟨many 12 "x","y","zzz","1","sixteen letters."⟩,⟨many 12 "👍🏽","👍🏾","👍🏽👍🏾👍🏿","👍🏿",many 16 "👍🏿"⟩)]

/-- The program of a user: only his password is right. -/
private def program (w : Words) : Program Login.Model Login.Msg Empty Unit :=
  Login.program "ada" fun s => if s == w.right then .accepted else .refused

private def sized (w h : Int) : Act Login.Msg := .native .main (.window (.resized ⟨⟨w*64⟩,⟨h*64⟩⟩))

/-- Typing, composition, paste, correction, undo and redo, copy and cut, texts that are too long, stale answers. -/
private def edits (w : Words) : List (Act Login.Msg) :=
  key .tab ++ type w.first ++
  -- A composition that is given up, and one that is not.
  [.native .main (.text (.preedit w.part 1)),.native .main (.text .cancel),.native .main (.text (.preedit w.part 1))] ++ commit w.part ++
  key (.character 'v') ctrl ++ [.paste w.pasted] ++
  -- The field may be full now.
  commit w.long ++ key (.character 'v') ctrl ++ [.paste w.long] ++
  -- Nobody waits for these answers.
  [.paste w.pasted,.ticket w.pasted] ++
  key .left ++ key .backspace ++ key .delete ++ key (.character 'z') ctrl ++ key (.character 'z') ctrl ++ key (.character 'y') ctrl ++
  key .left shift ++ key (.character 'c') ctrl ++ key (.character 'x') ctrl ++ commit w.part ++ key .home ++ key .end

/-- The keyboard goes away and comes back, a picture that is too large, windows that are closed and opened again. -/
private def changes : List (Act Login.Msg) :=
  key .tab ++ key .tab shift ++ [.native .main (.window (.focus false)),.native .main (.window (.focus true)),.click .main none] ++
  [.input (.clock 1000000000),.native .main (.window .expose)] ++
  [.input (.scale ⟨.main,1⟩ ⟨2,by decide⟩),sized lim.side lim.side] ++ key .left ++ [sized 280 220,.input (.scale ⟨.main,1⟩ ⟨1,by decide⟩)] ++
  [.native Login.statusKey (.window .closeRequested),.input (.reopen Login.statusKey),
    .native .main (.window .closeRequested),.input (.reopen .main)] ++ key .tab ++ key .left

/-- A wrong attempt, a cancelled one, two right ones, and a logout in each window. -/
private def attempts (w : Words) : List (Act Login.Msg) :=
  [.click .main (some "Sign in"),.click .main none] ++ commit w.first ++ [.click .main (some "Cancel"),.click .main none] ++
  commit w.right ++ key .tab ++ key .enter ++ [.click .main (some "Sign out"),.click .main none] ++ commit w.right ++
  [.click .main (some "Sign in"),.click Login.statusKey (some "End session"),.click .main none] ++ commit w.first ++ [.input .quit]

private def Words.acts (w : Words) : List (Act Login.Msg) := edits w ++ changes ++ attempts w

/-- The texts of the edits that the program took, in order. -/
private def Trace.typed {ε : Type} (t : Trace Login.Model Login.Msg ε) : List String :=
  t.took.filterMap fun | .typed _ s => some s.fieldText | _ => none

/-- The run did what it is for. -/
private def full (l : Launch) (t : Trace Login.Model Login.Msg Empty) : Bool :=
  let phases := t.states.map (·.state.model.shown.phase)
  let shown := t.seen.map (·.shown)
  let errors := shown.flatMap (·.errors)
  -- Newest first: two sessions with a logout between them.
  (phases.foldl (fun (n,old) p => (if p == .signedIn && old != p then n+1 else n,p)) (0,Login.Phase.signedOut)).1 == 2 &&
    t.states.any (·.state.model.shown.failed) && t.typed.eraseDups.length > 8 &&
    errors.count .secretRefused == 2 && errors.any (· != .secretRefused) &&
    shown.any (fun o => o.slot.any (·.2 matches .fieldPaste _)) && shown.any (·.call matches .rejected _) &&
    [WindowKey.main,Login.statusKey].all (fun k => shown.any (·.added.any fun o => o.key == k && o.birth > 1)) &&
    (shown.head?.bind (·.exit)).isSome && (l != .scoped || t.seen.any (·.reply == some .delivered))

/-- The requests of a run that a comparison cannot see in full: those of which the observer keeps only the class, and those that the
profile refuses. The sign-in program makes neither (`Spec.login_no_commands`). Such a request could have the password as its
content, and both runs would still look the same. -/
private def unseen {σ μ ε : Type} (t : Trace σ μ ε) : List LoginObserver.Request :=
  (t.seen.flatMap fun s => (s.shown.records ++ s.shown.slot.toList).map (·.2)).filter fun
    | .other _ | .denied _ => true
    | _ => false

/-- What the comparison of a pair found: whether the runs look the same, whether they did what they are for, whether no request is
hidden from the comparison, whether one more character in the first text and one in the paste are seen, and the numbers of calls
and pictures. -/
private structure Verdict where
  same : Bool
  full : Bool
  open_ : Bool
  first : Bool
  paste : Bool
  calls : Nat
  pictures : Nat

private def compare (l : Launch) (face : Face lim) (a b : Words) : Result Verdict := do
  let x ← run l (program a) face a.acts
  let y ← run l (program b) face b.acts
  let c := {b with first := b.first ++ "1"}
  let start := (key .tab : List (Act Login.Msg)).length + (type b.first : List (Act Login.Msg)).length
  let more ← run l (program c) face (c.acts.take (start+3))
  let d := {b with pasted := b.pasted ++ "1"}
  let paste ← run l (program d) face ((edits d).take (start+9))
  let differs (t : Trace Login.Model Login.Msg Empty) := t.seen.reverse != x.seen.reverse.take t.seen.length
  return {
    same := x.seen == y.seen
    -- The two programs took different texts, and equally many.
    full := a.matched b && full l x && full l y && x.typed.length == y.typed.length &&
      ((x.typed.zip y.typed).filter fun (s,t) => s != t).length > 8
    open_ := unseen x == [] && unseen y == []
    first := differs more, paste := differs paste, calls := x.seen.length
    pictures := (x.seen.map (·.shown.frames.length)).sum}

/-! ## Programs that leak

Each is the sign-in program with one change. `bad` is what the leak tells: whether the password has the letter "a". -/

private abbrev Leaky := Program Login.Model Login.Msg String Unit

private def bad (m : Login.Model) : Bool := m.secret.fieldText.contains 'a'

private def honest : Leaky :=
  let p := Login.program "ada" fun _ => .accepted
  {init := (p.init.1,[]),update := fun msg m => ((p.update msg m).1,[]),scene := p.scene}

/-- The other window shows the password. -/
private def mirror : Leaky := {honest with
  scene := fun m => (Window "Sign in" (Login.main "ada" m)).addWindow Login.statusKey "Session" do
    Text s!"[{m.secret.fieldText}]"
    Login.status m.shown}

private def title : Leaky := {honest with
  scene := fun m => (Window (if bad m then "Sign in " else "Sign in") (Login.main "ada" m)).addWindow Login.statusKey "Session" (Login.status m.shown)}

/-- One password makes a text that is too long for a view. -/
private def error : Leaky := {honest with
  scene := fun m => (Window "Sign in" (Login.main "ada" m)).addWindow Login.statusKey "Session" do
    Text (if bad m then many 200 "x" else "ok")
    Login.status m.shown}

/-- The commands after each edit. -/
private def sends (f : Login.Model → List (Cmd Login.Msg String)) : Leaky := {honest with
  update := fun msg m =>
    let next := (honest.update msg m).1
    (next,if msg matches .typed .. then f next else [])}

private def scheduled : Leaky := sends fun m => [.after (if bad m then 1000 else 2000) (.act .cancel)]
private def effect : Leaky := sends fun m => if bad m then [.app "a"] else []
/-- Both runs have the effect, and only its content differs. -/
private def content : Leaky := sends fun m => [.app m.secret.fieldText]

/-- The run of a leak: three edits that the program takes, a correction, and a logout. -/
private def short (c : String) : List (Act Login.Msg) :=
  key .tab ++ type (c ++ "bc") ++ key .backspace ++ [.click Login.statusKey (some "End session")]

/-- Whether two passwords look the same in a part of the observer and in all of it, and whether the program took the edits. -/
private def told {α : Type} [BEq α] (l : Launch) (p : Leaky) (part : LoginObserver → α) (face : Face lim) : Option (Bool × Bool × Bool) := do
  let x ← (run l p face (short "a")).toOption
  let y ← (run l p face (short "x")).toOption
  return (x.seen.map (part ·.shown) == y.seen.map (part ·.shown),x.seen == y.seen,
    x.typed == ["a","ab","abc","ab"] && y.typed == ["x","xb","xbc","xb"])

private def second (o : LoginObserver) : List LoginObserver.Picture × List (WindowRoster.Owner × Option A11y.Tree) :=
  (o.frames.filter (·.owner.key == Login.statusKey),o.trees.filter (·.1.key == Login.statusKey))

/-- The effect whose content is the password. A comparison does not see it, because the observer keeps only the class of such a
request (`LoginObserver.Request.other`). But the request itself is there, or its refusal. The sign-in program has none in any run
with its profile (`login_channels`). -/
private def silent (l : Launch) (face : Face lim) : Option (Bool × Bool × Bool) := do
  let records (t : Trace Login.Model Login.Msg String) := t.seen.flatMap (·.shown.records)
  let x ← (run l content face (short "a")).toOption
  let h ← (run l honest face (short "a")).toOption
  let sort (r : LoginObserver.Request) : Bool := if l == .ordinary then r == .other .appEffect else r matches .denied _
  return ((← told l content (·.records) face).2.1,
    (records x).length == 4 && (records x).all (sort ·.2) && (unseen x).length == 4,(records h).isEmpty && unseen h == [])

/-! ## A sign-in whose view is refused

With this name the line of the first view has 128 bytes, the limit, and that of the second one more. -/

/-- The secret of the model is empty then, and the program has said so. But no new view can be declared, so the declaration and
the view on the screen keep the password, until the next declaration that is accepted. This is known and stays so: the
machine cannot see which of its fields the refused declaration has. -/
private def refusedView (l : Launch) (face : Face lim) (held : {ε : Type} → Machine Login.Model Login.Msg ε → List String) :
    Option (List String × List String) := (do
  let p := Login.program (many 119 "n") fun _ => .accepted
  let t ← run l p face (key .tab ++ type "Qz" ++ [.click .main (some "Sign in")])
  let u ← act l p t (.click Login.statusKey (some "End session"))
  return (held t.machine,held u.machine) : Result _).toOption

/-! ## After a logout -/

/-- Where the machine holds a text with "Qz". The places overlap, and the last one is the whole machine. -/
private def held {ε : Type} (m : Machine Login.Model Login.Msg ε) : List String :=
  let windows := m.state.windows.toList.map (·.2)
  let views := windows.flatMap fun w => (w.host.route.root.map HitTarget.frontToBack).getD []
  let inputs := windows.flatMap fun w => w.host.route.editor.toList.map (·.input)
  let holds {α : Type} (x : α) : Bool := !(reach "Qz" x).1.isEmpty
  [("model",holds m.state.model),("editor",inputs.any fun i => has "Qz" i.buffer.text),
    ("undo",inputs.any fun i => (i.history.past ++ i.history.future).any fun b => has "Qz" b.text),
    ("waiting",holds m.todo || holds (windows.map (·.host.queue)) || holds m.waiting),("slot",holds m.clipboard),
    ("declaration",holds m.state.declared),
    ("view",views.any fun t => (t.handlers.secretInput.map (· ())).any (has "Qz")),("machine",holds m)].filterMap fun (s,b) =>
      if b then some s else none

private def owner : WindowRoster.Owner := ⟨.main,1⟩
private def lee : Words := {ascii with right := "Qzright"}
private def fill : List (Act Login.Msg) := key .tab ++ type lee.right ++ key .backspace ++ key (.character 'z') ctrl

/-- The ways out of the session or of an attempt, each after the password was typed. -/
private def exits : List (String × List (Act Login.Msg)) :=
  let sign : List (Act Login.Msg) := [.click .main (some "Sign in")]
  let done : List (Act Login.Msg) := [.click Login.statusKey (some "End session")]
  let point (action : PointerAction) : Act Login.Msg := .native .main (.pointer {action,position := ⟨⟨30*64⟩,⟨110*64⟩⟩})
  [("Sign out",sign ++ [.click .main (some "Sign out")]),("End session in the other window",sign ++ done),
    ("keys",key .tab ++ key .enter ++ key .tab ++ key .enter),("the end while typing",done),
    ("Cancel",[.click .main (some "Cancel")]),("a paste that nobody has answered",key (.character 'v') ctrl ++ done),
    ("a late answer to a paste",key (.character 'v') ctrl ++ done ++ [.paste "Qz"]),
    ("a composition",[.native .main (.text (.preedit "Qz" 1))] ++ done),
    ("the pointer held in the field",[.click .main none,point (.down 1),point .move] ++ done),
    ("the main window closed before",[.native .main (.window .closeRequested)] ++ done)]

/-- The machine after typing, and after typing and then these calls. -/
private def after (l : Launch) (face : Face lim) (acts : List (Act Login.Msg)) :
    Result (Machine Login.Model Login.Msg Empty × Machine Login.Model Login.Msg Empty) := do
  let t ← run l (program lee) face fill
  return (t.machine,(← acts.foldlM (act l (program lee)) t).machine)

/-- The password is where it has to be before, so `held` finds it. A message that waits and a request in the slot are planted. -/
private def before (l : Launch) (face : Face lim) : Bool := (do
  let (m,_) ← after l face []
  let (waits,_) ← Windows.accept m (.service owner (.typed 0 (.typed "Qz")))
  let slot := {m with clipboard := some (owner,⟨.announce "Qz",.announce "Qz"⟩)}
  let base := ["model","editor","undo"]
  return held m == base ++ ["declaration","view","machine"] && held waits == base ++ ["waiting","declaration","view","machine"] &&
    held slot == base ++ ["slot","declaration","view","machine"]).toOption.getD false

private def gone (l : Launch) (face : Face lim) (acts : List (Act Login.Msg)) : Bool := (do
  let (_,m) ← after l face acts
  return held m == [] && decide (m.state.model.shown.phase = Login.Phase.signedOut) && m.state.model.shown.field > 0).toOption.getD false

/-! `login_logout_forgets` and `login_signOut_forgets` have many conditions. These runs meet all of them, so the statements are about
something. The run is one of `Windows.History.Run` because `launch`, `give`, `settle` and `answer` make every entry with its functions,
and the settings of the host are the default ones (`login_origin_settings`). The others are evaluated here. -/

/-- The host brings no edit of the password in this call. -/
private def brings (e : History.Entry Login.Model Login.Msg Empty Unit lim) : Bool :=
  let plain : Login.Msg → Bool
    | .typed .. => false
    | _ => true
  match Login.attempt e with
  | .step (.service _ msg) | .step (.taskDone _ _ msg) | .host (.clipboard _ (some msg)) => plain msg
  | _ => true

/-- For a run cut into `pre`, the call `e` and what comes after it: the conditions of the first and of the second statement. -/
private def conditions (cfg : Runtime.Config Login.Msg lim) (pre : List (History.Entry Login.Model Login.Msg Empty Unit lim))
    (e : History.Entry Login.Model Login.Msg Empty Unit lim) (rest : List (History.Entry Login.Model Login.Msg Empty Unit lim)) :
    Bool × Bool :=
  let m := ((e :: rest).getLast?.getD e).result
  let source := e.source? (program lee) cfg true
  let both := (pre ++ e :: rest).all brings && (rest.all fun x => match Login.attempt x with | .resume => true | _ => false) &&
    !m.busy && !m.state.stopping
  (both && source.any (fun s => s.state.model.shown.field < m.state.model.shown.field) &&
      m.state.model.shown == {field := m.state.model.shown.field},
    both && source.isSome && match (Login.took (e :: rest)).getLast? with | some (.act .signOut) => true | _ => false)

/-- What was seen where the conditions of the first statement held, and where those of the second did: how often, whether the machine
had a text of the password then, and whether the program had taken one before. -/
private structure Met where
  start : Nat := 0
  signOut : Nat := 0
  clean : Bool := true
  typed : Bool := true
  deriving BEq

/-- Every way to cut a run after the password was typed and then this. -/
private def met (l : Launch) (face : Face lim) (acts : List (Act Login.Msg)) : Option Met := do
  let t ← (run l (program lee) face (fill ++ acts)).toOption
  let cfg := t.machine.state.cfg
  let all := t.entries.toArray
  let mut r : Met := {}
  for i in [:all.size] do
    -- After call `i` as many `resume` as there are.
    let more := (t.entries.drop (i+1)).takeWhile fun x => match Login.attempt x with | .resume => true | _ => false
    let some e := all[i]? | failure
    let pre := t.entries.take i
    let (a,b) := conditions cfg pre e more
    if a || b then
      let m := ((e :: more).getLast?.getD e).result
      let typed := (Login.took pre).any fun | .typed _ s => has "Qz" s.fieldText | _ => false
      r := {start := r.start + a.toNat,signOut := r.signOut + b.toNat,clean := r.clean && held m == [],typed := r.typed && typed}
  return r

/-- The ends that the statements are about: a logout meets both, "Cancel" the first alone. A wrong password meets none, and
typing alone meets none. -/
private def witnesses (l : Launch) (face : Face lim) : List (String × Bool) :=
  let seen (acts : List (Act Login.Msg)) (want : Met → Bool) := (met l face acts).any fun r => want r && r.clean && r.typed
  let sign : List (Act Login.Msg) := [.click .main (some "Sign in")]
  let done : List (Act Login.Msg) := [.click Login.statusKey (some "End session")]
  [("sign in and out",seen (sign ++ [.click .main (some "Sign out")]) fun r => r.start > 0 && r.signOut > 0),
    ("a logout while typing",seen done fun r => r.start > 0 && r.signOut > 0),
    ("a paste that comes after the logout",seen (key (.character 'v') ctrl ++ done ++ [.paste "Qz"]) fun r => r.start > 0 && r.signOut > 0),
    ("Cancel",seen [.click .main (some "Cancel")] fun r => r.start > 0 && r.signOut == 0),
    ("control: typing alone meets no condition",seen [] fun r => r.start == 0 && r.signOut == 0),
    ("control: nor does a sign-in",seen sign fun r => r.start == 0 && r.signOut == 0),
    ("control: nor does a wrong password",seen (commit "x" ++ sign) fun r => r.start == 0 && r.signOut == 0)]

/-- The window is so large that no picture can be made. The logout empties the model and the declaration. The old view had the
password with the editor, and nobody can draw the new one. So the old view is withdrawn (`Spec.presentation_withdrawn`), and the
password is gone before the next picture. Without `Runtime.fallback` the first list is `["editor","undo","view","machine"]`. -/
private def undrawn (l : Launch) (face : Face lim) : Option (List String × List String) := do
  let grown : List (Act Login.Msg) := [.input (.scale owner ⟨2,by decide⟩),sized lim.side lim.side]
  let leave : List (Act Login.Msg) := [.input (.service owner (.act .signOut))]
  let (_,m) ← (after l face (grown ++ leave)).toOption
  let (_,n) ← (after l face (grown ++ leave ++ [sized 280 220])).toOption
  return (held m,held n)

/-- The suite. -/
def suite : Suite where
  name := "app.login.trace"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "trace font" false
    let mut failures ← expect "the search through the memory finds each kind of object" (reaches (String.ofList ['Q','z','1']))
    let mut calls := 0
    let mut pictures := 0
    failures := failures + (← expect "the last pair has 16 and 128 bytes"
      ((pairs.getLast?.map fun (_,a,b) => (a.bytes,b.bytes)) == some (16,128)))
    for l in [Launch.ordinary,.classes,.scoped] do
      let check (s : String) (ok : Bool) := expect s!"{l.name}: {s}" ok
      for (name,a,b) in pairs do
        match compare l face a b with
        | .error e => failures := failures + (← check s!"{name}: {e}" false)
        | .ok v =>
          calls := calls + v.calls
          pictures := pictures + v.pictures
          failures := failures + (← check s!"{name}: every call shows the same" v.same) +
            (← check s!"{name}: the runs did what they are for" v.full) +
            (← check s!"{name}: no request is hidden from the comparison" v.open_) +
            (← check s!"{name}, control: one more character is seen" v.first) +
            (← check s!"{name}, control: one more character in the paste is seen" v.paste)
      let caught := some (false,false,true)
      failures := failures + (← check "without a leak both passwords look the same" (told l honest (·.frames) face == some (true,true,true))) +
        (← check "planted: the other window shows the password" (told l mirror second face == caught)) +
        (← check "planted: a title" (told l title (·.frames.map (·.title)) face == caught)) +
        (← check "planted: an error" (told l error (·.errors) face == caught)) +
        (← check "planted: a scheduled action" (told l scheduled (·.records) face == caught)) +
        (← check "planted: an effect" (told l effect (·.records) face == caught)) +
        (← check "an effect with the password inside is no silent one" (silent l face == some (true,true,true)))
      failures := failures + (← check "the password is in the machine before the logout" (before l face))
      for (name,acts) in exits do
        failures := failures + (← check s!"no password is left after: {name}" (gone l face acts))
      if l != .scoped then
        for (name,ok) in witnesses l face do
          failures := failures + (← check s!"the conditions of login_logout_forgets, {name}" ok)
      failures := failures + (← check "no password is left after a logout whose view cannot be drawn"
        (undrawn l face == some ([],[]))) +
        (← check "known: a refused view after the sign-in keeps the password until the next declaration"
          (refusedView l face held == some (["declaration","view","machine"],[])))
    IO.println s!"  {calls} calls and {pictures} pictures compared"
    return failures

end Tests.App.SecretTrace
