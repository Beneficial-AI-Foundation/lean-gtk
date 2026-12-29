import LeanGtk.App.MenuCommands
import LeanGtk.Core.Bytes.Writer
import Std.Data.HashSet.Basic

/-! # AppKit command menus (Plan.md §3.4, §4.6 H-7, §4.10 B-9, R-PDF-5, R-PDF-11)

Keep one snapshot chain for the host lifetime. Publish the same command
table as the installed route, only for a committed presentation. Replace
the native menu atomically. A failed replacement must stop dispatch, and
teardown must clear the menu before another window can accept actions.
The main thread retains each item's original revision and tag together.
Resolve that pair on the worker against the *current* installed snapshot
at delivery, after draining continuations. `Snapshot.update` keeps the revision
while the rows stay the same, and `Snapshot.late` finds the row of a choice of one
of the last `remembered` menus again by its keys and its text, never by its old
tag (docs/menu-choice-plan.md §5.2, S-7, C-1). Never turn a click into a
synthetic key. A choice gives a user activation only through `Snapshot.choose`,
which `Snapshot.late` calls: for a row of the current snapshot whose command
asks for it, and only if the shim reports that a mouse or key event caused the
choice.

Shortcut hints are display text only. Leave key equivalents empty so that
text, scope, conflict and repeat handling stay with Shortcut.routeEvent.
As in Menu.Item.node, scope affects keyboard routing, while direct selection
uses the presented row's enabled flag.
-/

namespace LeanGtk.Mac.Menu

variable {μ : Type} {lim : Limits}

/-- Native metadata only. Tags start at one in declaration order, even
when rows in different groups were interleaved. -/
structure Item where
  key : String
  title : String
  hint : String
  tag : UInt32
  enabled : Bool
  deriving Repr, DecidableEq

/-- A localized heading and its rows in the order used by MenuBar. -/
structure Group where
  key : String
  title : String
  items : Array Item
  deriving Repr, DecidableEq

/-- The bytes of a row in the packet that shows the menu: 20 and its texts. -/
def Item.bytes (a : Item) : Nat := 20 + a.key.utf8ByteSize + a.title.utf8ByteSize + a.hint.utf8ByteSize

/-- The bytes of a heading and its rows in that packet. -/
def Group.bytes (g : Group) : Nat :=
  12 + g.key.utf8ByteSize + g.title.utf8ByteSize + (g.items.toList.map Item.bytes).sum

/-- What the limits allow a menu to be: at most `nodes` rows under at most `children` headings, and a packet of
at most `displayReply` bytes, in which all its texts are. -/
structure Small (lim : Limits) (groups : Array Group) : Prop where
  headings : groups.size ≤ lim.children
  rows : (groups.toList.map (·.items.size)).sum ≤ lim.nodes
  bytes : (groups.toList.map Group.bytes).sum ≤ lim.displayReply

/-- How many menus before the current one are remembered, so that a choice of one of them can still
find its row. Each change of the rows needs a frame of its own, and a choice waits for a few frames at
most. The choice of a menu that is older than these finds no row. -/
def remembered : Nat := 4

-- No two rows of a menu have the same tag.
private def Distinct (groups : Array Group) : Prop :=
  ∀ g ∈ groups, ∀ h ∈ groups, ∀ a ∈ g.items, ∀ b ∈ h.items, a.tag = b.tag → g.key = h.key ∧ a = b

-- Tags are places in `targets`, counted from one, and an enabled row has a target there.
private def Filled {α : Type} (groups : Array Group) (targets : Array (Option α)) : Prop :=
  ∀ g ∈ groups, ∀ a ∈ g.items, a.tag ≠ 0 ∧ a.tag.toNat ≤ targets.size ∧
    (a.enabled = true → ∃ t, targets[a.tag.toNat - 1]? = some (some t))

-- What holds of every snapshot. The proof costs nothing at run time.
private structure Sound {α : Type} (lim : Limits) (groups : Array Group) (older : List (UInt64 × Array Group))
    (targets : Array (Option α)) : Prop where
  distinct : Distinct groups
  filled : Filled groups targets
  bounded : older.length ≤ remembered
  before : ∀ p ∈ older, Distinct p.2
  small : ∀ g ∈ groups :: older.map Prod.snd, Small lim g
  messages : targets.size = (groups.toList.map (·.items.size)).sum

/-- A successfully checked menu, and the rows of the last `remembered` menus before it. Only Lean
retains application messages, and only those of the current menu. Disabled items have no target. -/
structure Snapshot (μ : Type) (lim : Limits) where
  private mk ::
  revision : UInt64
  groups : Array Group
  -- The menus before this one with their revisions, the newest first.
  private older : List (UInt64 × Array Group)
  private targets : Array (Option (μ × Option (UserActivation → μ)))
  private sound : Sound lim groups older targets

/-- Initial state before the host installs any menu. Do not reset the
counter while callbacks from an earlier publication can still arrive. -/
def Snapshot.empty (μ : Type) (lim : Limits) : Snapshot μ lim :=
  ⟨0,#[],[],#[],⟨by simp [Distinct],by simp [Filled],by simp [remembered],by simp,
    by simpa using ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,rfl⟩⟩

/-- All menus that a snapshot remembers, the current one first. -/
def Snapshot.menus (s : Snapshot μ lim) : List (Array Group) := s.groups :: s.older.map Prod.snd

/-- How many messages it has. Only those of the current menu are kept. -/
def Snapshot.messages (s : Snapshot μ lim) : Nat := s.targets.size

/-- Every snapshot has at most five menus, each within the limits, and one place for a message in each row of
the current one. -/
theorem Snapshot.small (s : Snapshot μ lim) :
    s.menus.length ≤ remembered + 1 ∧ (∀ g ∈ s.menus, Small lim g) ∧
      s.messages = (s.groups.toList.map (·.items.size)).sum :=
  ⟨by simpa [menus] using s.sound.bounded,s.sound.small,s.sound.messages⟩

/-- The rows that the shim showed under this revision, if it is the current one or a remembered one. -/
def Snapshot.shown (s : Snapshot μ lim) (revision : UInt64) : Option (Array Group) :=
  if revision = s.revision then some s.groups else s.older.lookup revision

/-- The message of an enabled row of this revision, and `Command.activated` of its command. -/
def Snapshot.target (s : Snapshot μ lim) (revision : UInt64) (tag : UInt32) :
    Option (μ × Option (UserActivation → μ)) :=
  if revision ≠ s.revision ∨ tag = 0 then none else s.targets[tag.toNat - 1]?.join

/-- Validate a native selection using the original revision and tag.
An unknown, disabled or obsolete item cannot produce a message. -/
def Snapshot.lookup (s : Snapshot μ lim) (revision : UInt64) (tag : UInt32) : Option μ :=
  (s.target revision tag).map Prod.fst

/-- Even if a new row occupies the same slot, the old action cannot target it. -/
theorem Snapshot.lookup_stale (s : Snapshot μ lim) (revision : UInt64) (tag : UInt32)
    (stale : revision ≠ s.revision) : s.lookup revision tag = none := by
  simp [lookup,target,stale]

/-- The message for a choice, and the ledger after it. `none` if `lookup` finds no row. A token is
issued only if the command has `activated` and the user caused the choice. -/
def Snapshot.choose (s : Snapshot μ lim) (ledger : Activation.State) (revision : UInt64)
    (tag : UInt32) (cause : Activation.Cause) : Option (Activation.State × μ) :=
  match s.target revision tag with
  | none => none
  | some (message,none) => some (ledger,message)
  | some (message,some activated) =>
    match ledger.choose cause with
    | (next,some token) => some (next,activated token)
    | (_,none) => some (ledger,message)

/-- Whether a row of now still is the row of an older menu: the same key, title and hint, and enabled
then and now. The place, the tag and the message are not compared. -/
def Item.same (old now : Item) : Bool :=
  old.enabled && now.enabled && now.key == old.key && now.title == old.title && now.hint == old.hint

/-- The tag of now for a choice with this revision and tag. For the current revision it is the tag
itself. For a remembered one, the row that had the tag there is looked up, and then the first row of now
that is the same (`Item.same`) in a group with the same key. The old tag is never used as a place in
the menu of now. -/
def Snapshot.resolve (s : Snapshot μ lim) (revision : UInt64) (tag : UInt32) : Option UInt32 :=
  if revision = s.revision then some tag else
    match s.older.lookup revision with
    | none => none
    | some groups =>
      match groups.toList.findSome? fun g => (g.items.toList.find? (·.tag == tag)).map (g.key,·) with
      | none => none
      | some (group,old) => s.groups.toList.findSome? fun g =>
          if g.key = group then (g.items.toList.find? old.same).map (·.tag) else none

/-- `choose` for a choice that may be of an older menu: it is the choice of the row that `resolve`
finds, with the message of now and under the conditions of `choose` for a token. `none` if there is no
such row. -/
def Snapshot.late (s : Snapshot μ lim) (ledger : Activation.State) (revision : UInt64)
    (tag : UInt32) (cause : Activation.Cause) : Option (Activation.State × μ) :=
  match s.resolve revision tag with
  | none => none
  | some now => s.choose ledger s.revision now cause

-- The shim can always enforce the project caps even if the application
-- selects larger limits. In particular all lengths and tags fit UInt32.
private def check (limits : Limits) (kind : LimitKind) (n : Nat) : Result Unit := do
  limits.check kind n
  Limits.default.check kind n

private def text (limits : Limits) (value : String) : Result Unit := do
  check limits .paragraphBytes value.utf8ByteSize
  if value.contains '\x00' then throw (.invalidArgument "NUL in menu string")

private def key (limits : Limits) (value : String) : Result Unit := do
  text limits value
  if value.isEmpty then throw (.invalidArgument "empty menu key")

private def label (limits : Limits) (value fallback : String) : Result String := do
  text limits value
  if !value.trimAscii.isEmpty then return value
  text limits fallback
  return fallback

private def shortcut (limits : Limits) (chord : Option Shortcut.Chord) : Result String := do
  let some c := chord | return ""
  if let .function n := c.key then
    if n > 0xffffffff then throw (.invalidArgument "invalid menu function key")
  let hint := LeanGtk.Menu.hint c
  text limits hint
  return hint

private def string (w : Bytes.Writer) (s : String) : Bytes.Writer :=
  (w.u32le s.utf8ByteSize.toUInt32).append s.toUTF8

private def encode (revision : UInt64) (groups : Array Group) (size : Nat) : Result ByteArray := do
  let mut w := (Bytes.Writer.empty size).u32le 0x314d474c
  w := ((w.u32le revision.toUInt32).u32le (revision >>> 32).toUInt32).u32le groups.size.toUInt32
  for g in groups do
    w := string (string (w.u32le g.items.size.toUInt32) g.key) g.title
    for row in g.items do
      w := (w.u32le row.tag).u32le (if row.enabled then 1 else 0)
      w := string (string (string w row.key) row.title) row.hint
  if w.size != size then throw (.protocol "AppKit" "menu size mismatch")
  return w.bytes

-- What `publish` knows after some rows of the table.
private structure Build (μ : Type) where
  groups : Array Group := #[]
  targets : Array (Option (μ × Option (UserActivation → μ))) := #[]
  indices : Std.HashMap String Nat := ∅
  seen : Std.HashSet (String × String) := ∅
  size : Nat := 16

-- The checks of a new group. The result has its index, its heading and the size with it.
private def caption (lim : Limits) (title : String → String) (count size : Nat) (group : String) :
    Result (String × Nat) := do
  check lim .children (count+1)
  let heading ← label lim (title group) "Menu"
  let size := size + 12 + group.utf8ByteSize + heading.utf8ByteSize
  check lim .displayReply size
  return (heading,size)

-- The checks of a row in a group that has `count` rows, in a menu with `groups` groups and `rows` rows.
private def item (lim : Limits) (count groups rows size : Nat) (row : MenuCommands.Row μ) :
    Result (Item × Nat) := do
  check lim .children (count+1)
  check lim .nodes (groups+rows+1)
  let name ← label lim row.item.title "Menu item"
  let hint ← shortcut lim row.item.shortcut
  let size := size + 20 + row.item.key.utf8ByteSize + name.utf8ByteSize + hint.utf8ByteSize
  check lim .displayReply size
  return (⟨row.item.key,name,hint,(rows+1).toUInt32,row.item.enabled⟩,size)

private def Build.add (lim : Limits) (title : String → String) :
    Build μ → MenuCommands.Row μ → Result (Build μ)
  | ⟨groups,targets,indices,seen,size⟩, row => do
    key lim row.group
    key lim row.item.key
    let address := (row.group,row.item.key)
    if seen.contains address then throw (.invalidArgument "duplicate item key within menu")
    let seen := seen.insert address
    match indices[row.group]? with
    | none =>
      let (heading,size) ← caption lim title groups.size size row.group
      let (item,size) ← item lim 0 (groups.size+1) targets.size size row
      return ⟨groups.push ⟨row.group,heading,#[item]⟩,
        targets.push (if item.enabled then some (row.item.message,row.activated) else none),
        indices.insert row.group groups.size,seen,size⟩
    | some index =>
      let some group := groups[index]? | throw (.protocol "AppKit" "missing menu group")
      let (item,size) ← item lim group.items.size groups.size targets.size size row
      return ⟨groups.modify index fun g => {g with items := g.items.push item},
        targets.push (if item.enabled then some (row.item.message,row.activated) else none),
        indices,seen,size⟩

private def build (lim : Limits) (title : String → String) (rows : List (MenuCommands.Row μ)) :
    Result (Build μ) := do
  check lim .displayReply 16
  rows.foldlM (Build.add lim title) {}

private theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a,rfl,h⟩

private theorem item_tag {lim : Limits} {count groups rows size : Nat} {row : MenuCommands.Row μ}
    {out : Item × Nat} (h : item lim count groups rows size row = .ok out) :
    out.1.tag.toNat = rows + 1 := by
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,nodes,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,nodes⟩ := bind_ok nodes
  have small := (Limits.check_eq_ok_iff _ _ _).mp nodes
  simp only [Limits.get,Limits.default] at small
  cases Except.ok.inj h
  simp only [Nat.toUInt32_eq,UInt32.toNat_ofNat']
  omega

-- A new row at the end of a group, whose tag is the next place, keeps what is known of the tags.
private theorem extend {α : Type} {groups next : Array Group} {targets : Array (Option α)}
    {row : Item} {t : α} (group : String)
    (from' : ∀ g ∈ next, ∀ a ∈ g.items, (a = row ∧ g.key = group) ∨ ∃ h ∈ groups, a ∈ h.items ∧ h.key = g.key)
    (tag : row.tag.toNat = targets.size + 1) (d : Distinct groups) (f : Filled groups targets) :
    Distinct next ∧ Filled next (targets.push (if row.enabled then some t else none)) := by
  have old : ∀ h ∈ groups, ∀ a ∈ h.items, a.tag ≠ row.tag := by
    intro h hh a ha e
    have := (f h hh a ha).2.1
    rw [e] at this
    omega
  constructor
  · intro g hg h hh a ha b hb e
    rcases from' g hg a ha with ⟨rfl,k⟩ | ⟨g',hg',ha',k⟩ <;>
      rcases from' h hh b hb with ⟨rfl,l⟩ | ⟨h',hh',hb',l⟩
    · exact ⟨k.trans l.symm,rfl⟩
    · exact absurd e.symm (old h' hh' b hb')
    · exact absurd e (old g' hg' a ha')
    · have := d g' hg' h' hh' a ha' b hb' e
      exact ⟨k ▸ l ▸ this.1,this.2⟩
  · intro g hg a ha
    rcases from' g hg a ha with ⟨rfl,_⟩ | ⟨h,hh,ha',_⟩
    · refine ⟨fun z => by simp [z] at tag,by simp [tag],fun on => ⟨t,?_⟩⟩
      simp [tag,on]
    · obtain ⟨z,le,on⟩ := f h hh a ha'
      refine ⟨z,by simp; omega,fun e => ?_⟩
      obtain ⟨u,hu⟩ := on e
      have lt := (Array.getElem?_eq_some_iff.mp hu).1
      exact ⟨u,by rw [Array.getElem?_push_lt lt,← hu,Array.getElem?_eq_getElem lt]⟩

private theorem add_sound {lim : Limits} {title : String → String} {b next : Build μ}
    {row : MenuCommands.Row μ} (h : b.add lim title row = .ok next)
    (d : Distinct b.groups) (f : Filled b.groups b.targets) :
    Distinct next.groups ∧ Filled next.groups next.targets := by
  obtain ⟨groups,targets,indices,seen,size⟩ := b
  simp only [Build.add] at h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  split at h
  · exact nomatch h
  split at h
  · obtain ⟨⟨heading,_⟩,_,h⟩ := bind_ok h
    obtain ⟨⟨row',_⟩,made,h⟩ := bind_ok h
    cases Except.ok.inj h
    refine extend row.group ?_ (item_tag made) d f
    intro g hg a ha
    rcases Array.mem_push.mp hg with hg | rfl
    · exact .inr ⟨g,hg,ha,rfl⟩
    · exact .inl ⟨by simpa using ha,rfl⟩
  · split at h
    · rename_i index _ _ group at_
      obtain ⟨⟨row',_⟩,made,h⟩ := bind_ok h
      cases Except.ok.inj h
      refine extend group.key ?_ (item_tag made) d f
      intro g hg a ha
      obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp hg
      simp only [Array.size_modify] at lt
      simp only [Array.getElem_modify] at ha ⊢
      split at ha
      · rename_i e
        subst e
        have e : groups[index] = group := by
          rw [Array.getElem?_eq_getElem lt] at at_; exact Option.some.inj at_
        simp only [ite_true]
        rcases Array.mem_push.mp ha with ha | rfl
        · exact .inr ⟨_,Array.getElem_mem lt,ha,rfl⟩
        · exact .inl ⟨rfl,by rw [e]⟩
      · rename_i ne
        exact .inr ⟨_,Array.getElem_mem lt,ha,by simp [ne]⟩
    · exact nomatch h

private theorem build_sound {lim : Limits} {title : String → String}
    {rows : List (MenuCommands.Row μ)} {out : Build μ} (h : build lim title rows = .ok out) :
    Distinct out.groups ∧ Filled out.groups out.targets := by
  obtain ⟨_,_,h⟩ := bind_ok h
  suffices all : ∀ (rows : List (MenuCommands.Row μ)) (b : Build μ),
      rows.foldlM (Build.add lim title) b = .ok out → Distinct b.groups → Filled b.groups b.targets →
      Distinct out.groups ∧ Filled out.groups out.targets from
    all rows {} h (by simp [Distinct]) (by simp [Filled])
  intro rows
  induction rows with
  | nil => intro b h d f; cases Except.ok.inj h; exact ⟨d,f⟩
  | cons row rows ih =>
    intro b h d f
    rw [List.foldlM_cons] at h
    obtain ⟨next,one,h⟩ := bind_ok h
    exact ih next h (add_sound one d f).1 (add_sound one d f).2

-- What the running counts of a build stand for.
private structure Counted (lim : Limits) (b : Build μ) : Prop where
  small : Small lim b.groups
  size : b.size = 16 + (b.groups.toList.map Group.bytes).sum
  rows : b.targets.size = (b.groups.toList.map (·.items.size)).sum

private theorem check_le {lim : Limits} {kind : LimitKind} {n : Nat} {u : Unit} (h : check lim kind n = .ok u) :
    n ≤ lim.get kind := by
  obtain ⟨_,first,_⟩ := bind_ok h
  exact (Limits.check_eq_ok_iff ..).mp first

private theorem item_size {lim : Limits} {count groups rows size : Nat} {row : MenuCommands.Row μ}
    {out : Item × Nat} (h : item lim count groups rows size row = .ok out) :
    out.2 = size + out.1.bytes ∧ out.2 ≤ lim.displayReply ∧ rows + 1 ≤ lim.nodes := by
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,nodes,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,room,h⟩ := bind_ok h
  have nodes : _ ≤ lim.nodes := check_le nodes
  have room : _ ≤ lim.displayReply := check_le room
  cases Except.ok.inj h
  refine ⟨?_,room,by omega⟩
  simp only [Item.bytes]
  omega

private theorem caption_size {lim : Limits} {title : String → String} {count size : Nat} {group : String}
    {out : String × Nat} (h : caption lim title count size group = .ok out) :
    out.2 = size + 12 + group.utf8ByteSize + out.1.utf8ByteSize ∧ count + 1 ≤ lim.children := by
  obtain ⟨_,room,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases Except.ok.inj h
  exact ⟨rfl,check_le room⟩

private theorem sum_modify {α : Type} (w : α → Nat) (f : α → α) (d : Nat) :
    ∀ (xs : List α) (i : Nat) (x : α), xs[i]? = some x → w (f x) = w x + d →
      ((xs.modify i f).map w).sum = (xs.map w).sum + d
  | [], _, _, at_, _ => by simp at at_
  | y :: ys, 0, x, at_, grows => by
    cases Option.some.inj at_
    simp only [List.modify_zero_cons,List.map_cons,List.sum_cons]
    omega
  | y :: ys, i+1, x, at_, grows => by
    simp only [List.modify_succ_cons,List.map_cons,List.sum_cons]
    rw [sum_modify w f d ys i x at_ grows]
    omega

private theorem add_counted {lim : Limits} {title : String → String} {b next : Build μ}
    {row : MenuCommands.Row μ} (h : b.add lim title row = .ok next) (c : Counted lim b) :
    Counted lim next := by
  obtain ⟨groups,targets,indices,seen,size⟩ := b
  obtain ⟨⟨headings,rows,bytes⟩,total,count⟩ := c
  dsimp only at headings rows bytes total count
  simp only [Build.add] at h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  split at h
  · exact nomatch h
  split at h
  · obtain ⟨⟨heading,_⟩,first,h⟩ := bind_ok h
    obtain ⟨⟨row',_⟩,made,h⟩ := bind_ok h
    cases Except.ok.inj h
    have a := caption_size first
    have b := item_size made
    dsimp only at a b
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
      simp only [Array.toList_push,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
        List.sum_nil,Array.size_push,Group.bytes,List.size_toArray,List.length_cons,List.length_nil] <;> omega
  · split at h
    · rename_i index _ _ group at_
      obtain ⟨⟨row',_⟩,made,h⟩ := bind_ok h
      cases Except.ok.inj h
      have b := item_size made
      have at_ : groups.toList[index]? = some group := by simpa using at_
      have more := sum_modify Group.bytes (fun g => {g with items := g.items.push row'}) row'.bytes _ _ _ at_
        (by simp [Group.bytes]; omega)
      have one := sum_modify (fun g : Group => g.items.size) (fun g => {g with items := g.items.push row'}) 1 _ _ _
        at_ (by simp)
      dsimp only at b
      refine ⟨⟨by simpa using headings,?_,?_⟩,?_,?_⟩ <;>
        simp only [Array.toList_modify,more,one,Array.size_push] <;> omega
    · exact nomatch h

private theorem build_counted {lim : Limits} {title : String → String}
    {rows : List (MenuCommands.Row μ)} {out : Build μ} (h : build lim title rows = .ok out) :
    Counted lim out := by
  obtain ⟨_,_,h⟩ := bind_ok h
  suffices all : ∀ (rows : List (MenuCommands.Row μ)) (b : Build μ),
      rows.foldlM (Build.add lim title) b = .ok out → Counted lim b → Counted lim out from
    all rows {} h ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,rfl,rfl⟩
  intro rows
  induction rows with
  | nil => intro b h c; cases Except.ok.inj h; exact c
  | cons row rows ih =>
    intro b h c
    rw [List.foldlM_cons] at h
    obtain ⟨next,one,h⟩ := bind_ok h
    exact ih next h (add_counted one c)

-- The older menus once this one is replaced. No row ever had the revision 0 of the empty snapshot.
private def Snapshot.replaced (s : Snapshot μ lim) : List (UInt64 × Array Group) :=
  if s.revision = 0 then [] else ((s.revision,s.groups) :: s.older).take remembered

private theorem Snapshot.replaced_sound (s : Snapshot μ lim) {α : Type} {groups : Array Group}
    {targets : Array (Option α)} (d : Distinct groups) (f : Filled groups targets)
    (small : Small lim groups) (count : targets.size = (groups.toList.map (·.items.size)).sum) :
    Sound lim groups s.replaced targets := by
  refine ⟨d,f,?_,?_,?_,count⟩
  · simp only [replaced]; split
    · exact Nat.zero_le _
    · simp only [List.length_take]; exact Nat.min_le_left _ _
  · intro p hp
    simp only [replaced] at hp
    split at hp
    · exact nomatch hp
    · rcases List.mem_cons.mp (List.mem_of_mem_take hp) with rfl | hp
      · exact s.sound.distinct
      · exact s.sound.before p hp
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact small
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    simp only [replaced] at hp
    split at hp
    · exact nomatch hp
    · exact s.sound.small _ (List.mem_map_of_mem (List.mem_of_mem_take hp) : p.2 ∈ s.menus)

/-- Prepare one replacement, checking all keys, counts and total wire
size before allocating the packet. Publishing an empty table clears the
menu. Each replacement advances the revision, even if labels are unchanged,
and the replaced menu is remembered. For a table that may show the same rows
as before use `update`.

LGM1 layout, little endian without padding. The 16-byte header is ASCII
LGM1, u64 revision, u32 group count. Each group is u32 item count, key,
title, then its items. Each item is u32 tag, u32 enabled (0 or 1), key,
title, shortcut hint. Every string is a u32 byte count and exactly that
many NUL-free UTF-8 bytes. The receiver must consume the entire packet. -/
def Snapshot.publish (s : Snapshot μ lim) (table : MenuCommands.Table μ)
    (title : String → String := id) : Result (Snapshot μ lim × ByteArray) := do
  if s.revision == 0xffffffffffffffff then throw (.invalidArgument "menu revision exhausted")
  match built : build lim title table.rows with
  | .error e => throw e
  | .ok out =>
    let packet ← encode (s.revision + 1) out.groups out.size
    return (⟨s.revision + 1,out.groups,s.replaced,out.targets,
      s.replaced_sound (build_sound built).1 (build_sound built).2
        (build_counted built).small (build_counted built).rows⟩,packet)

/-- Publish the table of a new frame. It makes the checks of `publish` and fails with the same errors.
If the rows are those that the shim shows already, the snapshot keeps its revision and takes only the
new messages, and there is no packet to send. Otherwise it is `publish` with its packet. The first
publication always has a packet, also for an empty table. -/
def Snapshot.update (s : Snapshot μ lim) (table : MenuCommands.Table μ)
    (title : String → String := id) : Result (Snapshot μ lim × Option ByteArray) :=
  match s.publish table title with
  | .error e => .error e
  | .ok (next,packet) =>
    if same : s.revision ≠ 0 ∧ next.groups = s.groups then
      .ok (⟨s.revision,s.groups,s.older,next.targets,
        ⟨s.sound.distinct,same.2 ▸ next.sound.filled,s.sound.bounded,s.sound.before,s.sound.small,
          same.2 ▸ next.sound.messages⟩⟩,none)
    else .ok (next,some packet)

private theorem lookup_mem {r : UInt64} {g : Array Group} :
    ∀ {l : List (UInt64 × Array Group)}, l.lookup r = some g → (r,g) ∈ l
  | [], h => nomatch h
  | (k,v) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases Option.some.inj h
      rw [eq_of_beq e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

private theorem lookup_take {r : UInt64} {g : Array Group} :
    ∀ {n : Nat} {l : List (UInt64 × Array Group)}, (l.take n).lookup r = some g → l.lookup r = some g
  | 0, _, h => nomatch h
  | _+1, [], h => nomatch h
  | n+1, (k,v) :: l, h => by
    rw [List.take_succ_cons,List.lookup_cons] at h
    rw [List.lookup_cons]
    split at h
    · exact h
    · exact lookup_take h

/-- At most `remembered` revisions other than the current one have rows in `shown` (S-7). -/
theorem Snapshot.shown_bounded (s : Snapshot μ lim) : ∃ older : List UInt64,
    older.length ≤ remembered ∧
    ∀ revision groups, revision ≠ s.revision → s.shown revision = some groups → revision ∈ older := by
  refine ⟨s.older.map Prod.fst,by simpa using s.sound.bounded,fun r g ne h => ?_⟩
  simp only [shown,ne,ite_false] at h
  exact List.mem_map_of_mem (f := Prod.fst) (lookup_mem h)

/-- What `publish` does to the revision and to the menus that `shown` knows: the revision goes up by
one, the replaced menu is remembered, and nothing else is added or changed. -/
theorem Snapshot.publish_shown {s next : Snapshot μ lim} {table : MenuCommands.Table μ}
    {title : String → String} {packet : ByteArray} (h : s.publish table title = .ok (next,packet)) :
    next.revision.toNat = s.revision.toNat + 1 ∧
    (s.revision ≠ 0 → next.shown s.revision = some s.groups) ∧
    ∀ revision groups, revision ≠ next.revision → next.shown revision = some groups →
      s.shown revision = some groups := by
  have facts : next.revision = s.revision + 1 ∧ next.older = s.replaced ∧
      s.revision ≠ 0xffffffffffffffff := by
    revert h
    simp only [publish]
    split
    · exact nofun
    · rename_i more
      split
      · exact nofun
      · intro h
        obtain ⟨_,_,h⟩ := bind_ok h
        cases Except.ok.inj h
        exact ⟨rfl,rfl,by simpa using more⟩
  obtain ⟨rev,older,more⟩ := facts
  have up : next.revision.toNat = s.revision.toNat + 1 := by
    have lt := s.revision.toNat_lt
    have ne : s.revision.toNat ≠ 18446744073709551615 := fun e => more (UInt64.toNat_inj.mp e)
    rw [rev,UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    omega
  have other : s.revision ≠ next.revision := fun e => by rw [← e] at up; omega
  refine ⟨up,fun nz => ?_,fun r g ne h => ?_⟩
  · simp [shown,other,older,replaced,nz,remembered]
  · simp only [shown,ne,ite_false,older,replaced] at h
    split at h
    · exact nomatch h
    · have h := lookup_take h
      rw [List.lookup_cons] at h
      simp only [shown]
      split at h
      · rename_i e
        rw [ite_eq_left_of_eq_true _ _ (eq_true (eq_of_beq e))]
        exact h
      · rename_i e
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun e' => by simp [e'] at e)]
        exact h

/-- `update` when the rows are those that the shim shows already. -/
theorem Snapshot.update_same {s next : Snapshot μ lim} {table : MenuCommands.Table μ}
    {title : String → String} {packet : ByteArray} (h : s.publish table title = .ok (next,packet))
    (first : s.revision ≠ 0) (same : next.groups = s.groups) :
    ∃ out, s.update table title = .ok (out,none) ∧ out.groups = next.groups ∧
      out.revision = s.revision ∧ (∀ revision, out.shown revision = s.shown revision) ∧
      ∀ tag, out.target out.revision tag = next.target next.revision tag := by
  simp only [update,h]
  rw [dite_eq_left_of_eq_true (eq_true ⟨first,same⟩)]
  exact ⟨_,rfl,same.symm,rfl,fun _ => rfl,fun _ => by simp [target]⟩

/-- `update` in every other case. -/
theorem Snapshot.update_new {s next : Snapshot μ lim} {table : MenuCommands.Table μ}
    {title : String → String} {packet : ByteArray} (h : s.publish table title = .ok (next,packet))
    (new : s.revision = 0 ∨ next.groups ≠ s.groups) :
    s.update table title = .ok (next,some packet) := by
  simp only [update,h]
  rw [dite_eq_right_of_eq_false (eq_false fun ⟨a,b⟩ => new.elim a (· b))]

/-- For the current revision `late` is `choose`. -/
theorem Snapshot.late_current (s : Snapshot μ lim) (ledger : Activation.State) (tag : UInt32)
    (cause : Activation.Cause) :
    s.late ledger s.revision tag cause = s.choose ledger s.revision tag cause := by
  simp [late,resolve]

/-- The choice of an enabled row of now always has a result. -/
theorem Snapshot.choose_enabled (s : Snapshot μ lim) (ledger : Activation.State)
    (cause : Activation.Cause) {g : Group} {row : Item} (hg : g ∈ s.groups) (hr : row ∈ g.items)
    (on : row.enabled = true) : (s.choose ledger s.revision row.tag cause).isSome = true := by
  obtain ⟨nz,_,f⟩ := s.sound.filled g hg row hr
  obtain ⟨⟨message,activated⟩,ht⟩ := f on
  have ht : s.target s.revision row.tag = some (message,activated) := by simp [target,nz,ht]
  cases activated with
  | none => simp [choose,ht]
  | some f =>
    simp only [choose,ht]
    split <;> rfl

private theorem Snapshot.shown_distinct {s : Snapshot μ lim} {r : UInt64} {groups : Array Group}
    (h : s.shown r = some groups) : Distinct groups := by
  simp only [shown] at h
  split at h
  · cases Option.some.inj h; exact s.sound.distinct
  · exact s.sound.before _ (lookup_mem h)

private def named (groups : List Group) (tag : UInt32) : Option (String × Item) :=
  groups.findSome? fun g => (g.items.toList.find? (·.tag == tag)).map (g.key,·)

private theorem named_some {groups : List Group} {tag : UInt32} {k : String} {row : Item}
    (h : named groups tag = some (k,row)) :
    ∃ g ∈ groups, g.key = k ∧ row ∈ g.items ∧ row.tag = tag := by
  obtain ⟨g,hg,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨row',found,e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact ⟨g,hg,rfl,Array.mem_toList_iff.mp (List.mem_of_find?_eq_some found),
    by simpa using List.find?_some found⟩

private theorem named_of {groups : Array Group} (d : Distinct groups) {g : Group} {row : Item}
    (hg : g ∈ groups) (hr : row ∈ g.items) : named groups.toList row.tag = some (g.key,row) := by
  cases e : named groups.toList row.tag with
  | none =>
    have := List.findSome?_eq_none_iff.mp e g (Array.mem_toList_iff.mpr hg)
    have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp this) row (Array.mem_toList_iff.mpr hr)
    simp at this
  | some p =>
    obtain ⟨k,row'⟩ := p
    obtain ⟨g',hg',rfl,hr',t⟩ := named_some e
    obtain ⟨k,rfl⟩ := d g' (Array.mem_toList_iff.mp hg') g hg row' hr' row hr t
    rw [k]

private theorem first_same (k : String) (p : Item → Bool) (groups : List Group) :
    (groups.findSome? fun g => if g.key = k then (g.items.toList.find? p).map (·.tag) else none) =
    ((groups.flatMap fun g => if g.key = k then g.items.toList.filter p else []).head?).map (·.tag) := by
  induction groups with
  | nil => rfl
  | cons g rest ih =>
    rw [List.findSome?_cons,List.flatMap_cons,List.head?_append,ih]
    by_cases e : g.key = k
    · simp only [e,ite_true,List.head?_filter]
      cases g.items.toList.find? p <;> rfl
    · simp [e]

private theorem Snapshot.resolve_older (s : Snapshot μ lim) {r : UInt64} (ne : r ≠ s.revision)
    (tag : UInt32) : s.resolve r tag = match s.shown r with
      | none => none
      | some groups => match named groups.toList tag with
        | none => none
        | some (k,old) => ((s.groups.toList.flatMap fun g =>
            if g.key = k then g.items.toList.filter old.same else []).head?).map (·.tag) := by
  simp only [resolve,shown,ne,ite_false,named,first_same]
  rfl

/-- A choice of another menu has a result only through a row that is the same then and now. -/
theorem Snapshot.late_some {s : Snapshot μ lim} {ledger : Activation.State} {revision : UInt64}
    {tag : UInt32} {cause : Activation.Cause} {out : Activation.State × μ}
    (ne : revision ≠ s.revision) (h : s.late ledger revision tag cause = some out) :
    ∃ groups, s.shown revision = some groups ∧ ∃ g ∈ groups, ∃ old ∈ g.items, old.tag = tag ∧
      ∃ now ∈ s.groups, now.key = g.key ∧ ∃ row ∈ now.items, old.same row = true ∧
        s.choose ledger s.revision row.tag cause = some out := by
  simp only [late,s.resolve_older ne] at h
  split at h
  · exact nomatch h
  rename_i found
  split at found
  · exact nomatch found
  rename_i groups known
  split at found
  · exact nomatch found
  rename_i k old at_
  obtain ⟨row,first,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨g,hg,rfl,ho,t⟩ := named_some at_
  obtain ⟨now,hn,hr⟩ := List.mem_flatMap.mp (List.mem_of_head? first)
  split at hr
  · rename_i key
    obtain ⟨hr,same⟩ := List.mem_filter.mp hr
    exact ⟨groups,known,g,Array.mem_toList_iff.mp hg,old,ho,t,now,Array.mem_toList_iff.mp hn,key,
      row,Array.mem_toList_iff.mp hr,same,h⟩
  · exact nomatch hr

/-- If there are such rows, a choice of another menu is the choice of the first of them. -/
theorem Snapshot.late_first {s : Snapshot μ lim} (ledger : Activation.State) {revision : UInt64}
    (cause : Activation.Cause) (ne : revision ≠ s.revision) {groups : Array Group}
    (known : s.shown revision = some groups) {g : Group} (hg : g ∈ groups) {old : Item}
    (ho : old ∈ g.items) {row : Item}
    (first : (s.groups.toList.flatMap fun now =>
      if now.key = g.key then now.items.toList.filter old.same else []).head? = some row) :
    s.late ledger revision old.tag cause = s.choose ledger s.revision row.tag cause ∧
    (s.late ledger revision old.tag cause).isSome = true := by
  have eq : s.late ledger revision old.tag cause = s.choose ledger s.revision row.tag cause := by
    simp only [late,s.resolve_older ne,known,named_of (shown_distinct known) hg ho,first,Option.map_some]
  refine ⟨eq,eq ▸ ?_⟩
  obtain ⟨now,hn,hr⟩ := List.mem_flatMap.mp (List.mem_of_head? first)
  split at hr
  · obtain ⟨hr,same⟩ := List.mem_filter.mp hr
    simp only [Item.same,Bool.and_eq_true] at same
    exact s.choose_enabled ledger cause (Array.mem_toList_iff.mp hn) (Array.mem_toList_iff.mp hr)
      same.1.1.1.2
  · exact nomatch hr

end LeanGtk.Mac.Menu
