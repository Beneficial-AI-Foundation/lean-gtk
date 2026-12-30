import LeanGtk.Backend.X11.Keymap
import LeanGtk.Core.Decimal
import LeanGtk.Event.Input
import Std.Data.TreeMap.Basic

/-! # Wayland seat keyboard subset (Plan.md §3.4, §4.10 B-6)

[wl_keyboard](https://wayland.freedesktop.org/docs/html/apa.html#protocol-spec-wl_keyboard)
and [compiled XKB v1](https://xkbcommon.org/doc/current/keymap-text-format-v1-v2.html).
The input is the complete NUL-terminated descriptor payload. Accept what
libxkbcommon writes for a compiled keymap: direct named keycodes and
comma-separated symbol levels, compact or by group. No file lookup, includes
or comments.

There are two notations. Before 1.12 the library writes `symbols[Group1]=`
and names of keysyms. Since 1.12 it writes `symbols[1]=` and `0x61`, and only
`NoSymbol` by name. A number means the same as the name of the same keysym.
Names outside ASCII and Latin-1 are not known here, but their numbers are.

A keymap may have up to four groups. Such a map was refused earlier and is now
read, but there is no layout switching: only the first group gives keys, and
switching away from group zero disables translation. The other properties of a
key (`type`, `virtualMods`, `groupsClamp`, `groupsRedirect`, `actions`) are
checked for their form, in the order of the library, and have no effect. A level
with several keysyms and a key without symbols give no key.
Strings are labels that nobody reads. Their escapes are only followed to find
the closing quote.

`repeat= Yes` or `No` says whether a key repeats while it is held (`repeats`).
A key without it is decided by the `interpret` entries of the compatibility
section in libxkbcommon. They are not read here. Instead the keysym of the first
level decides: modifiers, the shifts, latches and locks of levels and groups, and
locks such as Caps Lock do not repeat, everything else does. That is what the
keymaps of xkeyboard-config say, but for a key with an ordinary symbol that
somebody made a modifier or gave an entry of its own.

Interpret the usual evdev real modifier slots and common Shift, Caps,
NumLock and Level3 combinations. Types and compatibility sections are
balanced opaque metadata. Their programs, modifier assignments and
aliases are never executed or resolved. This is deliberately a projection
of compiled maps, not an XKB compiler. Unknown symbols, compose and dead
keys yield no input.
-/

namespace LeanGtk.Wayland

/-! ## Counted readers (Plan.md §4.7, review/PLAN.md §8)

A counted reader is the text of a reader with charges in it. Its result is that of the reader, and the charges
of everything that ran are added up, also when it fails. -/

/-- What a reader gives, and what it has done until then. -/
structure Count (α : Type) where
  result : Result α
  cost : Nat

namespace Count

variable {α β γ : Type}

/-- Go on after a success. The work of a failure is kept. -/
def next (x : Count α) (f : α → Count β) : Count β :=
  match x.result with
  | .ok a => ⟨(f a).result,x.cost + (f a).cost⟩
  | .error e => ⟨.error e,x.cost⟩

instance : Monad Count where
  pure a := ⟨.ok a,0⟩
  bind := next

instance : MonadExceptOf Error Count where
  throw e := ⟨.error e,0⟩
  tryCatch x f := match x.result with
    | .ok _ => x
    | .error e => ⟨(f e).result,x.cost + (f e).cost⟩

/-- Charge this much. -/
def tick (n : Nat) : Count Unit := ⟨.ok (),n⟩

/-- A step of a library or without a loop, for this charge. -/
def lump (n : Nat) (x : Result α) : Count α := ⟨x,n⟩

theorem ext {x y : Count α} (r : x.result = y.result) (c : x.cost = y.cost) : x = y := by
  cases x; cases y; cases r; cases c; rfl

theorem result_bind (x : Count α) (f : α → Count β) :
    (x >>= f).result = x.result >>= fun a => (f a).result := by
  change (next x f).result = _
  unfold next
  cases x.result <;> rfl

theorem cost_bind (x : Count α) (f : α → Count β) : (x >>= f).cost =
    x.cost + (match x.result with | .ok a => (f a).cost | .error _ => 0) := by
  change (next x f).cost = _
  unfold next
  cases x.result <;> rfl

instance : LawfulMonad Count := LawfulMonad.mk' _
  (id_map := fun x => by
    change next x _ = x
    obtain ⟨r,c⟩ := x
    cases r <;> rfl)
  (pure_bind := fun a f => by
    refine ext rfl ?_
    exact Nat.zero_add _)
  (bind_assoc := fun x f g => by
    change next (next x f) g = next x fun a => next (f a) g
    obtain ⟨r,c⟩ := x
    cases r with
    | error => rfl
    | ok a =>
      unfold next
      dsimp only
      cases (f a).result with
      | error => rfl
      | ok => exact ext rfl (Nat.add_assoc ..))

theorem result_pure (a : α) : (pure a : Count α).result = .ok a := rfl
theorem result_throw (e : Error) : (throw e : Count α).result = .error e := rfl
theorem result_tick (n : Nat) (f : Unit → Count α) : (tick n >>= f).result = (f ()).result := rfl
theorem result_lump (n : Nat) (x : Result α) : (lump n x).result = x := rfl
theorem result_ite {c : Prop} [Decidable c] (x y : Count α) :
    (if c then x else y).result = if c then x.result else y.result := by split <;> rfl

theorem twin_ite {c : Prop} [Decidable c] {x y : Count α} {u v : Result α} (yes : c → x.result = u)
    (no : ¬ c → y.result = v) : (if c then x else y).result = if c then u else v := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem twin_tick {n : Nat} {f : Unit → Count α} {r : Result α} (h : (f ()).result = r) :
    (tick n >>= f).result = r := h

theorem twin_throw {e : Error} {f : α → Count β} {g : α → Result β} :
    ((throw e : Count α) >>= f).result = (throw e >>= g) := rfl

theorem twin_bind {x : Count α} {f : α → Count β} {y : Result α} {g : α → Result β} (h : x.result = y)
    (k : ∀ a, (f a).result = g a) : (x >>= f).result = y >>= g := by
  rw [result_bind,h]; congr 1; funext a; exact k a

theorem result_forIn (l : List α) (b : β) (f : α → β → Count (ForInStep β)) :
    (forIn l b f).result = forIn l b fun a b => (f a b).result := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons,List.forIn_cons,result_bind]
    congr 1; funext s
    cases s with
    | done => rfl
    | yield b => exact ih b

theorem twin_forIn {l : List α} {b : β} {f : α → β → Count (ForInStep β)} {g : α → β → Result (ForInStep β)}
    (h : ∀ a b, (f a b).result = g a b) : (forIn l b f).result = forIn l b g := by
  rw [result_forIn]; congr 1; funext a b; exact h a b

theorem twin_array {l : Array α} {b : β} {f : α → β → Count (ForInStep β)} {g : α → β → Result (ForInStep β)}
    (h : ∀ a b, (f a b).result = g a b) : (forIn l b f).result = forIn l b g := by
  rw [← Array.forIn_toList,← Array.forIn_toList]; exact twin_forIn h

theorem twin_lump {n : Nat} {x : Result α} : (lump n x).result = x := rfl

theorem result_mapM (l : List α) (f : α → Count β) : (l.mapM f).result = l.mapM fun a => (f a).result := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons,List.mapM_cons,result_bind]
    congr 1; funext x
    rw [result_bind,ih]; rfl

theorem result_foldlM (l : List α) (b : β) (f : β → α → Count β) :
    (l.foldlM f b).result = l.foldlM (fun b a => (f b a).result) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldlM_cons,List.foldlM_cons,result_bind]
    congr 1; funext x; exact ih x

theorem twin_mapM {l : Array α} {f : α → Count β} {g : α → Result β} (h : ∀ a, (f a).result = g a) :
    (l.mapM f).result = l.mapM g := by
  rw [Array.mapM_eq_mapM_toList,Array.mapM_eq_mapM_toList]
  change (List.toArray <$> l.toList.mapM f).result = _
  rw [map_eq_pure_bind,result_bind,result_mapM,map_eq_pure_bind,funext h]
  rfl

theorem twin_foldlM {l : Array α} {b : β} {f : β → α → Count β} {g : β → α → Result β}
    (h : ∀ b a, (f b a).result = g b a) : (l.foldlM f b).result = l.foldlM g b := by
  rw [← Array.foldlM_toList,← Array.foldlM_toList,result_foldlM]
  congr 1; funext b a; exact h b a

/-- With this budget the reader runs to its end. If it succeeds then its value is good, and this much of
the budget is left. -/
def Pays (x : Count α) (budget : Nat) (good : α → Prop) (left : α → Nat) : Prop :=
  x.cost ≤ budget ∧ ∀ a, x.result = .ok a → good a ∧ x.cost + left a ≤ budget

theorem Pays.pure {a : α} {n : Nat} {good : α → Prop} {left : α → Nat} (g : good a) (h : left a ≤ n) :
    Pays (Pure.pure a) n good left :=
  ⟨Nat.zero_le _,fun b e => by cases e; exact ⟨g,by rw [show (Pure.pure a : Count α).cost = 0 from rfl]; omega⟩⟩

theorem Pays.throw {e : Error} {n : Nat} {good : α → Prop} {left : α → Nat} :
    Pays (throw e) n good left := ⟨Nat.zero_le _,fun _ h => by cases h⟩

theorem Pays.fail {e : Error} {f : α → Count β} {n : Nat} {good : β → Prop} {left : β → Nat} :
    Pays ((MonadExcept.throw e : Count α) >>= f) n good left := ⟨Nat.zero_le _,fun _ h => by cases h⟩

theorem Pays.ite {c : Prop} [Decidable c] {x y : Count α} {n : Nat} {good : α → Prop} {left : α → Nat}
    (yes : c → Pays x n good left) (no : ¬ c → Pays y n good left) :
    Pays (if c then x else y) n good left := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem Pays.lump {x : Result α} {k n : Nat} {good : α → Prop} {left : α → Nat} (fits : k ≤ n)
    (h : ∀ a, x = .ok a → good a ∧ k + left a ≤ n) : Pays (lump k x) n good left := ⟨fits,h⟩

theorem Pays.bind {x : Count α} {f : α → Count β} {n : Nat} {good : α → Prop} {left : α → Nat}
    {good' : β → Prop} {left' : β → Nat} (h : Pays x n good left)
    (k : ∀ a, x.result = .ok a → good a → Pays (f a) (left a) good' left') : Pays (x >>= f) n good' left' := by
  obtain ⟨c,ok⟩ := h
  unfold Pays
  rw [cost_bind,result_bind]
  cases r : x.result with
  | error e => exact ⟨c,fun _ h => by cases h⟩
  | ok a =>
    obtain ⟨g,m⟩ := ok a r
    obtain ⟨c',ok'⟩ := k a r g
    refine ⟨?_,fun b e => ?_⟩
    · dsimp only; omega
    · have := ok' b e
      exact ⟨this.1,by dsimp only; omega⟩

theorem Pays.tick {f : Unit → Count β} {k n : Nat} {good : β → Prop} {left : β → Nat} (fits : k ≤ n)
    (h : Pays (f ()) (n-k) good left) : Pays (Count.tick k >>= f) n good left :=
  Pays.bind (good := fun _ => True) (left := fun _ => n-k)
    ⟨fits,fun _ _ => ⟨trivial,by rw [show (Count.tick k).cost = k from rfl]; dsimp only; omega⟩⟩ fun _ _ _ => h

theorem Pays.mono {x : Count α} {n m : Nat} {good good' : α → Prop} {left left' : α → Nat}
    (h : Pays x n good left) (more : n ≤ m) (g : ∀ a, good a → good' a ∧ left' a + n ≤ left a + m) :
    Pays x m good' left' :=
  ⟨Nat.le_trans h.1 more,fun a e => by
    obtain ⟨a₁,a₂⟩ := h.2 a e
    have := g a a₁
    exact ⟨this.1,by omega⟩⟩

/-- A bound on the charge, and what is known of the result. -/
theorem Pays.of {x : Count α} {n : Nat} {good : α → Prop} (h : x.cost ≤ n)
    (g : ∀ a, x.result = .ok a → good a) : Pays x n good fun _ => 0 := ⟨h,fun a ok => ⟨g a ok,h⟩⟩

/-- One reader after the other. -/
theorem Pays.seq {x : Count α} {f : α → Count β} {n : Nat} (m : Nat) {good : α → Prop} {good' : β → Prop}
    (h : Pays x n good fun _ => 0)
    (k : ∀ a, x.result = .ok a → good a → Pays (f a) m good' fun _ => 0) :
    Pays (x >>= f) (n + m) good' fun _ => 0 :=
  Pays.bind (Pays.mono (left' := fun _ => m) (good' := good) h (Nat.le_add_right ..)
    fun _ g => ⟨g,by omega⟩) k

/-- Less was enough. -/
theorem Pays.within {x : Count α} {n m : Nat} {good good' : α → Prop} (h : Pays x n good fun _ => 0)
    (more : n ≤ m) (g : ∀ a, good a → good' a) : Pays x m good' fun _ => 0 :=
  Pays.mono h more fun a k => ⟨g a k,by omega⟩

theorem Pays.charge {f : Unit → Count β} {n m k : Nat} {good : β → Prop}
    (h : Pays (f ()) m good fun _ => 0) (fits : k + m ≤ n) : Pays (Count.tick k >>= f) n good fun _ => 0 :=
  Pays.tick (by omega) (Pays.within h (by omega) fun _ g => g)

/-- A charged step of a decoder, and what its success says to the rest. -/
theorem Pays.next {x : Result α} {f : α → Count β} {k n : Nat} {good : β → Prop} {left : β → Nat} (fits : k ≤ n)
    (rest : ∀ a, x = .ok a → Pays (f a) (n-k) good left) : Pays (Count.lump k x >>= f) n good left :=
  Pays.bind (good := fun a => x = .ok a) (left := fun _ => n-k) (Pays.lump fits fun _ ok => ⟨ok,by omega⟩)
    fun a _ ok => rest a ok

theorem Pays.forIn {l : List α} {b : β} {f : α → β → Count (ForInStep β)} {inv : List α → β → Prop}
    {left : List α → β → Nat} (start : inv l b)
    (round : ∀ a l b, inv (a::l) b → Pays (f a b) (left (a::l) b)
      (fun s => match s with | .yield b => inv l b | .done _ => False)
      (fun s => match s with | .yield b => left l b | .done _ => 0)) :
    Pays (ForIn.forIn l b f) (left l b) (inv []) (left []) := by
  induction l generalizing b with
  | nil => exact Pays.pure start (Nat.le_refl _)
  | cons a l ih =>
    rw [List.forIn_cons]
    refine Pays.bind (round a l b start) fun s _ g => ?_
    cases s with
    | done => exact g.elim
    | yield b => exact ih g

theorem Pays.mapM {l : List α} {f : α → Count β} {rest : Nat} {cap : α → Nat}
    (h : ∀ a ∈ l, (f a).cost ≤ cap a) :
    Pays (l.mapM f) ((l.map cap).sum + rest) (fun _ => True) (fun _ => rest) := by
  induction l with
  | nil => exact Pays.pure trivial (by simp)
  | cons a l ih =>
    rw [List.mapM_cons]
    refine Pays.bind (good := fun _ => True) (left := fun _ => (l.map cap).sum + rest) ?_ fun _ _ _ => ?_
    · have := h a (.head _)
      simp only [List.map_cons,List.sum_cons]
      exact ⟨by omega,fun _ _ => ⟨trivial,by dsimp only; omega⟩⟩
    · exact Pays.bind (ih fun b m => h b (.tail _ m)) fun _ _ _ => Pays.pure trivial (Nat.le_refl _)

theorem Pays.foldlM {l : List α} {b : β} {f : β → α → Count β} {rest : Nat} {cap : α → Nat}
    (h : ∀ b, ∀ a ∈ l, (f b a).cost ≤ cap a) :
    Pays (l.foldlM f b) ((l.map cap).sum + rest) (fun _ => True) (fun _ => rest) := by
  induction l generalizing b with
  | nil => exact Pays.pure trivial (by simp)
  | cons a l ih =>
    rw [List.foldlM_cons]
    refine Pays.bind (good := fun _ => True) (left := fun _ => (l.map cap).sum + rest) ?_ fun _ _ _ => ?_
    · have := h b a (.head _)
      simp only [List.map_cons,List.sum_cons]
      exact ⟨by omega,fun _ _ => ⟨trivial,by dsimp only; omega⟩⟩
    · exact ih fun b a m => h b a (.tail _ m)

theorem Pays.mapArray {l : Array α} {f : α → Count β} {cap : α → Nat} (h : ∀ a, (f a).cost ≤ cap a) :
    Pays (l.mapM f) (l.toList.map cap).sum (fun _ => True) (fun _ => 0) := by
  rw [Array.mapM_eq_mapM_toList,map_eq_pure_bind]
  exact Pays.bind (Pays.mapM (rest := 0) fun a _ => h a) fun _ _ _ => Pays.pure trivial (Nat.le_refl _)

theorem Pays.foldArray {l : Array α} {b : β} {f : β → α → Count β} {cap : α → Nat}
    (h : ∀ b a, (f b a).cost ≤ cap a) :
    Pays (l.foldlM f b) (l.toList.map cap).sum (fun _ => True) (fun _ => 0) := by
  rw [← Array.foldlM_toList]
  exact Pays.foldlM (rest := 0) fun b a _ => h b a

/-- A loop whose rounds all go on, each for its own charge. -/
theorem Pays.roundsOf {l : Array α} {b : β} {f : α → β → Count (ForInStep β)} (cap : α → Nat) {keep : β → Prop}
    (start : keep b)
    (round : ∀ a ∈ l.toList, ∀ b, keep b → Pays (f a b) (cap a) (fun s => ∃ b, s = .yield b ∧ keep b) fun _ => 0) :
    Pays (ForIn.forIn l b f) (l.toList.map cap).sum keep fun _ => 0 := by
  rw [← Array.forIn_toList]
  refine Pays.mono (Pays.forIn (inv := fun r b => keep b ∧ ∀ a ∈ r, a ∈ l.toList)
    (left := fun l _ => (l.map cap).sum) ⟨start,fun _ h => h⟩ ?_)
    (Nat.le_refl _) fun _ g => ⟨g.1,by simp⟩
  intro a r b k
  refine Pays.mono (round a (k.2 a List.mem_cons_self) b k.1) (by simp) ?_
  rintro _ ⟨b,rfl,h⟩
  exact ⟨⟨h,fun a m => k.2 a (List.mem_cons_of_mem _ m)⟩,by simp only [List.map_cons,List.sum_cons]; omega⟩

/-- The same where the rounds need not know that their element is one of the loop. -/
theorem Pays.rounds {l : Array α} {b : β} {f : α → β → Count (ForInStep β)} (cap : α → Nat) {keep : β → Prop}
    (start : keep b)
    (round : ∀ a b, keep b → Pays (f a b) (cap a) (fun s => ∃ b, s = .yield b ∧ keep b) fun _ => 0) :
    Pays (ForIn.forIn l b f) (l.toList.map cap).sum keep fun _ => 0 :=
  Pays.roundsOf cap start fun a _ => round a

end Count

/-- One level of a key: its meaning, if there is one, and whether Num Lock applies to it. A key with
this keysym in its first level repeats if `repeats`, unless the keymap says otherwise. -/
private structure XkbLevel where
  key : Option LogicalKey := none
  keypad : Bool := false
  repeats : Bool := false

/-- The levels of the first group of a key, and whether it repeats while it is held. -/
private structure XkbKey where
  levels : Array XkbLevel
  repeats : Bool

/-- The keys by direct XKB keycode, resolved at decode time. -/
structure XkbKeymap where
  private mk ::
  private entries : Std.TreeMap Nat XkbKey

namespace XkbKeymap

private def bad (s : String) : Error := .protocol "Wayland XKB" s

private def punctuation : List (String × Char) :=
  [("exclam",'!'),("at",'@'),("numbersign",'#'),("dollar",'$'),("percent",'%'),
   ("asciicircum",'^'),("ampersand",'&'),("asterisk",'*'),("parenleft",'('),("parenright",')'),
   ("minus",'-'),("underscore",'_'),("equal",'='),("plus",'+'),("bracketleft",'['),
   ("bracketright",']'),("braceleft",'{'),("braceright",'}'),("semicolon",';'),("colon",':'),
   ("apostrophe",'\''),("quotedbl",'"'),("grave",'`'),("asciitilde",'~'),("backslash",'\\'),
   ("bar",'|'),("comma",','),("less",'<'),("period",'.'),("greater",'>'),("slash",'/'),
   ("question",'?'),("quoteright",'\''),("quoteleft",'`'),("EuroSign",'€'),
   ("guillemetleft",'«'),("guillemetright",'»'),("ordmasculine",'º'),("Eth",'Ð'),
   ("Ooblique",'Ø'),("Thorn",'Þ'),("ooblique",'ø'),("KP_Add",'+'),("KP_Subtract",'-'),
   ("KP_Multiply",'*'),("KP_Divide",'/'),("KP_Decimal",'.'),("KP_Separator",','),
   ("KP_Equal",'=')]

-- The first names in keysymdef.h for U+00A0 to U+00FF, in order.
private def latin1 : List String :=
  ("nobreakspace exclamdown cent sterling currency yen brokenbar section diaeresis copyright " ++
   "ordfeminine guillemotleft notsign hyphen registered macron degree plusminus twosuperior " ++
   "threesuperior acute mu paragraph periodcentered cedilla onesuperior masculine " ++
   "guillemotright onequarter onehalf threequarters questiondown Agrave Aacute Acircumflex " ++
   "Atilde Adiaeresis Aring AE Ccedilla Egrave Eacute Ecircumflex Ediaeresis Igrave Iacute " ++
   "Icircumflex Idiaeresis ETH Ntilde Ograve Oacute Ocircumflex Otilde Odiaeresis multiply " ++
   "Oslash Ugrave Uacute Ucircumflex Udiaeresis Yacute THORN ssharp agrave aacute acircumflex " ++
   "atilde adiaeresis aring ae ccedilla egrave eacute ecircumflex ediaeresis igrave iacute " ++
   "icircumflex idiaeresis eth ntilde ograve oacute ocircumflex otilde odiaeresis division " ++
   "oslash ugrave uacute ucircumflex udiaeresis yacute thorn ydiaeresis").splitOn " "

-- A character that a key can type: no control character and no surrogate.
private def scalar? (n : Nat) : Option Char := do
  guard (n ≥ 32 && !(127 ≤ n && n ≤ 159) && (Char.ofNat n).toNat == n)
  return Char.ofNat n

private def unicode? (s : String) : Option Char := do
  let 'U' :: digits := s.toList | none
  guard (4 ≤ digits.length && digits.length ≤ 6)
  let mut n := 0
  for c in digits do
    let x := c.toLower.toNat
    if c.isDigit then n := n*16 + (x - 48)
    else if 97 ≤ x && x ≤ 102 then n := n*16 + (x - 87)
    else none
  scalar? n

private def logical? (s : String) : Option LogicalKey :=
  match s with
  | "space" | "KP_Space" => some .space
  | "Return" | "KP_Enter" | "ISO_Enter" => some .enter
  | "Tab" | "ISO_Left_Tab" | "KP_Tab" => some .tab
  | "Escape" => some .escape
  | "BackSpace" => some .backspace
  | "Delete" | "KP_Delete" => some .delete
  | "Insert" | "KP_Insert" => some .insert
  | "Home" | "KP_Home" => some .home
  | "Left" | "KP_Left" => some .left
  | "Up" | "KP_Up" => some .up
  | "Right" | "KP_Right" => some .right
  | "Down" | "KP_Down" => some .down
  | "Prior" | "Page_Up" | "KP_Prior" | "KP_Page_Up" => some .pageUp
  | "Next" | "Page_Down" | "KP_Next" | "KP_Page_Down" => some .pageDown
  | "End" | "KP_End" => some .end
  | "Shift_L" | "Shift_R" => some .shift
  | "Control_L" | "Control_R" => some .control
  | "Caps_Lock" | "Shift_Lock" => some .capsLock
  | "Num_Lock" => some .numLock
  | "Meta_L" | "Meta_R" | "Super_L" | "Super_R" => some .meta
  | "Alt_L" | "Alt_R" | "ISO_Level3_Shift" => some .alt
  | "KP_F1" => some (.function 1)
  | "KP_F2" => some (.function 2)
  | "KP_F3" => some (.function 3)
  | "KP_F4" => some (.function 4)
  | _ => do
    if let [c] := s.toList then
      guard c.isAlphanum
      return .character c
    if let ['K','P','_',c] := s.toList then
      guard c.isDigit
      return .character c
    if s.startsWith "F" && s.length ≤ 3 then
      let n ← Decimal.nat? 35 (s.drop 1).toString
      guard (1 ≤ n)
      return .function n
    return .character (← punctuation.lookup s <|>
      (latin1.idxOf? s).map (Char.ofNat <| 0xa0 + ·) <|> unicode? s)

-- The keysyms that do not repeat by themselves, by name. The library writes the first of two names.
private def still : List String :=
  ["NoSymbol","Shift_L","Shift_R","Control_L","Control_R","Caps_Lock","Shift_Lock","Meta_L","Meta_R",
   "Alt_L","Alt_R","Super_L","Super_R","Hyper_L","Hyper_R","Num_Lock","Mode_switch","ISO_Group_Shift",
   "script_switch","kana_switch","Arabic_switch","Greek_switch","Hebrew_switch","Hangul_switch",
   "Eisu_Shift","Eisu_toggle","ISO_Lock","ISO_Level2_Latch","ISO_Level3_Shift","ISO_Level3_Latch",
   "ISO_Level3_Lock","ISO_Level5_Shift","ISO_Level5_Latch","ISO_Level5_Lock","ISO_Group_Latch",
   "ISO_Group_Lock","ISO_Next_Group","ISO_Next_Group_Lock","ISO_Prev_Group","ISO_Prev_Group_Lock",
   "ISO_First_Group","ISO_First_Group_Lock","ISO_Last_Group","ISO_Last_Group_Lock"]

private def ofName (s : String) : XkbLevel := ⟨logical? s,s.startsWith "KP_",!still.contains s⟩

-- The same for a number. Direct Unicode keysyms start at 0x01000000.
private def ofNumber (n : Nat) : XkbLevel where
  key := if n == 0xfe03 then some .alt
    else if n ≥ 0x01000000 then (scalar? (n - 0x01000000)).map .character
    else match X11.Keysym.logical n.toUInt32 with
      | .other _ => none
      | .character c => (scalar? c.toNat).map .character
      | key => some key
  keypad := 0xff80 ≤ n && n ≤ 0xffbd
  -- No symbol, the shifts and locks of levels and groups, Eisu, Mode_switch, Num Lock, the modifiers.
  repeats := !(n == 0 || (0xfe01 ≤ n && n ≤ 0xfe13) || n == 0xff2f || n == 0xff30 || n == 0xff7e ||
    n == 0xff7f || (0xffe1 ≤ n && n ≤ 0xffee))

-- Keep attacker-controlled tokens short before any numeric conversion.
private def tokenize (text : String) : Result (List String) := do
  let mut tokens := #[]
  let mut word := ""
  let mut quoted := false
  -- 1 after a backslash in a string, then 2 to 4 before the digits of an octal escape.
  let mut escape := 0
  for c in text do
    if c == '\x00' then throw (bad "NUL")
    if quoted then
      word := word.push c
      if escape == 1 then
        if c == '0' then escape := 2
        else if c == 'n' || c == '\\' then escape := 0
        else throw (bad "unknown escape")
      else if escape > 1 then
        if c < '0' || '7' < c then throw (bad "octal escape")
        escape := if escape == 4 then 0 else escape + 1
      else if c == '\\' then escape := 1
      else if c == '"' then
        quoted := false
        tokens := tokens.push word
        word := ""
    else if c.isWhitespace || "{}[](),;=\"".contains c then
      if !word.isEmpty then
        if word.toLower == "include" then throw (.unsupported "XKB include")
        tokens := tokens.push word
        word := ""
      if c == '"' then
        quoted := true
        word := "\""
      else if !c.isWhitespace then tokens := tokens.push (String.singleton c)
    else if c == '/' || c == '#' || c == '\\' || c.toNat < 32 then throw (bad "unexpected character")
    else word := word.push c
    if word.utf8ByteSize > 256 || tokens.size > 65536 then throw (bad "token budget")
  if quoted || !word.isEmpty then throw (bad "incomplete keymap")
  return tokens.toList

-- Split only at a balanced outer separator, and return what follows the last
-- one. No recursive descent through user-controlled nesting, even in the
-- opaque type and compatibility data.
private def split (separator : String) (ts : List String) :
    Result (Array (List String) × List String) := do
  let mut out := #[]
  let mut row := []
  let mut stack : List String := []
  for t in ts do
    if t == separator && stack.isEmpty then
      if row.isEmpty then throw (bad "empty declaration or item")
      out := out.push row.reverse
      row := []
      continue
    if t == "{" then stack := "}" :: stack
    if t == "[" then stack := "]" :: stack
    if t == "(" then stack := ")" :: stack
    if t == "}" || t == "]" || t == ")" then
      if stack.head? != some t then throw (bad "unbalanced delimiter")
      stack := stack.drop 1
    if stack.length > 16 then throw (bad "nesting limit")
    row := t :: row
  if !stack.isEmpty then throw (bad "unterminated declaration")
  return (out,row.reverse)

private def statements (ts : List String) : Result (Array (List String)) := do
  let (rows,rest) ← split ";" ts
  if !rest.isEmpty then throw (bad "unterminated declaration")
  return rows

-- At least one item, and a comma only between two items.
private def items (ts : List String) : Result (Array (List String)) := do
  let (rows,last) ← split "," ts
  if last.isEmpty then throw (bad "empty item")
  return rows.push last

private def inside (opening closing : String) (ts : List String) : Result (List String) := do
  let first :: inner := ts | throw (bad s!"expected {opening}")
  let last :: rev := inner.reverse | throw (bad s!"expected {closing}")
  if first != opening || last != closing then throw (bad s!"expected {opening} and {closing}")
  return rev.reverse

-- Say which declaration was refused, in at most 100 printable characters.
private def naming {α : Type} (row : List String) : Result α → Result α
  | .error (.protocol source message) =>
    let text := ((" ".intercalate (row.take 24)).take 100).toString
    let text := text.map fun c => if ' ' ≤ c && c ≤ '~' then c else '?'
    .error (.protocol source s!"{message} in: {text}")
  | r => r

private def body (ts : List String) : Result (List String) := do
  let rest := match ts with
    | s :: more => if s.startsWith "\"" then more else ts
    | [] => []
  inside "{" "}" rest

private def nameOK (s : String) : Bool :=
  s.startsWith "<" && s.endsWith ">" && 3 ≤ s.length && s.length ≤ 6 &&
    ((s.toList.drop 1).dropLast.all fun c => c.isAlphanum || "+-_".contains c)

private def number (s : String) : Result Nat := do
  if s.length > 4 then throw (bad "keycode length")
  let some n := Decimal.nat? 9999 s | throw (bad "expected decimal keycode")
  if n < 8 || n > 4095 then throw (bad "keycode range")
  return n

private structure Codes where
  codes : Std.TreeMap String Nat := ∅
  seen : Std.TreeMap Nat Unit := ∅
  low : Option Nat := none
  high : Option Nat := none

private def keycode (c : Codes) (row : List String) : Result Codes := do
  match row with
  | ["minimum","=",s] =>
    if c.low.isSome then throw (bad "repeated minimum")
    return {c with low := some (← number s)}
  | ["maximum","=",s] =>
    if c.high.isSome then throw (bad "repeated maximum")
    return {c with high := some (← number s)}
  | ["indicator",n,"=",label] =>
    if !Decimal.digits n || !label.startsWith "\"" then throw (bad "indicator")
    return c
  | ["alias",a,"=",b] =>
    if !nameOK a || !nameOK b then throw (bad "alias")
    return c
  | [name,"=",s] =>
    let n ← number s
    if !nameOK name || c.codes.contains name || c.seen.contains n then
      throw (bad "invalid or duplicate keycode")
    return {c with codes := c.codes.insert name n,seen := c.seen.insert n ()}
  | _ => throw (bad "keycode declaration")

private def keycodes (ts : List String) : Result (Std.TreeMap String Nat) := do
  let mut c : Codes := {}
  for row in ← statements ts do c ← naming row (keycode c row)
  for (n,_) in c.seen do
    if n < c.low.getD 8 || n > c.high.getD 4095 then throw (bad "keycode outside range")
  return c.codes

private def isWord (t : String) : Bool :=
  !t.startsWith "\"" && !["{","}","[","]","(",")",",",";","="].contains t

private def hex? (s : String) : Option Nat := do
  let ds := s.toList
  guard (1 ≤ ds.length && ds.length ≤ 8)
  let mut n := 0
  for c in ds do
    if '0' ≤ c && c ≤ '9' then n := n*16 + (c.toNat - 48)
    else if 'a' ≤ c && c ≤ 'f' then n := n*16 + (c.toNat - 87)
    else none
  return n

private def keysym (row : List String) : Result XkbLevel := do
  let [t] := row | throw (bad "missing comma")
  if !t.toList.all (fun c => c.isAlphanum || c == '_') then throw (bad "invalid symbol")
  if t.startsWith "0x" then
    let some n := hex? (t.drop 2).toString | throw (bad "keysym number")
    return ofNumber n
  return ofName t

private def levels (ts : List String) : Result (Array XkbLevel) := do
  let rows ← items (← inside "[" "]" ts)
  if rows.size > 8 then throw (bad "too many levels")
  rows.mapM fun row => do
    if row.head? != some "{" then return ← keysym row
    -- Several keysyms at once are no key. The library writes one without braces.
    let several ← items (← inside "{" "}" row)
    if several.size < 2 then throw (bad "single keysym in braces")
    return {repeats := (← several.mapM keysym).any (·.repeats)}

-- `modifiers=Shift+Lock,clearLocks` or `data[0]=0x00`, or nothing.
private def arguments : List String → Bool
  | "[" :: t :: "]" :: more => isWord t && arguments more
  | t :: more => (t == "=" || t == "," || isWord t) && arguments more
  | [] => true

private def action (row : List String) : Result Unit := do
  let name :: more := row | throw (bad "action")
  if !isWord name || !arguments (← inside "(" ")" more) then throw (bad "action")

-- Libraries before the second format can write several actions of a level in braces.
private def actions (ts : List String) : Result Unit := do
  let rows ← items (← inside "[" "]" ts)
  if rows.size > 8 then throw (bad "too many levels")
  for row in rows do
    if row.head? == some "{" then
      for one in ← items (← inside "{" "}" row) do action one
    else action row

-- The format has four groups. The oldest libraries write a small letter.
private def group (s : String) : Result Nat :=
  match s with
  | "1" | "Group1" | "group1" => .ok 1
  | "2" | "Group2" | "group2" => .ok 2
  | "3" | "Group3" | "group3" => .ok 3
  | "4" | "Group4" | "group4" => .ok 4
  | _ => .error (bad "group index")

private structure Key where
  /-- The place of the last property in the order in which the library writes them. -/
  place : Nat := 0
  /-- How many groups have symbols. -/
  groups : Nat := 0
  /-- The first group. -/
  first : Array XkbLevel := #[]
  /-- What the keymap says about repeating, if it does. -/
  repeats : Option Bool := none

private def property (key : Key) (row : List String) : Result Key := do
  let (place,next) ← match row with
    | ["type","=",s] =>
      if !s.startsWith "\"" || key.place != 0 then throw (bad "key type")
      pure (5,key)
    | ["type","[",g,"]","=",s] =>
      if !s.startsWith "\"" then throw (bad "key type")
      pure (← group g,key)
    | ["repeat","=",s] =>
      if s != "Yes" && s != "No" then throw (bad "key repeat")
      pure (6,{key with repeats := some (s == "Yes")})
    | ["virtualMods","=",s] =>
      if !isWord s then throw (bad "virtual modifiers")
      pure (7,key)
    | ["groupsClamp"] => pure (8,key)
    | ["groupsRedirect","=",g] =>
      let _ ← group g
      pure (8,key)
    | "[" :: _ =>
      if key.groups != 0 then throw (bad "symbols without a group")
      pure (20,{key with first := ← levels row})
    | "symbols" :: "[" :: g :: "]" :: "=" :: more =>
      let g ← group g
      if g != key.groups + 1 then throw (bad "groups out of order")
      let row ← levels more
      pure (8 + 2*g,{key with groups := g,first := if g == 1 then row else key.first})
    | "actions" :: "[" :: g :: "]" :: "=" :: more =>
      let g ← group g
      if key.place != 8 + 2*g then throw (bad "actions without symbols")
      actions more
      pure (9 + 2*g,key)
    | _ => throw (bad "unsupported key property")
  if place ≤ key.place then throw (bad "repeated or misplaced key property")
  return {next with place}

private structure Rows where
  entries : Std.TreeMap Nat XkbKey := ∅
  /-- The groups that have a name. -/
  named : List Nat := []

private def symbol (codes : Std.TreeMap String Nat) (r : Rows) (row : List String) :
    Result Rows := do
  match row with
  | ["name","[",g,"]","=",label] =>
    let g ← group g
    if !label.startsWith "\"" || r.named.contains g then throw (bad "group name")
    return {r with named := g :: r.named}
  | "modifier_map" :: _ :: fields =>
    let _ ← body fields
    return r
  | "key" :: name :: fields =>
    let some code := codes[name]? | throw (bad "undeclared key")
    if r.entries.contains code then throw (bad "duplicate key")
    let key ← (← items (← body fields)).foldlM property {}
    let repeats := key.repeats.getD (key.first[0]?.any (·.repeats))
    return {r with entries := r.entries.insert code ⟨key.first,repeats⟩}
  | _ => throw (bad "unsupported symbols declaration")

private def symbols (codes : Std.TreeMap String Nat) (ts : List String) : Result XkbKeymap := do
  let mut r : Rows := {}
  for row in ← statements ts do r ← naming row (symbol codes r row)
  if r.entries.isEmpty then throw (bad "no keys")
  return ⟨r.entries⟩

/-- Parse the exact descriptor contents for format XKB_V1. In addition to the
caller display budget the subset caps input at 256 KiB and 65536 tokens. -/
def decode (lim : Limits) (b : ByteArray) : Result XkbKeymap := do
  lim.check .displayReply b.size
  if b.size > 262144 then throw (.limitExceeded .displayReply b.size 262144)
  let (data,r) ← (Bytes.Reader.ofBytes b "XKB").bytesN (b.size - 1)
  let (nul,_) ← r.u8
  if nul != 0 then throw (bad "missing terminator")
  let some text := String.fromUTF8? data | throw (bad "invalid UTF-8")
  let #[top] ← statements (← tokenize text) | throw (bad "expected one keymap")
  let "xkb_keymap" :: rest := top | throw (bad "keymap header")
  let mut codes := none
  let mut syms := none
  let mut types := false
  let mut compat := false
  for part in ← statements (← body rest) do
    let kind :: fields := part | throw (bad "empty section")
    let contents ← body fields
    match kind with
    | "xkb_keycodes" =>
      if codes.isSome then throw (bad "duplicate keycodes")
      codes := some (← keycodes contents)
    | "xkb_symbols" =>
      if syms.isSome then throw (bad "duplicate symbols")
      syms := some contents
    | "xkb_types" =>
      if types then throw (bad "duplicate types")
      types := true
    | "xkb_compatibility" | "xkb_compat" =>
      if compat then throw (bad "duplicate compatibility")
      compat := true
    | _ => throw (bad "unknown section")
  let some table := codes | throw (bad "missing keycodes")
  let some keys := syms | throw (bad "missing symbols")
  symbols table keys

/-- Effective compositor modifier state. Group numbers are zero based.
The real slots follow evdev Mod1 Alt, Mod2 NumLock, Mod4 Super, Mod5 AltGr. -/
structure State where
  depressed : UInt32 := 0
  latched : UInt32 := 0
  locked : UInt32 := 0
  group : UInt32 := 0
  deriving Repr

private def alphabetic (low high : XkbLevel) : Bool :=
  match low.key,high.key with
  | some (.character a),some (.character b) => a != b && X11.Keysym.toUpper a == b
  | _,_ => false

/-- Translate the original Wayland evdev code. Widen before adding eight
for XKB lookup. Preserve the original code on the physical transition. -/
def translate (map : XkbKeymap) (state : State) (code : UInt32) (down : Bool)
    (repeated : Bool := false) : Option KeyEvent := do
  guard (state.group == 0)
  let row := (← map.entries[code.toNat + 8]?).levels
  let mask := state.depressed ||| state.latched ||| state.locked
  let active := fun bit => mask &&& bit != 0
  let mods : Modifiers := {
    shift := active 1, capsLock := active 2, control := active 4,
    alt := active 8, numLock := active 16, «meta» := active 64 }
  let start := if active 128 && row.size > 2 then 2 else 0
  let low ← row[start]?
  let high := row[start+1]?.getD low
  let invert := if low.keypad then mods.numLock
    else mods.capsLock && alphabetic low high
  let key ← (if mods.shift != invert then high else low).key
  return {physical := code,logical := key,down,modifiers := mods,«repeat» := down && repeated}

/-- Whether the key with this evdev code repeats while it is held. A code that the keymap does not have
does not. -/
def repeats (map : XkbKeymap) (code : UInt32) : Bool :=
  map.entries[code.toNat + 8]?.any (·.repeats)

/-- How many keys the keymap has. -/
def size (map : XkbKeymap) : Nat := map.entries.size

/-- How many levels all its keys have together. A level is one meaning of a key, of fixed size. -/
def cells (map : XkbKeymap) : Nat := (map.entries.toList.map fun e => e.2.levels.size).sum

/-- A physical event and its optional printable companion in dispatch order.
Use the same control, meta and Alt suppression as the X11 keyboard. -/
def events (map : XkbKeymap) (state : State) (code : UInt32) (down : Bool)
    (repeated : Bool := false) : List RawEvent :=
  match map.translate state code down repeated with
  | none => []
  | some key => .key key :: (X11.Keymap.text? key).toList.map (fun s => .text (.commit s))

/-! ## What an accepted keymap is (Plan.md §4.10 B-1) -/

/-- The bytes are one string in UTF-8 and then the one zero that ends it. -/
def Terminated (b : ByteArray) : Prop :=
  ∃ text : String, b = text.toUTF8.push 0 ∧ '\x00' ∉ text.toList

private theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (ok : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

-- What each round of a loop keeps is true at its end.
private theorem loop_keeps {α β : Type} {P : β → Prop} {f : α → β → Result (ForInStep β)}
    {l : List α} {a b : β} (step : ∀ x a r, P a → f x a = .ok r → P r.value)
    (start : P a) (ok : forIn l a f = .ok b) : P b := by
  induction l generalizing a with
  | nil => cases ok; exact start
  | cons x l ih =>
    simp only [List.forIn_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i r got
    have k := step x a r start got
    cases r with
    | done => cases ok; exact k
    | yield => exact ih k ok

-- What each round that goes on needs is true of every element, if no round ends the loop.
private theorem loop_all {α β : Type} {P : α → Prop} {f : α → β → Result (ForInStep β)}
    {l : List α} {a b : β} (step : ∀ x a r, f x a = .ok r → P x ∧ ∃ c, r = .yield c)
    (ok : forIn l a f = .ok b) : ∀ x ∈ l, P x := by
  induction l generalizing a with
  | nil => nofun
  | cons x l ih =>
    simp only [List.forIn_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i r got
    obtain ⟨k,c,rfl⟩ := step x a r got
    exact List.forall_mem_cons.mpr ⟨k,ih ok⟩

-- A round that does not end the loop.
private def Goes {β : Type} (x : Result (ForInStep β)) : Prop := ∀ r, x = .ok r → ∃ c, r = .yield c

private theorem goes_pure {β : Type} {b : β} : Goes (pure (.yield b)) := fun _ e => by
  cases e; exact ⟨b,rfl⟩

private theorem goes_throw {α β : Type} {e : Error} {f : α → Result (ForInStep β)} :
    Goes ((throw e : Result α) >>= f) := nofun

private theorem goes_ite {β : Type} {c : Prop} [Decidable c] {x y : Result (ForInStep β)}
    (a : Goes x) (b : Goes y) : Goes (if c then x else y) := by split <;> assumption

private theorem tokenize_clean {text : String} {ts : List String} (ok : tokenize text = .ok ts) :
    '\x00' ∉ text.toList := by
  unfold tokenize at ok
  obtain ⟨_,done,_⟩ := bind_ok ok
  rw [String.forIn_eq_forIn_toList] at done
  intro has
  refine loop_all (P := (· ≠ '\x00')) ?_ done _ has rfl
  intro x a r got
  refine ⟨fun zero => ?_,?_⟩
  · subst zero; cases got
  · revert r
    show Goes _
    repeat' first
      | exact goes_throw
      | exact goes_pure
      | refine goes_ite ?_ ?_

private theorem naming_ok {α : Type} {row : List String} {r : Result α} {x : α}
    (ok : naming row r = .ok x) : r = .ok x := by
  unfold naming at ok
  split at ok
  · contradiction
  · exact ok

private theorem number_range {s : String} {n : Nat} (ok : number s = .ok n) : 8 ≤ n ∧ n ≤ 4095 := by
  simp only [number,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; simp_all)

-- Every code of the table can be one of X11.
private def Ranged (codes : Std.TreeMap String Nat) : Prop :=
  ∀ (name : String) (n : Nat), codes[name]? = some n → 8 ≤ n ∧ n ≤ 4095

private theorem keycode_ranged {c d : Codes} {row : List String} (h : Ranged c.codes)
    (ok : keycode c row = .ok d) : Ranged d.codes := by
  simp only [keycode,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok
       intro name n has
       have r := number_range ‹_›
       simp only [Std.TreeMap.getElem?_insert] at has
       split at has
       · cases has; exact r
       · exact h name n has)

private theorem keycodes_ranged {ts : List String} {codes : Std.TreeMap String Nat}
    (ok : keycodes ts = .ok codes) : Ranged codes := by
  simp only [keycodes,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i done
  split at ok <;> try contradiction
  cases ok
  rw [← Array.forIn_toList] at done
  refine loop_keeps (P := fun c : Codes => Ranged c.codes) ?_ ?_ done
  · intro row c r h got
    split at got <;> try contradiction
    cases got
    exact keycode_ranged h (naming_ok ‹_›)
  · intro name n has
    simp at has

-- Every key has a code that X11 can have.
private def Coded (entries : Std.TreeMap Nat XkbKey) : Prop :=
  ∀ n, entries.contains n = true → 8 ≤ n ∧ n ≤ 4095

private theorem symbol_coded {codes : Std.TreeMap String Nat} {r t : Rows} {row : List String}
    (ranged : Ranged codes) (h : Coded r.entries) (ok : symbol codes r row = .ok t) :
    Coded t.entries := by
  simp only [symbol,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok
       intro n has
       simp only [Std.TreeMap.contains_insert,Bool.or_eq_true,beq_iff_eq,
         Std.LawfulEqCmp.compare_eq_iff_eq] at has
       rcases has with rfl | has
       · exact ranged _ _ ‹_›
       · exact h n has)

private theorem symbols_coded {codes : Std.TreeMap String Nat} {ts : List String} {map : XkbKeymap}
    (ranged : Ranged codes) (ok : symbols codes ts = .ok map) : Coded map.entries := by
  simp only [symbols,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i done
  split at ok <;> try contradiction
  cases ok
  rw [← Array.forIn_toList] at done
  refine loop_keeps (P := fun r : Rows => Coded r.entries) ?_ ?_ done
  · intro row c r h got
    split at got <;> try contradiction
    cases got
    exact symbol_coded ranged h (naming_ok ‹_›)
  · intro n has
    simp at has

-- The reads of `decode`, in their order.
private theorem decode_parts {lim : Limits} {b : ByteArray} {map : XkbKeymap}
    (ok : decode lim b = .ok map) : lim.check .displayReply b.size = .ok () ∧ b.size ≤ 262144 ∧
      ∃ data r rest text ts keys table,
        (Bytes.Reader.ofBytes b "XKB").bytesN (b.size - 1) = .ok (data,r) ∧ r.u8 = .ok (0,rest) ∧
        String.fromUTF8? data = some text ∧ tokenize text = .ok ts ∧ Ranged table ∧
        symbols table keys = .ok map := by
  unfold decode at ok
  obtain ⟨_,fits,ok⟩ := bind_ok ok
  extract_lets jp at ok
  by_cases large : b.size > 262144
  · rw [ite_eq_left large] at ok; cases ok
  rw [ite_eq_right large] at ok
  obtain ⟨⟨data,r⟩,read,ok⟩ := bind_ok ok
  obtain ⟨⟨nul,rest⟩,ended,ok⟩ := bind_ok ok
  replace ok : (if (nul != 0) = true then _ else _) = Except.ok map := ok
  by_cases zero : (nul != 0) = true
  · rw [ite_eq_left zero] at ok; cases ok
  rw [ite_eq_right zero] at ok
  have zero : nul = 0 := by simpa using zero
  subst zero
  cases valid : String.fromUTF8? data with
  | none => rw [valid] at ok; cases ok
  | some text =>
  rw [valid] at ok
  obtain ⟨ts,tokens,ok⟩ := bind_ok ok
  obtain ⟨⟨rows⟩,_,ok⟩ := bind_ok ok
  rcases rows with _ | ⟨top,_ | ⟨_,_⟩⟩
  · cases ok
  · replace ok : (match top with
      | "xkb_keymap" :: rest => (_ : Result XkbKeymap)
      | _ => _) = .ok map := ok
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨parts,_,ok⟩ := bind_ok ok
      obtain ⟨⟨codes,syms,_⟩,done,ok⟩ := bind_ok ok
      cases codes with
      | none => cases ok
      | some table =>
      cases syms with
      | none => cases ok
      | some keys =>
      refine ⟨fits,Nat.le_of_not_lt large,data,r,rest,text,ts,keys,table,read,ended,valid,tokens,?_,ok⟩
      rw [← Array.forIn_toList] at done
      refine loop_keeps (P := fun x : Option (Std.TreeMap String Nat) × Option (List String) × Bool × Bool =>
        ∀ table, x.1 = some table → Ranged table) ?_ ?_ done table rfl
      · intro part a r h got
        simp only [bind,Except.bind,pure,Except.pure] at got
        repeat' split at got
        all_goals first
          | contradiction
          | (cases got; exact h)
          | (cases got; intro _ e; cases e; exact keycodes_ranged ‹_›)
      · intro _ e
        cases e
    · cases ok
  · cases ok

/-- What was accepted is within both limits and is one string with its zero at the end. -/
theorem decode_framed {lim : Limits} {b : ByteArray} {map : XkbKeymap} (ok : decode lim b = .ok map) :
    b.size ≤ lim.displayReply ∧ b.size ≤ 262144 ∧ Terminated b := by
  obtain ⟨fits,small,data,r,_,text,_,_,_,read,ended,valid,tokens,_,_⟩ := decode_parts ok
  refine ⟨(Limits.check_eq_ok_iff ..).mp fits,small,text,?_,tokenize_clean tokens⟩
  unfold String.fromUTF8? at valid
  split at valid <;> cases valid
  unfold Bytes.Reader.bytesN Bytes.Reader.take at read
  split at read <;> cases read
  rename_i valid
  unfold Bytes.Reader.u8 Bytes.Reader.take at ended
  split at ended <;> try contradiction
  rename_i more
  have last := congrArg Prod.fst (Except.ok.inj ended)
  simp only [Bytes.Reader.byte,Bytes.Reader.advance,Bytes.Reader.ofBytes] at last more
  have whole : (String.fromUTF8 _ valid).toUTF8 = b.extract 0 (0 + (b.size - 1)) := rfl
  refine Eq.trans ?_ (congrArg (ByteArray.push · 0) whole).symm
  refine ByteArray.ext_getElem ?_ fun i h k => ?_
  · simp only [ByteArray.size_push,ByteArray.size_extract]; omega
  · simp only [ByteArray.getElem_eq_getElem_data,ByteArray.data_push,Array.getElem_push]
    split
    · simp
    · rename_i away
      simp only [ByteArray.size_data,ByteArray.size_extract] at away
      have : i = 0 + (b.size - 1) + 0 := by omega
      subst this
      exact last

private theorem decode_coded {lim : Limits} {b : ByteArray} {map : XkbKeymap}
    (ok : decode lim b = .ok map) : Coded map.entries := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ranged,made⟩ := decode_parts ok
  exact symbols_coded ranged made

-- No key has more than eight levels.
private def Narrow (entries : Std.TreeMap Nat XkbKey) : Prop :=
  ∀ (n : Nat) (k : XkbKey), entries[n]? = some k → k.levels.size ≤ 8

private theorem mapM_length {α β : Type} {f : α → Result β} :
    ∀ {l : List α} {out : List β}, l.mapM f = .ok out → out.length = l.length
  | [],_,ok => by cases ok; rfl
  | x :: l,_,ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨_,rest,ok⟩ := bind_ok ok
    cases ok
    exact congrArg (· + 1) (mapM_length rest)

private theorem levels_few {ts : List String} {row : Array XkbLevel} (ok : levels ts = .ok row) : row.size ≤ 8 := by
  unfold levels at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨rows,_,ok⟩ := bind_ok ok
  extract_lets at ok
  split at ok
  · cases ok
  rename_i few
  have sized {f : List String → Result XkbLevel} (ok : rows.mapM f = .ok row) : row.size = rows.size := by
    rw [Array.mapM_eq_mapM_toList] at ok
    cases made : rows.toList.mapM f with
    | error => rw [made] at ok; cases ok
    | ok out => rw [made] at ok; cases ok; exact mapM_length made
  have := sized ok
  omega

private theorem property_few {key next : Key} {row : List String} (h : key.first.size ≤ 8)
    (ok : property key row = .ok next) : next.first.size ≤ 8 := by
  simp only [property,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact h
         | exact levels_few ‹_›
         | (dsimp only; split <;> first | exact h | exact levels_few ‹_›))

private theorem properties_few : ∀ {rows : List (List String)} {key next : Key}, key.first.size ≤ 8 →
    rows.foldlM property key = .ok next → next.first.size ≤ 8
  | [],_,_,h,ok => by cases ok; exact h
  | _ :: _,_,_,h,ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨_,one,rest⟩ := bind_ok ok
    exact properties_few (property_few h one) rest

private theorem symbol_narrow {codes : Std.TreeMap String Nat} {r t : Rows} {row : List String}
    (h : Narrow r.entries) (ok : symbol codes r row = .ok t) : Narrow t.entries := by
  simp only [symbol,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok
       rename_i made
       rw [← Array.foldlM_toList] at made
       have few := properties_few (Nat.zero_le _) made
       intro n k has
       simp only [Std.TreeMap.getElem?_insert] at has
       split at has
       · cases has; exact few
       · exact h n k has)

private theorem symbols_narrow {codes : Std.TreeMap String Nat} {ts : List String} {map : XkbKeymap}
    (ok : symbols codes ts = .ok map) : Narrow map.entries := by
  simp only [symbols,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i done
  split at ok <;> try contradiction
  cases ok
  rw [← Array.forIn_toList] at done
  refine loop_keeps (P := fun r : Rows => Narrow r.entries) ?_ ?_ done
  · intro row c r h got
    split at got <;> try contradiction
    cases got
    exact symbol_narrow h (naming_ok ‹_›)
  · intro n k has
    simp at has

private theorem sum_cap {α : Type} (f : α → Nat) (c : Nat) :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ c * l.length
  | [],_ => Nat.zero_le _
  | x :: l,h => by
    have a := h x List.mem_cons_self
    have b := sum_cap f c fun y mem => h y (List.mem_cons_of_mem _ mem)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- A key that repeats has a code of the keymap. -/
theorem decode_repeats {lim : Limits} {b : ByteArray} {map : XkbKeymap} (ok : decode lim b = .ok map)
    {code : UInt32} (yes : map.repeats code = true) : code.toNat ≤ 4087 := by
  unfold repeats at yes
  cases has : map.entries[code.toNat + 8]? with
  | none => simp [has] at yes
  | some =>
    have := decode_coded ok (code.toNat + 8) (by
      rw [Std.TreeMap.contains_eq_isSome_getElem?,has]; rfl)
    omega

/-- A key event names the key that the compositor named, one that the keymap has, and says whether it
went down. Only the first group gives any. -/
theorem decode_translate {lim : Limits} {b : ByteArray} {map : XkbKeymap} (ok : decode lim b = .ok map)
    {state : State} {code : UInt32} {down again : Bool} {key : KeyEvent}
    (gives : map.translate state code down again = some key) :
    state.group = 0 ∧ code.toNat ≤ 4087 ∧ key.physical = code ∧ key.down = down := by
  unfold translate at gives
  obtain ⟨_,zero,gives⟩ := Option.bind_eq_some_iff.mp gives
  obtain ⟨row,has,gives⟩ := Option.bind_eq_some_iff.mp gives
  obtain ⟨_,_,gives⟩ := Option.bind_eq_some_iff.mp gives
  obtain ⟨_,_,gives⟩ := Option.bind_eq_some_iff.mp gives
  cases gives
  have := decode_coded ok (code.toNat + 8) (by
    rw [Std.TreeMap.contains_eq_isSome_getElem?,has]; rfl)
  refine ⟨?_,by omega,rfl,rfl⟩
  unfold guard at zero
  split at zero
  · exact eq_of_beq ‹_›
  · cases zero

/-! ## The work of the decoder (Plan.md §4.10 B-1, review/PLAN.md §8b)

`decodeW` is the text of `decode` with charges. One unit is a visit of a character, a token or an entry of a
table, or a fixed number of comparisons with words of the format. Every loop over the input is counted round
by round. What the library does with one string or list is charged by its size. The tables of names have a
fixed size, and one keysym is charged `names` for all of them. An operation on a tree is charged all of its
entries, as if every one was compared. The names of keys have at most six characters. A `push` is one unit: that assumes that the array or string is not
shared, as in `decode`. -/

namespace Work
open Count

/-- The size of tokens: their bytes, and one for each. -/
def weight (ts : List String) : Nat := (ts.map fun t => t.utf8ByteSize + 1).sum

/-- More than the entries of all tables of names that one keysym is compared with. -/
def names : Nat := 1024

private def tokenizeW (text : String) : Count (List String) := do
  let mut tokens := #[]
  let mut word := ""
  let mut quoted := false
  let mut escape := 0
  for c in text do
    tick 16
    if c == '\x00' then throw (bad "NUL")
    if quoted then
      word := word.push c
      if escape == 1 then
        if c == '0' then escape := 2
        else if c == 'n' || c == '\\' then escape := 0
        else throw (bad "unknown escape")
      else if escape > 1 then
        if c < '0' || '7' < c then throw (bad "octal escape")
        escape := if escape == 4 then 0 else escape + 1
      else if c == '\\' then escape := 1
      else if c == '"' then
        quoted := false
        tokens := tokens.push word
        word := ""
    else if c.isWhitespace || "{}[](),;=\"".contains c then
      if !word.isEmpty then
        tick word.utf8ByteSize
        if word.toLower == "include" then throw (.unsupported "XKB include")
        tokens := tokens.push word
        word := ""
      if c == '"' then
        quoted := true
        word := "\""
      else if !c.isWhitespace then tokens := tokens.push (String.singleton c)
    else if c == '/' || c == '#' || c == '\\' || c.toNat < 32 then throw (bad "unexpected character")
    else word := word.push c
    if word.utf8ByteSize > 256 || tokens.size > 65536 then throw (bad "token budget")
  if quoted || !word.isEmpty then throw (bad "incomplete keymap")
  tick tokens.size
  return tokens.toList

private def splitW (separator : String) (ts : List String) :
    Count (Array (List String) × List String) := do
  let mut out := #[]
  let mut row := []
  let mut stack : List String := []
  for t in ts do
    tick 16
    if t == separator && stack.isEmpty then
      if row.isEmpty then throw (bad "empty declaration or item")
      tick row.length
      out := out.push row.reverse
      row := []
      continue
    if t == "{" then stack := "}" :: stack
    if t == "[" then stack := "]" :: stack
    if t == "(" then stack := ")" :: stack
    if t == "}" || t == "]" || t == ")" then
      if stack.head? != some t then throw (bad "unbalanced delimiter")
      stack := stack.drop 1
    tick stack.length
    if stack.length > 16 then throw (bad "nesting limit")
    row := t :: row
  if !stack.isEmpty then throw (bad "unterminated declaration")
  tick row.length
  return (out,row.reverse)

private def statementsW (ts : List String) : Count (Array (List String)) := do
  let (rows,rest) ← splitW ";" ts
  if !rest.isEmpty then throw (bad "unterminated declaration")
  return rows

private def itemsW (ts : List String) : Count (Array (List String)) := do
  let (rows,last) ← splitW "," ts
  if last.isEmpty then throw (bad "empty item")
  return rows.push last

-- Two reversals.
private def insideW (opening closing : String) (ts : List String) : Count (List String) :=
  lump (2 * ts.length + 8) (inside opening closing ts)

private def bodyW (ts : List String) : Count (List String) := lump (2 * ts.length + 16) (body ts)

-- The text of an error message has at most 24 tokens of the row.
private def namingW {α : Type} (row : List String) (x : Count α) : Count α :=
  ⟨naming row x.result,x.cost + match x.result with
    | .error (.protocol ..) => 2 * weight (row.take 24) + 512
    | _ => 0⟩

private def keycodeW (c : Codes) (row : List String) : Count Codes :=
  lump (32 * weight row + 64 + 4 * (c.codes.size + c.seen.size + 1)) (keycode c row)

private def keycodesW (ts : List String) : Count (Std.TreeMap String Nat) := do
  let mut c : Codes := {}
  for row in ← statementsW ts do
    tick 1
    c ← namingW row (keycodeW c row)
  for (n,_) in c.seen do
    tick 2
    if n < c.low.getD 8 || n > c.high.getD 4095 then throw (bad "keycode outside range")
  return c.codes

private def keysymW (row : List String) : Count XkbLevel := lump (16 * weight row + names) (keysym row)

private def levelsW (ts : List String) : Count (Array XkbLevel) := do
  let rows ← itemsW (← insideW "[" "]" ts)
  if rows.size > 8 then throw (bad "too many levels")
  rows.mapM fun row => do
    tick 2
    if row.head? != some "{" then return ← keysymW row
    let several ← itemsW (← insideW "{" "}" row)
    if several.size < 2 then throw (bad "single keysym in braces")
    tick several.size
    let keys ← several.mapM keysymW
    return {repeats := keys.any (·.repeats)}

-- One pass over the arguments and two reversals.
private def actionW (row : List String) : Count Unit := lump (32 * weight row + 32) (action row)

private def actionsW (ts : List String) : Count Unit := do
  let rows ← itemsW (← insideW "[" "]" ts)
  if rows.size > 8 then throw (bad "too many levels")
  for row in rows do
    tick 2
    if row.head? == some "{" then
      for one in ← itemsW (← insideW "{" "}" row) do actionW one
    else actionW row

private def groupW (s : String) : Count Nat := lump 16 (group s)

private def propertyW (key : Key) (row : List String) : Count Key := do
  tick 64
  let (place,next) ← match row with
    | ["type","=",s] =>
      if !s.startsWith "\"" || key.place != 0 then throw (bad "key type")
      pure (5,key)
    | ["type","[",g,"]","=",s] =>
      if !s.startsWith "\"" then throw (bad "key type")
      pure (← groupW g,key)
    | ["repeat","=",s] =>
      if s != "Yes" && s != "No" then throw (bad "key repeat")
      pure (6,{key with repeats := some (s == "Yes")})
    | ["virtualMods","=",s] =>
      if !isWord s then throw (bad "virtual modifiers")
      pure (7,key)
    | ["groupsClamp"] => pure (8,key)
    | ["groupsRedirect","=",g] =>
      let _ ← groupW g
      pure (8,key)
    | "[" :: _ =>
      if key.groups != 0 then throw (bad "symbols without a group")
      pure (20,{key with first := ← levelsW row})
    | "symbols" :: "[" :: g :: "]" :: "=" :: more =>
      let g ← groupW g
      if g != key.groups + 1 then throw (bad "groups out of order")
      let row ← levelsW more
      pure (8 + 2*g,{key with groups := g,first := if g == 1 then row else key.first})
    | "actions" :: "[" :: g :: "]" :: "=" :: more =>
      let g ← groupW g
      if key.place != 8 + 2*g then throw (bad "actions without symbols")
      actionsW more
      pure (9 + 2*g,key)
    | _ => throw (bad "unsupported key property")
  if place ≤ key.place then throw (bad "repeated or misplaced key property")
  return {next with place}

private def symbolW (codes : Std.TreeMap String Nat) (r : Rows) (row : List String) :
    Count Rows := do
  tick 32
  match row with
  | ["name","[",g,"]","=",label] =>
    let g ← groupW g
    tick r.named.length
    if !label.startsWith "\"" || r.named.contains g then throw (bad "group name")
    return {r with named := g :: r.named}
  | "modifier_map" :: _ :: fields =>
    let _ ← bodyW fields
    return r
  | "key" :: name :: fields =>
    tick codes.size
    let some code := codes[name]? | throw (bad "undeclared key")
    tick (2 * r.entries.size)
    if r.entries.contains code then throw (bad "duplicate key")
    let key ← (← itemsW (← bodyW fields)).foldlM propertyW {}
    let repeats := key.repeats.getD (key.first[0]?.any (·.repeats))
    return {r with entries := r.entries.insert code ⟨key.first,repeats⟩}
  | _ => throw (bad "unsupported symbols declaration")

private def symbolsW (codes : Std.TreeMap String Nat) (ts : List String) : Count XkbKeymap := do
  let mut r : Rows := {}
  for row in ← statementsW ts do
    tick 1
    r ← namingW row (symbolW codes r row)
  if r.entries.isEmpty then throw (bad "no keys")
  return ⟨r.entries⟩

-- Both texts take the same branch, and there they are the same but for the charges.
local macro "twin" : tactic => `(tactic| repeat first
  | exact twin_throw | exact result_pure _ | exact result_throw _ | exact twin_lump
  | with_reducible apply twin_tick
  | (refine twin_ite (fun _ => ?_) (fun _ => ?_)) | (refine twin_forIn fun _ _ => ?_)
  | (refine twin_array fun _ _ => ?_) | (refine twin_mapM fun _ => ?_) | (refine twin_foldlM fun _ _ => ?_)
  | (refine twin_bind ?_ fun _ => ?_))

private theorem tokenizeW_result (text : String) : (tokenizeW text).result = tokenize text := by
  unfold tokenizeW tokenize
  simp only [String.forIn_eq_forIn_toList]
  twin

private theorem splitW_result (sep : String) (ts : List String) : (splitW sep ts).result = split sep ts := by
  unfold splitW split
  dsimp only
  twin

private theorem statementsW_result (ts : List String) : (statementsW ts).result = statements ts := by
  unfold statementsW statements
  refine twin_bind (splitW_result ..) fun _ => ?_
  twin

private theorem itemsW_result (ts : List String) : (itemsW ts).result = items ts := by
  unfold itemsW items
  refine twin_bind (splitW_result ..) fun _ => ?_
  twin

private theorem namingW_result {α : Type} {row : List String} {x : Count α} {y : Result α} (h : x.result = y) :
    (namingW row x).result = naming row y := by
  subst h; rfl

private theorem keycodesW_result (ts : List String) : (keycodesW ts).result = keycodes ts := by
  unfold keycodesW keycodes
  refine twin_bind (statementsW_result ts) fun _ => twin_bind (twin_array fun _ _ => ?_) fun _ => ?_
  · refine twin_tick (twin_bind (namingW_result rfl) fun _ => ?_)
    twin
  · simp only [Std.TreeMap.forIn_eq_forIn_toList]
    twin

private theorem levelsW_result (ts : List String) : (levelsW ts).result = levels ts := by
  unfold levelsW levels
  refine twin_bind rfl fun _ => twin_bind (itemsW_result _) fun _ => twin_ite (fun _ => rfl) fun _ =>
    twin_mapM fun _ => twin_tick (twin_ite (fun _ => rfl) fun _ => ?_)
  refine twin_bind rfl fun _ => twin_bind (itemsW_result _) fun _ => twin_ite (fun _ => rfl) fun _ => ?_
  exact twin_tick (twin_bind (twin_mapM fun _ => rfl) fun _ => rfl)

private theorem actionsW_result (ts : List String) : (actionsW ts).result = actions ts := by
  unfold actionsW actions
  refine twin_bind rfl fun _ => twin_bind (itemsW_result _) fun _ => twin_ite (fun _ => rfl) fun _ => ?_
  refine twin_bind (twin_array fun _ _ => twin_tick (twin_ite (fun _ => ?_) fun _ => ?_)) fun _ => rfl
  · refine twin_bind rfl fun _ => twin_bind (itemsW_result _) fun _ => ?_
    twin
  · twin

private theorem propertyW_result (key : Key) (row : List String) :
    (propertyW key row).result = property key row := by
  unfold propertyW property
  refine twin_tick ?_
  dsimp only
  split
  all_goals
    repeat first
      | exact levelsW_result _ | exact actionsW_result _
      | exact twin_throw | exact result_pure _ | exact result_throw _ | exact twin_lump
      | (refine twin_ite (fun _ => ?_) (fun _ => ?_)) | (refine twin_bind ?_ fun _ => ?_)

private theorem symbolW_result (codes : Std.TreeMap String Nat) (r : Rows) (row : List String) :
    (symbolW codes r row).result = symbol codes r row := by
  unfold symbolW symbol
  refine twin_tick ?_
  split
  · twin
  · twin
  · refine twin_tick ?_
    split
    · refine twin_tick (twin_ite (fun _ => rfl) fun _ => ?_)
      refine twin_bind rfl fun _ => twin_bind (itemsW_result _) fun _ => twin_bind ?_ fun _ => rfl
      exact twin_foldlM propertyW_result
    · rfl
  · rfl

private theorem symbolsW_result (codes : Std.TreeMap String Nat) (ts : List String) :
    (symbolsW codes ts).result = symbols codes ts := by
  unfold symbolsW symbols
  refine twin_bind (statementsW_result ts) fun _ => twin_bind (twin_array fun _ _ => ?_) fun _ => ?_
  · refine twin_tick (twin_bind (namingW_result (symbolW_result ..)) fun _ => ?_)
    twin
  · twin

/-- `decode` with charges. -/
def decodeW (lim : Limits) (b : ByteArray) : Count XkbKeymap := do
  tick 8
  lump 1 (lim.check .displayReply b.size)
  if b.size > 262144 then throw (.limitExceeded .displayReply b.size 262144)
  let (data,r) ← lump (b.size + 1) ((Bytes.Reader.ofBytes b "XKB").bytesN (b.size - 1))
  let (nul,_) ← lump 1 r.u8
  if nul != 0 then throw (bad "missing terminator")
  tick data.size
  let some text := String.fromUTF8? data | throw (bad "invalid UTF-8")
  let #[top] ← statementsW (← tokenizeW text) | throw (bad "expected one keymap")
  let "xkb_keymap" :: rest := top | throw (bad "keymap header")
  let mut codes := none
  let mut syms := none
  let mut types := false
  let mut compat := false
  for part in ← statementsW (← bodyW rest) do
    tick 32
    let kind :: fields := part | throw (bad "empty section")
    let contents ← bodyW fields
    match kind with
    | "xkb_keycodes" =>
      if codes.isSome then throw (bad "duplicate keycodes")
      codes := some (← keycodesW contents)
    | "xkb_symbols" =>
      if syms.isSome then throw (bad "duplicate symbols")
      syms := some contents
    | "xkb_types" =>
      if types then throw (bad "duplicate types")
      types := true
    | "xkb_compatibility" | "xkb_compat" =>
      if compat then throw (bad "duplicate compatibility")
      compat := true
    | _ => throw (bad "unknown section")
  let some table := codes | throw (bad "missing keycodes")
  let some keys := syms | throw (bad "missing symbols")
  symbolsW table keys

/-- The counted text gives what `decode` gives, also the error. -/
theorem decodeW_result (lim : Limits) (b : ByteArray) : (decodeW lim b).result = decode lim b := by
  unfold decodeW decode
  refine twin_tick (twin_bind rfl fun _ => twin_ite (fun _ => rfl) fun _ => ?_)
  refine twin_bind rfl fun _ => twin_bind rfl fun _ => twin_ite (fun _ => rfl) fun _ => twin_tick ?_
  split
  case h_2 => rfl
  refine twin_bind (tokenizeW_result _) fun _ => twin_bind (statementsW_result _) fun tops => ?_
  obtain ⟨tops⟩ := tops
  match tops with
  | [] | _::_::_ => rfl
  | [top] =>
  change (match top with
    | "xkb_keymap" :: rest => (_ : Count XkbKeymap)
    | _ => _).result = (match top with
    | "xkb_keymap" :: rest => (_ : Result XkbKeymap)
    | _ => _)
  split
  case h_2 => rfl
  refine twin_bind rfl fun _ => twin_bind (statementsW_result _) fun _ => twin_bind (twin_array fun _ _ => ?_) fun _ => ?_
  · refine twin_tick ?_
    split
    case h_2 => rfl
    refine twin_bind rfl fun _ => ?_
    split
    · exact twin_ite (fun _ => rfl) fun _ => twin_bind (keycodesW_result _) fun _ => rfl
    all_goals twin
  · dsimp only
    split
    case h_2 => rfl
    split
    case h_2 => rfl
    exact symbolsW_result ..

/-! ### Bounds -/

private def chars (l : List Char) : Nat := (l.map Char.utf8Size).sum

private theorem chars_toList (s : String) : chars s.toList = s.utf8ByteSize := by
  induction s using String.push_induction with
  | empty => rfl
  | push b c ih =>
    rw [String.toList_push,String.utf8ByteSize_push,← ih]
    simp [chars]

private theorem weight_cons (t : String) (ts : List String) :
    weight (t::ts) = t.utf8ByteSize + 1 + weight ts := by simp [weight]

private theorem weight_append (a b : List String) : weight (a ++ b) = weight a + weight b := by
  simp [weight]

private theorem weight_reverse (a : List String) : weight a.reverse = weight a := by
  simp [weight,List.sum_reverse]

private theorem length_weight (ts : List String) : ts.length ≤ weight ts := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih => rw [weight_cons,List.length_cons]; omega

-- The word that is not yet a token.
private def open_ (word : String) : Nat := if word.utf8ByteSize = 0 then 0 else word.utf8ByteSize + 1

private theorem open_push (w : String) (c : Char) :
    w.utf8ByteSize + c.utf8Size + 1 = open_ (w.push c) ∧ open_ (w.push c) ≤ open_ w + 2 * c.utf8Size := by
  have := c.utf8Size_pos
  unfold open_
  rw [String.utf8ByteSize_push]
  rw [ite_eq_right (by omega)]
  split <;> omega

private theorem open_empty : open_ "" = 0 := rfl
private theorem open_quote : open_ "\"" = 2 := rfl
private theorem open_some {w : String} (h : (!w.isEmpty) = true) : open_ w = w.utf8ByteSize + 1 := by
  unfold open_; exact ite_eq_right (by simpa [String.isEmpty] using h)
private theorem open_none {w : String} (h : ¬ (!w.isEmpty) = true) : open_ w = 0 := by
  unfold open_; exact ite_eq_left (by simpa [String.isEmpty] using h)
private theorem weight_push (a : Array String) (t : String) :
    weight (a.push t).toList = weight a.toList + t.utf8ByteSize + 1 := by
  simp [weight]; omega

-- The paths of one round.
local macro "paths" : tactic => `(tactic| repeat' first
  | exact Pays.throw | exact Pays.fail | with_reducible refine Pays.tick ?_ ?_
  | refine Pays.pure ?_ ?_ | (refine Pays.ite ?_ ?_ <;> intro _))

private theorem tokenizeW_pays (text : String) : Pays (tokenizeW text) (20 * text.utf8ByteSize)
    (fun ts => weight ts ≤ 2 * text.utf8ByteSize) (fun _ => 0) := by
  unfold tokenizeW
  dsimp only
  rw [String.forIn_eq_forIn_toList]
  refine Pays.bind (Pays.mono (Pays.forIn
    (inv := fun l (s : Array String × String × Bool × Nat) =>
      weight s.1.toList + open_ s.2.1 + 2 * chars l ≤ 2 * text.utf8ByteSize)
    (left := fun l s => 20 * chars l + open_ s.2.1 + s.1.size) ?_ ?_) ?_
    (good' := fun s => weight s.1.toList + open_ s.2.1 ≤ 2 * text.utf8ByteSize)
    (left' := fun s => s.1.size) ?_) ?_
  · simp [weight,open_,chars_toList]
  · intro c l s inv
    have pos := c.utf8Size_pos
    have step : chars (c::l) = c.utf8Size + chars l := by simp [chars]
    rw [step] at inv ⊢
    obtain ⟨toks,word,quoted,escape⟩ := s
    dsimp only at inv ⊢
    have pushed := open_push word c
    paths
    all_goals
      try have flushed := open_some ‹(!word.isEmpty) = true›
      try have nothing := open_none ‹¬ (!word.isEmpty) = true›
      try simp only [weight_push,Array.size_push,open_empty,open_quote,String.utf8ByteSize_push,
        String.utf8ByteSize_singleton] at *
      omega
  · rw [open_empty,chars_toList]; exact Nat.le_refl _
  · intro s h
    rw [open_empty,chars_toList]
    refine ⟨by simpa [chars] using h,?_⟩
    simp only [chars,List.map_nil,List.sum_nil,List.size_toArray,List.length_nil]
    omega
  · intro s _ h
    split
    · exact Pays.fail
    · exact Pays.tick (Nat.le_refl _) (Pays.pure (by omega) (Nat.zero_le _))

-- The size of rows: their tokens, and one for the separator of each.
private def bulk (rows : List (List String)) : Nat := (rows.map fun r => weight r + 1).sum

private theorem bulk_member {r : List String} {rows : List (List String)} (is : r ∈ rows) :
    weight r ≤ bulk rows := by
  induction is with
  | head => simp only [bulk,List.map_cons,List.sum_cons]; omega
  | tail _ _ ih => simp only [bulk,List.map_cons,List.sum_cons] at *; omega

private theorem bulk_push (rows : Array (List String)) (r : List String) :
    bulk (rows.push r).toList = bulk rows.toList + weight r + 1 := by
  simp [bulk]; omega

private theorem length_bulk (rows : List (List String)) : rows.length ≤ bulk rows := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons r rows ih => simp only [bulk,List.map_cons,List.sum_cons,List.length_cons] at *; omega

-- A charge in proportion to each row is one in proportion to all.
private theorem bulk_scale (k : Nat) (rows : List (List String)) :
    (rows.map fun r => k * (weight r + 1)).sum = k * bulk rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp only [bulk,List.map_cons,List.sum_cons] at *; rw [ih,← Nat.mul_add]

private theorem splitW_pays (sep : String) (ts : List String) : Pays (splitW sep ts) (40 * weight ts + 1)
    (fun s => bulk s.1.toList + weight s.2 ≤ weight ts) (fun _ => 0) := by
  unfold splitW
  dsimp only
  refine Pays.bind (Pays.mono (Pays.forIn
    (inv := fun l (s : Array (List String) × List String × List String) =>
      bulk s.1.toList + weight s.2.1 + weight l ≤ weight ts ∧ s.2.2.length ≤ 16)
    (left := fun l s => 40 * weight l + s.2.1.length) ?_ ?_) ?_
    (good' := fun s => bulk s.1.toList + weight s.2.1 ≤ weight ts)
    (left' := fun s => s.2.1.length) ?_) ?_
  · simp [bulk,weight]
  · rintro t l ⟨out,row,stack⟩ ⟨inv,low⟩
    dsimp only at inv low ⊢
    have cons := weight_cons t row
    have rev := weight_reverse row
    have dropped := List.length_drop (i := 1) (l := stack)
    rw [weight_cons] at inv ⊢
    paths
    all_goals
      simp only [bulk_push,List.length_cons,List.length_drop,List.length_nil,gt_iff_lt,Nat.not_lt,
        show weight [] = 0 from rfl] at *
      first | omega | trace_state
  · simp
  · intro s h
    exact ⟨by simpa [weight] using h.1,by simp [weight]⟩
  · intro s _ h
    refine Pays.ite (fun _ => Pays.fail) fun _ => Pays.tick (Nat.le_refl _) (Pays.pure ?_ (Nat.zero_le _))
    rw [weight_reverse]; exact h

private theorem statementsW_pays (ts : List String) : Pays (statementsW ts) (40 * weight ts + 1)
    (fun rows => bulk rows.toList ≤ weight ts) (fun _ => 0) := by
  unfold statementsW
  refine Pays.within (Pays.seq 0 (splitW_pays ..) fun s _ h => ?_) (Nat.le_refl _) fun _ g => g
  exact Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure (by omega) (Nat.zero_le _)

private theorem itemsW_pays (ts : List String) : Pays (itemsW ts) (40 * weight ts + 1)
    (fun rows => bulk rows.toList ≤ weight ts + 1) (fun _ => 0) := by
  unfold itemsW
  refine Pays.within (Pays.seq 0 (splitW_pays ..) fun s _ h => ?_) (Nat.le_refl _) fun _ g => g
  exact Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure (by rw [bulk_push]; omega) (Nat.zero_le _)

private theorem inside_weight {a b : String} {ts out : List String} (ok : inside a b ts = .ok out) :
    weight out ≤ weight ts := by
  unfold inside at ok
  split at ok
  case h_2 => cases ok
  rename_i first inner
  split at ok
  case h_2 => cases ok
  rename_i last rev turned
  have sizes := congrArg weight turned
  rw [weight_reverse,weight_cons] at sizes
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  rw [weight_reverse,weight_cons]; omega

private theorem insideW_pays (a b : String) (ts : List String) : Pays (insideW a b ts) (2 * weight ts + 8)
    (fun out => weight out ≤ weight ts) (fun _ => 0) := by
  have := length_weight ts
  exact Pays.lump (by omega) fun _ ok => ⟨inside_weight ok,by omega⟩

private theorem bodyW_pays (ts : List String) : Pays (bodyW ts) (2 * weight ts + 16)
    (fun out => weight out ≤ weight ts) (fun _ => 0) := by
  have := length_weight ts
  refine Pays.lump (by omega) fun _ ok => ⟨?_,by omega⟩
  unfold body at ok
  refine Nat.le_trans (inside_weight ok) ?_
  split
  · split
    · rw [weight_cons]; omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem levelsW_pays (ts : List String) : Pays (levelsW ts) (1300 * (weight ts + 1))
    (fun _ => True) (fun _ => 0) := by
  have one (row : List String) : (keysymW row).cost ≤ 1024 * (weight row + 1) := by
    change 16 * weight row + names ≤ _
    unfold names; omega
  unfold levelsW
  refine Pays.within (Pays.seq (40 * weight ts + 1 + 1100 * (weight ts + 1)) (insideW_pays ..) fun inner _ a =>
    Pays.within (Pays.seq (1100 * (weight ts + 1)) (itemsW_pays inner) fun rows _ b => ?_) (by omega)
      fun _ g => g) (by omega) fun _ g => g
  refine Pays.ite (fun _ => Pays.fail) fun _ => ?_
  refine Pays.within (Pays.mapArray (cap := fun r => 1100 * (weight r + 1)) fun row => ?_) ?_ fun _ g => g
  · refine (Pays.charge (good := fun _ => True) (m := 1098 * (weight row + 1)) ?_ (by omega)).1
    refine Pays.ite (fun _ => ?_) fun _ => ?_
    · have := one row
      exact ⟨by omega,fun _ _ => ⟨trivial,by dsimp only; omega⟩⟩
    · refine Pays.within (Pays.seq (40 * weight row + 1 + 1025 * (weight row + 1)) (insideW_pays ..) fun inner _ a =>
        Pays.within (Pays.seq (1025 * (weight row + 1)) (itemsW_pays inner) fun several _ b => ?_) (by omega)
          fun _ g => g) (by omega) fun _ g => g
      refine Pays.ite (fun _ => Pays.fail) fun _ => ?_
      have count := length_bulk several.toList
      refine Pays.charge (Pays.seq 0 (Pays.mapArray one) fun keys _ _ => Pays.pure trivial (Nat.le_refl _)) ?_
      rw [bulk_scale]
      simp only [Array.length_toList] at count
      omega
  · rw [bulk_scale]; omega

private theorem actionsW_pays (ts : List String) : Pays (actionsW ts) (1300 * (weight ts + 1))
    (fun _ => True) (fun _ => 0) := by
  have one (row : List String) : (actionW row).cost ≤ 32 * (weight row + 1) := by
    change 32 * weight row + 32 ≤ _
    omega
  unfold actionsW
  refine Pays.within (Pays.seq (40 * weight ts + 1 + 1100 * (weight ts + 1)) (insideW_pays ..) fun inner _ a =>
    Pays.within (Pays.seq (1100 * (weight ts + 1)) (itemsW_pays inner) fun rows _ b => ?_) (by omega)
      fun _ g => g) (by omega) fun _ g => g
  refine Pays.ite (fun _ => Pays.fail) fun _ => ?_
  refine Pays.within (Pays.seq 0 (Pays.rounds (fun r => 1100 * (weight r + 1)) (keep := fun _ => True) trivial
    fun row _ _ => ?_) fun _ _ _ => Pays.pure trivial (Nat.le_refl _)) ?_ fun _ g => g
  · refine Pays.charge (m := 1098 * (weight row + 1)) ?_ (by omega)
    refine Pays.ite (fun _ => ?_) fun _ => ?_
    · refine Pays.within (Pays.seq (40 * weight row + 1 + 33 * (weight row + 1)) (insideW_pays ..) fun inner _ a =>
        Pays.within (Pays.seq (33 * (weight row + 1)) (itemsW_pays inner) fun several _ b => ?_) (by omega)
          fun _ g => g) (by omega) fun _ g => g
      refine Pays.within (Pays.seq 0 (Pays.rounds (fun r => 32 * (weight r + 1)) (keep := fun _ => True) trivial
        fun row _ _ => ?_) fun _ _ _ => Pays.pure ⟨_,rfl,trivial⟩ (Nat.le_refl _)) ?_ fun _ g => g
      · exact Pays.within (Pays.seq 0 (good := fun _ => True) ⟨one row,fun _ _ => ⟨trivial,one row⟩⟩
          fun _ _ _ => Pays.pure ⟨_,rfl,trivial⟩ (Nat.le_refl _)) (Nat.le_refl _) fun _ g => g
      · rw [bulk_scale]; omega
    · refine Pays.within (Pays.seq 0 (good := fun _ => True) ⟨one row,fun _ _ => ⟨trivial,one row⟩⟩
        fun _ _ _ => Pays.pure ⟨_,rfl,trivial⟩ (Nat.le_refl _)) (by omega) fun _ g => g
  · rw [bulk_scale]; omega

private theorem groupW_pays (g : String) : Pays (groupW g) 16 (fun n => 1 ≤ n ∧ n ≤ 4) (fun _ => 0) := by
  refine Pays.lump (Nat.le_refl _) fun n ok => ⟨?_,Nat.le_refl _⟩
  unfold group at ok
  split at ok <;> cases ok <;> decide

private theorem propertyW_pays (key : Key) (row : List String) :
    Pays (propertyW key row) (1400 * (weight row + 1)) (fun _ => True) (fun _ => 0) := by
  have last (p : Nat × Key) : Pays (do
      let (place,next) ← pure p
      if place ≤ key.place then throw (bad "repeated or misplaced key property")
      return {next with place} : Count Key) 0 (fun _ => True) (fun _ => 0) :=
    Pays.seq 0 (good := fun _ => True) (Pays.pure trivial (Nat.le_refl _)) fun _ _ _ =>
      Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure trivial (Nat.le_refl _)
  unfold propertyW
  refine Pays.charge (m := 16 + 1300 * (weight row + 1)) ?_ (by omega)
  dsimp only
  split
  · exact Pays.ite (fun _ => Pays.fail) fun _ => Pays.within (last (5,key)) (Nat.zero_le _) fun _ g => g
  · exact Pays.ite (fun _ => Pays.fail) fun _ =>
      Pays.within (Pays.seq 0 (groupW_pays _) fun g _ _ => last (g,key)) (by omega) fun _ g => g
  · exact Pays.ite (fun _ => Pays.fail) fun _ => Pays.within (last (6,_)) (Nat.zero_le _) fun _ g => g
  · exact Pays.ite (fun _ => Pays.fail) fun _ => Pays.within (last (7,key)) (Nat.zero_le _) fun _ g => g
  · exact Pays.within (last (8,key)) (Nat.zero_le _) fun _ g => g
  · exact Pays.within (Pays.seq 0 (groupW_pays _) fun _ _ _ => last (8,key)) (by omega) fun _ g => g
  · exact Pays.ite (fun _ => Pays.fail) fun _ =>
      Pays.within (Pays.seq 0 (levelsW_pays _) fun _ _ _ => last (20,_)) (by omega) fun _ g => g
  · rename_i g more
    have := weight_cons "symbols" ("[" :: g :: "]" :: "=" :: more)
    have := weight_cons "[" (g :: "]" :: "=" :: more)
    have := weight_cons g ("]" :: "=" :: more)
    have := weight_cons "]" ("=" :: more)
    have := weight_cons "=" more
    refine Pays.within (Pays.seq (1300 * (weight more + 1)) (groupW_pays _) fun g _ _ => ?_) (by omega) fun _ g => g
    exact Pays.ite (fun _ => Pays.fail) fun _ =>
      Pays.within (Pays.seq 0 (levelsW_pays _) fun _ _ _ => last (8 + 2*g,_)) (by omega) fun _ g => g
  · rename_i g more
    have := weight_cons "actions" ("[" :: g :: "]" :: "=" :: more)
    have := weight_cons "[" (g :: "]" :: "=" :: more)
    have := weight_cons g ("]" :: "=" :: more)
    have := weight_cons "]" ("=" :: more)
    have := weight_cons "=" more
    refine Pays.within (Pays.seq (1300 * (weight more + 1)) (groupW_pays _) fun g _ _ => ?_) (by omega) fun _ g => g
    exact Pays.ite (fun _ => Pays.fail) fun _ =>
      Pays.within (Pays.seq 0 (actionsW_pays _) fun _ _ _ => last (9 + 2*g,key)) (by omega) fun _ g => g
  · exact Pays.fail

-- A table of codes that X11 can have is small.
private theorem small_table {β : Type} (t : Std.TreeMap Nat β) (h : ∀ n, t.contains n = true → n ≤ 4095) :
    t.size ≤ 4096 := by
  rw [← Std.TreeMap.length_keys]
  have distinct : t.keys.Nodup := t.distinct_keys.imp fun h e => h (by subst e; exact Std.ReflCmp.compare_self)
  refine Nat.le_trans (distinct.length_le_of_subset (l₂ := List.range 4096) fun n has => ?_) (by simp)
  have := h n (by rw [Std.TreeMap.mem_keys] at has; exact has)
  exact List.mem_range.mpr (by omega)

-- What the reader of codes keeps.
private def Few (c : Codes) : Prop :=
  c.codes.size ≤ c.seen.size ∧ ∀ n, c.seen.contains n = true → n ≤ 4095

private theorem few_small {c : Codes} (h : Few c) : c.codes.size ≤ 4096 ∧ c.seen.size ≤ 4096 := by
  have := small_table c.seen h.2
  exact ⟨Nat.le_trans h.1 this,this⟩

private theorem keycode_few {c d : Codes} {row : List String} (h : Few c)
    (ok : keycode c row = .ok d) : Few d := by
  simp only [keycode,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok
       have r := number_range ‹_›
       rename_i fresh
       simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at fresh
       refine ⟨?_,fun m has => ?_⟩
       · simp only [Std.TreeMap.size_insert,fresh.1.2,fresh.2]
         exact Nat.succ_le_succ h.1
       · simp only [Std.TreeMap.contains_insert,Bool.or_eq_true,beq_iff_eq,
           Std.LawfulEqCmp.compare_eq_iff_eq] at has
         rcases has with rfl | has
         · exact r.2
         · exact h.2 m has)

-- An error costs its text.
private theorem namingW_cost {α : Type} (row : List String) (x : Count α) :
    (namingW row x).cost ≤ x.cost + (2 * weight row + 512) := by
  have cut : weight (row.take 24) ≤ weight row := by
    have := weight_append (row.take 24) (row.drop 24)
    rw [List.take_append_drop] at this; omega
  unfold namingW
  dsimp only
  split <;> omega

private theorem namingW_pays {α : Type} (row : List String) {x : Count α} {n m : Nat} {good : α → Prop}
    (h : Pays x n good fun _ => 0) (fits : n + (2 * weight row + 512) ≤ m) :
    Pays (namingW row x) m good fun _ => 0 := by
  have := namingW_cost row x
  have := h.1
  exact Pays.of (by omega) fun a ok => (h.2 a (naming_ok ((namingW_result rfl).symm.trans ok))).1

private theorem keycodesW_pays (ts : List String) : Pays (keycodesW ts) (42000 * (weight ts + 1))
    (fun t => t.size ≤ 4096) (fun _ => 0) := by
  unfold keycodesW
  refine Pays.within (Pays.seq (33400 * weight ts + 8192) (statementsW_pays ts) fun rows _ a => ?_) (by omega)
    fun _ g => g
  refine Pays.within (Pays.seq 8192 (Pays.rounds (fun r => 33400 * (weight r + 1)) (keep := Few)
    ⟨Nat.le_refl _,fun n has => by simp at has⟩ fun row c few => ?_) fun c _ few => ?_) ?_ fun _ g => g
  · have small := few_small few
    refine Pays.charge (m := 32 * weight row + 64 + 4 * (c.codes.size + c.seen.size + 1) + (2 * weight row + 512)) ?_ (by omega)
    refine Pays.seq 0 (Pays.of (good := Few) (namingW_cost ..) fun d ok => ?_) fun d _ few =>
      Pays.pure ⟨_,rfl,few⟩ (Nat.le_refl _)
    exact keycode_few few (naming_ok ((namingW_result rfl).symm.trans ok))
  · have small := few_small few
    simp only [Std.TreeMap.forIn_eq_forIn_toList]
    refine Pays.within (Pays.seq 0 (Pays.mono (Pays.forIn (inv := fun _ _ => True)
      (left := fun l _ => 2 * l.length) trivial ?_) (Nat.le_refl _) (good' := fun _ => True)
        (left' := fun _ => 0) fun _ _ => ⟨trivial,by simp⟩) fun _ _ _ => Pays.pure small.1 (Nat.le_refl _)) ?_
        fun _ g => g
    · rintro ⟨n,_⟩ l _ _
      refine Pays.tick (by simp only [List.length_cons]; omega) (Pays.ite (fun _ => Pays.fail) fun _ => ?_)
      exact Pays.pure trivial (by simp only [List.length_cons]; omega)
    · rw [Std.TreeMap.length_toList]; omega
  · rw [bulk_scale]; omega

-- What the reader of symbols keeps.
private def Named (r : Rows) : Prop := r.named.Nodup ∧ ∀ g ∈ r.named, g ≤ 4

private theorem named_small {r : Rows} (h : Named r) : r.named.length ≤ 5 :=
  Nat.le_trans (h.1.length_le_of_subset (l₂ := List.range 5) fun g has =>
    List.mem_range.mpr (Nat.lt_succ_of_le (h.2 g has))) (by simp)

private theorem symbol_named {codes : Std.TreeMap String Nat} {r t : Rows} {row : List String}
    (h : Named r) (ok : symbol codes r row = .ok t) : Named t := by
  simp only [symbol,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok
       rename_i got fresh
       simp only [Bool.or_eq_true,not_or,List.contains_iff_mem] at fresh
       refine ⟨List.nodup_cons.mpr ⟨fresh.2,h.1⟩,List.forall_mem_cons.mpr ⟨?_,h.2⟩⟩
       unfold group at got
       split at got <;> cases got <;> decide)

private theorem symbolW_pays {codes : Std.TreeMap String Nat} (few : codes.size ≤ 4096) (ranged : Ranged codes)
    {r : Rows} (coded : Coded r.entries) (named : Named r) (row : List String) :
    Pays (symbolW codes r row) (13900 * (weight row + 1)) (fun t => Coded t.entries ∧ Named t) (fun _ => 0) := by
  refine Pays.of (good := fun t => Coded t.entries ∧ Named t) ?_ fun t ok => by
    rw [symbolW_result] at ok
    exact ⟨symbol_coded ranged coded ok,symbol_named named ok⟩
  have entries := small_table r.entries fun n has => (coded n has).2
  have names := named_small named
  suffices Pays (symbolW codes r row) (13900 * (weight row + 1)) (fun _ => True) (fun _ => 0) from this.1
  unfold symbolW
  refine Pays.charge (m := 13800 * (weight row + 1)) ?_ (by omega)
  split
  · refine Pays.within (Pays.seq 5 (groupW_pays _) fun g _ _ => ?_) (by omega) fun _ g => g
    exact Pays.charge (Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure trivial (Nat.le_refl _)) (by omega)
  · rename_i head fields
    have := weight_cons "modifier_map" (head :: fields)
    have := weight_cons head fields
    exact Pays.within (Pays.seq 0 (bodyW_pays _) fun _ _ _ => Pays.pure trivial (Nat.le_refl _)) (by omega)
      fun _ g => g
  · rename_i name fields
    have := weight_cons "key" (name :: fields)
    have := weight_cons name fields
    refine Pays.charge (m := 8192 + 1500 * (weight fields + 1)) ?_ (by omega)
    split
    · refine Pays.charge (m := 1500 * (weight fields + 1)) (Pays.ite (fun _ => Pays.fail) fun _ => ?_) (by omega)
      refine Pays.within (Pays.seq (40 * weight fields + 1 + 1400 * (weight fields + 1)) (bodyW_pays _)
        fun inner _ a => Pays.within (Pays.seq (1400 * (weight fields + 1)) (itemsW_pays inner)
          fun rows _ b => ?_) (by omega) fun _ g => g) (by omega) fun _ g => g
      refine Pays.within (Pays.seq 0 (Pays.foldArray (cap := fun r => 1400 * (weight r + 1))
        fun key row => (propertyW_pays key row).1) fun _ _ _ => Pays.pure trivial (Nat.le_refl _)) ?_ fun _ g => g
      rw [bulk_scale]; omega
    · exact Pays.throw
  · exact Pays.throw

private theorem symbolsW_pays {codes : Std.TreeMap String Nat} (few : codes.size ≤ 4096) (ranged : Ranged codes)
    (ts : List String) : Pays (symbolsW codes ts) (14600 * (weight ts + 1)) (fun _ => True) (fun _ => 0) := by
  unfold symbolsW
  refine Pays.within (Pays.seq (14500 * weight ts) (statementsW_pays ts) fun rows _ a => ?_) (by omega)
    fun _ g => g
  refine Pays.within (Pays.seq 0 (Pays.rounds (fun r => 14500 * (weight r + 1))
    (keep := fun r => Coded r.entries ∧ Named r) ⟨fun n has => by simp at has,List.nodup_nil,nofun⟩
    fun row r keep => ?_) fun _ _ _ => ?_) ?_ fun _ g => g
  · refine Pays.charge (m := 14480 * (weight row + 1)) ?_ (by omega)
    exact Pays.within (Pays.seq 0 (namingW_pays row (symbolW_pays few ranged keep.1 keep.2 row) (Nat.le_refl _))
      fun t _ k => Pays.pure ⟨_,rfl,k⟩ (Nat.le_refl _)) (by omega) fun _ g => g
  · exact Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure trivial (Nat.le_refl _)
  · rw [bulk_scale]; omega

-- What the loop over the sections keeps.
private def Section (n : Nat) (x : Option (Std.TreeMap String Nat) × Option (List String) × Bool × Bool) : Prop :=
  (∀ t, x.1 = some t → t.size ≤ 4096 ∧ Ranged t) ∧ ∀ ts, x.2.1 = some ts → weight ts ≤ n

/-- The charge is linear in the bytes of the input, whatever they are and whether the result is a keymap or an
error. -/
theorem decodeW_cost (lim : Limits) (b : ByteArray) : (decodeW lim b).cost ≤ 115000 * b.size + 16000 := by
  suffices Pays (decodeW lim b) (115000 * b.size + 16000) (fun _ => True) (fun _ => 0) from this.1
  unfold decodeW
  refine Pays.charge (m := 115000 * b.size + 15900) ?_ (by omega)
  refine Pays.within (Pays.seq (115000 * b.size + 15800) (good := fun _ => True) (Pays.of (Nat.le_refl _)
    fun _ _ => trivial) fun _ _ _ => ?_) (by change 1 + _ ≤ _; omega) fun _ g => g
  refine Pays.ite (fun _ => Pays.fail) fun _ => ?_
  refine Pays.within (Pays.seq (114900 * b.size + 15700) (good := fun x => x.1.size ≤ b.size)
    (Pays.of (Nat.le_refl _) fun x ok => ?_) fun x _ fits => ?_) (by change b.size + 1 + _ ≤ _; omega) fun _ g => g
  · change (Bytes.Reader.ofBytes b "XKB").bytesN (b.size - 1) = .ok x at ok
    unfold Bytes.Reader.bytesN Bytes.Reader.take at ok
    split at ok <;> cases ok
    simp only [Bytes.Reader.ofBytes,ByteArray.size_extract]; omega
  obtain ⟨data,r⟩ := x
  refine Pays.within (Pays.seq (114900 * b.size + 15600) (good := fun _ => True) (Pays.of (Nat.le_refl _)
    fun _ _ => trivial) fun x _ _ => ?_) (by change 1 + _ ≤ _; omega) fun _ g => g
  refine Pays.ite (fun _ => Pays.fail) fun _ => ?_
  dsimp only at fits ⊢
  refine Pays.charge (m := 114800 * b.size + 15500) ?_ (by omega)
  split
  case h_2 => exact Pays.throw
  rename_i text valid
  have long : text.utf8ByteSize = data.size := by
    unfold String.fromUTF8? at valid
    split at valid <;> cases valid
    rfl
  refine Pays.within (Pays.seq (114700 * b.size + 15500) (tokenizeW_pays text) fun ts _ few => ?_) (by omega)
    fun _ g => g
  refine Pays.within (Pays.seq (114600 * b.size + 15400) (statementsW_pays ts) fun tops _ all => ?_) (by omega)
    fun _ g => g
  obtain ⟨tops⟩ := tops
  match tops with
  | [] | _::_::_ => exact Pays.throw
  | [top] =>
  have one : weight top + 1 ≤ weight ts := by simpa [bulk] using all
  change Pays (match top with
    | "xkb_keymap" :: rest => (_ : Count XkbKeymap)
    | _ => _) _ _ _
  split
  case h_2 => exact Pays.throw
  rename_i rest _
  rw [weight_cons] at one
  refine Pays.within (Pays.seq (114500 * b.size + 15300) (bodyW_pays rest) fun inner _ a => ?_) (by omega)
    fun _ g => g
  refine Pays.within (Pays.seq (114400 * b.size + 15200) (statementsW_pays inner) fun parts _ c => ?_) (by omega)
    fun _ g => g
  have inside {part : List String} (is : part ∈ parts.toList) : weight part ≤ bulk parts.toList := by
    exact bulk_member is
  refine Pays.within (Pays.seq (30000 * b.size + 15000) (Pays.roundsOf (fun r => 42100 * (weight r + 1))
    (keep := Section (weight ts)) ⟨nofun,nofun⟩ fun part is x keep => ?_) fun x _ keep => ?_) ?_ fun _ g => g
  · have is := inside is
    refine Pays.charge (m := 42060 * (weight part + 1)) ?_ (by omega)
    split
    case h_2 => exact Pays.fail
    rename_i kind fields _
    rw [weight_cons] at is ⊢
    refine Pays.within (Pays.seq (42000 * (weight fields + 1)) (bodyW_pays fields) fun contents _ d => ?_)
      (by omega) fun _ g => g
    split
    · refine Pays.ite (fun _ => Pays.fail) fun _ => ?_
      refine Pays.within (Pays.seq 0 (good := fun t => t.size ≤ 4096 ∧ Ranged t)
        (Pays.of (keycodesW_pays contents).1 fun t ok => ?_) fun t _ g => ?_) (by omega) fun _ g => g
      · exact ⟨((keycodesW_pays contents).2 t ok).1,keycodes_ranged ((keycodesW_result _).symm.trans ok)⟩
      · exact Pays.pure ⟨_,rfl,fun _ e => by cases e; exact g,keep.2⟩ (Nat.le_refl _)
    · refine Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure ⟨_,rfl,keep.1,fun _ e => ?_⟩ (Nat.zero_le _)
      cases e
      omega
    · exact Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure ⟨_,rfl,keep⟩ (Nat.zero_le _)
    · exact Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure ⟨_,rfl,keep⟩ (Nat.zero_le _)
    · exact Pays.ite (fun _ => Pays.fail) fun _ => Pays.pure ⟨_,rfl,keep⟩ (Nat.zero_le _)
    · exact Pays.fail
  · obtain ⟨codes,syms,_,_⟩ := x
    cases codes with
    | none => exact Pays.throw
    | some table =>
    cases syms with
    | none => exact Pays.throw
    | some keys =>
    have g := keep.1 table rfl
    have := keep.2 keys rfl
    exact Pays.within (symbolsW_pays g.1 g.2 keys) (by omega) fun _ g => g
  · rw [bulk_scale]; omega

/-- More than the limits allow is refused before the input is read, at a fixed charge. -/
theorem decodeW_large {lim : Limits} {b : ByteArray} (large : b.size > min lim.displayReply 262144) :
    (decodeW lim b).cost ≤ 9 := by
  unfold decodeW
  rcases show ¬ b.size ≤ lim.displayReply ∨ b.size > 262144 by omega with over | over
  · have no : ∃ e, lim.check .displayReply b.size = .error e := by
      cases h : lim.check .displayReply b.size with
      | error e => exact ⟨e,rfl⟩
      | ok => exact absurd ((Limits.check_eq_ok_iff ..).mp h) over
    obtain ⟨e,no⟩ := no
    rw [no]; exact Nat.le_refl _
  · refine (Pays.charge (good := fun _ => True) (m := 1) (Pays.seq 0 (good := fun _ => True)
      (Pays.of (Nat.le_refl _) fun _ _ => trivial) fun _ _ _ => ?_) (Nat.le_refl _)).1
    dsimp only
    rw [ite_eq_left over]
    exact Pays.fail

/-- So it is linear in the largest input that the limits allow. -/
theorem decodeW_bound (lim : Limits) (b : ByteArray) :
    (decodeW lim b).cost ≤ 115000 * min b.size (min lim.displayReply 262144) + 16000 := by
  by_cases large : b.size > min lim.displayReply 262144
  · exact Nat.le_trans (decodeW_large large) (by omega)
  · rw [Nat.min_eq_left (Nat.le_of_not_lt large)]; exact decodeW_cost lim b

end Work

/-- A keymap that was read has no more keys than there are codes. -/
theorem decode_size {lim : Limits} {b : ByteArray} {map : XkbKeymap} (ok : decode lim b = .ok map) :
    map.size ≤ 4096 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ranged,read⟩ := decode_parts ok
  exact Work.small_table map.entries fun n has => (symbols_coded ranged read n has).2

/-- It has at most eight levels for each key. -/
theorem decode_cells {lim : Limits} {b : ByteArray} {map : XkbKeymap} (ok : decode lim b = .ok map) :
    map.cells ≤ 32768 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := decode_parts ok
  have each := sum_cap (l := map.entries.toList) (fun e => e.2.levels.size) 8 fun e mem =>
    symbols_narrow read e.1 e.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem)
  have few : map.entries.toList.length ≤ 4096 := by rw [Std.TreeMap.length_toList]; exact decode_size ok
  unfold cells
  omega

end XkbKeymap
end LeanGtk.Wayland
