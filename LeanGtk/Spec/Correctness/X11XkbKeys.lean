import LeanGtk.Backend.X11.Windows

/-! # The symbols of `XkbGetMap` on the X11 connection (Plan.md §4.10 B-1, B-3, B-6)

`docs/requests-plan-2.md` §4.2, row 24.4. That a real server answers as assumed here is tested by
`scripts/x11-keys.sh`, not proved. The types of the keys are not read: the level comes from Shift and
AltGr alone.
-/

namespace LeanGtk.Spec
open X11 X11.Wire

/-- The symbol that the answer has for a key, a layout and a level. It is 0 (NoSymbol) where the key
has none. -/
def xkbAt (map : XkbMap.SymMap) (code : UInt8) (g level : Nat) : UInt32 :=
  (map.symbol code g level).getD 0

/-- The level that Shift and AltGr ask for, 0 to 3. -/
def xkbLevel (m : Keymap) (state : UInt16) : Nat :=
  (if (m.modifiers state).shift then 1 else 0) + (if m.thirdLevel state then 2 else 0)

/-- PRIMARY SPEC
B-6. A key press gives the symbol that the server names for it. The table comes from a decoded answer to
`XkbGetMap`. If the key has the state's layout `g` and the level `l` that Shift and AltGr ask for, the
symbol is the one at `g × width + l` of the key's record. There are two exceptions. The symbol must not
be NoSymbol or VoidSymbol, and Num Lock must not turn the key into a number key: that is so when Num
Lock is on and the second symbol of the pair, at the odd one of the two levels, is a keypad symbol.
`x11_xkb_keys_all` says what happens then. -/
def x11_xkb_keys : Prop :=
  ∀ lim lo hi r map rest mods m, XkbMap.replyBody lim lo hi r = .ok (map,rest) →
    Keymap.ofXkb lo hi map mods = some m →
    ∀ code key state down isRepeat, map.key? code = some key →
      let g := (Keymap.layout state).toNat
      let l := xkbLevel m state
      g < key.layouts → l < key.width.toNat →
      ∃ x, key.syms[g * key.width.toNat + l]? = some x ∧
        (x ≠ 0 → x ≠ 0xffffff →
          m.keypadLocked state (xkbAt map code g (if m.thirdLevel state then 3 else 1)) = false →
          (m.select code state down isRepeat).map Prod.fst = some x)

/-- PRIMARY SPEC
B-6. The symbol of every key in every state, for a table from `XkbGetMap`. AltGr counts only if the key
has a symbol at one of the levels 2 and 3 of the layout, else it is dropped. Then there are two symbols,
`low` and `high`. Shift chooses `high`, and the other way round for a keypad key under Num Lock. If
`high` is NoSymbol, `low` is taken. If the result is NoSymbol or VoidSymbol there is no event. -/
def x11_xkb_keys_all : Prop :=
  ∀ lo hi map mods m, Keymap.ofXkb lo hi map mods = some m →
    ∀ code state down isRepeat,
      let at_ := xkbAt map code (Keymap.layout state).toNat
      let third := m.thirdLevel state = true ∧ (at_ 2 ≠ 0 ∨ at_ 3 ≠ 0)
      let low := if third then at_ 2 else at_ 0
      let high := if third then at_ 3 else at_ 1
      let shift := (m.modifiers state).shift != m.keypadLocked state high
      let k := if shift = true ∧ high ≠ 0 then high else low
      (m.select code state down isRepeat).map Prod.fst =
        if k = 0 ∨ k = 0xffffff then none else some k

/-- PRIMARY SPEC
B-1, B-6. An answer that makes no sense does not end the connection. Every complete reply to
`XkbGetMap` is accepted by the reader of the session, whatever it holds. It is the map that the bounded
decoder finds, or it is marked as refused exactly when that decoder refuses it. -/
def x11_xkb_keys_refused : Prop :=
  ∀ lim lo hi r p next, Packet.read lim r = .ok (p,next) → p.kind = .reply →
    ∃ map, Reply.read lim (.keySymbols lo hi) r = .ok (⟨p.sequence,.keySymbols map⟩,next) ∧
      ∃ w, p.window.skip 8 = .ok ((),w) ∧ match map with
        | .ok m => ∃ t, XkbMap.replyBody lim lo hi w = .ok (m,t)
        | .error n => n = p.size ∧ ∃ e, XkbMap.replyBody lim lo hi w = .error e

/-- PRIMARY SPEC
B-6. Which table a connection uses. Without an answer to `XkbGetMap`, or without XKB, it is the core
table. With both it is the one by layout, whenever that can be made. -/
def x11_xkb_keys_table : Prop :=
  ∀ (lim : Limits) (s : MultiSession.State lim) keys mods,
    let core := Keymap.ofReplies s.client.info.minKeycode s.client.info.maxKeycode keys mods
      s.client.xkb.ready?.isSome
    s.table? keys mods none = core ∧
    (s.client.xkb.ready? = none → ∀ map, s.table? keys mods map = core) ∧
    (s.client.xkb.ready?.isSome = true → ∀ map m,
      Keymap.ofXkb s.client.info.minKeycode s.client.info.maxKeycode map mods = some m →
      s.table? keys mods (some map) = some m)

/-- PRIMARY SPEC
B-3. `XkbGetMap` is sent only while XKB is on, and to the extension that the server named. A client
without XKB cannot send it. The only packet that may go out in its place is a barrier. -/
def x11_xkb_keys_request : Prop :=
  ∀ (lim : Limits) (s : Client.State lim) ext first last auth tag w,
    s.issue (.keySymbols ext first last) auth tag = .ok (some w) →
      w.retry = true ∨ s.xkb.ready? = some ext

end LeanGtk.Spec
