import LeanGtk.Backend.X11.Keymap

/-! # The third level of an X11 keyboard (Plan.md §4.10 B-6, docs/requests-plan-2.md §4.2) -/

namespace LeanGtk.Spec
open X11

/-- PRIMARY SPEC
B-6. A key table made for a connection without XKB reads every key in every
state as the reference `selectCore` does: `Mode_switch` and `ISO_Level3_Shift`
together select columns 2 and 3. -/
def x11_keymap_core : Prop :=
  ∀ first last perKeycode syms perModifier codes (m : Keymap),
    Keymap.create first last perKeycode syms perModifier codes (xkb := false) = some m →
    ∀ code state down isRepeat,
      m.select code state down isRepeat = m.selectCore code state down isRepeat

/-- PRIMARY SPEC
B-6. With XKB on, in the first layout, AltGr reads the pair of columns 4 and 5
when one of them has a symbol and Num Lock does not make the key a number key.
The symbol is the one of column 4. With Shift it is the one of column 5, or of
column 4 if column 5 is empty. If the chosen column holds NoSymbol or
VoidSymbol, there is no event. -/
def x11_keymap_level3 : Prop :=
  ∀ (m : Keymap) code state down isRepeat,
    m.usesXkb = true → Keymap.layout state = 0 → m.thirdLevel state = true →
    (m.symbolAt code 4 ≠ 0 ∨ m.symbolAt code 5 ≠ 0) →
    m.keypadLocked state (m.symbolAt code 5) = false →
    (m.select code state down isRepeat).map Prod.fst =
      let k := if (m.modifiers state).shift = true ∧ m.symbolAt code 5 ≠ 0
        then m.symbolAt code 5 else m.symbolAt code 4
      if k = 0 ∨ k = 0xffffff then none else some k

/-- PRIMARY SPEC
B-6. With XKB on, a key whose pair of the third level is empty gives the same
symbol and the same event with AltGr as without it, in every layout, for a core table
and for one from `XkbGetMap`. The one
condition is that AltGr is not also Alt, Meta or Num Lock in this state: a server
can put two of them on one modifier bit, and the event then reports the other. -/
def x11_keymap_plain : Prop :=
  ∀ (m : Keymap) code state down isRepeat,
    m.usesXkb = true →
    m.symbolAt code (m.thirdPair state) = 0 →
    m.symbolAt code (m.thirdPair state + 1) = 0 →
    m.modifiers (m.withoutThirdLevel state) = m.modifiers state →
    m.select code state down isRepeat =
      m.select code (m.withoutThirdLevel state) down isRepeat

end LeanGtk.Spec
