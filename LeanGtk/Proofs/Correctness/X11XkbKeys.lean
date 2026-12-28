import LeanGtk.Spec.Correctness.X11XkbKeys

/-! # Proofs for the symbols of `XkbGetMap` (Plan.md §4.10 B-1, B-3, B-6) -/

namespace LeanGtk.Proofs
open X11 X11.Wire

/-- `Keymap.select_pair` with the columns of `Keymap.exact_column`, read back by `Keymap.ofXkb_ok`. -/
theorem x11_xkb_keys_all : Spec.x11_xkb_keys_all := by
  intro lo hi map mods m made code state down isRepeat
  obtain ⟨on,exact,-,at_⟩ := Keymap.ofXkb_ok made
  have small := Keymap.layout_lt state
  have next (g l : Nat) (h : l % 2 = 0) : Keymap.columnOf g l + 1 = Keymap.columnOf g (l+1) := by
    unfold Keymap.columnOf; omega
  have column := Keymap.exact_column exact code state
  have chosen := Keymap.select_pair on code state down isRepeat
  dsimp only at column chosen ⊢
  rw [at_ _ _ _ small (by omega),at_ _ _ _ small (by omega)] at column
  rw [chosen,column]
  unfold Spec.xkbAt
  split
  · rw [next _ _ (by omega),at_ _ _ _ small (by omega),at_ _ _ _ small (by omega)]
  · rw [next _ _ (by omega),at_ _ _ _ small (by omega),at_ _ _ _ small (by omega)]

/-- The case of `x11_xkb_keys_all` in which the key has the level. -/
theorem x11_xkb_keys : Spec.x11_xkb_keys := by
  intro lim lo hi r map rest mods m read made code key state down isRepeat found g l hg hl
  obtain ⟨x,wire,symbol⟩ := (XkbMap.replyBody_ok read).2.2.2.symbol found hg hl
  refine ⟨x,wire,fun some void plain => ?_⟩
  have all := x11_xkb_keys_all lo hi map mods m made code state down isRepeat
  have here : Spec.xkbAt map code g l = x := by simp [Spec.xkbAt,symbol]
  dsimp only at all
  rw [all]
  clear all
  change Spec.xkbAt map code (Keymap.layout state).toNat (Spec.xkbLevel m state) = x at here
  change m.keypadLocked state (Spec.xkbAt map code (Keymap.layout state).toNat _) = false at plain
  unfold Spec.xkbLevel at here
  cases third : m.thirdLevel state <;> cases shift : (m.modifiers state).shift <;>
    simp_all

/-- `Reply.read_keySymbols`. -/
theorem x11_xkb_keys_refused : Spec.x11_xkb_keys_refused :=
  fun _ _ _ _ _ _ framed kind => Reply.read_keySymbols framed kind

/-- By the cases of `State.table?`. -/
theorem x11_xkb_keys_table : Spec.x11_xkb_keys_table := by
  intro lim s keys mods
  refine ⟨?_,?_,?_⟩
  · unfold MultiSession.State.table?
    split <;> first | contradiction | rfl
  · intro off map
    unfold MultiSession.State.table? MultiSession.State.coreTable?
    rw [off]
  · intro on map m made
    obtain ⟨ext,on⟩ := Option.isSome_iff_exists.mp on
    simp [MultiSession.State.table?,on,made]

/-- `Client.State.issue_symbols`. -/
theorem x11_xkb_keys_request : Spec.x11_xkb_keys_request :=
  fun _ s ext first last auth tag w ok => s.issue_symbols ext first last auth tag w ok

end LeanGtk.Proofs
