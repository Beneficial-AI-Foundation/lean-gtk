import LeanGtk.App.LoginRelation

/-! # Two editors of a secret stay alike (Plan.md §4.9 X-6, §4.6 H-10, review/PLAN.md §4b.edit)

`TextInput.Alike` says that two editors of a secret show the same: the number of characters, the caret, the
selection, and all this for every step of the undo history. This file takes everything that the router can do to such an
editor and shows that both editors take it or both refuse it, that they are alike afterwards, and that
the program gets equally many messages. `Twin` is that conclusion for one edit.

The lemmas about single commands are in `Event/SecretShape.lean`. No running code uses this module.
-/

namespace LeanGtk.Route

variable {μ α : Type} {lim : Limits}

/-- Two edits `r` of the editor `a` and `q` of the editor `b` that nobody can tell apart. -/
structure Twin (a b : TextInput lim) (act act' : TextInput.Act) (r q : Result (TextInput lim)) : Prop where
  /-- The router knows what kind of edit it is before it looks at the text. -/
  kind : act = act'
  /-- Both are refused with the same error, or both are taken and the editors are alike. -/
  result : TextInput.Agree (a.guarded act r) (b.guarded act' q)
  /-- If the program does not hear of every edit of this kind, the text stays in both. -/
  quiet : a.tells act = false → (∀ n, r = .ok n → n.buffer.text = a.buffer.text) ∧
    ∀ n, q = .ok n → n.buffer.text = b.buffer.text

variable {a b : TextInput lim}

private theorem tells_change (hidden : a.secret = true) {act : TextInput.Act} (kind : act = .insert ∨ act = .rewrite) :
    a.tells act = true := by
  rcases kind with rfl | rfl <;> simp [TextInput.tells,hidden]

private theorem Twin.loud (hidden : a.secret = true) {act : TextInput.Act} (kind : act = .insert ∨ act = .rewrite)
    {r q : Result (TextInput lim)} (same : TextInput.Agree (a.guarded act r) (b.guarded act q)) : Twin a b act act r q :=
  ⟨rfl,same,fun no => by rw [tells_change hidden kind] at no; cases no⟩

-- The caret alone.
private theorem Twin.caret {c d : Edit} {x y : TextBuffer lim} (left : a.buffer.apply c = .ok x)
    (right : b.buffer.apply d = .ok y) (text : x.text = a.buffer.text) (text' : y.text = b.buffer.text)
    (same : TextInput.Agree (a.guarded .move (a.edit c)) (b.guarded .move (b.edit d))) :
    Twin a b .move .move (a.edit c) (b.edit d) := by
  have keep {u n : TextInput lim} {e : Edit} {z : TextBuffer lim} (ok : u.buffer.apply e = .ok z)
      (text : z.text = u.buffer.text) (h : u.edit e = .ok n) : n.buffer.text = u.buffer.text := by
    unfold TextInput.edit EditHistory.apply at h
    rw [show u.history.current.apply e = .ok z from ok] at h
    cases h
    have : (u.history.record z).current = z := by unfold EditHistory.record; split <;> rfl
    rw [TextInput.buffer,this,text]
  exact ⟨rfl,same,fun _ => ⟨fun _ h => keep left text h,fun _ h => keep right text' h⟩⟩

private theorem Twin.stay (same : TextInput.Alike a b) : Twin a b .move .move (.ok a) (.ok b) :=
  ⟨rfl,by simpa [TextInput.guarded,same.left,same.right,TextInput.Agree] using same,
    fun _ => ⟨fun _ h => by cases h; rfl,fun _ h => by cases h; rfl⟩⟩

private theorem Twin.cancel (same : TextInput.Alike a b) : Twin a b .move .move (.ok a.cancel) (.ok b.cancel) :=
  ⟨rfl,by simpa [TextInput.guarded,same.left,same.right,TextInput.Agree] using same.cancel,
    fun _ => ⟨fun _ h => by cases h; rfl,fun _ h => by cases h; rfl⟩⟩

private theorem Twin.select (same : TextInput.Alike a b) (anchor caret : Nat) :
    Twin a b .move .move (a.edit (.select anchor caret)) (b.edit (.select anchor caret)) :=
  .caret rfl rfl rfl rfl (same.select anchor caret)

private theorem Twin.move (same : TextInput.Alike a b) (direction : EditDirection) (extend : Bool) :
    Twin a b .move .move (a.edit (.move .cluster direction extend)) (b.edit (.move .cluster direction extend)) :=
  .caret (a.buffer.apply_cluster ..) (b.buffer.apply_cluster ..) rfl rfl (same.move direction extend)

/-- **One text event.** -/
theorem TextAlike.twin (same : TextInput.Alike a b) {x y : TextEvent} (h : TextAlike a b x y) :
    Twin a b x.act y.act (a.step x) (b.step y) := by
  cases h with
  | commit shape => exact .loud same.left (.inl rfl) (same.insert _ _ shape)
  | preedit i j taken =>
    refine ⟨rfl,same.preedit _ _ i j taken,fun _ => ⟨fun n h => ?_,fun n h => ?_⟩⟩ <;>
      (unfold TextInput.step at h; dsimp only at h; split at h <;> cases h; rfl)
  | cancel => exact .cancel same
  | replace s t s' t' =>
    have still (u : TextInput lim) (hidden : u.secret = true) (s t : String) : u.step (.replace s t) = .ok u := by
      simp [TextInput.step,hidden]
    rw [still a same.left,still b same.right]
    exact .stay same

-- A dead-key step changes the text at most once.
private theorem step_once (ed : Editor lim) (k : KeyEvent) (u : TextInput lim) :
    (texts (ed.composition k) = [] ∧ (ed.composition k).apply u = .ok u ∧
      TextInput.batchAct (ed.composition k).events = .move) ∨
    ∃ e, texts (ed.composition k) = [e] ∧ (ed.composition k).apply u = u.step e ∧
      TextInput.batchAct (ed.composition k).events = e.act := by
  have key (u : TextInput lim) : u.handle ⟨.key k,false⟩ = .ok u := rfl
  have emitted (d : Compose.Decision) :
      (texts (d.emit k fun _ => none) = [] ∧ (d.emit k fun _ => none).apply u = .ok u ∧
        TextInput.batchAct (d.emit k fun _ => none).events = .move) ∨
      ∃ e, texts (d.emit k fun _ => none) = [e] ∧ (d.emit k fun _ => none).apply u = u.step e ∧
        TextInput.batchAct (d.emit k fun _ => none).events = e.act := by
    cases d with
    | pass interrupt =>
      cases interrupt with
      | false => exact .inl ⟨rfl,rfl,rfl⟩
      | true => exact .inr ⟨.cancel,rfl,rfl,rfl⟩
    | hold => exact .inl ⟨rfl,rfl,rfl⟩
    | beginEdit =>
      refine .inr ⟨.preedit "" 0,rfl,?_,rfl⟩
      simp only [Compose.Batch.apply,Compose.Decision.emit,List.foldlM_cons,List.foldlM_nil,key,bind,Except.bind]
      cases h : u.step (.preedit "" 0) <;> simp [TextInput.handle,h,pure,Except.pure]
    | commit value =>
      refine .inr ⟨.commit value,rfl,?_,rfl⟩
      simp only [Compose.Batch.apply,Compose.Decision.emit,List.foldlM_cons,List.foldlM_nil,key,bind,Except.bind]
      cases h : u.step (.commit value) <;> simp [TextInput.handle,h,pure,Except.pure]
    | cancel => exact .inr ⟨.cancel,rfl,rfl,rfl⟩
  unfold Editor.composition
  split
  · exact .inl ⟨rfl,rfl,rfl⟩
  · split
    · exact .inl ⟨rfl,rfl,rfl⟩
    · exact emitted _
  · split
    · exact .inl ⟨rfl,rfl,rfl⟩
    · exact emitted _

/-- **One key of a dead-key sequence.** -/
theorem StepAlike.twin {c d : Editor lim} (same : TextInput.Alike c.input d.input) {k l : KeyEvent}
    (h : StepAlike c.input d.input (c.composition k) (d.composition l)) :
    Twin c.input d.input (TextInput.batchAct (c.composition k).events) (TextInput.batchAct (d.composition l).events)
      ((c.composition k).apply c.input) ((d.composition l).apply d.input) := by
  obtain ⟨long,each⟩ := h.texts
  rcases step_once c k c.input with ⟨t,r,act⟩ | ⟨e,t,r,act⟩ <;>
    rcases step_once d l d.input with ⟨t',r',act'⟩ | ⟨e',t',r',act'⟩ <;>
    rw [t,t'] at long each <;> simp only [List.length_nil,List.length_cons,Nat.zero_add,Nat.reduceEqDiff] at long
  · rw [r,r',act,act']; exact .stay same
  · rw [r,r',act,act']; exact (each 0 e e' rfl rfl).twin same

/-- **One key that is no part of such a sequence.** Both editors leave the key to others, or both take it. -/
theorem key_twin (same : TextInput.Alike a b) (k l : KeyEvent)
    (keys : k = l ∨ k.down = l.down ∧ types k = true ∧ types l = true)
    (backward : k.logical = .backspace → k.modifiers.alt = false → a.composition = none →
      Shape.delete a.buffer .deleteBackward = Shape.delete b.buffer .deleteBackward)
    (forward : k.logical = .delete → k.modifiers.alt = false → a.composition = none →
      Shape.delete a.buffer .deleteForward = Shape.delete b.buffer .deleteForward) :
    Option.Rel (Twin a b (keyAct a k) (keyAct b l)) (editKey a k) (editKey b l) := by
  have caret : a.buffer.caret = b.buffer.caret := congrArg Shape.caret same.shape
  have anchor : a.buffer.anchor = b.buffer.anchor := congrArg Shape.anchor same.shape
  have count : a.buffer.length = b.buffer.length := congrArg Shape.count same.shape
  have open' := same.composing
  rcases keys with rfl | ⟨down,left,right⟩
  · by_cases off : (!k.down || k.modifiers.alt) = true
    · simp only [editKey,off,↓reduceIte]; exact .none
    rw [Bool.not_eq_true] at off
    have alt : k.modifiers.alt = false := (Bool.or_eq_false_iff.mp off).2
    by_cases on : a.composition.isSome = true
    · have on' := open' ▸ on
      simp only [editKey,keyAct,off,on,on',↓reduceIte,Bool.false_eq_true]
      split
      · exact Option.Rel.some (Twin.cancel same)
      · exact Option.Rel.some (Twin.stay same)
    have on' := open' ▸ on
    have closed : a.composition = none := by simpa using on
    simp only [editKey,keyAct,off,on,on',↓reduceIte,same.left,same.right,Bool.and_true,anchor,count,Bool.false_eq_true]
    cases l : k.logical with
    | character c =>
      dsimp only
      by_cases command : (!(k.modifiers.control || k.modifiers.meta)) = true
      · simp only [command,↓reduceIte]; exact .none
      by_cases all : (c.toLower == 'a') = true
      · simp only [command,all,↓reduceIte]
        exact .some (.caret rfl rfl rfl rfl same.selectAll)
      have undo := same.undo
      have redo := same.redo
      rw [same.left,same.right] at undo redo
      by_cases z : (c.toLower == 'z') = true
      · simp only [command,all,z,↓reduceIte,Bool.false_eq_true]
        refine .some (.loud same.left (.inr rfl) ?_)
        split
        · exact redo
        · exact undo
      by_cases y : (c.toLower == 'y') = true
      · simp only [command,all,z,y,↓reduceIte,Bool.false_eq_true]
        exact .some (.loud same.left (.inr rfl) redo)
      · simp only [command,all,z,y,↓reduceIte,Bool.false_eq_true]; exact .none
    | backspace => exact .some (.loud same.left (.inr rfl) (same.delete _ (.inl rfl) (backward l alt closed)))
    | delete => exact .some (.loud same.left (.inr rfl) (same.delete _ (.inr rfl) (forward l alt closed)))
    | left =>
      dsimp only
      split
      · exact .some (.select same _ _)
      · exact .some (.move same _ _)
    | right =>
      dsimp only
      split
      · exact .some (.select same _ _)
      · exact .some (.move same _ _)
    | up => exact .some (.select same _ _)
    | down => exact .some (.select same _ _)
    | home => exact .some (.select same _ _)
    | «end» => exact .some (.select same _ _)
    | _ => exact .none
  · -- A key that types is for the text event after it. Only an open composition takes it, and leaves it.
    have typed (u : TextInput lim) (k : KeyEvent) (h : types k = true) :
        editKey u k = if k.down && u.composition.isSome then some (.ok u) else none := by
      simp only [types,Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨⟨⟨control,alt⟩,super⟩,kind⟩ := h
      unfold editKey
      simp only [control,alt,super,Bool.or_false,Bool.not_false]
      cases k.down <;> cases u.composition <;> simp
      · cases l : k.logical <;> simp [l] at kind ⊢
      · intro e; rw [e] at kind; cases kind
    rw [typed a k left,typed b l right,down,← open']
    split
    · rename_i on
      have on : a.composition.isSome = true := by simp only [Bool.and_eq_true] at on; exact on.2
      refine .some ?_
      simp only [keyAct,on,← open',↓reduceIte]
      exact .stay same
    · exact .none

/-- **The answer to a paste.** -/
theorem paste_twin (same : TextInput.Alike a b) (x y : String)
    (shape : Shape.insert a.buffer (Field.singleLine x) = Shape.insert b.buffer (Field.singleLine y)) :
    Twin a b .insert .insert (TextField.insert a x) (TextField.insert b y) :=
  .loud same.left (.inl rfl) (same.insert _ _ shape)

private theorem tells_same (same : TextInput.Alike a b) (act : TextInput.Act) : a.tells act = b.tells act := by
  simp only [TextInput.tells,same.left,same.right]

/-- **What the router makes of twins.** The same errors, alike editors, and a message for the program in both or in
neither. A message is the new text for the field, `u` in one run and `v` in the other. -/
theorem changed_twin (cfg : Config μ lim α) {s t : State μ lim α} {c d : Editor lim} {u v : HitTarget μ lim}
    (left : s.editor = some c) (right : t.editor = some d) (view : focused s = some u) (view' : focused t = some v)
    (hidden : c.input.secret = true) (same : c.Alike d)
    {act act' : TextInput.Act} {r q : Result (TextInput lim)} (twin : Twin c.input d.input act act' r q) :
    let out := changed cfg s act r
    let out' := changed cfg t act' q
    out.errors = out'.errors ∧ Option.Rel Editor.Alike out.state.editor out'.state.editor ∧
      (out.emissions = [] ∧ out'.emissions = [] ∨ ∃ x y,
        out.emissions = EventDispatch.emissions (EventDispatch.run u (.changed x) cfg.handler) ∧
        out'.emissions = EventDispatch.emissions (EventDispatch.run v (.changed y) cfg.handler)) := by
  obtain ⟨kind,result,quiet⟩ := twin
  subst kind
  obtain ⟨alike,idle⟩ := same.secret hidden
  dsimp only
  unfold changed
  rw [left,right,view,view']
  simp only [Option.elim_some]
  cases x : c.input.guarded act r with
  | error e =>
    cases y : d.input.guarded act q with
    | error f =>
      rw [x,y] at result
      cases (show e = f from result)
      exact ⟨rfl,by dsimp only; rw [left,right]; exact .some same,.inl ⟨rfl,rfl⟩⟩
    | ok n => rw [x,y] at result; exact result.elim
  | ok m =>
    cases y : d.input.guarded act q with
    | error f => rw [x,y] at result; exact result.elim
    | ok n =>
      rw [x,y] at result
      have next : TextInput.Alike m n := result
      refine ⟨rfl,.some ⟨same.owner,next.left.trans next.right.symm,same.stale,fun no => ?_,fun _ => ⟨next,idle⟩⟩,?_⟩
      · rw [show m.secret = true from next.left] at no; cases no
      · dsimp only
        rw [← tells_same alike act]
        cases loud : c.input.tells act with
        | true =>
          simp only [Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte]
          exact .inr ⟨_,_,rfl,rfl⟩
        | false =>
          have p := (quiet loud).1 m (c.input.guarded_ok m act r x)
          have p' := (quiet loud).2 n (d.input.guarded_ok n act q y)
          simp only [p,p',beq_self_eq_true,Bool.not_false,Bool.and_true,↓reduceIte]
          exact .inl ⟨trivial,trivial⟩

/-- The same for the two states: they differ from the old ones in the editors alone, and each new editor has the result of
its edit. What the program hears is the text of the new editor. -/
theorem changed_pair (cfg : Config μ lim α) {s t : State μ lim α} {c d : Editor lim} {u v : HitTarget μ lim}
    (left : s.editor = some c) (right : t.editor = some d) (view : focused s = some u) (view' : focused t = some v)
    (hidden : c.input.secret = true) (same : c.Alike d)
    {act act' : TextInput.Act} {r q : Result (TextInput lim)} (twin : Twin c.input d.input act act' r q) :
    (∃ e, changed cfg s act r = {state := s,errors := [e]} ∧ changed cfg t act' q = {state := t,errors := [e]}) ∨
      ∃ m n, r = .ok m ∧ q = .ok n ∧ Editor.Alike {c with input := m} {d with input := n} ∧ ∃ silent : Bool,
        changed cfg s act r = {state := {s with editor := some {c with input := m}},emissions := if silent then [] else
          EventDispatch.emissions (EventDispatch.run u (.changed m.buffer.text) cfg.handler)} ∧
        changed cfg t act' q = {state := {t with editor := some {d with input := n}},emissions := if silent then [] else
          EventDispatch.emissions (EventDispatch.run v (.changed n.buffer.text) cfg.handler)} := by
  obtain ⟨kind,result,quiet⟩ := twin
  subst kind
  obtain ⟨alike,idle⟩ := same.secret hidden
  unfold changed
  rw [left,right,view,view']
  simp only [Option.elim_some]
  cases x : c.input.guarded act r with
  | error e =>
    cases y : d.input.guarded act q with
    | error f =>
      rw [x,y] at result
      cases (show e = f from result)
      exact .inl ⟨e,rfl,rfl⟩
    | ok n => rw [x,y] at result; exact result.elim
  | ok m =>
    cases y : d.input.guarded act q with
    | error f => rw [x,y] at result; exact result.elim
    | ok n =>
      rw [x,y] at result
      have next : TextInput.Alike m n := result
      have ok := c.input.guarded_ok m act r x
      have ok' := d.input.guarded_ok n act q y
      refine .inr ⟨m,n,ok,ok',⟨same.owner,next.left.trans next.right.symm,same.stale,fun no => ?_,fun _ => ⟨next,idle⟩⟩,
        !c.input.tells act,?_,?_⟩
      · rw [show m.secret = true from next.left] at no; cases no
      · cases loud : c.input.tells act with
        | true => simp [loud]
        | false => simp [loud,(quiet loud).1 m ok]
      · dsimp only
        rw [← tells_same alike act]
        cases loud : c.input.tells act with
        | true => simp
        | false => simp [(quiet loud).2 n ok']

/-- The end of a dead-key sequence, as each other key of the field brings it. -/
theorem Editor.Alike.endLocal {c d : Editor lim} (same : c.Alike d) : c.endLocal.Alike d.endLocal := by
  cases hidden : c.input.secret with
  | false => rw [same.plain hidden]; exact .refl _
  | true =>
    obtain ⟨alike,idle⟩ := same.secret hidden
    unfold Editor.endLocal
    rw [idle]
    split
    · exact same
    · exact ⟨same.owner,same.hidden,same.stale,fun no => (by rw [show c.input.cancel.secret = _ from hidden] at no; cases no),
        fun _ => ⟨alike.cancel,rfl⟩⟩

/-- An edit that both editors were asked for before they gave up a dead-key sequence. -/
theorem Twin.endLocal {c d : Editor lim} {act act' : TextInput.Act} {r q : Result (TextInput lim)}
    (twin : Twin c.input d.input act act' r q) : Twin c.endLocal.input d.endLocal.input act act' r q := by
  have same (e : Editor lim) : e.endLocal.input.secret = e.input.secret ∧ e.endLocal.input.buffer = e.input.buffer := by
    unfold Editor.endLocal
    split <;> exact ⟨rfl,rfl⟩
  refine ⟨twin.kind,?_,?_⟩
  · simpa only [TextInput.guarded,(same c).1,(same d).1] using twin.result
  · simpa only [TextInput.tells,(same c).1,(same c).2,(same d).2] using twin.quiet

private theorem paste_guarded (c : Editor lim) (hidden : c.input.secret = true) (x : String) :
    (FieldText.line c).guarded (do lim.check .clipboard x.utf8ByteSize; (FieldText.line c).paste x) =
      if x.utf8ByteSize ≤ lim.clipboard then
        (c.input.guarded .insert (TextField.insert c.input x)).map fun input => .line {c with input}
      else .error .secretRefused := by
  have secret : (FieldText.line c).secret = true := hidden
  by_cases room : x.utf8ByteSize ≤ lim.clipboard
  · have check : lim.check .clipboard x.utf8ByteSize = .ok () := (Limits.check_eq_ok_iff _ _ _).mpr room
    simp only [room,check,bind,Except.bind,↓reduceIte,FieldText.guarded,secret,FieldText.paste,TextInput.guarded,hidden]
    cases done : TextField.insert c.input x with
    | error e => rfl
    | ok n =>
      have none_left := (TextInput.commit_ok (s := c.input) (text := Field.singleLine x) done).1
      have fits : n.fits = TextInput.short lim n.buffer.clusters := by simp only [TextInput.fits,none_left]
      simp only [Except.map,fits,FieldText.buffer]
      by_cases h : TextInput.short lim n.buffer.clusters = true <;> simp [h]
  · have check : ∃ e, lim.check .clipboard x.utf8ByteSize = .error e := by
      cases h : lim.check .clipboard x.utf8ByteSize with
      | error e => exact ⟨e,rfl⟩
      | ok => exact absurd ((Limits.check_eq_ok_iff _ _ _).mp h) room
    obtain ⟨e,check⟩ := check
    simp only [room,check,bind,Except.bind,↓reduceIte,FieldText.guarded,secret]

/-- **A paste.** Both fields refuse it with the same error, or both take it and the editors are alike. -/
theorem paste_same {c d : Editor lim} (same : c.Alike d) (hidden : c.input.secret = true) {x y : String}
    (size : decide (x.utf8ByteSize ≤ lim.clipboard) = decide (y.utf8ByteSize ≤ lim.clipboard))
    (shape : Shape.insert c.input.buffer (Field.singleLine x) = Shape.insert d.input.buffer (Field.singleLine y)) :
    (∃ e, (FieldText.line c).guarded (do lim.check .clipboard x.utf8ByteSize; (FieldText.line c).paste x) = .error e ∧
      (FieldText.line d).guarded (do lim.check .clipboard y.utf8ByteSize; (FieldText.line d).paste y) = .error e) ∨
    ∃ m n, (FieldText.line c).guarded (do lim.check .clipboard x.utf8ByteSize; (FieldText.line c).paste x) = .ok (.line m) ∧
      (FieldText.line d).guarded (do lim.check .clipboard y.utf8ByteSize; (FieldText.line d).paste y) = .ok (.line n) ∧
      m.Alike n := by
  obtain ⟨alike,idle⟩ := same.secret hidden
  rw [paste_guarded c hidden,paste_guarded d (same.hidden ▸ hidden)]
  have twin := (paste_twin alike x y shape).result
  by_cases room : x.utf8ByteSize ≤ lim.clipboard
  · have room' : y.utf8ByteSize ≤ lim.clipboard := by simpa [room] using size
    simp only [room,room',↓reduceIte]
    cases p : c.input.guarded .insert (TextField.insert c.input x) <;>
      cases q : d.input.guarded .insert (TextField.insert d.input y) <;> rw [p,q] at twin
    · exact .inl ⟨_,rfl,by rw [show _ = _ from twin]; rfl⟩
    · exact twin.elim
    · exact twin.elim
    · rename_i m n
      have next : TextInput.Alike m n := twin
      exact .inr ⟨_,_,rfl,rfl,same.owner,next.left.trans next.right.symm,
        same.stale,fun no => (by rw [show m.secret = true from next.left] at no; cases no),fun _ => ⟨next,idle⟩⟩
  · have room' : ¬ y.utf8ByteSize ≤ lim.clipboard := by simpa [room] using size
    simp only [room,room',↓reduceIte]
    exact .inl ⟨_,rfl,rfl⟩

end LeanGtk.Route
