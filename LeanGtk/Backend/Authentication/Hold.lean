import LeanGtk.App.Commands
import LeanGtk.Event.Input
import Std.Data.TreeMap.Lemmas

/-! # Keys around a question of the authentication service (Plan.md §4.6 H-3, §4.7 V-9, §4.11 C-1, C-5)

The desktop shows its password prompt over all windows and takes the keyboard. When the prompt goes away while
the user types, the display server gives the keyboard back, and the rest of the password would go to the program.
`Hold` keeps it away. There is one for all windows of a run of the driver. If a run ends before
it is over, the next one in the same process begins with it (`Hold.start`).

**When it starts.** In the turn in which the runtime hands out the question, so before the service can see it. That is
the same for every question and every end: an answer, a withdrawal, a deadline, a closed window, an agent, polkitd or a
bus that ends, and a question that no service took.

**What it keeps away.** Presses, repeats and text of every kind. They are dropped and nothing of them comes later. A
release passes only if its press did. So no key hangs, and a release does not tell which key was typed for the prompt.

**What it changes** (`shown`). What is not a key passes, but without its modifiers. Shift that is down for a password would
otherwise be seen in each event of the pointer and the wheel. A release that passes has the character of its press and no
modifiers, because the layout gives another character with Shift. The press of the pointer that ends it has none either:
the keys that are down then may be those of the password. From the next event on the modifiers are those of the display server
again. If Shift is still down then, or Caps Lock was changed, the program sees that. It is what the keyboard is like after the
user has come back to the window, and it says nothing about the keys that were typed before.

**When it ends.** Never while a question is open. After that either of these ends it:

* The user presses a button of the pointer in a window of the program.
* A window of the program has the keyboard, and for `Limits.promptQuiet` no key came. The time starts anew with every
  key, with the end of a question and when a window gets the keyboard. So a prompt that stays on the screen after its
  question is over does not use the time up.

The host must call `rest` only when nothing that arrived is left unread. Otherwise a program that is slow, by accident
or not, would let time pass while keys wait.

There is no operation for the program. -/

namespace LeanGtk.Authentication

/-- Which keys the program may get. `Hold.start` is the only way to begin. -/
structure Hold where
  private mk ::
  /-- The questions without an answer, by their effects. -/
  questions : List EffectId := []
  /-- Keys are kept away if this is there. From this time on it has been quiet. -/
  since : Option Instant := none
  /-- There was a question before. Without one everything passes. -/
  armed : Bool := false
  /-- A window of the program has the keyboard. -/
  focused : Bool := false
  /-- The keys whose press the program got, but not their release, with the last press of each. -/
  down : Std.TreeMap UInt32 KeyEvent := ∅
  /-- The last key was dropped, so its text is too. -/
  mute : Bool := false

namespace Hold

/-- Nothing was asked, and no earlier run left anything. -/
def initial : Hold := {}

/-- How a run begins. `held`: an earlier run ended while keys were kept away. Then they are kept away from the start
on, without an open question. Nobody saw what was typed between the two, so the quiet time starts anew. -/
def start (held : Bool) : Hold := if held then {since := some 0,armed := true} else initial

/-- Keys are kept away. -/
def holding (s : Hold) : Bool := s.since.isSome

/-- The quiet time starts anew, never earlier than before. -/
def touch (s : Hold) (now : Instant) : Hold := {s with since := s.since.map (max now)}

/-- These questions leave the runtime. -/
def asked (s : Hold) (ids : List EffectId) (now : Instant) : Hold :=
  if ids.isEmpty then s
  else {s with questions := s.questions ++ ids,since := some (max now (s.since.getD now)),armed := true}

/-- The program is about to hear how this effect ended. -/
def answered (s : Hold) (id : EffectId) (now : Instant) : Hold :=
  if s.questions.contains id then {s with questions := s.questions.erase id}.touch now else s

/-- When the quiet time is over, if no key comes before. -/
def due (lim : Limits) (s : Hold) : Option Instant :=
  if s.questions.isEmpty && s.focused then s.since.map (· + lim.promptQuiet) else none

/-- Nothing that arrived is left unread at this time. -/
def rest (lim : Limits) (s : Hold) (now : Instant) : Hold :=
  if (s.due lim).any (· ≤ now) then {s with since := none} else s

/-- A key, or text of any kind. -/
def typed : RawEvent → Bool
  | .key _ | .text _ => true
  | _ => false

/-- A button of the pointer goes down. -/
def pressed : RawEvent → Bool
  | .pointer p => (p.action matches .down _)
  | _ => false

/-- It names no modifier that is down. -/
def Bare : RawEvent → Prop
  | .key k => k.modifiers = {}
  | .pointer p => p.modifiers = {}
  | .scroll p => p.modifiers = {}
  | _ => True

/-- The event without what the modifiers do to it. Of a key only which one it is, and what happened to it. -/
def plain : RawEvent → RawEvent
  | .key k => .key {physical := k.physical,logical := .other 0,down := k.down,«repeat» := k.repeat}
  | .pointer p => .pointer {p with modifiers := {}}
  | .scroll p => .scroll {p with modifiers := {}}
  | e => e

/-- An event of a window, not one that was made up. The answer says whether the program gets it. -/
def event (lim : Limits) (s : Hold) (now : Instant) (e : RawEvent) : Hold × Bool :=
  match e with
  | .key k =>
    let s := s.touch now
    if k.down then
      let pass := !s.holding && (!k.repeat || !s.armed || s.down.contains k.physical)
      let down := if pass && s.down.size < lim.eventQueue then s.down.insert k.physical k else s.down
      ({s with down,mute := !pass},pass)
    else
      let pass := !s.armed || s.down.contains k.physical
      ({s with down := if pass then s.down.erase k.physical else s.down,mute := !pass},pass)
  | .text _ => let s := s.touch now; (s,!s.holding && !s.mute)
  | .window (.focus true) => ({s with focused := true}.touch now,true)
  | .pointer _ => (if pressed e && s.questions.isEmpty then {s with since := none} else s,true)
  | _ => (if e.resets then {s with focused := false,down := ∅} else s,true)

/-- The rule after this event, if there is one and it is kept away. -/
def withheld (lim : Limits) (s : Hold) (now : Instant) (e : Option RawEvent) : Option Hold :=
  match e with
  | none => none
  | some e => let next := s.event lim now e; if next.2 then none else some next.1

/-- What the program sees of an event that passes. While keys are kept away it says nothing about the modifiers. -/
def shown (s : Hold) (e : RawEvent) : RawEvent :=
  if s.holding then
    match e with
    | .pointer p => .pointer {p with modifiers := {}}
    | .scroll p => .scroll {p with modifiers := {}}
    | .key k =>
      let as := (s.down[k.physical]?).getD {physical := k.physical,logical := .other 0,down := true}
      .key {k with logical := as.logical,composition := as.composition,modifiers := {}}
    | e => e
  else e

/-- Events that always pass, in their order. -/
def events (lim : Limits) (s : Hold) (now : Instant) (es : List RawEvent) : Hold :=
  es.foldl (fun s e => (s.event lim now e).1) s

/-- What the program sees of them. -/
def seen (lim : Limits) (s : Hold) (now : Instant) (es : List RawEvent) : List RawEvent :=
  if s.holding then
    (es.foldl (fun (s,rev) e => ((s.event lim now e).1,s.shown e :: rev)) (s,[])).2.reverse
  else es

/-- All that can happen to it. -/
inductive Input where
  /-- These questions leave the runtime. -/
  | asked (ids : List EffectId) (now : Instant)
  /-- The program is about to hear how this effect ended. -/
  | answered (id : EffectId) (now : Instant)
  /-- Nothing that arrived is left unread. -/
  | rest (now : Instant)
  /-- An event of a window. -/
  | event (now : Instant) (e : RawEvent)

/-- One of these. -/
def step (lim : Limits) (s : Hold) : Input → Hold
  | .asked ids now => s.asked ids now
  | .answered id now => s.answered id now
  | .rest now => s.rest lim now
  | .event now e => (s.event lim now e).1

/-- Several, in this order. -/
def run (lim : Limits) (s : Hold) (xs : List Input) : Hold := xs.foldl (step lim) s

/-- Events are inputs. -/
theorem events_run (lim : Limits) (s : Hold) (now : Instant) (es : List RawEvent) :
    s.events lim now es = s.run lim (es.map (.event now)) := by
  unfold events run
  rw [List.foldl_map]
  rfl

/-- The time from which the quiet time starts anew at the earliest, because of this input in this state. -/
def wakes (s : Hold) : Input → Option Instant
  | .asked ids now => if ids.isEmpty then none else some now
  | .answered id now => if s.questions.contains id then some now else none
  | .rest _ => none
  | .event now e => if typed e || e == .window (.focus true) then some now else none

/-- The press of this key was the last that the program got of it, and the window kept the keyboard. -/
def Got (held : Bool) (lim : Limits) (code : UInt32) (xs : List Input) : Prop :=
  ∃ pre now k post, xs = pre ++ .event now (.key k) :: post ∧ k.down = true ∧ k.physical = code ∧
    (((start held).run lim pre).event lim now (.key k)).2 = true ∧
    ∀ now e, .event now e ∈ post → e.resets = false ∧ ∀ k, e = .key k → k.physical = code → k.down = true

/-! ## What follows -/

/-- A question keeps keys away. -/
theorem asked_holds {s : Hold} {ids : List EffectId} {now : Instant} (some_ : ids ≠ []) :
    (s.asked ids now).holding = true := by
  unfold asked holding
  rw [ite_eq_right (by simpa using some_)]
  rfl

private theorem touch_holding (s : Hold) (now : Instant) : (s.touch now).holding = s.holding := by
  simp [touch,holding]

/-- At the start no window has the keyboard, so waiting ends nothing. -/
theorem rest_start (lim : Limits) (held : Bool) (now : Instant) : (start held).rest lim now = start held := by
  cases held <;> rfl

/-- Without a question before it nothing is changed. -/
theorem shown_free {s : Hold} (h : s.holding = false) (e : RawEvent) : s.shown e = e := by simp [shown,h]

/-- What is changed leaves the event of its kind. -/
theorem shown_typed (s : Hold) (e : RawEvent) : typed (s.shown e) = typed e := by
  unfold shown
  split
  · cases e <;> rfl
  · rfl

/-- No modifier is seen while keys are kept away. -/
theorem shown_bare {s : Hold} (h : s.holding = true) (e : RawEvent) : Bare (s.shown e) := by
  unfold shown
  rw [ite_eq_left h]
  cases e <;> first | rfl | trivial

/-- Nor anything else that a modifier does. -/
theorem shown_plain {s : Hold} (h : s.holding = true) {e f : RawEvent} (same : plain e = plain f) :
    s.shown e = s.shown f := by
  unfold shown
  rw [ite_eq_left h,ite_eq_left h]
  cases e <;> cases f <;> simp_all [plain]

/-- Only an event of the pointer becomes one. -/
theorem pointer_shown {s : Hold} {e : RawEvent} {p : PointerEvent} (h : s.shown e = .pointer p) : ∃ q, e = .pointer q := by
  unfold shown at h
  split at h
  · cases e <;> first | exact ⟨_,rfl⟩ | cases h
  · exact ⟨p,h⟩

/-- `Hold` does the same with an event and with what the program sees of it. -/
theorem event_shown (lim : Limits) (s : Hold) (now : Instant) (e : RawEvent) :
    (s.event lim now (s.shown e)).2 = (s.event lim now e).2 := by
  unfold shown
  split
  · cases e with
    | key k => simp only [event]; split <;> rfl
    | _ => rfl
  · rfl

/-- An event cannot begin to keep keys away. -/
theorem event_free {lim : Limits} {s : Hold} (h : s.holding = false) (now : Instant) (e : RawEvent) :
    (s.event lim now e).1.holding = false := by
  cases e with
  | key k => simp only [event]; split <;> exact (touch_holding ..).trans h
  | text x => exact (touch_holding ..).trans h
  | pointer p => simp only [event]; split <;> first | rfl | exact h
  | window w => cases w with
    | focus on => cases on <;> first | exact h | exact (touch_holding ..).trans h
    | _ => simp only [event]; split <;> exact h
  | _ => exact h

private theorem seen_fold (lim : Limits) (now : Instant) (es : List RawEvent) (s : Hold) (rev : List RawEvent) :
    (es.foldl (fun (s,rev) e => ((Hold.event lim s now e).1,s.shown e :: rev)) (s,rev)).2 =
      (es.foldl (fun (s,rev) e => ((Hold.event lim s now e).1,s.shown e :: rev)) (s,[])).2 ++ rev := by
  induction es generalizing s rev with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons,List.foldl_cons,ih,ih _ [s.shown e]]; simp

@[simp] theorem seen_nil (lim : Limits) (s : Hold) (now : Instant) : s.seen lim now [] = [] := by
  unfold seen; split <;> rfl

/-- One event after the other. -/
theorem seen_cons (lim : Limits) (s : Hold) (now : Instant) (e : RawEvent) (es : List RawEvent) :
    s.seen lim now (e :: es) = s.shown e :: (s.event lim now e).1.seen lim now es := by
  have free : ∀ (es : List RawEvent) (s : Hold), s.holding = false →
      (es.foldl (fun (s,rev) e => ((Hold.event lim s now e).1,s.shown e :: rev)) (s,[])).2.reverse = es := by
    intro es
    induction es with
    | nil => exact fun _ _ => rfl
    | cons e es ih =>
      intro s h
      rw [List.foldl_cons,seen_fold,List.reverse_append,ih _ (event_free h now e),shown_free h]
      rfl
  by_cases h : s.holding = true
  · rw [seen,ite_eq_left h,List.foldl_cons,seen_fold,List.reverse_append]
    refine congrArg (s.shown e :: ·) ?_
    unfold seen
    split
    · rfl
    · exact free es _ (Bool.eq_false_iff.mpr ‹_›)
  · have h := Bool.eq_false_iff.mpr h
    rw [seen,ite_eq_right (by simp [h]),seen,ite_eq_right (by simp [event_free h now e]),shown_free h]

/-- Each event that the program sees is one that came, changed as `shown` says. -/
theorem mem_seen {lim : Limits} {now : Instant} {e : RawEvent} : ∀ {es : List RawEvent} {s : Hold},
    e ∈ s.seen lim now es → ∃ (t : Hold) (o : RawEvent), o ∈ es ∧ e = t.shown o := by
  intro es
  induction es with
  | nil => intro s h; simp at h
  | cons o es ih =>
    intro s h
    rw [seen_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨s,o,.head _,rfl⟩
    · obtain ⟨t,o,mem,eq⟩ := ih h
      exact ⟨t,o,.tail _ mem,eq⟩

/-- In the middle of a list each event is shown as `Hold` is at that moment. -/
theorem seen_append (lim : Limits) (now : Instant) (more : List RawEvent) : ∀ (es : List RawEvent) (s : Hold),
    s.seen lim now (es ++ more) = s.seen lim now es ++ (s.events lim now es).seen lim now more := by
  intro es
  induction es with
  | nil => intro s; rw [seen_nil]; rfl
  | cons e es ih => intro s; rw [List.cons_append,seen_cons,seen_cons,ih]; rfl

/-- If keys are kept away after them too, none of them tells a modifier. -/
theorem seen_bare {lim : Limits} {now : Instant} : ∀ {es : List RawEvent} {s : Hold},
    (s.events lim now es).holding = true → ∀ e ∈ s.seen lim now es, Bare e := by
  have free : ∀ (es : List RawEvent) (s : Hold), s.holding = false → (s.events lim now es).holding = false := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun s h => ih _ (event_free h now e)
  intro es
  induction es with
  | nil => intro s _ e mem; simp at mem
  | cons o es ih =>
    intro s after e mem
    rw [seen_cons] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine shown_bare (Classical.byContradiction fun h => ?_) o
      rw [free (o :: es) s (Bool.eq_false_iff.mpr h)] at after
      cases after
    · exact ih (s := (s.event lim now o).1) after e mem

/-- A key or a text that passes while keys are kept away is a release of a key that the program got. -/
theorem pass_holding {lim : Limits} {s : Hold} (h : s.holding = true) {now : Instant} {e : RawEvent}
    (key : typed e = true) (pass : (s.event lim now e).2 = true) :
    ∃ k, e = .key k ∧ k.down = false ∧ (s.armed = false ∨ s.down.contains k.physical = true) := by
  cases e with
  | key k =>
    refine ⟨k,rfl,?_⟩
    simp only [event,touch_holding,h] at pass
    split at pass
    · simp at pass
    · rename_i up
      exact ⟨by simpa using up,by simpa [touch] using pass⟩
  | text x => simp [event,touch_holding,h] at pass
  | _ => simp [typed] at key

/-- A press or a text that passes is not changed. -/
theorem shown_pass {lim : Limits} {s : Hold} {now : Instant} {e : RawEvent} (key : typed e = true)
    (press : ∀ k, e = .key k → k.down = true) (pass : (s.event lim now e).2 = true) : s.shown e = e := by
  refine shown_free (Bool.eq_false_iff.mpr fun h => ?_) e
  obtain ⟨k,eq,up,_⟩ := pass_holding h key pass
  rw [press k eq] at up
  cases up

/-- Two lists of events that differ, while keys are kept away, only in what the modifiers do. -/
def Veiled (lim : Limits) (now : Instant) : Hold → List RawEvent → List RawEvent → Prop
  | _,[],[] => True
  | s,e :: es,f :: fs => (e = f ∨ s.holding = true ∧ plain e = plain f) ∧ Veiled lim now (s.event lim now e).1 es fs
  | _,_,_ => False

/-- Such an event does the same. -/
theorem event_plain (lim : Limits) {s : Hold} (h : s.holding = true) (now : Instant) {e f : RawEvent}
    (same : plain e = plain f) : s.event lim now e = s.event lim now f := by
  have busy (n : Instant) : (s.touch n).holding = true := (touch_holding ..).trans h
  cases e <;> cases f <;> first | (cases same; rfl) | simp_all [plain,event,pressed,RawEvent.resets]

/-- Such lists too, and the program sees the same. -/
theorem seen_veiled {lim : Limits} {now : Instant} : ∀ {es fs : List RawEvent} {s : Hold}, Veiled lim now s es fs →
    s.seen lim now es = s.seen lim now fs ∧ s.events lim now es = s.events lim now fs
  | [],[],_,_ => ⟨rfl,rfl⟩
  | e :: es,f :: fs,s,⟨head,rest⟩ => by
    obtain ⟨a,b⟩ := seen_veiled rest
    have one : s.shown e = s.shown f ∧ s.event lim now e = s.event lim now f := by
      rcases head with rfl | ⟨h,same⟩
      · exact ⟨rfl,rfl⟩
      · exact ⟨shown_plain h same,event_plain lim h now same⟩
    rw [seen_cons,seen_cons,a,one.1]
    refine ⟨by rw [one.2],?_⟩
    change ((s.event lim now e).1).events lim now es = ((s.event lim now f).1).events lim now fs
    rw [b,one.2]
  | [],_ :: _,_,no => no.elim
  | _ :: _,[],_,no => no.elim

/-- Two keys, or two texts. -/
def SameKind : RawEvent → RawEvent → Prop
  | .key _,.key _ | .text _,.text _ => True
  | _,_ => False

private theorem key_kept {lim : Limits} {s : Hold} {now : Instant} {k : KeyEvent}
    (h : (s.event lim now (.key k)).2 = false) : s.event lim now (.key k) = ({s.touch now with mute := true},false) := by
  simp only [event] at h ⊢
  split at h
  · rename_i d
    rw [ite_eq_left d]
    dsimp only at h ⊢
    rw [h]
    rfl
  · rename_i d
    rw [ite_eq_right d]
    dsimp only at h ⊢
    rw [h]
    rfl

/-- Which key or text is kept away makes no difference. -/
theorem event_kept {lim : Limits} {s : Hold} {now : Instant} {a b : RawEvent} (kind : SameKind a b)
    (first : (s.event lim now a).2 = false) (second : (s.event lim now b).2 = false) :
    s.event lim now a = s.event lim now b := by
  cases a <;> cases b <;> try exact kind.elim
  · rw [key_kept first,key_kept second]
  · rfl

/-- What stops keeping keys away. -/
theorem step_ends {lim : Limits} {s : Hold} {i : Input} (h : s.holding = true)
    (ends : (s.step lim i).holding = false) : s.questions = [] ∧
      ((∃ now p b, i = .event now (.pointer p) ∧ p.action = .down b) ∨
        ∃ now since, i = .rest now ∧ s.focused = true ∧ s.since = some since ∧ since + lim.promptQuiet ≤ now) := by
  cases i with
  | asked ids now =>
    simp only [step,asked] at ends
    split at ends
    · rw [h] at ends; cases ends
    · cases ends
  | answered id now =>
    simp only [step,answered] at ends
    split at ends
    · rw [touch_holding] at ends; exact absurd (h.symm.trans ends) (by decide)
    · rw [h] at ends; cases ends
  | rest now =>
    simp only [step,rest] at ends
    split at ends
    · rename_i due
      obtain ⟨d,hit,le⟩ : ∃ d, s.due lim = some d ∧ d ≤ now := by
        cases eq : s.due lim with
        | none => simp [eq] at due
        | some d => exact ⟨d,rfl,by simpa [eq] using due⟩
      unfold Hold.due at hit
      split at hit <;> try contradiction
      rename_i free
      obtain ⟨since,eq,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp only [Bool.and_eq_true,List.isEmpty_iff] at free
      exact ⟨free.1,.inr ⟨now,since,rfl,free.2,eq,by simpa using le⟩⟩
    · rw [h] at ends; cases ends
  | event now e =>
    cases e with
    | pointer p =>
      simp only [step,event] at ends
      by_cases free : (pressed (.pointer p) && s.questions.isEmpty) = true
      · rcases p with ⟨a,_,_,_⟩
        simp only [Bool.and_eq_true,List.isEmpty_iff,pressed] at free
        cases a <;> simp at free
        exact ⟨free,.inl ⟨now,_,_,rfl,rfl⟩⟩
      · rw [ite_eq_right free,h] at ends; cases ends
    | key k =>
      simp only [step,event] at ends
      split at ends <;> exact absurd (h.symm.trans ((touch_holding s now).symm.trans ends)) (by decide)
    | text x => exact absurd (h.symm.trans ((touch_holding s now).symm.trans ends)) (by decide)
    | window w =>
      cases w with
      | focus b =>
        cases b
        · exact absurd (h.symm.trans ends) (by decide)
        · exact absurd (h.symm.trans ((touch_holding {s with focused := true} now).symm.trans ends)) (by decide)
      | _ => simp only [step,event] at ends; split at ends <;> exact absurd (h.symm.trans ends) (by decide)
    | _ => exact absurd (h.symm.trans ends) (by decide)

/-- An event neither asks nor answers. -/
theorem event_questions (lim : Limits) (s : Hold) (now : Instant) (e : RawEvent) :
    (s.event lim now e).1.questions = s.questions := by
  cases e with
  | key k => simp only [event]; split <;> rfl
  | pointer p => simp only [event]; split <;> rfl
  | window w =>
    cases w with
    | focus on => cases on <;> rfl
    | _ => simp only [event]; split <;> rfl
  | _ => rfl

/-- Among events, only a press of the pointer lets keys pass again, and only without an open question. -/
theorem events_end {lim : Limits} {now : Instant} : ∀ {es : List RawEvent} {s : Hold}, s.holding = true →
    (s.events lim now es).holding = false →
    s.questions = [] ∧ ∃ e ∈ es, ∃ p b, e = .pointer p ∧ p.action = .down b := by
  intro es
  induction es with
  | nil => intro s h ends; exact absurd (h.symm.trans ends) (by decide)
  | cons e es ih =>
    intro s h ends
    by_cases still : (s.event lim now e).1.holding = true
    · obtain ⟨free,e',mem,press⟩ := ih still ends
      exact ⟨(event_questions ..).symm.trans free,e',List.mem_cons_of_mem _ mem,press⟩
    · obtain ⟨free,⟨_,p,b,eq,down⟩ | ⟨_,_,eq,_⟩⟩ := step_ends (i := .event now e) h (Bool.eq_false_iff.mpr still)
      · cases eq; exact ⟨free,_,List.mem_cons_self,p,b,rfl,down⟩
      · cases eq

/-- The quiet time only ever starts later. -/
theorem step_since {lim : Limits} {s : Hold} {i : Input} {b : Instant} (h : (s.step lim i).since = some b) :
    (∀ a, s.since = some a → a ≤ b) ∧ ∀ t, s.wakes i = some t → t ≤ b := by
  have touched {s : Hold} {now : Instant} (h : (s.touch now).since = some b) :
      (∀ a, s.since = some a → a ≤ b) ∧ now ≤ b := by
    obtain ⟨a,eq,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨fun c hit => by cases hit.symm.trans eq; exact Nat.le_max_right .., Nat.le_max_left ..⟩
  have same (h : s.since = some b) : ∀ a, s.since = some a → a ≤ b := fun a hit => by
    cases hit.symm.trans h; exact Nat.le_refl _
  cases i with
  | asked ids now =>
    simp only [step,asked] at h
    simp only [wakes]
    split at h
    · exact ⟨same h,by simp_all⟩
    · cases h
      refine ⟨fun a hit => ?_,fun t hit => ?_⟩
      · rw [hit]; exact Nat.le_max_right ..
      · rw [ite_eq_right ‹_›] at hit; cases hit; exact Nat.le_max_left ..
  | answered id now =>
    simp only [step,answered] at h
    simp only [wakes]
    split at h
    · exact ⟨(touched h).1,fun t hit => by rw [ite_eq_left ‹_›] at hit; cases hit; exact (touched h).2⟩
    · exact ⟨same h,fun t hit => by rw [ite_eq_right ‹_›] at hit; cases hit⟩
  | rest now =>
    simp only [step,rest] at h
    split at h
    · cases h
    · exact ⟨same h,nofun⟩
  | event now e =>
    cases e with
    | key k =>
      have h : (s.touch now).since = some b := by simp only [step,event] at h; split at h <;> exact h
      exact ⟨(touched h).1,fun t hit => by simp [wakes,typed] at hit; subst t; exact (touched h).2⟩
    | text x =>
      have h : (s.touch now).since = some b := h
      exact ⟨(touched h).1,fun t hit => by simp [wakes,typed] at hit; subst t; exact (touched h).2⟩
    | pointer p =>
      refine ⟨?_,fun t hit => by simp [wakes,typed] at hit⟩
      simp only [step,event] at h
      split at h
      · cases h
      · exact same h
    | window w =>
      cases w with
      | focus on =>
        cases on
        · exact ⟨same h,fun t hit => by simp [wakes,typed] at hit⟩
        · have h : (Hold.touch {s with focused := true} now).since = some b := h
          exact ⟨(touched h).1,fun t hit => by simp [wakes,typed] at hit; subst t; exact (touched h).2⟩
      | _ =>
        refine ⟨?_,fun t hit => by simp [wakes,typed] at hit⟩
        simp only [step,event] at h
        split at h <;> exact same h
    | _ => exact ⟨same h,fun t hit => by simp [wakes,typed] at hit⟩

/-- What waits for its answer stays until the answer. -/
theorem step_questions {lim : Limits} {s : Hold} {i : Input} {id : EffectId} (h : id ∈ s.questions)
    (other : ∀ now, i ≠ .answered id now) : id ∈ (s.step lim i).questions := by
  cases i with
  | asked ids now => simp only [step,asked]; split <;> simp [h]
  | answered other_ now =>
    simp only [step,answered]
    split
    · exact (List.mem_erase_of_ne fun eq => other now (by rw [eq])).mpr h
    · exact h
  | rest now => simp only [step,rest]; split <;> exact h
  | event now e =>
    cases e with
    | key k => simp only [step,event]; split <;> exact h
    | pointer p => simp only [step,event]; split <;> exact h
    | window w =>
      cases w with
      | focus on => cases on <;> exact h
      | _ => simp only [step,event]; split <;> exact h
    | _ => exact h

/-- Before the first question everything passes. -/
theorem unarmed {lim : Limits} {s : Hold} (h : s.armed = false) (clean : s.since = none ∧ s.mute = false)
    (now : Instant) (e : RawEvent) : (s.event lim now e).2 = true := by
  cases e with
  | key k => simp only [event]; split <;> simp [touch,holding,h,clean]
  | text x => simp [event,touch,holding,clean]
  | window w => cases w with
    | focus on => cases on <;> rfl
    | _ => rfl
  | _ => rfl

/-- Once there was a question, or an earlier run left the mark, it stays so. -/
theorem run_armed (lim : Limits) (xs : List Input) {s : Hold} (h : s.armed = true) : (s.run lim xs).armed = true := by
  induction xs generalizing s with
  | nil => exact h
  | cons i xs ih =>
    refine ih ?_
    cases i with
    | asked ids now => simp only [step,asked]; split <;> first | exact h | rfl
    | answered id now => simp only [step,answered]; split <;> exact h
    | rest now => simp only [step,rest]; split <;> exact h
    | event now e =>
      cases e with
      | key k => simp only [step,event]; split <;> exact h
      | pointer p => simp only [step,event]; split <;> exact h
      | window w => cases w with
        | focus on => cases on <;> exact h
        | _ => simp only [step,event]; split <;> exact h
      | _ => exact h

/-- What is true from the start on. -/
theorem run_clean (lim : Limits) (xs : List Input) :
    let s := initial.run lim xs
    s.armed = false → s.since = none ∧ s.mute = false ∧ ∀ ids now, .asked ids now ∈ xs → ids = [] := by
  suffices h : ∀ (xs : List Input) (s : Hold), (s.armed = false → s.since = none ∧ s.mute = false) →
      (s.run lim xs).armed = false →
      s.armed = false ∧ (s.run lim xs).since = none ∧ (s.run lim xs).mute = false ∧
        ∀ ids now, .asked ids now ∈ xs → ids = [] from
    fun off => (h xs initial (fun _ => ⟨rfl,rfl⟩) off).2
  intro xs
  induction xs with
  | nil => exact fun s clean off => ⟨off,(clean off).1,(clean off).2,nofun⟩
  | cons i xs ih =>
    intro s clean off
    have one : (s.step lim i).armed = false → s.armed = false ∧ ∀ ids now, i = .asked ids now → ids = [] := by
      cases i with
      | asked ids now =>
        simp only [step,asked]
        split
        · exact fun off => ⟨off,fun _ _ eq => by cases eq; simpa using ‹ids.isEmpty = true›⟩
        · exact nofun
      | answered id now => simp only [step,answered]; split <;> exact fun off => ⟨off,nofun⟩
      | rest now => simp only [step,rest]; split <;> exact fun off => ⟨off,nofun⟩
      | event now e =>
        refine fun off => ⟨?_,nofun⟩
        cases e with
        | key k => simp only [step,event] at off; split at off <;> exact off
        | pointer p => simp only [step,event] at off; split at off <;> exact off
        | window w => cases w with
          | focus on => cases on <;> exact off
          | _ => simp only [step,event] at off; split at off <;> exact off
        | _ => exact off
    have keeps : (s.step lim i).armed = false →
        (s.step lim i).since = none ∧ (s.step lim i).mute = false := by
      intro off
      obtain ⟨before,none_⟩ := one off
      obtain ⟨a,b⟩ := clean before
      have pass := unarmed (lim := lim) before ⟨a,b⟩
      cases i with
      | asked ids now => rw [none_ ids now rfl]; exact ⟨a,b⟩
      | answered id now => simp only [step,answered]; split <;> simp [touch,a,b]
      | rest now => simp only [step,rest]; split <;> simp [a,b]
      | event now e =>
        cases e with
        | key k => simp only [step,event]; split <;> simp [touch,holding,a,before]
        | text x => simp [step,event,touch,a,b]
        | pointer p => simp only [step,event]; split <;> simp [a,b]
        | window w => cases w with
          | focus on => cases on <;> simp [step,event,RawEvent.resets,touch,a,b]
          | _ => simp only [step,event]; split <;> simp [a,b]
        | _ => exact ⟨a,b⟩
    obtain ⟨here,rest⟩ := ih (s.step lim i) keeps off
    refine ⟨(one here).1,rest.1,rest.2.1,fun ids now mem => ?_⟩
    rcases List.mem_cons.mp mem with eq | mem
    · exact (one here).2 ids now eq.symm
    · exact rest.2.2 ids now mem

/-- The keys whose release passes are those that the program got. -/
theorem step_down {lim : Limits} {s : Hold} {i : Input} {code : UInt32}
    (h : (s.step lim i).down.contains code = true) :
    (∃ now k, i = .event now (.key k) ∧ k.down = true ∧ k.physical = code ∧ (s.event lim now (.key k)).2 = true) ∨
    (s.down.contains code = true ∧ ∀ now e, i = .event now e → e.resets = false ∧
      ∀ k, e = .key k → k.physical = code → k.down = true) := by
  cases i with
  | asked ids now => refine .inr ⟨?_,fun _ _ no => by cases no⟩; simp only [step,asked] at h; split at h <;> exact h
  | answered id now => refine .inr ⟨?_,fun _ _ no => by cases no⟩; simp only [step,answered] at h; split at h <;> exact h
  | rest now => refine .inr ⟨?_,fun _ _ no => by cases no⟩; simp only [step,rest] at h; split at h <;> exact h
  | event now e =>
    cases e with
    | key k =>
      cases d : k.down with
      | true =>
        by_cases old : s.down.contains code = true
        · exact .inr ⟨old,fun _ _ eq => by cases eq; exact ⟨rfl,fun _ eq _ => by cases eq; exact d⟩⟩
        refine .inl ⟨now,k,rfl,d,?_⟩
        simp only [step,event,d,ite_true] at h ⊢
        split at h
        · rename_i room
          simp only [Bool.and_eq_true] at room
          rw [Std.TreeMap.contains_insert] at h
          simp only [touch] at h old
          simp only [old,Bool.or_false,beq_iff_eq,Std.LawfulEqCmp.compare_eq_iff_eq] at h
          exact ⟨h,by simpa using room.1⟩
        · exact absurd h old
      | false =>
        simp only [step,event,d,Bool.false_eq_true,ite_false] at h
        have both : k.physical ≠ code ∧ s.down.contains code = true := by
          split at h
          · rw [Std.TreeMap.contains_erase,Bool.and_eq_true] at h
            exact ⟨by simpa using h.1,h.2⟩
          · rename_i no
            refine ⟨fun same => no ?_,h⟩
            rw [same,show (s.touch now).down.contains code = true from h,Bool.or_true]
        obtain ⟨other,h⟩ := both
        exact .inr ⟨h,fun _ _ eq => by cases eq; exact ⟨rfl,fun _ eq same => by cases eq; exact absurd same other⟩⟩
    | pointer p => refine .inr ⟨?_,fun _ _ eq => by cases eq; exact ⟨rfl,fun _ no => by cases no⟩⟩; simp only [step,event] at h; split at h <;> exact h
    | window w =>
      cases r : (RawEvent.window w).resets with
      | false =>
        refine .inr ⟨?_,fun _ _ eq => by cases eq; exact ⟨r,fun _ no => by cases no⟩⟩
        cases w with
        | focus on => cases on <;> first | exact h | exact nomatch r
        | _ => simp only [step,event,r] at h; exact h
      | true =>
        have : (s.step lim (.event now (.window w))).down = ∅ := by
          cases w with
          | focus on => cases on <;> first | rfl | exact nomatch r
          | _ => simp only [step,event,r,ite_true]
        rw [this] at h
        simp at h
    | _ => exact .inr ⟨h,fun _ _ eq => by cases eq; exact ⟨rfl,fun _ no => by cases no⟩⟩

private theorem run_snoc (lim : Limits) (s : Hold) (xs : List Input) (i : Input) :
    s.run lim (xs ++ [i]) = (s.run lim xs).step lim i := by simp [run]

private theorem snoc_induction {P : List Input → Prop} (nil : P []) (snoc : ∀ xs i, P xs → P (xs ++ [i])) :
    ∀ xs, P xs := by
  intro xs
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons i xs ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- In every run, a key whose release would pass is one that the program got. -/
theorem run_down (held : Bool) (lim : Limits) (code : UInt32) (xs : List Input)
    (h : ((start held).run lim xs).down.contains code = true) : Got held lim code xs := by
  revert h
  refine snoc_induction (P := fun xs => ((start held).run lim xs).down.contains code = true → Got held lim code xs)
    (fun h => by cases held <;> simp [run,start,initial] at h) (fun xs i ih h => ?_) xs
  rw [run_snoc] at h
  rcases step_down h with ⟨now,k,rfl,down,same,pass⟩ | ⟨old,keep⟩
  · exact ⟨xs,now,k,[],rfl,down,same,pass,fun _ _ no => by cases no⟩
  · obtain ⟨pre,now,k,post,rfl,down,same,pass,all⟩ := ih old
    refine ⟨pre,now,k,post ++ [i],by simp,down,same,pass,fun t e mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact all t e mem
    · exact keep t e (List.mem_singleton.mp mem).symm

/-- A key that the program got is not forgotten before its release. -/
theorem step_keeps {lim : Limits} {s : Hold} {i : Input} {code : UInt32} (h : s.down.contains code = true)
    (keep : ∀ now e, i = .event now e → e.resets = false ∧ ∀ k, e = .key k → k.physical = code → k.down = true) :
    (s.step lim i).down.contains code = true := by
  cases i with
  | asked ids now => simp only [step,asked]; split <;> exact h
  | answered id now => simp only [step,answered]; split <;> exact h
  | rest now => simp only [step,rest]; split <;> exact h
  | event now e =>
    have keep := keep now e rfl
    cases e with
    | key k =>
      simp only [step,event]
      split
      · dsimp only
        split
        · rw [Std.TreeMap.contains_insert]; simp [touch,h]
        · exact h
      · rename_i up
        dsimp only
        split
        · rw [Std.TreeMap.contains_erase,Bool.and_eq_true]
          exact ⟨by simpa using fun same => up (keep.2 k rfl same),h⟩
        · exact h
    | pointer p => simp only [step,event]; split <;> exact h
    | window w =>
      cases w with
      | focus on =>
        cases on
        · cases keep.1
        · exact h
      | _ => simp only [step,event,keep.1]; exact h
    | _ => exact h

/-- The release of a key that the program got passes, also while keys are kept away. -/
theorem run_release {held : Bool} {lim : Limits} {code : UInt32} {xs : List Input} (got : Got held lim code xs)
    (room : ∀ pre, pre <+: xs → ((start held).run lim pre).down.size < lim.eventQueue) {k : KeyEvent}
    (up : k.down = false) (same : k.physical = code) (now : Instant) :
    (((start held).run lim xs).event lim now (.key k)).2 = true := by
  obtain ⟨pre,t,p,post,rfl,down,rfl,pass,all⟩ := got
  have here : (((start held).run lim pre).step lim (.event t (.key p))).down.contains p.physical = true := by
    have room := room pre (List.prefix_append ..)
    simp only [step,event,down,ite_true] at pass ⊢
    rw [ite_eq_left (by simp only [pass,Bool.true_and]; exact decide_eq_true room),Std.TreeMap.contains_insert]
    simp
  have later : ∀ (post : List Input) (s : Hold), s.down.contains p.physical = true →
      (∀ now e, .event now e ∈ post → e.resets = false ∧ ∀ k, e = .key k → k.physical = p.physical → k.down = true) →
      (s.run lim post).down.contains p.physical = true := by
    intro post
    induction post with
    | nil => exact fun s h _ => h
    | cons i post ih =>
      exact fun s h all => ih _ (step_keeps h fun now e eq => all now e (by simp [eq]))
        fun now e mem => all now e (List.mem_cons_of_mem _ mem)
  have last := later post _ here all
  have eq : (start held).run lim (pre ++ .event t (.key p) :: post) =
      (((start held).run lim pre).step lim (.event t (.key p))).run lim post := by simp [run]
  rw [← eq] at last
  simp only [event,up,Bool.false_eq_true,ite_false,touch,same,last,Bool.or_true]

/-! ## The quiet time -/

/-- With an open question there is no end by waiting. -/
theorem due_asked {lim : Limits} {s : Hold} {ids : List EffectId} {now d : Instant}
    (h : (s.asked ids now).due lim = some d) : s.due lim = some d := by
  unfold asked at h
  split at h
  · exact h
  · rename_i some_
    have : (s.questions ++ ids).isEmpty = false := by cases ids <;> simp_all
    simp [due,this] at h

/-- After `rest` the end is still to come. -/
theorem rest_later {lim : Limits} {s : Hold} {now d : Instant} (h : (s.rest lim now).due lim = some d) :
    now < d := by
  unfold rest at h
  split at h
  · simp [due] at h
  · rename_i early
    rw [h] at early
    simpa using early

/-- It was a key or a text, and the program does not get it. -/
theorem withheld_event {lim : Limits} {s t : Hold} {now : Instant} {e : Option RawEvent}
    (h : s.withheld lim now e = some t) :
    ∃ x, e = some x ∧ typed x = true ∧ s.event lim now x = (t,false) := by
  cases e with
  | none => cases h
  | some x =>
    simp only [withheld] at h
    split at h
    · cases h
    · rename_i stop
      have stop : (s.event lim now x).2 = false := by simpa using stop
      refine ⟨x,rfl,?_,Prod.ext (Option.some.inj h) stop⟩
      cases x with
      | key _ | text _ => rfl
      | window w =>
        cases w with
        | focus on => cases on <;> cases stop
        | _ => cases stop
      | _ => cases stop

/-- It leaves the questions and the focus, and keys are kept away after it if they were before. -/
theorem withheld_same {lim : Limits} {s t : Hold} {now : Instant} {e : Option RawEvent}
    (h : s.withheld lim now e = some t) :
    t.questions = s.questions ∧ t.holding = s.holding ∧ t.focused = s.focused ∧ t.since = (s.touch now).since := by
  obtain ⟨x,_,key,eq⟩ := withheld_event h
  have eq := (congrArg Prod.fst eq).symm
  dsimp only at eq
  cases x with
  | key k =>
    simp only [event] at eq
    split at eq <;> subst eq <;> exact ⟨rfl,touch_holding ..,rfl,rfl⟩
  | text x => subst eq; exact ⟨rfl,touch_holding ..,rfl,rfl⟩
  | _ => cases key

/-- The quiet time is not over earlier than before. -/
theorem withheld_later {lim : Limits} {s t : Hold} {now d : Instant} {e : Option RawEvent}
    (h : s.withheld lim now e = some t) (due_ : t.due lim = some d) : ∃ c, s.due lim = some c ∧ c ≤ d := by
  obtain ⟨questions,_,focus,since⟩ := withheld_same h
  unfold due at due_ ⊢
  rw [questions,focus,since] at due_
  split at due_
  · rename_i open_
    rw [ite_eq_left open_]
    simp only [touch,Option.map_map,Option.map_eq_some_iff,Function.comp] at due_ ⊢
    obtain ⟨a,has,rfl⟩ := due_
    exact ⟨_,⟨a,has,rfl⟩,Nat.add_le_add_right (Nat.le_max_right ..) _⟩
  · cases due_

end Hold
end LeanGtk.Authentication
