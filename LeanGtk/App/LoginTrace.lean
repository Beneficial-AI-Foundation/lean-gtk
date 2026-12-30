import LeanGtk.App.LoginObserver
import LeanGtk.App.LoginTurn.Published

/-! # Whole runs of the sign-in program with two passwords (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4c)

A run is a list of calls (`Windows.History.Run`), and a call that was refused is one of them. Two runs are compared call by call, by
what the host tried (`Login.attempt`) and not by what came of it. So nothing is assumed about the result of a call: that both are
refused or neither is what `login_public_trace` proves.

No running code uses this module. -/

namespace LeanGtk

/-- Two lists that are related have related last elements. -/
theorem Pairs.last {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} {x : α} {y : β}
    (h : Pairs r (xs ++ [x]) (ys ++ [y])) : Pairs r xs ys ∧ r x y := by
  have size : xs.length = ys.length := by simpa using h.1
  refine ⟨⟨size,fun i u v l r => h.2 i u v ?_ ?_⟩,h.2 xs.length x y (by simp) (by simp [size])⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp l).1]; exact l
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp r).1]; exact r

end LeanGtk

namespace LeanGtk.Login

open Windows
open Windows.History

variable {lim : Limits}

/-- **What the host tries with one call**, whether it succeeds or not. -/
inductive Attempt (lim : Limits) where
  | start
  | step (input : Input)
  | resume
  | host (change : Change Msg lim)

/-- What the host tried in this entry of a run. -/
def attempt (e : Entry Model Msg Empty Unit lim) : Attempt lim :=
  match e.stage with
  | .start _ => .start
  | .step i _ | .rejected (.input i _) => .step i
  | .resume _ => .resume
  | .host change => .host change
  | .rejected (.clipboard o msg _) => .host (.clipboard o msg)
  | .rejected (.paste o text _) => .host (.paste o text)
  | .rejected (.drop o files) => .host (.drop o files)

/-- **Two calls that may stand for each other**, the first for the machine `m` and the second for `n`. The kind is always the same.
Only the private text of an event or of a paste may differ. -/
inductive Attempt.Related (m n : Machine lim) : Attempt lim → Attempt lim → Prop where
  | step {i j : Input} (inputs : Input.Related m n i j) : Attempt.Related m n (.step i) (.step j)
  | resume : Attempt.Related m n .resume .resume
  | host {a b : Change Msg lim} (changes : Change.Related m n a b) : Attempt.Related m n (.host a) (.host b)

/-- `Login.Brings` for what the host tries: it brings no edit of the password as the message of a service, of a task or of the
clipboard, not even in a call that is refused. The answer to a paste into a field is not meant. -/
def Attempt.Brings : Attempt lim → Prop
  | .step i => i.Gives fun _ => Msg.Plain
  | .host (.clipboard _ (some msg)) => msg.Plain
  | _ => True

/-- **What the check has said in this call**, one answer for each attempt to sign in, in their order. -/
def released (check : String → Outcome) (e : Entry Model Msg Empty Unit lim) : List Outcome :=
  match e.prior,e.report? with
  | some m,some out => answers check m.state.model (out.processed.map Prod.snd)
  | _,_ => []

/-- Two lists of answers do not contradict each other: where both have an answer, it is the same. Nothing is said about their
lengths. -/
def Agree (xs ys : List Outcome) : Prop := ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → x = y

/-- **What is asked of one call of two runs**: the host tries calls that may stand for each other, and the check gives no two different
answers. The start has no machine before it. -/
def Together (c d : String → Outcome) (e f : Entry Model Msg Empty Unit lim) : Prop :=
  match e.prior,f.prior with
  | some m,some n => Attempt.Related m n (attempt e) (attempt f) ∧ Agree (released c e) (released d f)
  | none,none => True
  | _,_ => False

/-! ## The messages of a call do not depend on the check -/

/-- If the messages are alike and no two answers contradict each other, the answers are equal, and so is their number. -/
theorem answers_agree (c d : String → Outcome) (xs ys : List Msg) (a b : Model) (msgs : Pairs (Msg.Alike lim) xs ys)
    (shown : a.shown = b.shown) (agree : Agree (answers c a xs) (answers d b ys)) : answers c a xs = answers d b ys := by
  induction xs generalizing ys a b with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [Pairs] at msgs
  | cons x xs ih =>
    cases ys with
    | nil => simp [Pairs] at msgs
    | cons y ys =>
      have head : x.Alike lim y := msgs.2 0 x y rfl rfl
      have tail : Pairs (Msg.Alike lim) xs ys := ⟨by simpa using msgs.1,fun i u v l r => msgs.2 (i+1) u v (by simpa using l) (by simpa using r)⟩
      by_cases now : x = .submit ∧ a.shown.phase = .signedOut
      · rw [answers_cons,answers_cons] at agree ⊢
        obtain ⟨rfl,phase⟩ := now
        cases head
        have phase' : b.shown.phase = .signedOut := shown ▸ phase
        simp only [phase,phase'] at agree ⊢
        have first : a.secret.release c = b.secret.release d := agree 0 _ _ rfl rfl
        rw [first,ih ys _ _ tail (step_alike (lim := lim) c d (.same .submit) shown fun _ _ => first)
          fun i u v l r => agree (i+1) u v (by simpa using l) (by simpa using r)]
      · have next := step_alike c d head shown fun e f => absurd ⟨e,f⟩ now
        have none_ : answers c a (x :: xs) = answers c (step c x a) xs := by
          rw [answers_cons]
          split
          · rename_i phase; exact absurd ⟨rfl,phase⟩ now
          · rfl
        have none' : answers d b (y :: ys) = answers d (step d y b) ys := by
          rw [answers_cons]
          split
          · rename_i phase
            cases head
            exact absurd ⟨rfl,shown ▸ phase⟩ now
          · rfl
        rw [none_,none'] at agree ⊢
        exact ih ys _ _ tail next agree

section
variable [Unicode.LineEndsAlone] {account : String} {c d : String → Outcome} {profile : Option Restricted.Profile}
  {cfg : Runtime.Config Msg lim} {serialize : Bool} {m n : Machine lim} {es fs : List (Entry Model Msg Empty Unit lim)}

/-- The messages that a turn takes are alike in both runs, whatever the two checks say. -/
theorem staged_messages (same : Related m n) (fit : Fit m) (fit' : Fit n) :
    Pairs (Msg.Alike lim) ((staged profile .ordinary (program account c) m).2.processed.map Prod.snd)
      ((staged profile .ordinary (program account d) n).2.processed.map Prod.snd) := by
  rcases same.todo.elim with ⟨none_,none'⟩ | ⟨⟨o,i⟩,⟨o',j⟩,tail,tail',todo,todo',⟨owner,input⟩,rest⟩
  · rw [staged_idle profile _ none_,staged_idle profile _ none']
    exact .nil
  dsimp only at owner input
  subst owner
  obtain ⟨v,here⟩ := Option.isSome_iff_exists.mp (fit.sole.stored (o,i) (by rw [todo]; exact .head _))
  obtain ⟨w,there⟩ := Option.isSome_iff_exists.mp (fit'.sole.stored (o,j) (by rw [todo']; exact .head _))
  dsimp only at here there
  have turn := staged_turn profile (program_calm account c) todo here
  have turn' := staged_turn profile (program_calm account d) todo' there
  rw [received_intake,worked_taken] at turn turn'
  have single := same.single here there
  rw [here,there] at input
  have inputs := input.input.reserve m.state.serial n.state.serial
  have ready := (fit.routed o v here).1
  have ready' := (fit'.routed o w there).1
  rw [← same.shown] at ready'
  have reserved {u : WindowState Msg lim} {k : Machine lim} (r : u.host.route.Ready (Held m.state.model.shown.field o)) :
      (k.single u).host.route.Ready (Held m.state.model.shown.field o) := ⟨r.every,r.seated,r.plain⟩
  have drive : n.drive = m.drive := (same.part (·.drive) fun _ _ => rfl).symm
  rw [turn.output,turn'.output]
  dsimp only
  rw [List.map_map,List.map_map,drive]
  exact (taken_messages profile single (fit.quiet o v here) (fit.bare.windows o v here) (reserved ready) (reserved ready')
    inputs m.drive).map fun _ _ h => h

/-- For `resume` it is enough that no two answers contradict each other. -/
theorem proceed_agree (quiet : Quiet lim cfg.host) (same : Related m n) (left : Reached profile account c cfg serialize m)
    (right : Reached profile account d cfg serialize n)
    (agree : Agree (answers c m.state.model ((proceed profile (program account c) m .ordinary).2.processed.map Prod.snd))
      (answers d n.state.model ((proceed profile (program account d) n .ordinary).2.processed.map Prod.snd))) :
    answers c m.state.model ((proceed profile (program account c) m .ordinary).2.processed.map Prod.snd) =
      answers d n.state.model ((proceed profile (program account d) n .ordinary).2.processed.map Prod.snd) := by
  have calm := ((left.bare quiet).staged (account := account) (check := c) (profile := profile) (left.routed quiet)).waiting
  have calm' := ((right.bare quiet).staged (account := account) (check := d) (profile := profile) (right.routed quiet)).waiting
  rw [proceed_processed _ _ _ calm,proceed_processed _ _ _ calm'] at agree ⊢
  exact answers_agree c d _ _ _ _ (staged_messages same (left.fit quiet) (right.fit quiet)) same.shown agree

/-- For `step` too. -/
theorem advance_agree (quiet : Quiet lim cfg.host) (same : Related m n)
    (left : History.Run profile (program account c) cfg .ordinary serialize m es) (brings : ∀ e ∈ es, Brings e)
    (right : History.Run profile (program account d) cfg .ordinary serialize n fs) (brings' : ∀ e ∈ fs, Brings e)
    {i j : Input} (inputs : Input.Related m n i j) (new : i.Gives fun _ => Msg.Plain) (new' : j.Gives fun _ => Msg.Plain)
    {x y : Machine lim × Output Msg Empty} (first : advance profile (program account c) m i .ordinary = .ok x)
    (second : advance profile (program account d) n j .ordinary = .ok y)
    (agree : Agree (answers c m.state.model (x.2.processed.map Prod.snd)) (answers d n.state.model (y.2.processed.map Prod.snd))) :
    answers c m.state.model (x.2.processed.map Prod.snd) = answers d n.state.model (y.2.processed.map Prod.snd) := by
  have before : Reached profile account c cfg serialize m := .run left brings
  rw [advance_eq] at first second
  split at first
  · cases first
  split at first
  · cases first
  split at second
  · cases second
  split at second
  · cases second
  rename_i idle _ idle'
  have idle : m.busy = false := by simpa using idle
  have idle' : n.busy = false := by simpa using idle'
  obtain ⟨_,_,held⟩ := before.held quiet
  have both := accept_related same idle (fun o v here => by rw [before.settings.2 o v here]; exact quiet.toDiscreet)
    (by rw [before.settings.1]; exact quiet) (before.bare quiet) held inputs
  cases one : Windows.accept m i with
  | error e => rw [one] at first; cases first
  | ok t =>
    cases two : Windows.accept n j with
    | error e => rw [two] at second; cases second
    | ok u =>
      rw [one,two] at both
      rw [one] at first
      rw [two] at second
      cases first
      cases second
      have next : Related t.1 u.1 := by cases both with | ok h => exact h.2
      dsimp only at agree ⊢
      rw [← (accept_admitted one).model,← (accept_admitted two).model] at agree ⊢
      exact proceed_agree quiet next (.accepted left brings idle one new) (.accepted right brings' idle' two new') agree

end

/-! ## One function for a call and what comes of it -/

/-- What a call that succeeds is called. -/
def Attempt.call : Attempt lim → LoginObserver.Call
  | .start => .start
  | .step _ => .step
  | .resume => .resume
  | .host _ => .host

/-- The result of a call: the machine and the report, or the reason of the refusal, which a drop that nobody takes does not have. -/
def tried (profile : Option Restricted.Profile) (p : Program Model Msg Empty Unit) (m : Machine lim) :
    Attempt lim → Except (Option Error) (Machine lim × Output Msg Empty)
  | .start => .ok (m,{})
  | .step i => (advance profile p m i .ordinary).mapError some
  | .resume => .ok (proceed profile p m .ordinary)
  | .host change => (changes m change).map (·,{})

/-- The last call of a run, with what it was tried on, what came of it and what it shows. A refused call leaves the machine as
it was. -/
structure Last (profile : Option Restricted.Profile) (p : Program Model Msg Empty Unit) (m next : Machine lim)
    (e : Entry Model Msg Empty Unit lim) : Prop where
  prior : e.prior = some m
  result : match tried profile p m (attempt e) with
    | .ok (k,out) => next = k ∧ LoginObserver.observe e = LoginObserver.look (attempt e).call out k ∧
        ((attempt e).call ≠ .host → e.report? = some out)
    | .error r => next = m ∧ LoginObserver.observe e = LoginObserver.look (.rejected r) {} m

/-- A run is its launch alone, or a shorter run and one call. -/
theorem run_last {profile : Option Restricted.Profile} {p : Program Model Msg Empty Unit} {cfg : Runtime.Config Msg lim}
    {serialize : Bool} {next : Machine lim} {es : List (Entry Model Msg Empty Unit lim)}
    (run : History.Run profile p cfg .ordinary serialize next es) :
    (∃ out, launch profile p cfg .ordinary serialize = .ok (next,out) ∧ es = [⟨none,.start out,next⟩]) ∨
      ∃ m before e, History.Run profile p cfg .ordinary serialize m before ∧ es = before ++ [e] ∧ Last profile p m next e := by
  cases run with
  | start ok => exact .inl ⟨_,ok,rfl⟩
  | step run ok => exact .inr ⟨_,_,_,run,rfl,rfl,by simp [tried,attempt,ok,Except.mapError,LoginObserver.observe,LoginObserver.Call.of,Attempt.call,Entry.report?]⟩
  | resume run eq => exact .inr ⟨_,_,_,run,rfl,rfl,by simp [tried,attempt,eq,LoginObserver.observe,LoginObserver.Call.of,Attempt.call,Entry.report?]⟩
  | host run between =>
    rw [changes_iff] at between
    exact .inr ⟨_,_,_,run,rfl,rfl,by simp [tried,attempt,between,Except.map,LoginObserver.observe,LoginObserver.Call.of,Attempt.call,Entry.report?]⟩
  | rejected run bad =>
    refine .inr ⟨_,_,_,run,rfl,rfl,?_⟩
    cases bad with
    | input h => simp [tried,attempt,h,Except.mapError,LoginObserver.observe,LoginObserver.Call.of,Entry.report?]
    | clipboard h | paste h | drop h =>
      simp [tried,attempt,changes,h,Except.mapError,Except.map,LoginObserver.observe,LoginObserver.Call.of,Entry.report?]

/-- What the host may bring in a call that is tried, it may bring in the entry. -/
theorem Attempt.Brings.entry {e : Entry Model Msg Empty Unit lim} (h : (attempt e).Brings) : Login.Brings e := by
  obtain ⟨prior,stage,result⟩ := e
  cases prior with
  | none => cases stage <;> trivial
  | some m =>
    cases stage with
    | step => exact h
    | host change =>
      cases change with
      | clipboard o msg => cases msg <;> first | trivial | exact h
      | _ => trivial
    | _ => trivial

end LeanGtk.Login
