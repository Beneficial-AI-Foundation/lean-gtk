import LeanGtk.Spec.Privacy.SecretTrace
import LeanGtk.Proofs.Privacy.LoginRelation
import LeanGtk.Proofs.Privacy.LoginStep

/-! # Whole runs of the sign-in program with two passwords: proofs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4c) -/

namespace LeanGtk.Proofs

open Windows

-- One call of each run, tried on related machines.
private theorem call_public {lim : Limits} {account : String} {c d : String → Login.Outcome} {profile : Option Restricted.Profile}
    {cfg : Runtime.Config Login.Msg lim} {serialize : Bool} {m n next next' : Login.Machine lim}
    {es fs : List (History.Entry Login.Model Login.Msg Empty Unit lim)}
    {e f : History.Entry Login.Model Login.Msg Empty Unit lim} (quiet : Login.Quiet lim cfg.host) (same : Login.Related m n)
    (left : History.Run profile (Login.program account c) cfg .ordinary serialize m es)
    (right : History.Run profile (Login.program account d) cfg .ordinary serialize n fs)
    (brings : ∀ e ∈ es, Login.Brings e) (brings' : ∀ e ∈ fs, Login.Brings e)
    (new : (Login.attempt e).Brings) (new' : (Login.attempt f).Brings)
    (last : Login.Last profile (Login.program account c) m next e) (last' : Login.Last profile (Login.program account d) n next' f)
    (both : Login.Together c d e f) :
    LoginObserver.observe e = LoginObserver.observe f ∧ Login.Related next next' := by
  have := Unicode.lineEndsAlone
  have step := login_public_step account c d profile cfg serialize m n quiet same
  have one := last.result
  have two := last'.result
  simp only [Login.Together,last.prior,last'.prior,Login.released] at both
  obtain ⟨related,agree⟩ := both
  revert one two new new' related
  generalize Login.attempt e = a
  generalize Login.attempt f = b
  intro new new' one two related
  cases related with
  | @step i j inputs =>
    have equal : ∀ x y, History.advance profile (Login.program account c) m i .ordinary = .ok x →
        History.advance profile (Login.program account d) n j .ordinary = .ok y →
        Login.answers c m.state.model (x.2.processed.map Prod.snd) = Login.answers d n.state.model (y.2.processed.map Prod.snd) := by
      intro x y first second
      simp only [Login.tried,first,second,Except.mapError] at one two
      rw [one.2.2 (by simp [Login.Attempt.call]),two.2.2 (by simp [Login.Attempt.call])] at agree
      exact Login.advance_agree quiet same left brings right brings' inputs new new' first second agree
    obtain ⟨turned,refused⟩ := step.1 es fs left right brings brings' i j inputs new equal
    cases first : History.advance profile (Login.program account c) m i .ordinary with
    | error r =>
      cases second : History.advance profile (Login.program account d) n j .ordinary with
      | ok y => rw [first,second] at turned; cases turned
      | error s =>
        have eq : r = s := by rw [first,second] at turned; cases turned; rfl
        subst eq
        simp only [Login.tried,first,second,Except.mapError] at one two
        exact ⟨by rw [one.2,two.2]; exact refused r first,by rw [one.1,two.1]; exact same⟩
    | ok x =>
      cases second : History.advance profile (Login.program account d) n j .ordinary with
      | error s => rw [first,second] at turned; cases turned
      | ok y =>
        have turn : Login.Turned x y := by rw [first,second] at turned; cases turned with | ok h => exact h
        simp only [Login.tried,first,second,Except.mapError] at one two
        exact ⟨by rw [one.2.1,two.2.1]; exact turn.look _,by rw [one.1,two.1]; exact turn.machines⟩
  | resume =>
    simp only [Login.tried] at one two
    rw [one.2.2 (by simp [Login.Attempt.call]),two.2.2 (by simp [Login.Attempt.call])] at agree
    have turn := step.2 (.run left brings) (.run right brings')
      (Login.proceed_agree quiet same (.run left brings) (.run right brings') agree)
    exact ⟨by rw [one.2.1,two.2.1]; exact turn.look _,by rw [one.1,two.1]; exact turn.machines⟩
  | @host x y change =>
    obtain ⟨done,refused⟩ := login_step_changes m n same (fun o v here => by
      rw [(Login.Reached.run left brings).settings.2 o v here]; exact quiet.toDiscreet) x y change
    cases first : Login.changes m x with
    | error r =>
      have all := refused r first
      simp only [Login.tried,first,all.1,Except.map] at one two
      exact ⟨by rw [one.2,two.2]; exact all.2,by rw [one.1,two.1]; exact same⟩
    | ok k =>
      obtain ⟨k',between,next_,look⟩ := done k ((Login.changes_iff ..).mpr first)
      have second := (Login.changes_iff ..).mp between
      simp only [Login.tried,first,second,Except.map] at one two
      exact ⟨by rw [one.2.1,two.2.1]; exact look,by rw [one.1,two.1]; exact next_⟩

-- The number of calls is a bound for the induction.
private theorem runs_public {lim : Limits} {account : String} {c d : String → Login.Outcome} {profile : Option Restricted.Profile}
    {cfg : Runtime.Config Login.Msg lim} {serialize : Bool} (quiet : Login.Quiet lim cfg.host) (k : Nat) :
    ∀ (m n : Login.Machine lim) es fs, es.length = k → History.Run profile (Login.program account c) cfg .ordinary serialize m es →
      History.Run profile (Login.program account d) cfg .ordinary serialize n fs →
      (∀ e ∈ es, (Login.attempt e).Brings) → (∀ e ∈ fs, (Login.attempt e).Brings) → Pairs (Login.Together c d) es fs →
        es.map LoginObserver.observe = fs.map LoginObserver.observe ∧ Login.Related m n := by
  induction k with
  | zero =>
    intro m n es fs size left
    rcases Login.run_last left with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl,_⟩ <;> simp at size
  | succ k ih =>
    intro m n es fs size left right brings brings' pairs
    rcases Login.run_last left with ⟨out,ok,rfl⟩ | ⟨m₀,es,e,run,rfl,last⟩ <;>
      rcases Login.run_last right with ⟨out',ok',rfl⟩ | ⟨n₀,fs,f,run',rfl,last'⟩
    · obtain ⟨n',again,same⟩ := (login_relation_start lim account c d profile cfg .ordinary serialize).2 m out ok
      cases again.symm.trans ok'
      have eq := (login_relation_start lim account c d profile cfg .ordinary serialize).1
      rw [ok,ok'] at eq
      cases eq
      exact ⟨rfl,same⟩
    · have empty : fs = [] := by
        have := pairs.1
        simp only [List.length_append,List.length_cons,List.length_nil] at this
        exact List.length_eq_zero_iff.mp (by omega)
      subst empty
      rcases Login.run_last run' with ⟨_,_,h⟩ | ⟨_,_,_,_,h,_⟩ <;> simp at h
    · have empty : es = [] := by
        have := pairs.1
        simp only [List.length_append,List.length_cons,List.length_nil] at this
        exact List.length_eq_zero_iff.mp (by omega)
      subst empty
      rcases Login.run_last run with ⟨_,_,h⟩ | ⟨_,_,_,_,h,_⟩ <;> simp at h
    · obtain ⟨before,both⟩ := pairs.last
      obtain ⟨looks,same⟩ := ih m₀ n₀ es fs (by simpa using size) run run' (fun e mem => brings e (by simp [mem]))
        (fun e mem => brings' e (by simp [mem])) before
      have now := call_public quiet same run run' (fun e mem => (brings e (by simp [mem])).entry)
        (fun e mem => (brings' e (by simp [mem])).entry) (brings e (by simp)) (brings' f (by simp)) last last' both
      exact ⟨by rw [List.map_append,List.map_append,looks,List.map_cons,List.map_cons,now.1],now.2⟩

theorem login_public_trace : Spec.login_public_trace := by
  intro lim account c d profile cfg serialize quiet
  refine ⟨(login_relation_start lim account c d profile cfg .ordinary serialize).1,fun m n es fs left right brings brings' pairs => ?_⟩
  have all := runs_public quiet _ m n es fs rfl left right brings brings' pairs
  exact ⟨all.1,all.2,all.2.machine.busy⟩

theorem login_trace_inputs : Spec.login_trace_inputs := by
  intro lim m n same room wide
  refine ⟨fun o a b left right hidden plain plain' s t fine fine' size => ?_,fun account c profile cfg serialize es run i => ?_⟩
  · have alike := same.typing o
    rw [left,right] at alike
    cases alike with
    | some alike =>
      have shape := (alike.secret hidden).1
      obtain ⟨v,here,l⟩ := Option.bind_eq_some_iff.mp left
      obtain ⟨w,there,r⟩ := Option.bind_eq_some_iff.mp right
      exact .step (.native o here there (.text l r
        (login_relation_plain.1 lim a.input b.input s t room wide plain plain' shape.shape fine fine' size).1))
  · cases h : History.advance profile (Login.program account c) m i .ordinary with
    | ok x => exact ⟨_,_,.step run h,rfl,rfl⟩
    | error e => exact ⟨_,_,.rejected run (.input h),rfl,rfl⟩

end LeanGtk.Proofs
