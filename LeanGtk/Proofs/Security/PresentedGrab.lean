import LeanGtk.Spec.Security.PresentedGrab

/-! # Who holds the pointer (Plan.md §4.6 H-1, H-4, H-8, §3.3, review/PLAN.md §6) -/

namespace LeanGtk.Proofs
open Presented

private theorem only_owner {μ : Type} {lim : Limits} {all : List (Grab.Delivery μ lim)}
    {held : Option Grab.Token} (h : Grab.Paired none all held) : Spec.OnlyOwner all held := by
  constructor
  · rintro pre d rest b rfl last
    obtain ⟨before,r,p,mid,eq,own,_,all⟩ := h.pressed last
    exact ⟨before,r,p,mid,eq,own,all⟩
  · rintro k rfl
    rcases h.opened with ⟨no,_⟩ | ⟨pre,r,p,mid,eq,own,_,all⟩
    · cases no
    · exact ⟨pre,r,p,mid,eq,own,all⟩

/-- Induction over the run, with one list of deliveries for each entry. -/
theorem grab_trace : Spec.grab_trace := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run o held
  obtain ⟨all,trace,holds⟩ := run.handled o
  have paired : Grab.Paired none all held := by
    unfold Windows.History.Handled at holds
    simp only [held]
    cases stored : m.state.windows[o]? with
    | none => rw [stored] at holds; exact holds
    | some w => rw [stored] at holds; exact holds.2
  exact ⟨all,trace,fun _ other => other.unique trace,paired,only_owner paired⟩

/-- The same for the runtime of one window. -/
theorem grab_trace_single : Spec.grab_trace_single := by
  intro σ μ ε ρ lim p cfg mode model initial s out entries run held
  obtain ⟨all,trace,holds⟩ := run.traced
  exact ⟨all,trace,fun _ other => other.unique trace,holds.2,only_owner holds.2⟩

/-- `Route.held_sent` for a live holder and `Route.lost_sent` for a lost one. -/
theorem grab_continues : Spec.grab_continues := by
  intro μ α lim cfg s e h ctx held shown kind
  have calm : e.raw.resets = false := by rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> rw [eq] <;> rfl
  refine ⟨fun q live => ⟨Grab.refresh_owner _ _ _ live,?_⟩,
    fun lost => Route.lost_sent cfg s e h ctx held shown lost kind⟩
  have given := Route.held_sent cfg s e h ctx q held shown live calm
  obtain ⟨raw,y⟩ := e
  rcases kind with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · exact given
  · exact given

/-- What is held afterwards was pressed in the trace, and `Route.native_down` finds the press. -/
theorem grab_begins : Spec.grab_begins := by
  intro σ μ ε ρ lim p s raw free t began
  have anchored : s.host.route.Anchored := fun h held => by rw [free] at held; cases held
  have paired := Runtime.receiveInput_sent p s (.native raw) anchored
  rw [free,began] at paired
  rcases paired.opened with ⟨no,_⟩ | ⟨pre,r,place,mid,eq,own,_,_⟩
  · cases no
  have mem : (⟨r,.down t.button place⟩ : Grab.Delivery μ lim) ∈ Runtime.inputSent s (.native raw : HostInput μ ρ) := by
    rw [eq]; simp
  obtain ⟨root,press,rfl,down,shown,clamped,hit,_⟩ := Route.native_down _ _ _ _ _ _ _ mem rfl
  exact ⟨press,place,r,rfl,down,clamped,
    by simp only [freshHit,Route.context,shown,Option.map_some,Option.bind_some]; exact hit,own⟩

/-- `Route.present_holder`, with `Grab.refresh_none` for the reason. -/
theorem grab_ends : Spec.grab_ends := by
  intro σ μ lim s h anchored held
  obtain ⟨shownRoot,shown,_⟩ := anchored h held
  have ended (cfg : Route.Config μ lim SecureAction.State) :
      Route.settled cfg s.host.route = [⟨h.recipient,.cancel h.button⟩] := by
    simp [Route.settled,Route.context,shown,held,Grab.finish_deliveries]
  refine ⟨ended _,?_,?_⟩
  · intro root routing ctx
    refine ⟨?_,?_,Grab.refresh_none ctx h.recipient⟩
    all_goals
      unfold Runtime.drawnSent
      dsimp only
      cases scale : s.rescaling with
      | some k => simp [ended]
      | none => ?_
    all_goals
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      have cases' := Route.present_holder (fresh := s.renewal == .due) routing s.host.route 0 root h held
    · exact cases'.imp (fun ⟨_,_,empty,_⟩ => empty) (fun ⟨_,one,_⟩ => one)
    · rcases cases' with ⟨q,live,empty,_,outer,own⟩ | ⟨lost,one,_⟩
      · exact ⟨fun _ => ⟨trivial,q,live,outer,
          fun yes => (own yes).imp id fun ⟨over,says⟩ => ⟨(SecureAction.clear_iff ..).mp over,says⟩⟩,fun _ => empty⟩
      · constructor
        · intro empty
          rw [show Route.presentSent (Host.routing s.cfg.host []) s.host.route root = _ from one] at empty
          cases empty
        · rintro ⟨_,q,live,outer,own⟩
          rcases lost with gone | ⟨q',live',bad⟩
          · cases gone.symm.trans live
          · cases Option.some.inj (live'.symm.trans live)
            rcases bad with secret | ⟨secret,wrong⟩
            · obtain ⟨a,mem,yes⟩ := List.any_eq_true.mp secret
              exact Bool.noConfusion (yes.symm.trans (outer a mem))
            · obtain ⟨approved,over,says⟩ := own secret
              rcases wrong with no | covered | ⟨p,kept,other⟩
              · exact absurd approved no
              · exact Bool.noConfusion (covered.symm.trans ((SecureAction.clear_iff ..).mpr over))
              · exact absurd (says p kept) other
  · intro n accept at' reason eligible
    obtain ⟨accepted,_,self,around⟩ := eligible
    rcases reason with ⟨a,mem,bad⟩ | no
    · have allows : HitTarget.Allows a at' := by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact self
        · exact around a mem
      simp only [HitTarget.Allows] at allows
      simp_all
    · rw [no] at accepted
      cases accepted

/-- By cases on the input and on the branch of the publisher. -/
theorem grab_quiet : Spec.grab_quiet := by
  intro σ μ ε ρ lim p mode
  refine ⟨?_,?_,?_,?_,fun cfg r id => (Route.quiet_grab cfg r).1 id⟩
  · intro s i anchored other still
    have none : Runtime.inputSent s i = [] := by
      cases i with
      | native raw => exact absurd rfl (other raw)
      | clock t => exact absurd rfl (still t)
      | _ => rfl
    have paired := Runtime.receiveInput_sent p s i anchored
    rw [none] at paired
    refine ⟨none,?_⟩
    generalize Grab.token _ = a at paired ⊢
    generalize Grab.token _ = b at paired ⊢
    cases paired
    rfl
  · intro s t h anchored held r late i
    rw [show (Runtime.receiveInput p s i).state.route = _ from Host.clock_route _ _ _ _ t]
    exact Route.clock_ends _ s.dispatchHost.route _ h anchored held
  · intro incoming w anchored post no stays
    have did := Runtime.publish_settles mode p incoming w anchored
    change Runtime.Settles post.published _ _ post.state at did
    simp only [Runtime.Settles,no,stays,Bool.false_eq_true,↓reduceIte,Bool.false_or] at did
    split
    · rename_i gone
      exact ⟨(Runtime.publish_left mode p incoming w gone).fields.2.1,
        fun h held => (grab_ends w.state h anchored held).1⟩
    · rename_i here
      rw [ite_eq_right here] at did
      exact did
  · intro s w subs anchored post no stays
    have did := Runtime.publishWindow_settles mode s w subs anchored
    change Runtime.Settles post.published _ _ post.state at did
    simp only [Runtime.Settles,no,stays,Bool.false_eq_true,↓reduceIte,Bool.false_or] at did
    split
    · rename_i gone
      exact ⟨(Runtime.publishWindow_left mode s w subs gone).fields.2.1,
        fun h held => (grab_ends s h anchored held).1⟩
    · rename_i here
      rw [ite_eq_right here] at did
      exact did

/-- By the lemmas of the router about its dispatch. -/
theorem grab_heard : Spec.grab_heard :=
  fun cfg s now => ⟨fun raw => Route.batch_heard cfg s now raw,
    fun root _ => Route.present_heard cfg s now root,fun ratio => Route.ended_heard cfg s ratio⟩

/-- By the lemmas of the router about its messages. -/
theorem grab_speakers : Spec.grab_speakers :=
  ⟨fun cfg s now raw => Route.batch_speakers cfg s now raw,
    fun id slot b p => Route.controls_silent id slot b p⟩

/-- By `Route.native_click`. -/
theorem grab_click : Spec.grab_click :=
  fun cfg s now later root p p' q q' r m a b c d e f g h i j k l n o x y z =>
    Route.native_click cfg s now later root p p' q q' r m a b c d e f g h i j k l n o x y z

/-- By `Route.calls_pressed`. -/
theorem secure_click_message : Spec.secure_click_message := by
  intro μ α lim cfg s d p b q tap token default up kept
  obtain ⟨r,sig⟩ := d
  cases up
  rw [← EventDispatch.emission_messages,Route.calls_pressed cfg token s.approvedCommand r p kept default]
  cases tap <;> cases EventDispatch.soundPath r.target <;> cases said : p.tap <;> simp [Grab.Press.said,said]

/-- By `Route.deliver_hold` and `Route.present_hold`. -/
theorem secure_message_kept : Spec.secure_message_kept := by
  intro μ α lim cfg s
  constructor
  · intro e g t used held
    rcases Route.deliver_hold cfg s e g held with ⟨same,oath,kept⟩ | ⟨p,ctx,r,eq,down,shown,hit,own,_,oath,kept⟩
    · exact .inl ⟨same,kept,congrArg (·.2.2) oath⟩
    · exact .inr ⟨p,ctx,r,eq,down,shown,hit,own,kept,congrArg (·.2.2) oath⟩
  · intro now root fresh t
    rcases Route.present_hold (fresh := fresh) cfg s now root with gone | ⟨same,_⟩
    · exact .inl gone
    · exact .inr ⟨congrArg (·.1.1) same,congrArg (·.1.2) same,congrArg (·.2.2.2) same⟩

/-- By `Route.present_changed` and `Route.present_contest`. -/
theorem secure_change_ends : Spec.secure_change_ends := by
  intro μ α lim cfg s now root fresh ctx t
  refine ⟨fun h p q held kept secure live other => ?_,fun c q here secure live other =>
    Route.present_contest cfg s now root here secure live other⟩
  exact Route.present_changed cfg s now root held kept secure live other

/-- By `Route.native_kept_click`. -/
theorem secure_click_counts : Spec.secure_click_counts := by
  intro μ α lim cfg s now root h p release place r q default shown held kept primary idle still unclaimed open' up clamped soon unspent ctx
    live control front own token m said
  exact Route.native_kept_click cfg s now root h p release place r q default shown held kept primary idle still unclaimed open' up
    clamped soon unspent live control front own m said

/-- By `Route.held_sent` and `Route.after_cancel`. -/
theorem secure_stamps_short : Spec.secure_stamps_short := by
  intro μ α lim cfg s h p ctx q release held kept shown live up long
  have late : q.overheld release = true := by
    simp only [Grab.Recipient.overheld,Grab.refresh_press _ _ _ live,Grab.refresh_spent _ _ _ live,kept,Option.any_some,
      Bool.or_eq_true]
    refine long.imp_right fun ⟨a,b,first,last,far⟩ => ?_
    simp only [Grab.tooLong,first,last,decide_eq_true_eq]
    exact far
  have given := Route.held_sent cfg s ⟨.pointer release,false⟩ h ctx q held shown live rfl
  simp only [up,↓reduceIte,late,Bool.or_true] at given
  exact ⟨given,fun fits => Route.after_cancel cfg s _ fits given⟩

/-- Induction over the history of the scoped budgets, with one list of deliveries for each entry. -/
theorem scoped_grab_trace : Spec.scoped_grab_trace := by
  intro σ μ ε ρ lim profile config p cfg mode m entries run o held
  obtain ⟨_,all,_,trace,_,holds⟩ := run.seen o
  have paired : Grab.Paired none all held := by
    unfold Windows.History.Handled at holds
    simp only [held]
    cases stored : m.state.windows[o]? with
    | none => rw [stored] at holds; exact holds
    | some w => rw [stored] at holds; exact holds.2
  exact ⟨all,trace,fun _ other => other.unique trace,paired,only_owner paired⟩

end LeanGtk.Proofs
