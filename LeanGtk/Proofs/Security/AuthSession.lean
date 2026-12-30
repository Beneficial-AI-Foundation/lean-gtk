import LeanGtk.Spec.Security.AuthSession

/-! # Proofs about sessions of trusted authentication (Plan.md §4.11 C-1, C-5, review/PLAN.md §5) -/

namespace LeanGtk.Proofs
open Authentication

/-- The free state permits the request, and the fitting reply passes every check. -/
theorem auth_request_served : Spec.auth_request_served := by
  intro lim cfg log s _ free env owner id a channel ledger live listed connected record pressed fresh fits
  exact step_serves cfg s free env owner id a channel ledger live listed connected record pressed fresh fits

/-- A window of a new application, a press of a key and one listed purpose. -/
private theorem served_once : ∃ (cfg : Config) (log : List (Turn .default)) (s : State .default),
    Run cfg log s ∧ ∃ x ∈ told log, x.outcome = .success := by
  let w : WindowSpec Unit := {title := "",content := (pure ⟨⟩ : ViewM Unit PUnit)}
  have declared : ∃ ws : WindowSet Unit, w ∈ ws.windows := by
    refine ⟨by constructor; case windows => exact [w]
               all_goals simp,?_⟩
    simp
  obtain ⟨ws,mem⟩ := declared
  let owner : WindowRoster.Owner := ⟨w.key,1⟩
  let press : Event := ⟨.key {physical := 22,logical := .character 'a',down := true},false⟩
  let token := (Activation.State.initial.observe press).2.get rfl
  let ledger := (Activation.State.initial.observe press).1
  let channel : Channel := ⟨"s","o","a"⟩
  let cfg : Config := {patience := 1,purposes := [⟨"p"⟩]}
  let env : Reading := ⟨WindowRoster.advance WindowRoster.empty ws,fun _ => some ledger,0,some channel⟩
  have live : env.roster.live owner = true := first_live ws w mem
  obtain ⟨r,_,_,_,_,_,good⟩ := auth_request_served .default cfg [] .initial .start rfl env owner 0
    ⟨⟨"p"⟩,token⟩ channel ledger live (by simp [cfg]) rfl rfl rfl (Nat.zero_le _) (by decide)
  have told := good env live rfl (Nat.zero_le _)
  exact ⟨cfg,_,_,(Run.start.turn env _).turn env _,_,by
    simp only [Authentication.told,List.flatMap_append,List.mem_append]
    right
    simp only [List.flatMap_singleton]
    rw [told]
    exact List.mem_singleton_self _,rfl⟩

/-- Count the numbers over the whole history, and follow each notice back to the turn that asked. -/
theorem auth_reply_once : Spec.auth_reply_once := by
  refine ⟨fun lim cfg log s run => ⟨run.counted.2.1,run.counted.2.2,fun pre turn post eq x mem => ?_⟩,served_once⟩
  obtain ⟨before,out⟩ := run.prior eq
  obtain ⟨gone,from_⟩ := step_told cfg turn.env turn.before turn.input x (out ▸ mem)
  refine ⟨fun later there y member same => ?_,?_,gone⟩
  · have once := run.counted.2.1
    rw [eq] at once
    simp only [told,List.flatMap_append,List.flatMap_cons,List.map_append,List.nodup_append] at once
    exact once.2.1.2.2 _ (List.mem_map_of_mem mem) _
      (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨later,there,member⟩)) same.symm
  · rcases from_ with ⟨r,waits,n,o,e⟩ | ⟨a,input,n⟩
    · obtain ⟨asked,there,_,a,input,p⟩ := before.asked waits
      exact ⟨asked,List.mem_append_left _ there,a,by rw [o,e]; exact input,n.trans p.number⟩
    · exact ⟨turn,List.mem_append_right _ (List.mem_singleton_self _),a,input,n⟩

/-- The step that accepts gives the matches, the history gives the request. -/
theorem auth_owner_live : Spec.auth_owner_live := by
  intro lim cfg log s run pre turn post eq
  obtain ⟨before,out⟩ := run.prior eq
  rw [out]
  refine ⟨fun ⟨x,mem,good⟩ => step_success cfg _ _ _ x mem good,fun ok => ?_⟩
  obtain ⟨r,x,o,waits,input,m,means,told⟩ := step_accepted cfg _ _ _ ok
  obtain ⟨asked,there,sent,a,wrote,p⟩ := before.asked waits
  obtain ⟨ledger,record,pressed⟩ := p.pressed
  have time := Nat.max_le.mp m.time
  exact ⟨r,x,o,waits,input,m.live,m.channel,m.connected,m.purpose,m.number,time.1,time.2,means,told,
    asked,there,sent,a,ledger,wrote,p.purpose.symm,p.purpose ▸ p.listed,p.connected,p.live,record,pressed,
    p.deadline⟩

/-- The first unspent press only grows, and a sent request needs one at or above it. -/
theorem auth_press_once : Spec.auth_press_once := by
  intro lim cfg log s run pre turn post r eq sent
  obtain ⟨before,out⟩ := run.prior eq
  obtain ⟨a,input,p,_⟩ := step_sent cfg _ _ _ r (out ▸ sent)
  refine ⟨p.purpose ▸ p.listed,r.owner,r.effect,a,input,fun earlier there q was owner id b wrote => ?_⟩
  exact Nat.lt_of_lt_of_le (before.spent earlier there q was owner id b wrote) p.fresh

end LeanGtk.Proofs
