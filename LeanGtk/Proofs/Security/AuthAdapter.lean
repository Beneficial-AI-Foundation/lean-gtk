import LeanGtk.Spec.Security.AuthAdapter

/-! # Proofs about the adapter for polkit (Plan.md §4.11 C-1, C-5, review/PLAN.md §5) -/

namespace LeanGtk.Proofs
open Authentication DBus DBus.Wire

section Witness
open Polkit

private def message (kind : UInt8) (serial : UInt32) (challenge : Bool) : Message := {
  endian := .little,kind,serial
  fields := [Message.field 7 "s" (.atom (.string ":1.7")),Message.field 6 "s" (.atom (.string ":1.42")),
    Message.field 8 "g" (.atom (.signature "(bba{ss})"))]
  body := [.record [.atom (.boolean !challenge),.atom (.boolean challenge),.dict []]]}

private def press : Event := ⟨.key {physical := 22,logical := .character 'a',down := true},false⟩
private def token : UserActivation := (Activation.State.initial.observe press).2.get rfl
private def spot : Place := ⟨WindowRoster.sole .main,fun _ => some (Activation.State.initial.observe press).1,0⟩
private def settings : Config := {patience := 1,purposes := [⟨"p"⟩]}

/-- An ordinary session: the bus, the service, the compositor, the request and two answers. -/
private def script : List Polkit.Input :=
  [.event (.registered ":1.42"),.event (.owner 2 service ":1.7"),.seat true,
    .effect ⟨.main,1⟩ 0 (.ask ⟨⟨"p"⟩,token⟩),.issued 1 5,.event (.returned 5 (message 2 8 true)),.issued 2 6]

private def play (s : Polkit.State .default) : List Polkit.Input → List (Moment .default) × Polkit.State .default
  | [] => ([],s)
  | i :: rest =>
    let (log,last) := play (s.step settings spot i).1 rest
    (⟨s,spot,i,(s.step settings spot i).2⟩ :: log,last)

private theorem play_run (steps : List Polkit.Input) : ∀ {log s}, Polkit.Run settings log s →
    Polkit.Run settings (log ++ (play s steps).1) (play s steps).2 := by
  induction steps with
  | nil => intro log s run; simpa [play] using run
  | cons i rest ih =>
    intro log s run
    have := ih (run.turn spot i)
    simpa [play] using this

private theorem served_once : ∃ (cfg : Config) (log : List (Moment .default)) (s : Polkit.State .default),
    Polkit.Run cfg log s ∧ ∃ x ∈ log, ∃ n ∈ x.output.told, n.outcome = .success := by
  have run := (play_run script (.start (lim := .default))).turn spot (.event (.returned 6 (message 2 9 false)))
  refine ⟨_,_,_,run,_,List.mem_append_right _ (List.mem_singleton_self _),⟨0,⟨.main,1⟩,0,.success⟩,?_,rfl⟩
  have live : WindowRoster.State.live (WindowRoster.sole .main) ⟨.main,1⟩ = true := (WindowRoster.sole_live _ _).mpr rfl
  have counts : ((Activation.State.initial.observe press).1.tick .default 0).accepts .default token = true := rfl
  have no : Polkit.read (message 2 8 true) = some ⟨false,true,false⟩ := by rfl
  have yes : Polkit.read (message 2 9 false) = some ⟨true,false,false⟩ := by rfl
  have sender : ∀ s c, Export.text (message 2 s c) 7 = some ":1.7" := fun _ _ => rfl
  have target : ∀ s c, Export.text (message 2 s c) 6 = some ":1.42" := fun _ _ => rfl
  have fits : "p".utf8ByteSize + service.utf8ByteSize + ":1.7".utf8ByteSize + ":1.42".utf8ByteSize ≤
      Limits.default.commandBytes := by decide
  have tags : (1 : UInt32) ≠ 0 ∧ (2 : UInt32) ≠ 0 ∧ (1 : UInt32) ≠ 2 ∧ (2 : UInt32) ≠ 1 := by decide
  simp [script,play,Polkit.State.step,Polkit.State.initial,State.protocol,State.hear,State.learn,State.take,State.channel,
    State.begin,Polkit.Output.told,Authentication.step,Authentication.State.initial,settle,act,ask,permit,settings,
    heard,judge,no,yes,sender,target,Stage.tag,spot,live,counts,answer,mismatch,Answer.outcome?,Request.notice,
    Phase.busy,fits,tags]
end Witness

/-- The step that tells has the message, and the history has the two questions. -/
theorem auth_adapter_evidence : Spec.auth_adapter_evidence := by
  refine ⟨fun lim cfg log s run pre x post eq n mem good => ?_,served_once⟩
  obtain ⟨before,out⟩ := run.prior eq
  obtain ⟨⟨j,k,m,v,me,r,job,stage,serial,input,reads,yes,sender,target,channel,phase,num,purp,live,time,eq,
    challenged,issued⟩⟩ := before.evidence x.place x.input (out ▸ mem) good
  exact ⟨j,k,m,v,me,r,input,reads,yes,job,stage,serial,issued k serial,challenged,sender,target,channel,phase,num,
    purp,live,time,eq⟩

/-- A desk makes a session of the link, the link one of the adapter, and the adapter one of the protocol. -/
theorem auth_adapter_protocol : Spec.auth_adapter_protocol := by
  intro lim cfg fetched d run
  obtain ⟨log,rest,adapter,eq⟩ := run.adapter
  exact ⟨log,rest,adapter,adapter.protocol,Polkit.told_turns log,eq⟩

/-- Two facts about the open job, in every session. -/
theorem auth_adapter_question : Spec.auth_adapter_question := by
  intro lim cfg log s run c mem ask
  obtain ⟨j,me,job,_,eq⟩ := run.asking c mem ask
  exact ⟨j,me,job,eq,(run.traced j job).1⟩

/-- Without the check there is no channel, and without a channel no request is permitted. -/
theorem auth_adapter_elsewhere : Spec.auth_adapter_elsewhere := by
  refine ⟨fun lim cfg log s run never => ?_,fun ε ρ m _ door effect e a is => by simp [Door.elsewhere,is]⟩
  obtain ⟨seat,job,queue⟩ := run.unseated never
  exact ⟨job,queue,fun p owner id a => Polkit.effect_unseated cfg p s seat owner id a⟩

/-- C-1 (extension): the host has the reason, the program the outcome alone. -/
theorem auth_adapter_reason : Spec.auth_adapter_reason :=
  ⟨fun _ _ _ _ _ _ run got => run.why got,fun _ _ door _ _ same => congrArg door.outcome same,
    fun name => ⟨name.formed,name.short⟩⟩

/-- The decision is the conjunction of these comparisons. -/
theorem auth_compositor_same : Spec.auth_compositor_same := fun _ _ _ yes => Compositor.accepts_same yes

end LeanGtk.Proofs
