import LeanGtk.Spec.Security.NativeRequests

/-! # The first native resources of an X11 launch: proofs (Plan.md §4.11 C-0, review/PLAN.md §9b) -/

namespace LeanGtk.Proofs
open X11 X11.Native Spec.NativeRequests

private theorem display_iff {grant : Native.Grant} {n : Nat} :
    grant.displays.permits n = true ↔ DisplayGranted grant n := by
  cases h : grant.displays <;> simp only [Displays.permits,DisplayGranted,h] <;> grind

private theorem file_iff {grant : Native.Grant} {p : String} :
    grant.authority.permits p = true ↔ FileGranted grant p := by
  cases h : grant.authority <;> simp only [Authorities.permits,FileGranted,h] <;> grind

private theorem connect_permitted {grant : Native.Grant} (r : Request grant) :
    Permitted grant (.connectDisplay r.plan.connect) := by
  simp only [Permitted,r.plan_number]
  exact display_iff.mp r.display

private theorem read_permitted {grant : Native.Grant} (r : Request grant) {read : AuthorityRead}
    (h : r.plan.authority = some read) : Permitted grant (.readAuthority read) := by
  simp only [Request.plan,Option.map_eq_some_iff] at h
  obtain ⟨s,eq,rfl⟩ := h
  exact ⟨file_iff.mp (r.authority s eq),rfl⟩

theorem native_plan_permitted : Spec.native_plan_permitted := by
  intro grant address configured env r _
  refine ⟨fun op mem => ?_,r.plan.authority,rfl⟩
  simp only [Plan.operations,List.mem_append,Option.mem_toList,Option.map_eq_some_iff,
    List.mem_singleton] at mem
  rcases mem with ⟨read,h,rfl⟩ | rfl
  · exact read_permitted r h
  · exact connect_permitted r

section
variable {m : Type → Type} [Monad m] {φ σ μ ε ρ τ : Type}

private theorem acquire_congr (ops : Driver.XHost.Ops m φ μ ε ρ τ) (cfg : Driver.Config)
    {grant : Native.Grant} (decision : Except Refusal (Request grant))
    (launch : φ → X11.Backend.Config μ .default → ByteArray → ByteArray → m Driver.Stats)
    (read : AuthorityRead → m (ByteArray × ByteArray))
    (display : DisplayConnect → (φ → m Driver.Stats) → m Driver.Stats)
    (sameRead : ∀ r, Permitted grant (.readAuthority r) → read r = ops.credentials r)
    (sameDisplay : ∀ c, Permitted grant (.connectDisplay c) → display c = ops.display c) :
    Driver.XHost.acquire {ops with credentials := read,display := display} cfg decision launch =
      Driver.XHost.acquire ops cfg decision launch := by
  unfold Driver.XHost.acquire
  cases decision with
  | error e => rfl
  | ok r =>
    simp only [sameDisplay _ (connect_permitted r)]
    cases h : r.plan.authority with
    | none => rfl
    | some a => simp only [sameRead a (read_permitted r h)]

private theorem with_congr (ops : Driver.XHost.Ops m φ μ ε ρ τ) (cfg : Driver.Config) (grant : Native.Grant)
    (launch : φ → X11.Backend.Config μ .default → ByteArray → ByteArray → m Driver.Stats)
    (read : AuthorityRead → m (ByteArray × ByteArray))
    (display : DisplayConnect → (φ → m Driver.Stats) → m Driver.Stats)
    (sameRead : ∀ r, Permitted grant (.readAuthority r) → read r = ops.credentials r)
    (sameDisplay : ∀ c, Permitted grant (.connectDisplay c) → display c = ops.display c) :
    Driver.XHost.withDisplay {ops with credentials := read,display := display} cfg grant launch =
      Driver.XHost.withDisplay ops cfg grant launch := by
  unfold Driver.XHost.withDisplay
  simp only [acquire_congr ops cfg _ launch read display sameRead sameDisplay]
end

theorem native_start_permitted : Spec.native_start_permitted := by
  intro m _ φ σ μ ε ρ τ cfg read display
  refine ⟨fun ops p mode bus sameRead sameDisplay => ?_,
    fun ops profile p access grant sameRead sameDisplay => ?_⟩
  · obtain ⟨launch,h⟩ := Driver.XHost.connect_reopen ops p cfg mode bus
    exact (h read display).trans ((with_congr ops cfg _ launch read display sameRead sameDisplay).trans
      (h ops.credentials ops.display).symm)
  · obtain ⟨launch,h⟩ := Driver.XHost.connectRestricted_reopen ops profile p cfg access grant
    refine (h read display).trans (Eq.trans ?_ (h ops.credentials ops.display).symm)
    rw [with_congr ops cfg _ launch read display sameRead sameDisplay]

theorem native_start_refused : Spec.native_start_refused := by
  intro m _ _ φ σ μ ρ τ ops profile p cfg access grant address env why allowed found refused
  unfold Driver.XHost.connectRestricted
  rw [allowed]
  unfold Driver.XHost.withDisplay
  obtain ⟨d | ⟨d,known⟩,⟨f,rfl⟩ | ⟨f,asked⟩⟩ := found
  · obtain ⟨path,f⟩ := Option.isSome_iff_exists.mp f
    rw [f] at refused
    simp only [d,f,pure_bind,refused,Driver.XHost.acquire]
  · rw [f] at refused
    simp only [d,f,asked,pure_bind,refused,Driver.XHost.acquire]
  · obtain ⟨path,f⟩ := Option.isSome_iff_exists.mp f
    rw [f] at refused
    simp only [d,known,f,pure_bind,refused,Driver.XHost.acquire]
  · rw [f] at refused
    simp only [d,known,f,asked,pure_bind,refused,Driver.XHost.acquire]

theorem native_request_exact : Spec.native_request_exact := by
  intro grant address configured env
  refine ⟨?_,fun r h => ?_⟩
  · simp only [request_isOk,display_iff,file_iff]
  · obtain ⟨a,b⟩ := request_ok.mp h
    rw [r.plan_number,← b]
    refine ⟨a,?_⟩
    simp [Request.plan,Function.comp_def]

/-! The kernel does not run `String.splitOn`, so the address of the witness is split step by step. -/

private theorem split_address : (":0".splitOn ":") = ["","0"] := by
  have one : String.splitOnAux ":0" ":" 0 0 0 [] = String.splitOnAux ":0" ":" ⟨1⟩ ⟨1⟩ 0 [""]  := by
    rw [String.splitOnAux]
    rfl
  have two : String.splitOnAux ":0" ":" ⟨1⟩ ⟨1⟩ 0 [""] = String.splitOnAux ":0" ":" ⟨1⟩ ⟨2⟩ 0 [""]  := by
    rw [String.splitOnAux]
    rfl
  have three : String.splitOnAux ":0" ":" ⟨1⟩ ⟨2⟩ 0 [""] = ["","0"]  := by
    rw [String.splitOnAux]
    rfl
  exact one.trans (two.trans three)
private theorem split_number : ("0".splitOn ".") = ["0"] := by
  have one : String.splitOnAux "0" "." 0 0 0 [] = String.splitOnAux "0" "." 0 ⟨1⟩ 0 []  := by
    rw [String.splitOnAux]
    rfl
  have two : String.splitOnAux "0" "." 0 ⟨1⟩ 0 [] = ["0"]  := by
    rw [String.splitOnAux]
    rfl
  exact one.trans two
private theorem zero_number (n : Nat) : Decimal.nat? n "0" = some 0 := by
  simp [Decimal.nat?,String.foldl_eq_foldl_toList,Decimal.next]
private theorem display_zero : Startup.display ":0" = .ok (0,0) := by
  unfold Startup.display
  have short : ¬ ":0".utf8ByteSize > 26 := by decide +kernel
  have empty : (("" : String) != "" && ("" : String) != "unix") = false := by decide +kernel
  simp only [split_address,split_number,short,empty,↓reduceIte,Bool.false_eq_true,pure,Except.pure,bind,
    Except.bind,zero_number]

theorem native_request_witness : Spec.native_request_witness := by
  refine ⟨fun grant mem => ?_,?_⟩
  · have yes : ∃ r, request grant ":0" (some "/run/app/auth") {} = .ok r :=
      request_isOk.mpr ⟨0,0,display_zero,by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl <;> exact ⟨rfl,fun s h => by cases h; rfl⟩⟩
    obtain ⟨r,h⟩ := yes
    obtain ⟨a,b⟩ := request_ok.mp h
    rw [display_zero] at a
    injection a with a
    injection a with number _
    refine ⟨r,h,?_,?_⟩
    · simp only [Request.plan,← number]; rfl
    · simp only [Request.plan,b]; rfl
  · unfold request
    rw [display_zero]
    rfl

end LeanGtk.Proofs
