import LeanGtk.Text.Unicode.Tables.Properties

/-!
# Extended grapheme clusters (Plan.md §4.4 T-2, §9)

[Unicode 17.0.0, UAX #29 revision 47, §3.1.1](https://www.unicode.org/reports/tr29/tr29-47.html#Grapheme_Cluster_Boundary_Rules).
One left-to-right fold carries the previous grapheme class, the parity of an RI run,
and the suffix states for Indic conjuncts and emoji. The rules never rescan a cluster.
Segmentation preserves the input's exact scalar sequence without normalization.
-/

namespace LeanGtk.Grapheme

open Unicode

private structure Context where
  prev : String := ""
  oddRI : Bool := false
  -- GB9c: a consonant followed by InCB Extend or Linker characters, with at least
  -- one Linker required before joining the next consonant.
  consonant : Bool := false
  linked : Bool := false
  -- GB11: Extended_Pictographic Extend*, and that same suffix followed by ZWJ.
  pict : Bool := false
  joined : Bool := false

private def control (g : String) : Bool :=
  g == "CR" || g == "LF" || g == "Control"

private def boundary (ctx : Context) (g incb : String) (ep : Bool) : Bool :=
  let p := ctx.prev
  if p == "CR" && g == "LF" then false                                         -- GB3
  else if control p || control g then true                                      -- GB4/5
  else if p == "L" && (g == "L" || g == "V" || g == "LV" || g == "LVT") then false -- GB6
  else if (p == "LV" || p == "V") && (g == "V" || g == "T") then false          -- GB7
  else if (p == "LVT" || p == "T") && g == "T" then false                       -- GB8
  else if g == "Extend" || g == "ZWJ" then false                                -- GB9
  else if g == "SpacingMark" || p == "Prepend" then false                        -- GB9a/b
  else if ctx.linked && incb == "Consonant" then false                           -- GB9c
  else if ctx.joined && ep then false                                            -- GB11
  else if ctx.oddRI && g == "Regional_Indicator" then false                       -- GB12/13
  else true                                                                      -- GB999

private def advance (ctx : Context) (g incb : String) (ep : Bool) : Context where
  prev := g
  oddRI := g == "Regional_Indicator" && !ctx.oddRI
  consonant := incb == "Consonant" ||
    (ctx.consonant && (incb == "Extend" || incb == "Linker"))
  linked := (ctx.linked && incb == "Extend") || (ctx.consonant && incb == "Linker")
  pict := ep || (ctx.pict && g == "Extend")
  joined := ctx.pict && g == "ZWJ"

-- The last cluster is at the head. GB1 starts a cluster even for an initial extender.
private def insert (br : Bool) (c : Char) : List String → List String
  | [] => [String.singleton c]
  | g :: rest => if br then String.singleton c :: g :: rest else g.push c :: rest

private structure State where
  ctx : Context := {}
  rev : List String := []

private def step (st : State) (c : Char) : State :=
  let g := graphemeBreak c.toNat
  let incb := indicConjunctBreak c.toNat
  let ep := extendedPictographic c.toNat
  ⟨advance st.ctx g incb ep, insert (boundary st.ctx g incb ep) c st.rev⟩

/-- The input's extended grapheme clusters, in order. Empty input yields an empty array.
GB2 needs no flush because the most recent cluster is already in the result. -/
def clusters (s : String) : Array String :=
  (s.foldl step {}).rev.reverse.toArray

private theorem insert_join (gs : List String) (br : Bool) (c : Char) :
    String.join (insert br c gs).reverse = (String.join gs.reverse).push c := by
  cases gs <;> cases br <;>
    simp only [insert, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.reverse_nil,
      String.join_append, String.join_cons, String.join_nil, String.append_empty,
      String.empty_append, String.push_eq_append, String.append_assoc]

private theorem insert_nonempty {gs : List String} (h : ∀ g ∈ gs, g ≠ "")
    (br : Bool) (c : Char) : ∀ g ∈ insert br c gs, g ≠ "" := by
  cases gs <;> cases br <;> simp_all [insert]

private theorem partition_fold (cs : List Char) (st : State) (h : ∀ g ∈ st.rev, g ≠ "") :
    String.join (cs.foldl step st).rev.reverse = String.join st.rev.reverse ++ String.ofList cs ∧
    ∀ g ∈ (cs.foldl step st).rev, g ≠ "" := by
  induction cs generalizing st with
  | nil => exact ⟨by simp, h⟩
  | cons c cs ih =>
    rw [List.foldl_cons]
    have hn : ∀ g ∈ (step st c).rev, g ≠ "" := insert_nonempty h _ c
    obtain ⟨hj, hall⟩ := ih (step st c) hn
    refine ⟨?_, hall⟩
    rw [hj]
    simp only [step, insert_join, String.ofList_cons, String.push_eq_append, String.append_assoc]

/-- T-2. Concatenation recovers the exact input, and every cluster is nonempty. -/
theorem partition (s : String) :
    String.join (clusters s).toList = s ∧ ∀ g ∈ clusters s, g ≠ "" := by
  have h := partition_fold s.toList {} (by simp)
  simpa [clusters, String.foldl_eq_foldl_toList, String.join_nil] using h

-- What `clusters_inner` says about one cluster.
private def Inner (g : String) : Prop :=
  ∃ r rest, g.toList = r :: rest ∧ ∀ c ∈ rest, control (graphemeBreak c.toNat) = true → graphemeBreak r.toNat = "CR"

private theorem inner_step {st : State} (all : ∀ g ∈ st.rev, Inner g)
    (last : st.ctx.prev = "CR" → ∀ g ∈ st.rev.head?, ∃ r rest, g.toList = r :: rest ∧ graphemeBreak r.toNat = "CR")
    (c : Char) : (∀ g ∈ (step st c).rev, Inner g) ∧
      ((step st c).ctx.prev = "CR" → ∀ g ∈ (step st c).rev.head?, ∃ r rest, g.toList = r :: rest ∧ graphemeBreak r.toNat = "CR") := by
  have single : Inner (String.singleton c) := ⟨c,[],by simp,by simp⟩
  obtain ⟨ctx,rev⟩ := st
  simp only [step,advance] at *
  cases rev with
  | nil => exact ⟨by simpa [insert] using single,fun is g mem => by simp [insert] at mem; subst mem; exact ⟨c,[],by simp,is⟩⟩
  | cons g gs =>
    generalize br : boundary ctx (graphemeBreak c.toNat) (indicConjunctBreak c.toNat) (extendedPictographic c.toNat) = b
    cases b with
    | true =>
      refine ⟨?_,fun is g mem => by simp [insert] at mem; subst mem; exact ⟨c,[],by simp,is⟩⟩
      intro x mem
      simp only [insert,↓reduceIte,List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact single
      · exact all x (List.mem_cons.mpr mem)
    | false =>
      -- A control character joins only as LF after CR.
      have why : control (graphemeBreak c.toNat) = true → ctx.prev = "CR" ∧ graphemeBreak c.toNat = "LF" := by
        intro is
        unfold boundary at br
        dsimp only at br
        split at br
        · rename_i h; simpa using h
        · simp [is] at br
      obtain ⟨r,rest,text,inside⟩ := all g (.head _)
      refine ⟨?_,fun is => ?_⟩
      · intro x mem
        simp only [insert,Bool.false_eq_true,↓reduceIte,List.mem_cons] at mem
        rcases mem with rfl | mem
        · refine ⟨r,rest ++ [c],by simp [text],fun d mem ctl => ?_⟩
          rcases List.mem_append.mp mem with mem | mem
          · exact inside d mem ctl
          · cases List.mem_singleton.mp mem
            obtain ⟨r',_,text',cr⟩ := last (why ctl).1 g rfl
            rw [text] at text'
            cases text'
            exact cr
        · exact all x (.tail _ mem)
      · have := (why (by simp [control,is])).2
        rw [is] at this
        exact absurd this (by decide)

/-- **Which characters a cluster can have behind its first one.** A control character is there only as LF after CR,
and then the cluster begins with CR. -/
theorem clusters_inner (s : String) : ∀ g ∈ clusters s, ∃ r rest, g.toList = r :: rest ∧
    ∀ c ∈ rest, graphemeBreak c.toNat ∈ ["CR","LF","Control"] → graphemeBreak r.toNat = "CR" := by
  have fold (cs : List Char) (st : State) (all : ∀ g ∈ st.rev, Inner g)
      (last : st.ctx.prev = "CR" → ∀ g ∈ st.rev.head?, ∃ r rest, g.toList = r :: rest ∧ graphemeBreak r.toNat = "CR") :
      ∀ g ∈ (cs.foldl step st).rev, Inner g := by
    induction cs generalizing st with
    | nil => exact all
    | cons c cs ih => exact ih _ (inner_step all last c).1 (inner_step all last c).2
  intro g mem
  obtain ⟨r,rest,text,inside⟩ := fold s.toList {} (by simp) (by simp) g (by
    simpa [clusters,String.foldl_eq_foldl_toList] using mem)
  exact ⟨r,rest,text,fun c mem ctl => inside c mem (by simpa [control,or_assoc] using ctl)⟩

private def plain (ctx : Context) : Prop :=
  (ctx.prev = "" ∨ ctx.prev = "Other" ∨ ctx.prev = "Control" ∨ ctx.prev = "LF") ∧
    ctx.linked = false ∧ ctx.joined = false

private theorem simple_step (st : State) (c : Char) (prev : plain st.ctx)
    (ok : (graphemeBreak c.toNat = "Other" ∨ graphemeBreak c.toNat = "Control" ∨
      graphemeBreak c.toNat = "LF") ∧ indicConjunctBreak c.toNat = "None") :
    plain (step st c).ctx ∧ (step st c).rev = String.singleton c :: st.rev := by
  obtain ⟨classify,incb⟩ := ok
  obtain ⟨prior,linked,joined⟩ := prev
  have br : boundary st.ctx (graphemeBreak c.toNat) (indicConjunctBreak c.toNat)
      (extendedPictographic c.toNat) = true := by
    rcases classify with h | h | h <;>
      rcases prior with p | p | p | p <;>
        simp [boundary,control,p,h,incb,joined,linked]
  constructor
  · rcases classify with h | h | h <;> simp [plain,step,advance,h,incb]
  · simp only [step,br]
    cases st.rev <;> rfl

private theorem singleton_fold (cs : List Char) (st : State) (prev : plain st.ctx)
    (all : ∀ c ∈ cs, (graphemeBreak c.toNat = "Other" ∨ graphemeBreak c.toNat = "Control" ∨
      graphemeBreak c.toNat = "LF") ∧ indicConjunctBreak c.toNat = "None") :
    (cs.foldl step st).rev.reverse = st.rev.reverse ++ cs.map String.singleton := by
  induction cs generalizing st with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨next,rev⟩ := simple_step st c prev (all _ List.mem_cons_self)
    rw [List.foldl_cons,ih _ next (fun x h => all x (List.mem_cons_of_mem _ h)),rev]
    simp

/-- A sequence of Other, Control and LF scalars with no Indic conjunct
property has a boundary before each scalar. Excluding CR prevents GB3
from joining a following LF. The suffix state stays private to the fold. -/
theorem clusters_singletons (s : String)
    (all : ∀ c ∈ s.toList, (graphemeBreak c.toNat = "Other" ∨ graphemeBreak c.toNat = "Control" ∨
      graphemeBreak c.toNat = "LF") ∧ indicConjunctBreak c.toNat = "None") :
    (clusters s).toList = s.toList.map String.singleton := by
  simpa [clusters,String.foldl_eq_foldl_toList] using
    singleton_fold s.toList {} (by simp [plain]) all

end LeanGtk.Grapheme
