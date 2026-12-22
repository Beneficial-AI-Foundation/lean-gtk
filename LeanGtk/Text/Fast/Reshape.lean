import LeanGtk.Text.Shape
import LeanGtk.Text.Break

/-!
# Incremental simple shaping (Plan.md §4.12 P-3, §8.4)

Shape backwards through the last hard separator, including the separator itself.
Only reuse earlier clusters if the resulting kerning context is empty and their
full grapheme sequence still matches. A changed CRLF or other Unicode boundary
therefore never relies on a guessed scalar cut. Each successful request retains
at most one prefix of its checked input.
-/

namespace LeanGtk.TextReshape

open Shape (scan cluster Next)
variable {lim : Limits}

/-- One prefix before a separator, keyed by font chain, size and the exact
graphemes in scan order. The retained clusters are in reading order. -/
structure Cache (fonts : Fallback lim) where
  private size : Len
  private key : List String
  private output : List (ShapedCluster lim)
  private valid : ∃ next, scan (cluster fonts size) key none [] = .ok (output,next)
  /-- True if the latest request reused this prefix. -/
  reused : Bool

/-- Number of shaped clusters retained before the final separator. -/
def Cache.count {fonts : Fallback lim} (c : Cache fonts) : Nat := c.output.length

private theorem scan_append {α β σ : Type} (f : α → σ → Result (β × σ))
    (xs ys : List α) (s : σ) (out : List β) :
    scan f (xs ++ ys) s out =
      match scan f xs s out with
      | .error e => .error e
      | .ok (bs,t) => scan f ys t bs := by
  induction xs generalizing s out with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, scan]
    split
    · rfl
    · exact ih _ _

private theorem scan_out {α β σ : Type} (f : α → σ → Result (β × σ))
    (xs : List α) (s : σ) (out tail : List β) :
    scan f xs s (out ++ tail) =
      match scan f xs s out with
      | .error e => .error e
      | .ok (bs,t) => .ok (bs ++ tail,t) := by
  induction xs generalizing s out with
  | nil => rfl
  | cons x xs ih =>
    simp only [scan]
    split
    · rfl
    · exact ih _ (_ :: out)

private def cut (xs : List String) : { pair : List String × List String //
    xs = pair.1 ++ pair.2 } :=
  let soft := fun g : String => !LineBreak.mandatory [⟨g,0⟩] []
  let last := xs.takeWhile soft
  have h : xs = last ++ xs.dropWhile soft := List.takeWhile_append_dropWhile.symm
  match hs : xs.dropWhile soft with
  | [] => ⟨(xs,[]), by simp⟩
  | g :: gs => ⟨(last ++ [g],gs), by rw [hs] at h; simpa using h⟩

private def resume (fonts : Fallback lim) (old : Option (Cache fonts)) (size : Len)
    (key : List String) (s : Next lim) (tail : List (ShapedCluster lim)) :
    Result (ShapedRun lim × Option (Cache fonts)) :=
  match s, key with
  | none, g :: gs =>
    let xs := g :: gs
    match old with
    | some c =>
      if c.size = size ∧ c.key = xs then
        .ok (⟨fonts,size,c.output ++ tail⟩, some {c with reused := true})
      else fresh fonts size xs tail
    | none => fresh fonts size xs tail
  | _, _ =>
    match scan (cluster fonts size) key s tail with
    | .error e => .error e
    | .ok (cs,_) => .ok (⟨fonts,size,cs⟩,none)
where
  fresh (fonts : Fallback lim) (size : Len) (xs : List String) (tail : List (ShapedCluster lim)) :
      Result (ShapedRun lim × Option (Cache fonts)) :=
    match h : scan (cluster fonts size) xs none [] with
    | .error e => .error e
    | .ok (cs,t) =>
      .ok (⟨fonts,size,cs ++ tail⟩,some ⟨size,xs,cs,⟨t,h⟩,false⟩)

-- Delay segmentation until the limits and font size have been checked.
private def getCore (fonts : Fallback lim) (old : Option (Cache fonts)) (size : Len)
    (text : String) (segments : Unit → Array String) :
    Result (ShapedRun lim × Option (Cache fonts)) := do
  lim.check .paragraphBytes text.utf8ByteSize
  lim.check .children (fonts.others.size + 1)
  if size ≤ 0 then throw (.invalidArgument "nonpositive font size")
  let pair := (cut (segments ()).toList.reverse).val
  let (tail,s) ← scan (cluster fonts size) pair.1 none []
  resume fonts old size pair.2 s tail

/-- Shape a new string, preserving the reference checks and their error order.
Pass the returned checkpoint into the next edit for this fallback chain. -/
def get (fonts : Fallback lim) (old : Option (Cache fonts)) (size : Len) (text : String) :
    Result (ShapedRun lim × Option (Cache fonts)) :=
  getCore fonts old size text (fun _ => Grapheme.clusters text)

/-- Use certified buffer boundaries without a second segmentation pass. -/
def getSegmented (fonts : Fallback lim) (old : Option (Cache fonts)) (size : Len)
    (text : String) (gs : Array String) (_valid : gs = Grapheme.clusters text) :
    Result (ShapedRun lim × Option (Cache fonts)) :=
  getCore fonts old size text (fun _ => gs)

/-- Cached boundaries preserve both the shaped run and the next checkpoint. -/
theorem getSegmented_eq (fonts : Fallback lim) (old : Option (Cache fonts)) (size : Len)
    (text : String) (gs : Array String) (h : gs = Grapheme.clusters text) :
    getSegmented fonts old size text gs h = get fonts old size text := by
  subst gs
  rfl

private def result (fonts : Fallback lim) (size : Len)
    (x : Result (List (ShapedCluster lim) × Next lim)) : Result (ShapedRun lim) :=
  match x with
  | .error e => .error e
  | .ok (cs,_) => .ok ⟨fonts,size,cs⟩

private theorem fresh_eq (fonts : Fallback lim) (size : Len) (xs : List String)
    (tail : List (ShapedCluster lim)) :
    (resume.fresh fonts size xs tail).map Prod.fst =
      result fonts size (scan (cluster fonts size) xs none tail) := by
  have h := scan_out (cluster fonts size) xs none [] tail
  rw [List.nil_append] at h
  rw [h]
  unfold resume.fresh
  split <;> rename_i he <;> simp only [he] <;> rfl

private theorem resume_eq (fonts : Fallback lim) (old : Option (Cache fonts)) (size : Len)
    (key : List String) (s : Next lim) (tail : List (ShapedCluster lim)) :
    (resume fonts old size key s tail).map Prod.fst =
      result fonts size (scan (cluster fonts size) key s tail) := by
  unfold resume
  split
  · dsimp only
    split
    · rename_i c
      split
      · rename_i h
        obtain ⟨t,ht⟩ := c.valid
        rw [h.1, h.2] at ht
        have he := scan_out (cluster fonts size) c.key none [] tail
        rw [List.nil_append, h.2, ht] at he
        rw [he]
        rfl
      · exact fresh_eq ..
    · exact fresh_eq ..
  · split <;> rename_i he <;> rw [he] <;> rfl

/-- For every prior checkpoint, the complete shaped result or error equals
whole-paragraph simple shaping. -/
theorem get_eq (fonts : Fallback lim) (old : Option (Cache fonts)) (size : Len) (text : String) :
    (get fonts old size text).map Prod.fst = shape fonts size text := by
  unfold get getCore shape
  simp only [bind, Except.bind]

  split
  · rfl
  split
  · rfl
  split
  · rfl
  let xs := (Grapheme.clusters text).toList.reverse
  have h := (cut xs).property
  have he := congrArg (fun ys => scan (cluster fonts size) ys none []) h
  dsimp only [xs] at he
  rw [he, scan_append]
  split <;> rename_i hc <;> rw [hc]
  · rfl
  · rw [resume_eq]
    unfold result
    split <;> rename_i hs <;> simp only [hs] <;> rfl

end LeanGtk.TextReshape
