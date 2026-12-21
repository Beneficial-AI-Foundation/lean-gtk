import LeanGtk.Graphics.Image

/-! # Asynchronous page tiles (Plan.md §1.4 R-PDF-2, §4.1 S-7, §5.8)

Use one cache per document and advance its generation on every change to
zoom, device scale or underlying content. Keep it across pans. Pass the
whole request through the render effect. Only the outstanding request can
supply a tile, including when a canceled job races its replacement.

The budget counts actual RGBA payload bytes. Pending requests retain no
pixels. The event queue limit independently bounds both metadata lists.
-/

namespace LeanGtk.TileCache

/-- Side of a full tile in device pixels. Edge tiles may be smaller. -/
def side : Nat := 512

/-- Zero-based page and tile coordinates within the current rasterization. -/
structure Key where
  page : Nat
  col : Nat
  row : Nat
  deriving DecidableEq, Repr

/-- Identity and exact expected dimensions of one asynchronous result. -/
structure Request where
  key : Key
  generation : Nat
  serial : Nat
  width : Nat
  height : Nat
  deriving DecidableEq, Repr

/-- Delivered pixels paired with the request that admitted them. -/
structure Entry where
  request : Request
  image : Image

/-- Total retained pixel bytes, counting each entry independently. -/
def bytes (entries : List Entry) : Nat :=
  (entries.map fun e => e.image.bytes.size).sum

/-- A bounded cache, most recently delivered tiles first. -/
structure State (lim : Limits) (budget : Nat) where
  private mk ::
  generation : Nat
  private serial : Nat
  pending : List Request
  entries : List Entry
  pendingBound : pending.length ≤ lim.eventQueue
  countBound : entries.length ≤ lim.eventQueue
  byteBound : bytes entries ≤ budget

variable {lim : Limits} {budget : Nat}

/-- Start a fresh document session. Retain this state across render effects. -/
def empty (lim : Limits) (budget : Nat) : State lim budget :=
  ⟨0, 0, [], [], Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- Drop pixels and outstanding work together. Late arrivals become inert. -/
def State.invalidate (s : State lim budget) : State lim budget :=
  {empty lim budget with generation := s.generation + 1}

/-- The canvas draws a placeholder on a miss. Reading does not change eviction order. -/
def State.lookup (s : State lim budget) (key : Key) : Option Image :=
  (s.entries.find? fun e => e.request.key == key).map (·.image)

/-- Issue a render only on a miss with no outstanding work. A change in
dimensions for a live key requires invalidation first. -/
def State.request (s : State lim budget) (key : Key) (width height : Nat) :
    Result (State lim budget × Option Request) := do
  if width == 0 || height == 0 || width > side || height > side then
    throw (.invalidArgument "invalid page tile dimensions")
  lim.check .imageSide (max width height)
  lim.check .side (max width height)
  if 4 * width * height > budget then
    throw (.invalidArgument "tile exceeds pixel cache budget")
  let resident := (s.entries.find? fun e => e.request.key == key).map (·.request)
  if let some r := resident <|> s.pending.find? (·.key == key) then
    if r.width != width || r.height != height then
      throw (.invalidArgument "tile dimensions changed within a generation")
    return (s, none)
  let r : Request := ⟨key, s.generation, s.serial, width, height⟩
  if h : (r :: s.pending).length ≤ lim.eventQueue then
    return ({s with serial := s.serial + 1, pending := r :: s.pending, pendingBound := h}, some r)
  throw (.limitExceeded .eventQueue (s.pending.length + 1) lim.eventQueue)

/-- Cancel a request, for example after a failed render. A retry gets a new serial. -/
def State.cancel (s : State lim budget) (r : Request) : State lim budget :=
  {s with pending := s.pending.filter (· != r)
          pendingBound := Nat.le_trans (List.length_filter_le _ _) s.pendingBound}

-- Keep a newest-first prefix. The accumulator is reversed to ensure tail
-- recursion, and the exact accounting proof is erased at runtime.
private def retain (rest rev : List Entry) (used count : Nat)
    (hu : bytes rev = used) (hn : rev.length = count)
    (hb : used ≤ budget) (hc : count ≤ lim.eventQueue) :
    {xs : List Entry // bytes xs ≤ budget ∧ xs.length ≤ lim.eventQueue} :=
  let finish := fun (_ : Unit) =>
    (⟨rev.reverse, by
      have he : bytes rev.reverse = bytes rev := by simp [bytes, List.sum_reverse]
      rw [he, hu, List.length_reverse, hn]
      exact ⟨hb,hc⟩⟩ : {xs : List Entry // bytes xs ≤ budget ∧ xs.length ≤ lim.eventQueue})
  match rest with
  | [] => finish ()
  | e :: es =>
    if h : e.image.bytes.size + used ≤ budget ∧ count + 1 ≤ lim.eventQueue then
      retain es (e :: rev) (e.image.bytes.size + used) (count + 1)
        (by rw [← hu]; simp [bytes]) (by simp [hn]) h.1 h.2
    else finish ()

/-- Accept only an exact live response, evicting oldest entries as needed.
Ignore duplicate, canceled or stale replies. On a malformed live response
the caller can cancel the request or wait for a corrected image. -/
def State.receive (s : State lim budget) (r : Request) (image : Image) :
    Result (State lim budget) := do
  if r.generation != s.generation || !s.pending.contains r then return s
  if image.w != r.width || image.h != r.height then
    throw (.invalidArgument "unexpected page tile dimensions")
  if image.bytes.size > budget then throw (.invalidArgument "tile exceeds pixel cache budget")
  let kept := retain (lim := lim) (budget := budget) (⟨r,image⟩ :: s.entries) [] 0 0
    rfl rfl (Nat.zero_le _) (Nat.zero_le _)
  return {s.cancel r with entries := kept.val, countBound := kept.property.2, byteBound := kept.property.1}

end LeanGtk.TileCache
