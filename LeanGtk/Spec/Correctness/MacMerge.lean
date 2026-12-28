import LeanGtk.Backend.Mac.Merge

/-! # Merging the input that waits on macOS (Plan.md §4.1 S-7, §4.6 H-3, H-9; docs/macos-frames-plan.md §5.3) -/

namespace LeanGtk.Spec
open Mac

namespace MacMerge

/-- `out` stands for the records `group`, which are neighbours in this order: the first one, with each of the
others merged into it by `Merge.join?`. A group of one record is that record itself. -/
def Stands (lim : Limits) (group : List ByteArray) (out : ByteArray) : Prop :=
  ∃ first rest, group = first :: rest ∧ rest.foldlM (Merge.join? lim) first = some out

/-- Both records are moves, or both are scrolls, or both are pinches that only change. -/
def Alike (lim : Limits) (a b : ByteArray) : Prop :=
  match Merge.kind lim a, Merge.kind lim b with
  | .move _, .move _ | .scroll _, .scroll _ | .pinch _, .pinch _ => True
  | _, _ => False

/-- A number moved into an interval. -/
def clamp (low high x : Int) : Int := max low (min high x)

/-- A scroll view whose offset is limited cannot tell the distances `x` and then `y` from their sum. -/
def SameEnd (x y : Int) : Prop :=
  ∀ low high offset, low ≤ offset → offset ≤ high →
    clamp low high (clamp low high (offset + x) + y) = clamp low high (offset + (x + y))

/-- A scale moved into an interval. -/
def limit (low high x : Rat) : Rat := max low (min high x)

/-- An item whose scale is limited cannot tell the factors `x` and then `y` from their exact product. -/
def SameScale (x y : Rat) : Prop :=
  ∀ low high scale, 0 < low → low ≤ scale → scale ≤ high →
    limit low high (limit low high (scale * x) * y) = limit low high (scale * (x * y))

/-- The event of a pinch in an input. -/
def pinch? : RawEvent → Option MagnifyEvent
  | .magnify m => some m
  | _ => none

end MacMerge
open MacMerge

/-- PRIMARY SPEC
If a pointer move merges with the record after it, that one is a move with the same modifier keys, and the
result is that second record, byte for byte. So no position of the pointer is made up (H-9). -/
def mac_merge_moves : Prop :=
  ∀ lim a b c e, Merge.kind lim a = .move e → Merge.join? lim a b = some c →
    c = b ∧ ∃ f, Merge.kind lim b = .move f ∧ e.modifiers = f.modifiers

/-- PRIMARY SPEC
If a scroll merges with the record after it, both are precise scrolls at the same place with the same modifier
keys. The backend reads the merged record as the second scroll with the sum of the two distances, and only the
eight bytes of the distances differ from the second record. No limit cuts the sum. For every scroll offset
within any interval, along each axis, the two distances one after the other and their sum end at the same
offset (H-9, H-3). -/
def mac_merge_scroll : Prop :=
  ∀ lim a b c e, Merge.kind lim a = .scroll e → Merge.join? lim a b = some c →
    ∃ f, Merge.kind lim b = .scroll f ∧ e.precise = true ∧ f.precise = true ∧
      e.position = f.position ∧ e.modifiers = f.modifiers ∧
      (let sum : Point := ⟨⟨e.delta.x.units + f.delta.x.units⟩, ⟨e.delta.y.units + f.delta.y.units⟩⟩;
        Event.decode lim c = .ok {raw := .scroll {f with delta := sum}} ∧
        sum.x.units.natAbs ≤ lim.side * 64 ∧ sum.y.units.natAbs ≤ lim.side * 64) ∧
      (∀ i, i < 24 ∨ 32 ≤ i → c[i]? = b[i]?) ∧
      SameEnd e.delta.x.units f.delta.x.units ∧ SameEnd e.delta.y.units f.delta.y.units

/-- PRIMARY SPEC
If a pinch merges with the record after it, that one is a pinch at the same place, both only change the scale,
and not one makes larger and the other smaller. The runtime gets one event for each of the two and one event for the merged record, all three `changed`
and at the same place. The factor of the merged event differs from the product of the two factors by less than
1/65536. For every scale within any interval of positive scales, the two factors one after the other and their
exact product end at the same scale (H-9, H-3). -/
def mac_merge_pinch : Prop :=
  ∀ lim a b c r, Merge.kind lim a = .pinch r → Merge.join? lim a b = some c →
    ∃ s t, Merge.kind lim b = .pinch s ∧ Magnify.decode lim c = .ok t ∧ r.place = s.place ∧ t.place = s.place ∧
      ∃ x y z, (r.events lim).map pinch? = [some x] ∧ (s.events lim).map pinch? = [some y] ∧
        (t.events lim).map pinch? = [some z] ∧
        (0 ≤ x.change ∧ 0 ≤ y.change ∨ x.change ≤ 0 ∧ y.change ≤ 0) ∧
        x.phase = .changed ∧ y.phase = .changed ∧ z.phase = .changed ∧
        z.position = x.position ∧ z.position = y.position ∧
        z.factor - x.factor * y.factor < 1 / 65536 ∧ x.factor * y.factor - z.factor < 1 / 65536 ∧
        SameScale x.factor y.factor

/-- PRIMARY SPEC
What a list of records becomes keeps its order. The list can be cut into groups of neighbours, one for each
record of the result: a group is one record that stays as it is, or several of one kind (moves, scrolls or
pinches that only change) merged one after the other. For a group of moves the result is its last record, so
the last position of the pointer is kept. All other records (buttons, keys and whatever cannot be read) are
still there, unchanged and in the same order (H-9). -/
def mac_merge_order : Prop :=
  ∀ lim records, let out := Merge.run lim records
    (∃ groups : List (List ByteArray × ByteArray),
      groups.flatMap (·.1) = records ∧ groups.map (·.2) = out ∧
      ∀ g ∈ groups, Stands lim g.1 g.2 ∧ (g.1 = [g.2] ∨ ∀ r ∈ g.1, Alike lim r g.2) ∧
        ∀ e, Merge.kind lim g.2 = .move e → g.1.getLast? = some g.2) ∧
    out.filter (Merge.kind lim · = .other) = records.filter (Merge.kind lim · = .other)

/-- PRIMARY SPEC
Merging never makes a list of records longer, and one record of the result stands for at most `lim.eventQueue`
records of the list. If that limit is 0, which `Limits.Valid` excludes, nothing merges and each record stands
for itself (S-7). -/
def mac_merge_bounded : Prop :=
  ∀ lim records, (Merge.run lim records).length ≤ records.length ∧
    ∃ groups : List (List ByteArray × ByteArray),
      groups.flatMap (·.1) = records ∧ groups.map (·.2) = Merge.run lim records ∧
      ∀ g ∈ groups, Stands lim g.1 g.2 ∧ g.1.length ≤ max 1 lim.eventQueue

end LeanGtk.Spec
