import Anna.Carriers

/-! Relate the populated part of a frame's scratch buffer to the
    intervals actually returned by the child's size dispatch. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix anna.paths anna.wire
open Anna.Paths Anna.Nodes Anna.Construct Anna.Starts Anna.Leading
open Anna.Encodings Anna.Budgets

namespace Anna.Slots

variable {S : Type} {ops : Scan S} {s : S} {l : Layout} {total : Size}
  {count : Std.U32} {slots : Slice Size}

/-- No trailing scratch capacity and no missing or reordered paths. -/
structure Aligned {S : Type} (ops : Scan S) (s : S) (count : Std.U32)
    (slots : Slice Size) : Prop where
  length : slots.val.length = count.val
  path : ∀ i : Std.U32, i.val < count.val →
    ∃ r, slots.val[i.val]? = some r ∧ ops.size_on s i = ok (.Ok r)

private theorem item (good : Certified ops s l total count) (table : Aligned ops s count slots)
    {r : Size} (mem : r ∈ slots.val) :
    ∃ p, r.max.val ≤ total.max.val ∧ Records.Spans (Encodes l true p) r := by
  obtain ⟨i, at_, eq⟩ := List.mem_iff_getElem.mp mem
  have lt : i < count.val := by rwa [← table.length]
  let p := U32.ofNatCore i (lt.trans count.hBounds)
  have val : p.val = i := U32.ofNatCore_val_eq _
  have inside : p.val < count.val := by rwa [val]
  obtain ⟨r₁, hit, size⟩ := table.path p inside
  obtain ⟨r₂, run, bounds, span, _⟩ := good.path p inside
  rw [size] at run
  cases run
  rw [val, List.getElem?_eq_getElem at_, eq] at hit
  cases hit
  exact ⟨_, bounds.high, span⟩

theorem occupied (good : Certified ops s l total count) (table : Aligned ops s count slots)
    (n : Nat) : (∃ r ∈ slots.val, Contains r n) ↔
      ∃ p xs, Encodes l true p xs ∧ xs.length = n := by
  constructor
  · rintro ⟨r, mem, contains⟩
    obtain ⟨p, _, span⟩ := item good table mem
    exact ⟨p, (span.2 _).mp contains⟩
  · rintro ⟨i, xs, value, rfl⟩
    have lt := good.complete _ _ value
    let p := U32.ofNatCore i (lt.trans count.hBounds)
    have val : p.val = i := U32.ofNatCore_val_eq _
    have inside : p.val < count.val := by rwa [val]
    obtain ⟨r, hit, size⟩ := table.path p inside
    obtain ⟨_, run, _, span, _⟩ := good.path p inside
    rw [size] at run
    cases run
    rw [val] at span
    exact ⟨_, List.mem_of_getElem? hit, (span.2 _).mpr ⟨xs, value, rfl⟩⟩

/-- info: 'Anna.Slots.occupied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms occupied

/-- Project the union of all path intervals, retaining any gaps. -/
theorem frame (h : Length) (good : Certified ops s l total count) (table : Aligned ops s count slots)
    (fit : total.max.val < 256 ^ (width h.word).val) :
    ∃ t, h.word.mark_lengths empty slots = ok t ∧ Exact (Wrapped.frame h l) t := by
  have valid (r : Size) (mem : r ∈ slots.val) : Marks.Fits h.word r := by
    obtain ⟨_, le, span⟩ := item good table mem
    exact ⟨span.1, le.trans_lt fit⟩
  obtain ⟨t, step, cells⟩ := Marks.lengths h.word empty slots valid
  refine ⟨t, step, ?_⟩
  intro b
  rw [cells, or_iff_right (clear b)]
  constructor
  · rintro ⟨r, mem, bit⟩
    obtain ⟨n, ys, inside, header⟩ := (initial h r b).mp bit
    obtain ⟨p, data, payload, len⟩ := (occupied good table n).mp ⟨r, mem, inside⟩
    refine ⟨p, ys ++ data, ?_⟩
    rw [Wrapped.language]
    exact ⟨b :: ys, data, rfl, len.symm ▸ header, payload⟩
  · rintro ⟨p, xs, value⟩
    rw [Wrapped.language] at value
    obtain ⟨head, data, eq, header, body⟩ := value
    obtain ⟨r, mem, inside⟩ := (occupied good table data.length).mpr ⟨p, data, body, rfl⟩
    obtain ⟨ys, rfl⟩ := front eq header
    exact ⟨r, mem, (initial h r b).mpr ⟨data.length, ys, inside, header⟩⟩

/-- info: 'Anna.Slots.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame

end Anna.Slots
