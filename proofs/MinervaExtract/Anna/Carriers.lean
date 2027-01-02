import Anna.Leading

/-! Records pass the first nonempty child's table through unchanged.
    Every declared tag has at least one value after it. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix anna.paths anna.wire
open Anna.Paths Anna.Nodes Anna.Construct Anna.Starts Anna.Leading

namespace Anna.Carriers

variable {S : Type} {src : Source S} {ops : Scan S} {s : S} {l : Layout} {total : Size}
  {count : Std.U32} {d : Nat}

def InhabitedLayout (a : Layout) : Prop := ∃ p xs, Encodes a true p xs

theorem limit (good : Certified ops s l total count) {p : Nat} {xs : Bytes}
    (value : Encodes l true p xs) : xs.length ≤ total.max.val := by
  have inside := good.complete p xs value
  let path := U32.ofNatCore p (inside.trans count.hBounds)
  have val : path.val = p := U32.ofNatCore_val_eq _
  obtain ⟨_, _, bounds, span, _⟩ := good.path path (by rwa [val])
  rw [val] at span
  exact ((span.2 _).mpr ⟨xs, value, rfl⟩).2.trans bounds.high

/-- info: 'Anna.Carriers.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms limit

private theorem reaches (good : Certified ops s l total count)
    (path : Std.U32) (ok : path.val < count.val) :
    ∃ xs, Encodes l true path.val xs ∧ (count.val = 1 → xs.length = total.max.val) := by
  obtain ⟨size, _, bounds, span, _⟩ := good.path path ok
  obtain ⟨xs, value, len⟩ := (span.2 size.max.val).mp ⟨span.1, le_rfl⟩
  exact ⟨xs, value, fun one => by rw [len, bounds.cached one]⟩

theorem present (good : Certified ops s l total count) : InhabitedLayout l := by
  obtain ⟨xs, value, _⟩ := reaches good 0#u32 good.positive
  exact ⟨_, xs, value⟩

/-- info: 'Anna.Carriers.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms present

/-- A field which admits the empty vector cannot have a second path. -/
theorem silent (good : Certified ops s l total count) {p : Nat} (value : Encodes l true p []) :
    total.max.val = 0 := by
  have unique (i : Std.U32) (inside : i.val < count.val) :
      p = i.val ∧ (count.val = 1 → total.max.val = 0) := by
    obtain ⟨xs, valid, size⟩ := reaches good i inside
    obtain ⟨eq, empty⟩ := unique_encoding _ _ _ _ _ (erase _ _ _ value)
      (erase _ _ _ valid) List.nil_prefix
    exact ⟨eq, fun one => by rw [← size one, ← empty]; rfl⟩
  obtain ⟨eq, last⟩ := unique 0#u32 good.positive
  apply last
  have pos := good.positive
  by_contra ne
  have other := (unique 1#u32 (by change 1 < count.val; omega)).1
  change p = 0 at eq
  change p = 1 at other
  omega

/-- info: 'Anna.Carriers.silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms silent

def firstField (src : Source S) (tables : S → Result Table) (fs : List S) : Result Table :=
  match fs.find? (fun v => (src.size v).max != 0#usize) with
  | none => ok empty
  | some v => tables v

theorem record {fields : List S} {n : Nat} {tables : S → Result Table}
    (parts : Products.Chain (Built src d) fields l total n)
    (child : ∀ v a b c, Built src d v a b c → ∃ t, tables v = ok t ∧ Exact a t) :
    InhabitedLayout l ∧ ∃ t, firstField src tables fields = ok t ∧ Exact l t := by
  induction parts with
  | empty =>
    refine ⟨⟨0, [], rfl, rfl, trivial⟩, empty, rfl, ?_⟩
    intro b
    simp [clear, First, Encodes, Leaves.opaqueBytes]
  | @cons v fs a b head tail total count n first _ _ _ ih =>
    obtain ⟨i, x, left⟩ := present (certify first)
    obtain ⟨⟨j, y, right⟩, t, run, exact_⟩ := ih
    refine ⟨⟨_, x ++ y, i, j, x, y, rfl, rfl, left, right⟩, ?_⟩
    have size := (stored first).1
    by_cases zero : head.max.val = 0
    · have silentAll (k : Nat) (xs : Bytes) (h : Encodes a true k xs) : xs = [] := by
        have := limit (certify first) h
        exact List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨t, by simpa [firstField, size, UScalar.eq_equiv, zero] using run, ?_⟩
      intro c
      rw [exact_]
      constructor
      · rintro ⟨k, xs, h⟩
        rw [silentAll _ _ left] at left
        exact ⟨_, xs, i, k, [], c :: xs, rfl, rfl, left, h⟩
      · rintro ⟨_, xs, k, p, u, w, _, eq, hu, hw⟩
        rw [silentAll _ _ hu, List.nil_append] at eq
        exact ⟨p, xs, eq.symm ▸ hw⟩
    · obtain ⟨u, step, cells⟩ := child _ _ _ _ first
      refine ⟨u, by simp [firstField, size, zero, step], ?_⟩
      intro c
      rw [cells]
      constructor
      · rintro ⟨p, xs, h⟩
        exact ⟨_, xs ++ y, p, j, c :: xs, y, rfl, rfl, h, right⟩
      · rintro ⟨_, xs, p, k, _ | ⟨u, us⟩, w, _, eq, hu, hw⟩
        · exact (zero (silent (certify first) hu)).elim
        · cases eq
          exact ⟨p, us, hu⟩

/-- info: 'Anna.Carriers.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms record

theorem tagged {xs : Slice (Std.U8 × S)} {label : Choices.Label} {ns : List Std.U32}
    (family : Choices.Family (Built src d) xs.val label ns total count) :
    Direct (.Tagged xs) total (Choices.layout (Choices.tags xs.val) ns label) := by
  obtain ⟨t, step, cells⟩ := Marks.tags xs total empty
  refine ⟨t, step, ?_⟩
  intro b
  rw [cells, or_iff_right (clear b)]
  constructor
  · rintro ⟨v, mem⟩
    obtain ⟨i, hit, eq⟩ := List.mem_iff_getElem.mp mem
    have small : i < ns.length := family.cases.length_eq ▸ hit
    have row := family.cases.get hit small
    simp only [List.get_eq_getElem, eq] at row
    obtain ⟨_, valid, _⟩ := row
    obtain ⟨k, ys, good⟩ := present (certify valid)
    have key : b ∈ Choices.tags xs.val := List.mem_map.mpr ⟨_, mem, rfl⟩
    exact ⟨_, ys, [b], ys, k, rfl, ⟨b, key, rfl⟩, rfl, rfl, good⟩
  · rintro ⟨_, _, _, _, _, _, ⟨tag, key, rfl⟩, _, eq, _⟩
    cases eq
    obtain ⟨⟨_, v⟩, mem, rfl⟩ := List.mem_map.mp key
    exact ⟨v, mem⟩

/-- info: 'Anna.Carriers.tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tagged

end Anna.Carriers
