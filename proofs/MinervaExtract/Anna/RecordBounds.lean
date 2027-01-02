import Anna.FrameBounds

/-! The Rust constructor supplies the field traversal and stores the result.
    The Lean fold links its extracted updates to the scanner's layout. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix anna.summary
open Anna.Nodes Anna.Construct Anna.FrameBounds
open Anna.Limits (Checked)

namespace Anna.RecordBounds

def FitsField (a b : Summary) : Prop :=
  a.size.max.val + b.size.max.val ≤ Routes.sliceMax.val ∧
    Limits.Room a.limits b.limits (a.limits.paths.val * b.limits.paths.val)

structure Added (a b out : Summary) : Prop where
  size : Routes.Bounded out.size
  lo : out.size.min.val = a.size.min.val + b.size.min.val
  hi : out.size.max.val = a.size.max.val + b.size.max.val
  cost : Limits.Joined a.limits b.limits (a.limits.paths.val * b.limits.paths.val) out.limits

/-- Reassemble the two updated locals of the record loop. -/
def field (a b : Summary) : Result Summary := do
  let (size, limits) ← Summary.add_field a.size a.limits b
  ok ⟨size, limits⟩

theorem field_exact {a b : Summary} (left : Valid a) (right : Valid b) :
    Checked (field a b) (FitsField a b) (Added a b) := by
  unfold field Summary.add_field
  rcases add_exact left.size right.size.1 with ⟨fit, size, add, good, lo, hi⟩ | ⟨bad, fail⟩
  · rw [add]
    rcases Limits.field_exact left.limits right.limits with
      ⟨room, cost, run, bounds⟩ | ⟨bad, fail⟩
    · simp only [bind_tc_ok, run]
      exact .inl ⟨⟨fit, room⟩, _, rfl, ⟨good, lo, hi, bounds⟩⟩
    · simp only [bind_tc_ok, fail]
      exact .inr ⟨fun h => bad h.2, rfl⟩
  · rw [fail]
    exact .inr ⟨fun h => bad h.1, rfl⟩

/-- info: 'Anna.RecordBounds.field_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms field_exact

variable {S : Type} (get : S → Summary)

def low (fs : List S) := (fs.map fun f => (get f).size.min.val).sum
def high (fs : List S) := (fs.map fun f => (get f).size.max.val).sum
def nodes (fs : List S) := (fs.map fun f => (get f).limits.nodes.val).sum
def paths (fs : List S) := (fs.map fun f => (get f).limits.paths.val).prod

def Fits (a : Summary) (fs : List S) : Prop :=
  a.size.max.val + high get fs ≤ Routes.sliceMax.val ∧
  a.limits.nodes.val + nodes get fs ≤ 1024 ∧
  a.limits.paths.val * paths get fs ≤ 256 ∧
  ∀ f ∈ fs, (get f).limits.wrappers.val < 32

structure Extended (a : Summary) (fs : List S) (out : Summary) : Prop where
  valid : Valid out
  lo : out.size.min.val = a.size.min.val + low get fs
  hi : out.size.max.val = a.size.max.val + high get fs
  count : out.limits.nodes.val = a.limits.nodes.val + nodes get fs
  product : out.limits.paths.val = a.limits.paths.val * paths get fs
  height : a.limits.wrappers.val ≤ out.limits.wrappers.val
  above : ∀ f ∈ fs, (get f).limits.wrappers.val < out.limits.wrappers.val

/-- Apply the production update once per field in declaration order. -/
def extend (a : Summary) : List S → Result Summary
  | [] => ok a
  | f :: fs => do
    let next ← field a (get f)
    extend next fs

variable {get} {a out : Summary} {fs : List S}

private theorem positive (good : ∀ f ∈ fs, Valid (get f)) : 0 < paths get fs := by
  induction fs with
  | nil => exact Nat.zero_lt_one
  | cons f fs ih =>
    simp only [List.forall_mem_cons] at good
    rw [paths, List.map_cons, List.prod_cons]
    exact Nat.mul_pos good.1.limits.positive (ih good.2)

theorem extend_exact (start : Valid a) (fields : ∀ f ∈ fs, Valid (get f)) :
    Checked (extend get a fs) (Fits get a fs) (Extended get a fs) := by
  induction fs generalizing a with
  | nil =>
    have fit : Fits get a [] := by
      simpa [Fits, high, nodes, paths] using
        And.intro start.size.2 (And.intro start.limits.nodes.2 start.limits.paths)
    exact .inl ⟨fit, a, rfl, ⟨start, by simp [low], by simp [high], by simp [nodes],
      by simp [paths], le_rfl, by simp⟩⟩
  | cons f fs ih =>
    simp only [List.forall_mem_cons] at fields
    simp only [extend, Fits, high, nodes, paths, List.map_cons, List.sum_cons,
      List.prod_cons, List.forall_mem_cons, ← Nat.add_assoc, ← Nat.mul_assoc]
    rcases field_exact start fields.1 with ⟨okFirst, b, step, added⟩ | ⟨bad, fail⟩
    · obtain ⟨_, _, height, _⟩ := okFirst
      obtain ⟨size, lo, hi, valid, prod, count, ht, _⟩ := added
      rw [step, bind_tc_ok]
      rcases ih ⟨size, valid⟩ fields.2 with ⟨fit, z, run, rest⟩ | ⟨bad, fail⟩
      · obtain ⟨fitSize, fitNodes, fitPaths, fitHeight⟩ := fit
        obtain ⟨good, l, h, n, p, up, above⟩ := rest
        rw [hi] at fitSize
        rw [count] at fitNodes
        rw [prod] at fitPaths
        refine .inl ⟨⟨fitSize, fitNodes, fitPaths, height, fitHeight⟩, z, run,
          ⟨good, ?_, ?_, ?_, ?_, by omega, ?_⟩⟩
        · simpa only [lo, low, List.map_cons, List.sum_cons, Nat.add_assoc] using l
        · simpa only [hi, high, List.map_cons, List.sum_cons, Nat.add_assoc] using h
        · simpa only [count, nodes, List.map_cons, List.sum_cons, Nat.add_assoc] using n
        · simpa only [prod, paths, List.map_cons, List.prod_cons, Nat.mul_assoc] using p
        · exact List.forall_mem_cons.mpr ⟨by omega, above⟩
      · refine .inr ⟨?_, fail⟩
        rintro ⟨h, n, p, _, tall⟩
        apply bad
        rw [Fits, hi, count, prod]
        exact ⟨h, n, p, tall⟩
    · rw [fail]
      refine .inr ⟨?_, rfl⟩
      rintro ⟨h, n, p, tall, _⟩
      apply bad
      refine ⟨by omega, by omega, tall, ?_⟩
      exact (Nat.le_mul_of_pos_right _ (positive fields.2)).trans p

/-- info: 'Anna.RecordBounds.extend_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extend_exact

def empty : Summary := ⟨fixed 0#usize, Limits.empty⟩

def record (get : S → Summary) (fs : List S) : Result Summary := do
  let row ← Summary.record
  extend get row fs

theorem record_exact (fields : ∀ f ∈ fs, Valid (get f)) :
    Checked (record get fs) (Fits get empty fs) (Extended get empty fs) := by
  have zero : (0#usize).val ≤ Routes.sliceMax.val := Nat.zero_le _
  obtain ⟨_, _, beginRow, valid, _⟩ := Limits.initial
  simp only [record, Summary.record, fixed_eq zero, beginRow, bind_tc_ok]
  exact extend_exact (a := empty) ⟨⟨le_rfl, zero⟩, valid⟩ fields

/-- info: 'Anna.RecordBounds.record_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms record_exact

variable {src : Source S} {d : Nat}

private theorem chain (children : ∀ f ∈ fs, ∃ l,
    Built src d f l (get f).size (get f).limits.paths)
    (fit : high get fs ≤ Routes.sliceMax.val) :
    ∃ l size, Products.Chain (Built src d) fs l size (paths get fs) ∧
      Routes.Bounded size ∧ size.min.val = low get fs ∧ size.max.val = high get fs := by
  induction fs with
  | nil => exact ⟨_, _, .empty, ⟨le_rfl, Nat.zero_le _⟩, rfl, rfl⟩
  | cons f fs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp children
    obtain ⟨l, head⟩ := first
    change (get f).size.max.val + high get fs ≤ Routes.sliceMax.val at fit
    obtain ⟨r, tail, later, bounded, lo, hi⟩ := ih rest (by omega)
    obtain ⟨s, _, safe, lowEq, highEq, _⟩ := Routes.plus_exact _ _
      (certify head).bounded bounded (by omega)
    rw [paths, List.map_cons, List.prod_cons]
    refine ⟨_, s, .cons head later lowEq highEq, safe, ?_, ?_⟩
    · simpa [low, lo] using lowEq
    · simpa [high, hi] using highEq

/-- Given certified children with valid summaries, the stored fold result
    supplies the scanner's right-associated chain. -/
theorem record_built {s : S} {fields : Slice S}
    (entry : Entry src s (.Record fields) out.size out.limits.paths)
    (children : ∀ f ∈ fields.val, ∃ l, Built src d f l (get f).size (get f).limits.paths)
    (valid : ∀ f ∈ fields.val, Valid (get f)) (run : record get fields.val = ok out) :
    ∃ l, Built src (d + 1) s l out.size out.limits.paths := by
  obtain ⟨_, result, lo, hi, _, product, _⟩ := (record_exact valid).accepted run
  change out.size.min.val = 0 + _ at lo
  change out.size.max.val = 0 + _ at hi
  change out.limits.paths.val = 1 * _ at product
  rw [Nat.zero_add] at lo hi
  rw [Nat.one_mul] at product
  obtain ⟨l, size, parts, _, minEq, maxEq⟩ := chain children (hi ▸ result.size.2)
  have same := interval_eq (minEq.trans lo.symm) (maxEq.trans hi.symm)
  rw [same, ← product] at parts
  exact ⟨l, Layer.record entry parts result.size.2⟩

/-- info: 'Anna.RecordBounds.record_built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms record_built

end Anna.RecordBounds
