import Minerva.Process.Cubes.SquareOrders

/-!
# A forward table without square normal forms

The 28-point table of RQ721b has 17 independently orientable squares. Its
repeated and missing configurations force the 18 implications below. The
contradiction uses only the necessity of the implications for length-three
classes. Forwardness is checked at every legal base of the table.

The directions in this file are numbered from zero.
-/

namespace Minerva.Process.Cubes.SquareOrders.Obstruction

abbrev Direction := Fin 4
abbrev Point := Direction → ℕ

private def points : List Point :=
  [
    ![0, 0, 2, 1], ![0, 0, 3, 0], ![0, 2, 0, 1], ![0, 3, 0, 0],
    ![1, 0, 2, 0], ![1, 2, 0, 0],
    ![0, 0, 3, 1], ![0, 1, 2, 1], ![0, 2, 1, 1], ![0, 3, 0, 1],
    ![1, 0, 3, 0], ![1, 1, 2, 0], ![1, 2, 1, 0], ![1, 3, 0, 0],
    ![0, 1, 3, 1], ![0, 3, 1, 1], ![1, 0, 3, 1], ![1, 1, 2, 1],
    ![1, 1, 3, 0], ![1, 2, 1, 1], ![1, 3, 0, 1], ![1, 3, 1, 0],
    ![1, 1, 3, 1], ![1, 2, 2, 1], ![1, 3, 1, 1], ![1, 2, 3, 1],
    ![1, 3, 2, 1], ![1, 3, 3, 1]
  ]

/-- The legal points of the obstruction lie in the box `(1, 3, 3, 1)`. -/
def obstruction : VSys Direction := ⟨fun x => x ∈ points⟩

private instance (x : Point) : Decidable (obstruction.legal x) :=
  inferInstanceAs (Decidable (x ∈ points))

private theorem obstruction_scan : ∀ x ∈ points, ∀ a b c : Direction,
    a ≠ b → b ≠ c → a ≠ c → obstruction.legal (up x {a, b, c}) →
    obstruction.legal (up x {a, b}) → obstruction.legal (up x {b, c}) →
    obstruction.legal (up x {a}) → obstruction.legal (up x {b}) →
    obstruction.legal (up x {c}) → obstruction.legal (up x {a, c}) := by
  decide +kernel

/-- Every legal shift of the obstruction satisfies the forward cube axiom. -/
theorem obstruction_forward : AllLegalForward obstruction := by
  apply allLegalForward_of_at
  intro x legal a b c hab hbc hac corners
  have lacksB : b ∉ ({a, c} : Finset Direction) := by simp [hab.symm, hbc]
  have excludedB (A : Finset Direction) (member : b ∈ A) : A ≠ {a, c} := by
    intro eq
    exact lacksB (eq ▸ member)
  have smallA : ({a} : Finset Direction) ≠ {a, c} := by
    intro eq
    have member : c ∈ ({a} : Finset Direction) := eq.symm ▸ (by simp)
    exact hac.symm (by simpa using member)
  have smallC : ({c} : Finset Direction) ≠ {a, c} := by
    intro eq
    have member : a ∈ ({c} : Finset Direction) := eq.symm ▸ (by simp)
    exact hac (by simpa using member)
  exact obstruction_scan x legal a b c hab hbc hac
    (corners _ (by rfl) (excludedB _ (by simp)))
    (corners _ (by simp [Finset.insert_subset_iff]) (excludedB _ (by simp)))
    (corners _ (by simp) (excludedB _ (by simp)))
    (corners _ (by simp) smallA)
    (corners _ (by simp) (excludedB _ (by simp)))
    (corners _ (by simp) smallC)

theorem obstruction_origin_illegal : ¬ obstruction.legal 0 := by
  decide +kernel

private structure Square where
  base : Point
  low : Direction
  high : Direction

private def squares : Fin 17 → Square :=
  ![
    ⟨![0, 0, 2, 1], 1, 2⟩, ⟨![0, 0, 3, 0], 0, 3⟩, ⟨![0, 2, 0, 1], 1, 2⟩,
    ⟨![0, 3, 0, 0], 0, 3⟩, ⟨![1, 0, 2, 0], 1, 2⟩, ⟨![1, 2, 0, 0], 1, 2⟩,
    ⟨![0, 0, 3, 1], 0, 1⟩, ⟨![0, 1, 2, 1], 0, 2⟩, ⟨![0, 2, 1, 1], 0, 1⟩,
    ⟨![0, 3, 0, 1], 0, 2⟩, ⟨![1, 0, 3, 0], 1, 3⟩, ⟨![1, 1, 2, 0], 2, 3⟩,
    ⟨![1, 2, 1, 0], 1, 3⟩, ⟨![1, 3, 0, 0], 2, 3⟩, ⟨![1, 1, 2, 1], 1, 2⟩,
    ⟨![1, 2, 1, 1], 1, 2⟩, ⟨![1, 2, 2, 1], 1, 2⟩
  ]

abbrev Literal := Fin 17 × Bool
abbrev Implication := Literal × Literal

/-- The 18 necessary implications. A positive bit puts the smaller direction first. -/
def core : Fin 18 → Implication :=
  ![
    ((0, true), (6, false)), ((0, false), (7, false)), ((1, true), (6, true)),
    ((1, false), (10, false)), ((2, true), (8, false)), ((2, false), (9, false)),
    ((3, true), (9, true)), ((3, false), (13, false)), ((4, true), (10, true)),
    ((4, false), (11, true)), ((5, true), (12, true)), ((5, false), (13, true)),
    ((7, false), (14, false)), ((8, false), (15, true)), ((11, true), (14, false)),
    ((12, true), (15, true)), ((14, false), (16, false)), ((15, true), (16, true))
  ]

/-- Truth of a single implication under independent square choices. -/
def Holds (bits : Fin 17 → Bool) (rule : Implication) : Prop :=
  bits rule.1.1 = rule.1.2 → bits rule.2.1 = rule.2.2

private def orderedPair (literal : Literal) : Direction × Direction :=
  let s := squares literal.1
  if literal.2 then (s.low, s.high) else (s.high, s.low)

private def bitsOf (order : Orientation Direction) (i : Fin 17) : Bool :=
  let s := squares i
  order s.base s.low s.high

private theorem squares_ordered (i : Fin 17) : (squares i).low < (squares i).high := by
  revert i
  decide +kernel

private theorem bit_prefers (order : Orientation Direction) (literal : Literal) :
    bitsOf order literal.1 = literal.2 ↔
      Prefers order (squares literal.1).base (orderedPair literal).1 (orderedPair literal).2 := by
  have ordered := squares_ordered literal.1
  cases polarity : literal.2 <;>
    simp [bitsOf, orderedPair, Prefers, polarity, ordered, not_lt_of_ge ordered.le]

private def Realized (rule : Implication) : Prop :=
  let x := (squares rule.1.1).base
  let y := (squares rule.2.1).base
  let a := (orderedPair rule.1).1
  let b := (orderedPair rule.1).2
  let c := (orderedPair rule.2).1
  let z := (orderedPair rule.2).2
  y = step x b ∧ c = a ∧ LegalSquare obstruction x a b ∧ LegalSquare obstruction y c z ∧
    (z = b ∨ ¬ obstruction.legal (step x z))

private theorem core_realized : ∀ i : Fin 18, Realized (core i) := by
  unfold Realized
  decide +kernel

private theorem holds_of_unique {order : Orientation Direction}
    (unique : UniqueLengthThree obstruction order) (i : Fin 18) :
    Holds (bitsOf order) (core i) := by
  obtain ⟨next, same, first, second, repeated | missing⟩ := core_realized i
  · rw [next, same] at second
    intro given
    apply (bit_prefers order (core i).2).mpr
    rw [next, same]
    exact overlap_implication unique first second (fun square => square.distinct repeated.symm)
      ((bit_prefers order (core i).1).mp given)
  · rw [next, same] at second
    intro given
    apply (bit_prefers order (core i).2).mpr
    rw [next, same]
    exact overlap_implication unique first second (fun square => missing square.second)
      ((bit_prefers order (core i).1).mp given)

/-- The left forcing chain fixes square 14, while its reflected chain fixes square 15.
The two repeated clauses carry these choices to opposite sides of square 16. -/
theorem core_unsatisfiable (bits : Fin 17 → Bool) (holds : ∀ i, Holds bits (core i)) : False := by
  have c0 : bits 0 = true → bits 6 = false := holds 0
  have c1 : bits 0 = false → bits 7 = false := holds 1
  have c2 : bits 1 = true → bits 6 = true := holds 2
  have c3 : bits 1 = false → bits 10 = false := holds 3
  have c4 : bits 2 = true → bits 8 = false := holds 4
  have c5 : bits 2 = false → bits 9 = false := holds 5
  have c6 : bits 3 = true → bits 9 = true := holds 6
  have c7 : bits 3 = false → bits 13 = false := holds 7
  have c8 : bits 4 = true → bits 10 = true := holds 8
  have c9 : bits 4 = false → bits 11 = true := holds 9
  have c10 : bits 5 = true → bits 12 = true := holds 10
  have c11 : bits 5 = false → bits 13 = true := holds 11
  have c12 : bits 7 = false → bits 14 = false := holds 12
  have c13 : bits 8 = false → bits 15 = true := holds 13
  have c14 : bits 11 = true → bits 14 = false := holds 14
  have c15 : bits 12 = true → bits 15 = true := holds 15
  have c16 : bits 14 = false → bits 16 = false := holds 16
  have c17 : bits 15 = true → bits 16 = true := holds 17
  simp only [Bool.eq_false_iff] at c0 c1 c3 c4 c5 c7 c9 c11 c12 c13 c14 c16
  have left : bits 14 ≠ true := by
    intro start
    have h7 : bits 7 = true := Decidable.byContradiction (fun neg => c12 neg start)
    have h0 : bits 0 = true := Decidable.byContradiction (fun neg => c1 neg h7)
    have h1 : bits 1 ≠ true := fun pos => c0 h0 (c2 pos)
    have h4 : bits 4 ≠ true := fun pos => c3 h1 (c8 pos)
    exact c14 (c9 h4) start
  have right : bits 15 = true := by
    apply Decidable.byContradiction
    intro start
    have h8 : bits 8 = true := Decidable.byContradiction (fun neg => start (c13 neg))
    have h2 : bits 2 ≠ true := fun pos => c4 pos h8
    have h3 : bits 3 ≠ true := fun pos => c5 h2 (c6 pos)
    have h5 : bits 5 = true := Decidable.byContradiction (fun neg => c7 h3 (c11 neg))
    exact start (c15 (c10 h5))
  exact c16 left (c17 right)

/-- Some length-three flip class has two irreducibles for every square orientation. -/
theorem obstruction_no_unique_length_three (order : Orientation Direction) :
    ¬ UniqueLengthThree obstruction order :=
  fun unique => core_unsatisfiable _ (holds_of_unique unique)

theorem obstruction_has_two_irreducibles (order : Orientation Direction) :
    ∃ x u v, u.length = 3 ∧ v.length = 3 ∧ IsRun (obstruction.shift x) u ∧
      IsRun (obstruction.shift x) v ∧ Flips (obstruction.shift x) u v ∧
        Irreducible obstruction order x u ∧ Irreducible obstruction order x v ∧ u ≠ v := by
  classical
  by_contra missing
  apply obstruction_no_unique_length_three order
  intro x u v ulen vlen runU runV flips normalU normalV
  by_contra distinct
  exact missing ⟨x, u, v, ulen, vlen, runU, runV, flips, normalU, normalV, distinct⟩

private def deletionWitness : Fin 18 → ℕ :=
  ![
    120051, 120050, 119987, 119985, 10078, 10074,
    9562, 9554, 118961, 118945, 1394, 1362,
    119922, 9822, 120993, 5490, 103538, 38002
  ]

private def deletionBits (removed : Fin 18) (i : Fin 17) : Bool :=
  (deletionWitness removed).testBit i.val

private theorem deletion_checked : ∀ removed kept : Fin 18, kept ≠ removed →
    Holds (deletionBits removed) (core kept) := by
  unfold Holds
  decide +kernel

/-- Each single deletion restores satisfiability of the Boolean formula. -/
theorem core_deletion_satisfiable (removed : Fin 18) :
    ∃ bits, ∀ kept, kept ≠ removed → Holds bits (core kept) :=
  ⟨deletionBits removed, deletion_checked removed⟩

/-! ## Positive control -/

private def unitPoints : List Point :=
  [![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 1, 0],
    ![1, 0, 0, 0], ![1, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 1, 0]]

/-- The full unit cube in the first three directions. -/
def unitCube : VSys Direction := ⟨fun x => x ∈ unitPoints⟩

private instance (x : Point) : Decidable (unitCube.legal x) :=
  inferInstanceAs (Decidable (x ∈ unitPoints))

/-- Choose the direction with the smaller number at every square. -/
def increasing : Orientation Direction := fun _ _ _ => true

private theorem increasing_iff (x : Point) (a b : Direction) :
    Prefers increasing x a b ↔ a < b := by
  by_cases asc : a < b <;> simp [Prefers, increasing, asc]

private theorem unit_scan : ∀ x ∈ unitPoints, ∀ a b z : Direction,
    unitCube.legal (step x a) → unitCube.legal (step (step x a) b) →
    unitCube.legal (step (step (step x a) b) z) →
    (LegalSquare unitCube x a b → a < b) →
    (LegalSquare unitCube (step x a) b z → b < z) →
    a = 0 ∧ b = 1 ∧ z = 2 := by
  decide +kernel

private theorem unit_normal_word {x : Point} {u : List Direction} (len : u.length = 3)
    (run : IsRun (unitCube.shift x) u) (normal : Irreducible unitCube increasing x u) :
    u = [0, 1, 2] := by
  obtain ⟨a, b, z, rfl⟩ := List.length_eq_three.mp len
  obtain ⟨base, first, second, third⟩ := (isRun_three_iff unitCube x a b z).mp run
  obtain ⟨prefixNormal, suffixNormal⟩ :=
    (irreducible_three_iff unitCube increasing x a b z).mp normal
  obtain ⟨rfl, rfl, rfl⟩ := unit_scan x base a b z first second third
    (fun square => (increasing_iff x a b).mp (prefixNormal square))
    (fun square => (increasing_iff (step x a) b z).mp (suffixNormal square))
  rfl

/-- The increasing orientation has unique adjacent irreducibles on length-three classes
in the full unit cube. -/
theorem unit_cube_unique_length_three : UniqueLengthThree unitCube increasing := by
  intro _ _ _ lenU lenV runU runV _ normalU normalV
  exact (unit_normal_word lenU runU normalU).trans (unit_normal_word lenV runV normalV).symm

/-- The positive control includes a nontrivial class, with a legal flip to its normal word. -/
theorem unit_cube_normal_flip :
    IsRun (unitCube.shift 0) [0, 1, 2] ∧ IsRun (unitCube.shift 0) [1, 0, 2] ∧
      Irreducible unitCube increasing 0 [0, 1, 2] ∧
        Flips (unitCube.shift 0) [1, 0, 2] [0, 1, 2] := by
  have sorted : IsRun (unitCube.shift 0) [0, 1, 2] :=
    (isRun_three_iff unitCube 0 0 1 2).mpr (by decide +kernel)
  have swapped : IsRun (unitCube.shift 0) [1, 0, 2] :=
    (isRun_three_iff unitCube 0 1 0 2).mpr (by decide +kernel)
  refine ⟨sorted, swapped, (irreducible_three_iff unitCube increasing 0 0 1 2).mpr ?_, ?_⟩
  · exact ⟨fun _ => (increasing_iff 0 0 1).mpr (by decide),
      fun _ => (increasing_iff (step 0 0) 1 2).mpr (by decide)⟩
  · exact Relation.ReflTransGen.single (Flip.mk [] [2] 1 0 (by decide) swapped sorted)

end Minerva.Process.Cubes.SquareOrders.Obstruction

/-- info: 'Minerva.Process.Cubes.SquareOrders.Obstruction.obstruction_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.Obstruction.obstruction_forward

/-- info: 'Minerva.Process.Cubes.SquareOrders.Obstruction.obstruction_origin_illegal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.Obstruction.obstruction_origin_illegal

/-- info: 'Minerva.Process.Cubes.SquareOrders.Obstruction.core_unsatisfiable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.Obstruction.core_unsatisfiable

/-- info: 'Minerva.Process.Cubes.SquareOrders.Obstruction.obstruction_no_unique_length_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.Obstruction.obstruction_no_unique_length_three

/-- info: 'Minerva.Process.Cubes.SquareOrders.Obstruction.obstruction_has_two_irreducibles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.Obstruction.obstruction_has_two_irreducibles

/-- info: 'Minerva.Process.Cubes.SquareOrders.Obstruction.core_deletion_satisfiable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.Obstruction.core_deletion_satisfiable

/-- info: 'Minerva.Process.Cubes.SquareOrders.Obstruction.unit_cube_unique_length_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.Obstruction.unit_cube_unique_length_three

/-- info: 'Minerva.Process.Cubes.SquareOrders.Obstruction.unit_cube_normal_flip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.Obstruction.unit_cube_normal_flip
