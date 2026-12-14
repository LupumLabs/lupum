import Minerva.Intuit.WeightedObserver.Principal.Sectors
import Minerva.Intuit.Semantics
import Mathlib.Data.Fintype.Sigma

/-! The principal frame retains a canonical sector, a mask, and a legal
superset boundary. Its order is independent of the threshold observer order. -/

namespace Minerva.Intuit.WeightedObserver.Principal

open MinervaOrder.Intuitionistic

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom] (w : Cost Atom) (d : Nat)

def table (I : Sector w d) (S : Finset Atom) : Finset Nat :=
  ((Finset.univ \ S).powerset).image (fun A => boundary w d I.val (S ∪ A))

theorem mem_table_iff {I : Sector w d} {S : Finset Atom} {t : Nat} :
    t ∈ table w d I S ↔ ∃ T : Finset Atom, S ⊆ T ∧ boundary w d I.val T = t := by
  constructor
  · intro member
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp member
    exact ⟨S ∪ A, Finset.subset_union_left, rfl⟩
  · rintro ⟨T, nested, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨T \ S, Finset.mem_powerset.mpr ?_, ?_⟩
    · exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
    · rw [Finset.union_sdiff_of_subset nested]

theorem boundary_mem_table (I : Sector w d) (S : Finset Atom) :
    boundary w d I.val S ∈ table w d I S :=
  (mem_table_iff w d).mpr ⟨S, Finset.Subset.refl _, rfl⟩

theorem table_legal (positive : 0 < d) {I : Sector w d} {S : Finset Atom} {t : Nat}
    (member : t ∈ table w d I S) : boundary w d I.val S ≤ t := by
  obtain ⟨T, nested, rfl⟩ := (mem_table_iff w d).mp member
  exact boundary_mono w d positive I.val nested

theorem table_antitone {I : Sector w d} {S T : Finset Atom} (nested : S ⊆ T) :
    table w d I T ⊆ table w d I S := by
  intro t member
  obtain ⟨U, contains, equal⟩ := (mem_table_iff w d).mp member
  exact (mem_table_iff w d).mpr ⟨U, nested.trans contains, equal⟩

def floor (I : Sector w d) (S : Finset Atom) (q : Nat)
    (legal : boundary w d I.val S ≤ q) : Nat :=
  ((table w d I S).filter (· ≤ q)).max'
    ⟨boundary w d I.val S, Finset.mem_filter.mpr ⟨boundary_mem_table w d I S, legal⟩⟩

theorem floor_mem (I : Sector w d) (S : Finset Atom) (q : Nat)
    (legal : boundary w d I.val S ≤ q) : floor w d I S q legal ∈ table w d I S := by
  have member : floor w d I S q legal ∈ (table w d I S).filter (· ≤ q) :=
    Finset.max'_mem _ _
  exact (Finset.mem_filter.mp member).1

theorem floor_le (I : Sector w d) (S : Finset Atom) (q : Nat)
    (legal : boundary w d I.val S ≤ q) : floor w d I S q legal ≤ q := by
  have member : floor w d I S q legal ∈ (table w d I S).filter (· ≤ q) :=
    Finset.max'_mem _ _
  exact (Finset.mem_filter.mp member).2

theorem floor_table_iff {I : Sector w d} {S : Finset Atom} {q t : Nat}
    (legal : boundary w d I.val S ≤ q) (member : t ∈ table w d I S) :
    t ≤ floor w d I S q legal ↔ t ≤ q := by
  constructor
  · exact fun below => below.trans (floor_le w d I S q legal)
  · exact fun below => Finset.le_max' _ t (Finset.mem_filter.mpr ⟨member, below⟩)

theorem floor_eq_of_mem {I : Sector w d} {S : Finset Atom} {t : Nat}
    (legal : boundary w d I.val S ≤ t) (member : t ∈ table w d I S) :
    floor w d I S t legal = t :=
  Nat.le_antisymm (floor_le w d I S t legal) ((floor_table_iff w d legal member).mpr le_rfl)

structure World where
  sector : Sector w d
  present : Finset Atom
  threshold : Nat
  member : threshold ∈ table w d sector present

@[ext] theorem World.ext {x y : World w d} (sector : x.sector = y.sector)
    (present : x.present = y.present) (threshold : x.threshold = y.threshold) : x = y := by
  cases x
  cases y
  simp_all

def access (x y : World w d) : Prop :=
  x.sector = y.sector ∧ x.present ⊆ y.present ∧ y.threshold ≤ x.threshold

instance worldPartialOrder : PartialOrder (World w d) where
  le := access w d
  le_refl x := ⟨rfl, Finset.Subset.refl _, le_rfl⟩
  le_trans x y z xy yz := ⟨xy.1.trans yz.1, xy.2.1.trans yz.2.1, yz.2.2.trans xy.2.2⟩
  le_antisymm x y xy yx := World.ext w d xy.1
    (Finset.Subset.antisymm xy.2.1 yx.2.1) (Nat.le_antisymm yx.2.2 xy.2.2)

theorem access_iff (x y : World w d) :
    x ≤ y ↔ x.sector = y.sector ∧ x.present ⊆ y.present ∧ y.threshold ≤ x.threshold := Iff.rfl

theorem classify_legal (positive : 0 < d) (S : Finset Atom) (k : Nat) :
    boundary w d (sectorOf w d (potential w S k % d)).val S ≤ potential w S k / d := by
  rw [boundary_sector w d positive (Nat.mod_lt _ positive), boundary_le_iff w d positive]
  have decomposition := Nat.mod_add_div (potential w S k) d
  dsimp [potential] at decomposition ⊢
  omega

def classify (positive : 0 < d) (S : Finset Atom) (k : Nat) : World w d :=
  let I := sectorOf w d (potential w S k % d)
  let q := potential w S k / d
  ⟨I, S, floor w d I S q (classify_legal w d positive S k),
    floor_mem w d I S q (classify_legal w d positive S k)⟩

@[simp] theorem classify_sector (positive : 0 < d) (S : Finset Atom) (k : Nat) :
    (classify w d positive S k).sector = sectorOf w d (potential w S k % d) := rfl

@[simp] theorem classify_present (positive : 0 < d) (S : Finset Atom) (k : Nat) :
    (classify w d positive S k).present = S := rfl

theorem classify_threshold_le (positive : 0 < d) (S : Finset Atom) (k : Nat) :
    (classify w d positive S k).threshold ≤ potential w S k / d :=
  floor_le w d _ S _ (classify_legal w d positive S k)

theorem classify_mono (positive : 0 < d) {S T : Finset Atom} {k j : Nat}
    (nested : S ⊆ T) (residue : potential w S k % d = potential w T j % d)
    (quotient : potential w T j / d ≤ potential w S k / d) :
    classify w d positive S k ≤ classify w d positive T j := by
  have same : (classify w d positive S k).sector = (classify w d positive T j).sector := by
    simp only [classify_sector, residue]
  refine ⟨same, nested, ?_⟩
  have member := table_antitone w d nested (classify w d positive T j).member
  rw [← same] at member
  apply (floor_table_iff w d (classify_legal w d positive S k) member).mpr
  exact (classify_threshold_le w d positive T j).trans quotient

theorem classify_eq (positive : 0 < d) {S : Finset Atom} {k rho q : Nat}
    (residue : rho < d) (coordinate : potential w S k = rho + d * q)
    (member : q ∈ table w d (sectorOf w d rho) S) :
    classify w d positive S k = ⟨sectorOf w d rho, S, q, member⟩ := by
  have mod : potential w S k % d = rho := by
    rw [coordinate, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt residue]
  have div : potential w S k / d = q := by
    rw [coordinate, Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt residue, Nat.zero_add]
  apply World.ext w d
  · simp only [classify_sector, mod]
  · rfl
  · change floor w d (sectorOf w d (potential w S k % d)) S (potential w S k / d)
      (classify_legal w d positive S k) = q
    simp only [mod, div]
    exact floor_eq_of_mem w d _ member

def representative_credit (x : World w d) : Nat :=
  x.sector.val + d * x.threshold - w.sum x.present

theorem representative_potential (positive : 0 < d) (x : World w d) :
    potential w x.present (representative_credit w d x) = x.sector.val + d * x.threshold := by
  have legal := (boundary_le_iff w d positive x.sector.val x.threshold x.present).mp
    (table_legal w d positive x.member)
  exact Nat.sub_add_cancel legal

theorem classify_representative (positive : 0 < d) (x : World w d) :
    classify w d positive x.present (representative_credit w d x) = x := by
  have member : x.threshold ∈ table w d (sectorOf w d x.sector.val) x.present := by
    simpa only [sectorOf_start] using x.member
  have classified := classify_eq w d positive (start_lt w d positive x.sector)
    (representative_potential w d positive x) member
  simpa only [sectorOf_start] using classified

def worldEquiv : World w d ≃
    (Σ I : Sector w d, Σ S : Finset Atom, { t : Nat // t ∈ table w d I S }) where
  toFun x := ⟨x.sector, x.present, ⟨x.threshold, x.member⟩⟩
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨I, S, t⟩; rfl

noncomputable instance worldFintype : Fintype (World w d) :=
  Fintype.ofEquiv (Σ I : Sector w d, Σ S : Finset Atom, { t : Nat // t ∈ table w d I S })
    (worldEquiv w d).symm

theorem finite_worlds : Finite (World w d) := inferInstance

def model : Model (World w d) Atom where
  valuation a := ⟨{x | a ∈ (OrderDual.ofDual x).present}, by
    intro x y xy hy
    exact xy.2.1 hy⟩

@[simp] theorem atom_iff (x : World w d) (a : Atom) :
    (model w d).Forces x (.atom a) ↔ a ∈ x.present := Iff.rfl

end Minerva.Intuit.WeightedObserver.Principal

/-- info: 'Minerva.Intuit.WeightedObserver.Principal.mem_table_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.mem_table_iff
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.boundary_mem_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.boundary_mem_table
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.table_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.table_legal
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.table_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.table_antitone
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.floor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.floor_mem
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.floor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.floor_le
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.floor_table_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.floor_table_iff
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.floor_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.floor_eq_of_mem
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.World.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.World.ext
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.access_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.access_iff
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.classify_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.classify_legal
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.classify_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.classify_sector
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.classify_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.classify_present
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.classify_threshold_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.classify_threshold_le
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.classify_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.classify_mono
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.classify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.classify_eq
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.representative_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.representative_potential
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.classify_representative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.classify_representative
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.finite_worlds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.finite_worlds
/-- info: 'Minerva.Intuit.WeightedObserver.Principal.atom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.atom_iff
