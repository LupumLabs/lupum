import Minerva.Experiments.AdditiveCapCertificates
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# The SixB additive cap certificate

The six boundary points, eight marginal trades, and two gluing caps come from
the template certificate. The admission labels are defined by the boundary.
The trades rule out every four-element rejection set for an arbitrary integer
cap accepting those labels. Lowering the gluing thresholds gives an exact
two-cap cover of the side-six table.
-/

namespace Minerva.Experiments.AdditiveCapCertificates.SixB

/-- The labeled refusal positions from the certificate, in order. -/
def boundary : Fin 6 → Cell 6 6 6 :=
  ![(0, 2, 5), (1, 4, 3), (2, 5, 0), (3, 1, 4), (4, 3, 1), (5, 0, 2)]

/-- A cell is admitted when it lies outside the upward closure of the boundary. -/
def table : Table 6 6 6 := fun p =>
  !(List.finRange 6).any (fun i => decide (boundary i ≤ p))

theorem table_eq_true_iff (p : Cell 6 6 6) :
    table p = true ↔ ∀ i : Fin 6, ¬ boundary i ≤ p := by
  simp [table, List.any_eq_false]

theorem boundary_antichain :
    ∀ i j : Fin 6, boundary i ≤ boundary j → i = j := by decide

theorem boundary_axis_injective :
    Function.Injective (fun i => (boundary i).1) ∧
      Function.Injective (fun i => (boundary i).2.1) ∧
      Function.Injective (fun i => (boundary i).2.2) := by
  unfold Function.Injective
  decide

set_option maxRecDepth 1024 in
theorem admission_count :
    ((Finset.univ : Finset (Cell 6 6 6)).filter fun p => table p = true).card = 130 := by
  decide

/-- Each witness lists the refused indices and the admitted cells, with multiplicity one. -/
private abbrev TradeWitness := List (Fin 6) × List (Cell 6 6 6)

private def witnesses : List TradeWitness :=
  [([0, 1, 3], [(0, 4, 4), (1, 1, 5), (3, 2, 3)]),
   ([0, 2, 3], [(0, 5, 4), (2, 1, 5), (3, 2, 0)]),
   ([0, 2, 5], [(0, 5, 2), (2, 0, 5), (5, 2, 0)]),
   ([0, 4, 5], [(0, 3, 2), (4, 0, 5), (5, 2, 1)]),
   ([1, 2, 4], [(1, 5, 1), (2, 3, 3), (4, 4, 0)]),
   ([1, 2, 5], [(1, 5, 2), (2, 0, 3), (5, 4, 0)]),
   ([1, 3, 4], [(1, 3, 4), (3, 4, 1), (4, 1, 3)]),
   ([3, 4, 5], [(3, 3, 2), (4, 0, 4), (5, 1, 1)])]

private def toTrade (witness : TradeWitness) : Trade 6 6 6 where
  admitted := witness.2.map fun p => ⟨p, 1⟩
  refused := witness.1.map fun i => ⟨boundary i, 1⟩

private def checkTrades (catalogue : List TradeWitness) : Bool :=
  catalogue.all fun witness => (toTrade witness).check table

private def hits (catalogue : List TradeWitness) (indices : Finset (Fin 6)) : Bool :=
  catalogue.any fun witness => witness.1.all fun i => decide (i ∈ indices)

private def checkCoverage (catalogue : List TradeWitness) : Bool :=
  decide (∀ indices ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
    hits catalogue indices = true)

private theorem trades_checked : checkTrades witnesses = true := by decide

private theorem coverage_checked : checkCoverage witnesses = true := by decide

/-- Every four indices contain the refused support of a checked labeled trade. -/
theorem four_subset_has_trade (indices : Finset (Fin 6)) (size : indices.card = 4) :
    ∃ trade : Trade 6 6 6, trade.Valid table ∧
      ∀ entry ∈ trade.refused, ∃ i ∈ indices, entry.cell = boundary i := by
  have inDomain := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ indices, size⟩
  have covered : ∀ s ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
      hits witnesses s = true := of_decide_eq_true coverage_checked
  obtain ⟨witness, inCatalogue, fits⟩ := List.any_eq_true.mp (covered indices inDomain)
  have checked := List.all_eq_true.mp trades_checked witness inCatalogue
  refine ⟨toTrade witness, (Trade.check_iff _ _).mp checked, ?_⟩
  intro entry member
  obtain ⟨i, inWitness, rfl⟩ := List.mem_map.mp member
  exact ⟨i, of_decide_eq_true (List.all_eq_true.mp fits i inWitness), rfl⟩

/-- Every integer cap accepting all coarse admissions rejects at most three boundary points. -/
theorem accepts_at_most_three (cap : Cap 6 6 6)
    (acceptsAll : ∀ p, table p = true → cap.Accepts p) :
    ((Finset.univ : Finset (Fin 6)).filter fun i =>
      cap.threshold < cap.load (boundary i)).card ≤ 3 := by
  let rejected := (Finset.univ : Finset (Fin 6)).filter fun i =>
    cap.threshold < cap.load (boundary i)
  change rejected.card ≤ 3
  by_contra tooMany
  have four_le : 4 ≤ rejected.card := by omega
  obtain ⟨indices, subset, size⟩ := Finset.exists_subset_card_eq four_le
  obtain ⟨trade, valid, support⟩ := four_subset_has_trade indices size
  apply valid.excludes_cap acceptsAll
  intro entry member
  obtain ⟨i, inIndices, cell⟩ := support entry member
  rw [cell]
  exact (Finset.mem_filter.mp (subset inIndices)).2

private def duplicatedLastTrade : List TradeWitness :=
  witnesses.take 7 ++ witnesses.take 1

/-- Replacing trade 345 by a second copy of 013 loses coverage while preserving all trade checks. -/
theorem duplicate_trade_loses_coverage :
    duplicatedLastTrade.length = witnesses.length ∧
      checkTrades duplicatedLastTrade = true ∧
      hits duplicatedLastTrade {2, 3, 4, 5} = false ∧
      checkCoverage duplicatedLastTrade = false := by decide

/-- The two complementary triples used by the gluing construction. -/
def coarseSupport : Fin 2 → Finset (Fin 6) :=
  ![{0, 1, 4}, {2, 3, 5}]

/-- The gluing profiles place the selected boundary triple exactly on the threshold. -/
def coarseCap : Fin 2 → Cap 6 6 6 :=
  ![⟨![0, 3, 4, 5, 10, 11], ![0, 1, 11, 16, 19, 20], ![0, 5, 6, 9, 10, 20], 31⟩,
    ⟨![0, 1, 12, 15, 16, 22], ![0, 3, 4, 5, 6, 17], ![0, 1, 7, 8, 11, 12], 29⟩]

theorem coarse_support_partition :
    (coarseSupport 0).card = 3 ∧ (coarseSupport 1).card = 3 ∧
      Disjoint (coarseSupport 0) (coarseSupport 1) ∧
      coarseSupport 0 ∪ coarseSupport 1 = Finset.univ := by decide

/-- Gluing requires strict increments, unit slack away from the support, and exact equality on it. -/
def GluingMargins (cap : Cap 6 6 6) (support : Finset (Fin 6)) : Prop :=
  (∀ i : Fin 5, cap.x i.castSucc + 1 ≤ cap.x i.succ ∧
    cap.y i.castSucc + 1 ≤ cap.y i.succ ∧ cap.z i.castSucc + 1 ≤ cap.z i.succ) ∧
  (∀ x y z : Fin 6, table (x, y, z) = true → cap.load (x, y, z) ≤ cap.threshold - 1) ∧
  (∀ i : Fin 6, if i ∈ support then cap.load (boundary i) = cap.threshold
    else cap.load (boundary i) ≤ cap.threshold - 1)

theorem coarse_margins : ∀ group : Fin 2, GluingMargins (coarseCap group) (coarseSupport group) := by
  unfold GluingMargins
  decide

/-- Lowering the threshold turns the selected boundary equalities into strict rejections. -/
def loweredCap (group : Fin 2) : Cap 6 6 6 :=
  { coarseCap group with threshold := (coarseCap group).threshold - 1 }

theorem lowered_cap_rejects_group : ∀ group : Fin 2,
    ((Finset.univ : Finset (Fin 6)).filter fun i =>
      (loweredCap group).threshold < (loweredCap group).load (boundary i)) = coarseSupport group := by
  decide

theorem caps_checked : checkCover table [loweredCap 0, loweredCap 1] = true := by decide

/-- The side-six table has an exact two-cap cover and every exact cover uses at least two caps. -/
theorem table_exact_two :
    (∃ caps : List (Cap 6 6 6), caps.length = 2 ∧ Realizes table caps) ∧
      ∀ caps : List (Cap 6 6 6), Realizes table caps → 2 ≤ caps.length := by
  refine ⟨⟨[loweredCap 0, loweredCap 1], rfl, (checkCover_iff _ _).mp caps_checked⟩, ?_⟩
  intro caps cover
  obtain ⟨trade, valid, _⟩ := four_subset_has_trade {0, 1, 2, 3} (by decide)
  exact valid.two_le_cover_length cover


/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.boundary_axis_injective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms boundary_axis_injective

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.admission_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admission_count

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.four_subset_has_trade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms four_subset_has_trade

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.accepts_at_most_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms accepts_at_most_three

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.duplicate_trade_loses_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms duplicate_trade_loses_coverage

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.coarse_margins' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms coarse_margins

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.caps_checked' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms caps_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.table_exact_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms table_exact_two

end Minerva.Experiments.AdditiveCapCertificates.SixB
