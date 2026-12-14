/-
The Lean-only quotient baseline for merge-only amortization (S501, R-167).

`DeliveryBag` makes permutation invariance structural by retaining incoming
supports as a multiset. Only observations proved independent of delivery order
belong here. Schedule-sensitive work, release, ranks, and failure identities
remain on list representatives in `Amortization.lean`.
-/

import MinervaOrder.Amortization

namespace MinervaOrder.Amortization

open FiniteSupport GradeAbstraction VectorShell

/-- Incoming supports modulo delivery order. -/
structure DeliveryBag where
  frames : Multiset Supp
deriving DecidableEq

namespace DeliveryBag

/-- Forget the delivery order of a concrete schedule. -/
def ofList (frames : List Supp) : DeliveryBag :=
  ⟨frames⟩

/-- Two schedules construct the same bag exactly when they are permutations. -/
theorem ofList_eq_iff_perm {left right : List Supp} :
    ofList left = ofList right ↔ left.Perm right := by
  simp [ofList, Multiset.coe_eq_coe]

/-- The support reached after every incoming frame is merged. -/
def merged (bag : DeliveryBag) : Supp :=
  bag.frames.sup

/-- The sum of incoming excess charges. -/
def inputExcess (bag : DeliveryBag) : Nat :=
  (bag.frames.map excess).sum

/-- The sum of incoming support cardinalities. -/
def inputCard (bag : DeliveryBag) : Nat :=
  (bag.frames.map Finset.card).sum

/-- The final support from an explicit initial state. -/
def final (bag : DeliveryBag) (initial : Supp) : Supp :=
  initial ∪ bag.merged

/-- Schedule-independent absorption plus redundancy cost. -/
def combinedCost (bag : DeliveryBag) (initial : Supp) : Nat :=
  excess initial + bag.inputExcess - excess (bag.final initial)

/-- Schedule-independent overlap mass. -/
def overlapMass (bag : DeliveryBag) (initial : Supp) : Nat :=
  initial.card + bag.inputCard - (bag.final initial).card

/-- Forced levels through a finite observation bound. -/
def forcedLevels (bound : Nat) (bag : DeliveryBag) (initial : Supp) :
    Finset Nat :=
  Quotient.lift
    (fun frames => Amortization.forcedLevels bound frames initial)
    (fun _ _ perm => Amortization.forcedLevels_perm perm bound initial)
    bag.frames

@[simp]
theorem merged_ofList (frames : List Supp) :
    (ofList frames).merged = frames.foldl (· ∪ ·) ∅ := by
  exact Multiset.coe_fold_l (· ∪ ·) ∅ frames

@[simp]
theorem inputExcess_ofList (frames : List Supp) :
    (ofList frames).inputExcess = (frames.map excess).sum := rfl

@[simp]
theorem inputCard_ofList (frames : List Supp) :
    (ofList frames).inputCard = (frames.map Finset.card).sum := rfl

@[simp]
theorem final_ofList (frames : List Supp) (initial : Supp) :
    (ofList frames).final initial = frames.foldl (· ∪ ·) initial := by
  simp only [final, merged_ofList]
  exact (foldl_union_start frames initial).symm

/-- Final excess is funded by the initial potential and incoming charges. -/
theorem finalExcess_le (bag : DeliveryBag) (initial : Supp) :
    excess (bag.final initial) ≤ excess initial + bag.inputExcess := by
  rcases bag with ⟨frames⟩
  refine Quotient.inductionOn frames ?_
  intro schedule
  have ledger := merge_session schedule initial
  rw [final_merges] at ledger
  change excess ((ofList schedule).final initial) ≤
    excess initial + (ofList schedule).inputExcess
  rw [final_ofList, inputExcess_ofList]
  omega

/-- The quotient cost satisfies the exact session ledger. -/
theorem combinedCost_ledger (bag : DeliveryBag) (initial : Supp) :
    bag.combinedCost initial + excess (bag.final initial) =
      excess initial + bag.inputExcess := by
  exact Nat.sub_add_cancel (bag.finalExcess_le initial)

/-- Final cardinality is funded by the initial and incoming cardinalities. -/
theorem finalCard_le (bag : DeliveryBag) (initial : Supp) :
    (bag.final initial).card ≤ initial.card + bag.inputCard := by
  rcases bag with ⟨frames⟩
  refine Quotient.inductionOn frames ?_
  intro schedule
  have ledger := overlapSum_ledger schedule initial
  change ((ofList schedule).final initial).card ≤
    initial.card + (ofList schedule).inputCard
  rw [final_ofList, inputCard_ofList]
  omega

/-- The quotient overlap satisfies the exact cardinality ledger. -/
theorem overlapMass_ledger (bag : DeliveryBag) (initial : Supp) :
    bag.overlapMass initial + (bag.final initial).card =
      initial.card + bag.inputCard := by
  exact Nat.sub_add_cancel (bag.finalCard_le initial)

/-- The quotient cost agrees with every representative's combined spend. -/
theorem combinedCost_ofList (frames : List Supp) (initial : Supp) :
    (ofList frames).combinedCost initial =
      spend Step.apply Step.work (frames.map Step.merge) initial +
        spend Step.apply Step.release (frames.map Step.merge) initial := by
  have ledger := merge_session frames initial
  simp only [combinedCost, inputExcess_ofList, final_ofList]
  rw [final_merges] at ledger
  omega

/-- The quotient overlap agrees with every representative's overlap stream. -/
theorem overlapMass_ofList (frames : List Supp) (initial : Supp) :
    (ofList frames).overlapMass initial = overlapSum frames initial := by
  have ledger := overlapSum_ledger frames initial
  simp only [overlapMass, inputCard_ofList, final_ofList]
  omega

/-- Quotient forced levels agree with every representative schedule. -/
@[simp]
theorem forcedLevels_ofList (bound : Nat) (frames : List Supp)
    (initial : Supp) :
    (ofList frames).forcedLevels bound initial =
      Amortization.forcedLevels bound frames initial := rfl

end DeliveryBag
end MinervaOrder.Amortization

/-! The quotient boundary adds no axioms beyond the representative theorems. -/

/-- info: 'MinervaOrder.Amortization.DeliveryBag.ofList_eq_iff_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.ofList_eq_iff_perm

/-- info: 'MinervaOrder.Amortization.DeliveryBag.merged_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.merged_ofList

/-- info: 'MinervaOrder.Amortization.DeliveryBag.inputExcess_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.inputExcess_ofList

/-- info: 'MinervaOrder.Amortization.DeliveryBag.inputCard_ofList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.inputCard_ofList

/-- info: 'MinervaOrder.Amortization.DeliveryBag.final_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.final_ofList

/-- info: 'MinervaOrder.Amortization.DeliveryBag.finalExcess_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.finalExcess_le

/-- info: 'MinervaOrder.Amortization.DeliveryBag.combinedCost_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.combinedCost_ofList

/-- info: 'MinervaOrder.Amortization.DeliveryBag.combinedCost_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.combinedCost_ledger

/-- info: 'MinervaOrder.Amortization.DeliveryBag.finalCard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.finalCard_le

/-- info: 'MinervaOrder.Amortization.DeliveryBag.overlapMass_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.overlapMass_ofList

/-- info: 'MinervaOrder.Amortization.DeliveryBag.overlapMass_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.overlapMass_ledger

/-- info: 'MinervaOrder.Amortization.DeliveryBag.forcedLevels_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.DeliveryBag.forcedLevels_ofList
