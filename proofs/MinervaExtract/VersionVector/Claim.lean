/- Claims against a trusted lower bound over the generated `difference`
(S817 intake).

The denotational layer proves the generated `difference` denotes the
station residual and repays exactly against the creditor it was
computed against. This module states the claim-envelope laws of
`MinervaOrder.ClaimEnvelope` at the generated code. Against a trusted
lower bound of the creditor: the generated difference is the least
claim sound for every creditor above the bound; it repays exactly
against each of them, with the generated `merge` as the join; it never
exceeds the debtor; and a claim computed against a synthetic model
stalls at a station exactly where the creditor lies below the debtor
and the model at or above it.

Creditors above the bound are quantified as meanings, so a universal
statement needs no generated creditor. Hypotheses follow the
collection contract: `Ordered` entries where the pure read is
consulted. These theorems are corollaries of the governed denotation
claim over the same roots and operations; no new extraction touchpoint
is introduced. The claims remain relative to the executable collection
model and to translation adequacy. -/
import VersionVector.Denotation
import MinervaOrder.ClaimEnvelope

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace VersionVector

/-- Bridge to the `max` spelling the `omega` normalizer understands. -/
private theorem natMax_eq (left right : Nat) :
    Nat.max left right = max left right := rfl

/-- The pure law: the station residual against a lower bound repays
exactly against every creditor above the bound. -/
theorem max_chainResidual_of_le {debtor bound creditor : Nat}
    (h : bound ≤ creditor) :
    max creditor (MinervaOrder.Repair.chainResidual debtor bound) =
      max debtor creditor := by
  unfold MinervaOrder.Repair.chainResidual
  split <;> omega

/-- The pure stall law: the claim computed against `model` misses the
debtor against `creditor` exactly where the creditor lies below the
debtor and the model at or above it. -/
theorem chainResidual_stall_iff (debtor creditor model : Nat) :
    ¬ debtor ≤ max creditor (MinervaOrder.Repair.chainResidual debtor model) ↔
      creditor < debtor ∧ debtor ≤ model := by
  unfold MinervaOrder.Repair.chainResidual
  split <;> omega

/-- **Exact repayment above the bound, generated on both sides.** The
generated difference against a bound, merged by the generated `merge`
into any creditor above the bound, reaches exactly the join of debtor
and creditor. -/
theorem difference_bound_repays
    (left bound creditor : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hBound : Ordered bound.counters.entries)
    (hAbove : PointwiseLE bound creditor) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left bound
      ⦃ owed =>
        minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
            creditor owed
          ⦃ joined => ∀ query,
            denoteNat joined.counters.entries query =
              max (denoteNat left.counters.entries query)
                (denoteNat creditor.counters.entries query) ⦄ ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_denotes_chainResidual left bound hLeft hBound) ?_
  intro owed owedForm
  refine Aeneas.Std.WP.spec_mono (merge_pointwise_max creditor owed) ?_
  intro joined joinedForm query
  rw [joinedForm query, owedForm query, natMax_eq]
  exact max_chainResidual_of_le (hAbove query)

/-- **The generated difference is the least claim above the bound.** A
probe dominates the owed claim exactly when the debtor is covered by
every creditor meaning above the bound joined with the probe. -/
theorem difference_bound_least
    (left bound probe : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hBound : Ordered bound.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left bound
      ⦃ owed => PointwiseLE owed probe ↔
        ∀ creditor : Key → Nat,
          (∀ query, denoteNat bound.counters.entries query ≤ creditor query) →
          ∀ query, denoteNat left.counters.entries query ≤
            max (creditor query) (denoteNat probe.counters.entries query) ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_denotes_chainResidual left bound hLeft hBound) ?_
  intro owed owedForm
  constructor
  · intro below creditor above query
    have residualBelow := below query
    rw [owedForm query] at residualBelow
    have covered :=
      (MinervaOrder.Repair.chainResidual_le_iff _ _ _).mp residualBelow
    have bound := above query
    omega
  · intro covered query
    rw [owedForm query]
    exact (MinervaOrder.Repair.chainResidual_le_iff _ _ _).mpr
      (covered (fun q => denoteNat bound.counters.entries q) (fun _ => le_rfl) query)

/-- **The synthetic stall, generated.** The claim computed against a
model vector misses the debtor against a creditor at a station exactly
where the creditor lies below the debtor and the model at or above
it. -/
theorem difference_model_stall_iff
    (left model creditor : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hModel : Ordered model.counters.entries) (query : Key) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left model
      ⦃ owed =>
        ¬ denoteNat left.counters.entries query ≤
            max (denoteNat creditor.counters.entries query)
              (denoteNat owed.counters.entries query) ↔
          denoteNat creditor.counters.entries query <
              denoteNat left.counters.entries query ∧
            denoteNat left.counters.entries query ≤
              denoteNat model.counters.entries query ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_denotes_chainResidual left model hLeft hModel) ?_
  intro owed owedForm
  rw [owedForm query]
  exact chainResidual_stall_iff _ _ _

/-- The generated difference never overshoots: it lies below the
debtor, coordinatewise. -/
theorem difference_le_debtor
    (left bound : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hBound : Ordered bound.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left bound
      ⦃ owed => PointwiseLE owed left ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_denotes_chainResidual left bound hLeft hBound) ?_
  intro owed owedForm query
  rw [owedForm query]
  unfold MinervaOrder.Repair.chainResidual
  split <;> omega

/-! ## Axiom footprints -/

/-- info: 'VersionVector.max_chainResidual_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.max_chainResidual_of_le

/-- info: 'VersionVector.chainResidual_stall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.chainResidual_stall_iff

/-- info: 'VersionVector.difference_bound_repays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.difference_bound_repays

/-- info: 'VersionVector.difference_bound_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.difference_bound_least

/-- info: 'VersionVector.difference_model_stall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.difference_model_stall_iff

/-- info: 'VersionVector.difference_le_debtor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.difference_le_debtor

end VersionVector
