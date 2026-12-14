/- The actual constructor retains its bases and derives their opening frontier. -/
import EpochBasis.Funs
import Station.Observations

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis

abbrev Seal := metis.epoch.record.SealedEpoch
abbrev Basis := metis.epoch.basis.EpochBasis
abbrev Text := metis.causal_store.pair.Dotted metis.rhapsody.Rhapsody
abbrev Moves := metis.causal_store.pair.Dotted metis.metathesis.Metatheses
abbrev Map := metis.rhapsody.refound.RefoundMap
abbrev Consignment := metis.epoch.shadow.model.EpochConsignment

private theorem membership_clone (membership : metis.epoch.eviction.SealedMembership) :
    metis.epoch.eviction.SealedMembership.Insts.CoreCloneClone.clone membership =
      ok membership := by
  cases membership <;> rfl

theorem seal_clone (sealed : Seal) :
    metis.epoch.record.SealedEpoch.Insts.CoreCloneClone.clone sealed = ok sealed := by
  cases sealed with
  | mk profile declaration candidates protocol sealed_join membership =>
    cases profile <;> cases membership <;>
      simp [metis.epoch.record.SealedEpoch.Insts.CoreCloneClone.clone,
        metis.epoch.profile.EpochProfile.Insts.CoreCloneClone.clone,
        metis.epoch.gate.EpochAddress.Insts.CoreCloneClone.clone,
        alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone,
        metis.version_vector.VersionVector.Insts.CoreCloneClone.clone,
        alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone,
        core.option.Option.Insts.CoreCloneClone.clone,
        membership_clone]

/-- The normal return is indexed by the exact retained inputs and produced floor. -/
def Subject (text : Text) (moves : Moves) (map : Map) (sealed : Seal)
    (result : Consignment) : Prop :=
  result.text = text ∧ result.moves = moves ∧ result.map = map ∧
    result.basis.record = some sealed ∧
    ∃ context, metis.dot_set.algebra.DotSet.merge text.context moves.context = ok context ∧
      metis.dot_set.DotSet.floor context = ok result.basis.opening

/-- No normal constructor return can replace a base, map, seal, or opening. -/
theorem constructor_subject (text : Text) (moves : Moves) (map : Map) (sealed : Seal)
    (result : Consignment)
    (returned : metis.epoch.shadow.model.epoch_consignment_basis_extraction_root
      text moves map sealed = ok result) : Subject text moves map sealed result := by
  unfold metis.epoch.shadow.model.epoch_consignment_basis_extraction_root
    metis.epoch.shadow.model.EpochConsignment.new at returned
  rw [seal_clone] at returned
  simp only [bind_tc_ok, metis.causal_store.pair.Dotted.impl.context] at returned
  generalize mergeEq : metis.dot_set.algebra.DotSet.merge text.context moves.context =
    merged at returned
  cases merged with
  | fail error => simp at returned
  | div => simp at returned
  | ok context =>
    simp only [bind_tc_ok, metis.epoch.basis.EpochBasis.accepted] at returned
    generalize floorEq : metis.dot_set.DotSet.floor context = floor at returned
    cases floor with
    | fail error => simp at returned
    | div => simp at returned
    | ok opening =>
      simp only [bind_tc_ok, metis.attest.sources.Cut.from_witnessed] at returned
      cases returned
      exact ⟨rfl, rfl, rfl, rfl, context, mergeEq, floorEq⟩

/-- The actual merged context is canonical and denotes the two input supports. -/
def CanonicalSubject (text : Text) (moves : Moves) (result : Consignment) : Prop :=
  ∃ context, metis.dot_set.algebra.DotSet.merge text.context moves.context = ok context ∧
    Station.WholeCanonical context ∧
    Station.denoteWhole context = pure.FrameSupport.merge
      (Station.denoteWhole text.context) (Station.denoteWhole moves.context) ∧
    ∀ station, VersionVector.denoteNat result.basis.opening.counters.entries station =
      Station.observedAt (fun row => row.floor) context.stations.entries station

/-- Canonical input contexts make the actual constructor total with an exact floor. -/
theorem constructor_spec (text : Text) (moves : Moves) (map : Map) (sealed : Seal)
    (textCanonical : Station.WholeCanonical text.context)
    (movesCanonical : Station.WholeCanonical moves.context) :
    metis.epoch.shadow.model.epoch_consignment_basis_extraction_root text moves map sealed
      ⦃ result => Subject text moves map sealed result ∧
        CanonicalSubject text moves result ⦄ := by
  obtain ⟨context, merged, canonical, meaning⟩ := WP.spec_imp_exists
    (Station.dot_set_merge_spec text.context moves.context textCanonical movesCanonical)
  change metis.dot_set.algebra.DotSet.merge text.context moves.context = ok context at merged
  obtain ⟨observation, observed, _, coordinates⟩ := WP.spec_imp_exists
    (Station.dot_set_floor_exact context)
  have floorRun : metis.dot_set.DotSet.floor context = ok observation.2 := by
    unfold metis.dot_set.dot_set_floor_extraction_root at observed
    cases actual : metis.dot_set.DotSet.floor context <;> simp_all
    exact congrArg Prod.snd observed
  let result : Consignment :=
    { basis := { «record» := some sealed, opening := observation.2 }, text, moves, map }
  have returned :
      metis.epoch.shadow.model.epoch_consignment_basis_extraction_root text moves map sealed =
        ok result := by
    unfold metis.epoch.shadow.model.epoch_consignment_basis_extraction_root
      metis.epoch.shadow.model.EpochConsignment.new
    rw [seal_clone]
    simp [metis.causal_store.pair.Dotted.impl.context, merged,
      metis.epoch.basis.EpochBasis.accepted, floorRun,
      metis.attest.sources.Cut.from_witnessed, result]
  exact WP.exists_imp_spec ⟨result, returned,
    constructor_subject text moves map sealed result returned,
    context, merged, canonical, meaning, coordinates⟩

/-- Evidence remains attached to the actual generated constructor return. -/
abbrev Certified (text : Text) (moves : Moves) (map : Map) (sealed : Seal) :=
  { result : Consignment // Subject text moves map sealed result ∧
    CanonicalSubject text moves result }

noncomputable def certify (text : Text) (moves : Moves) (map : Map) (sealed : Seal)
    (textCanonical : Station.WholeCanonical text.context)
    (movesCanonical : Station.WholeCanonical moves.context) :
    Result (Certified text moves map sealed) :=
  match returned :
      metis.epoch.shadow.model.epoch_consignment_basis_extraction_root text moves map sealed with
  | ok result => ok ⟨result, by
      have spec := constructor_spec text moves map sealed textCanonical movesCanonical
      rw [returned] at spec
      exact (WP.spec_ok result).mp spec⟩
  | fail error => fail error
  | div => div

/-- Erasure preserves the exact return and every outer failure mode. -/
theorem certify_erases (text : Text) (moves : Moves) (map : Map) (sealed : Seal)
    (textCanonical : Station.WholeCanonical text.context)
    (movesCanonical : Station.WholeCanonical moves.context) :
    (do let result ← certify text moves map sealed textCanonical movesCanonical
        ok result.val) =
      metis.epoch.shadow.model.epoch_consignment_basis_extraction_root text moves map sealed := by
  unfold certify
  split <;> simp_all

/-- info: 'EpochBasis.seal_clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.seal_clone

/-- info: 'EpochBasis.constructor_subject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.constructor_subject

/-- info: 'EpochBasis.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.constructor_spec

/-- info: 'EpochBasis.certify_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.certify_erases

end EpochBasis
