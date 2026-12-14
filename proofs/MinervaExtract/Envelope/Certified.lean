/- distinct raw and operational certificates at the generated admission decision.

The new operational bridge checks the envelope of the unit representative, then transfers
least closure along equality of the complete action family. Raw arcs of the original target
are unchanged. These are theorem interfaces, not runtime evidence inferred from annotations.

The fixed-input VersionVector merge is the first code-to-envelope instance: its generated
pointwise-max theorem supplies the evaluation correspondence and a semantic theorem proves
raw containment. Input representation is explicit on the entire finite box. The generated
merge still writes the whole target; both unit and coordinate-jump guarantees are proved
separately. Relating a caller's scheduling to these actions requires its own proof.
No new extraction roots or compiler adequacy claims are introduced.
-/
import Envelope.Admission
import MinervaOrder.UnitEnvelope
import VersionVector.Proofs

open Aeneas Aeneas.Std Result WP
open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure MinervaOrder.UnitEnvelope

namespace Envelope.Certified

/-- A raw code certificate discharges the original inflationarity and containment premises. -/
theorem admits_raw {n : ℕ} {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.admits E = ok true)
    {h : Fin n → ℕ} {F : Net h} (cert : RawCertificate (envelopeOf E hE) F) (s : Box h) :
    LeastClosure (unit F) s :=
  Admission.admits_leastClosure hE hb h F cert.inflationary cert.covers s

/-- Unit evidence is checked against the representative, with behavior transferred to F. -/
theorem admits_operational {n : ℕ} {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.admits E = ok true)
    {h : Fin n → ℕ} {F : Net h}
    (cert : OperationalCertificate (envelopeOf E hE) F) (s : Box h) :
    LeastClosure (unit F) s := by
  have ht := Admission.admits_leastClosure hE hb h (unitTarget F)
    (unitTarget_inflationary F) cert.covers_unit s
  rwa [unit_unitTarget] at ht

/-- The operational credential also transfers equality of reachable fixed endpoints. -/
theorem admits_operational_forkFree {n : ℕ} {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.admits E = ok true)
    {h : Fin n → ℕ} {F : Net h}
    (cert : OperationalCertificate (envelopeOf E hE) F) (s : Box h) : ¬Fork F s := by
  haveI := Admission.nonempty_of_wf hE
  exact (not_fork_iff_determinate cert.inflationary s).mpr
    (LeastClosure.determinate (admits_operational hE hb cert s))

section Merge

variable {n : ℕ} {h : Fin n → ℕ}

/-- Pointwise decoding of selected counter keys represents a lawful box state. -/
def RepresentsBox (keys : Fin n → VersionVector.Key)
    (v : minerva.metis.version_vector.VersionVector) (x : Box h) : Prop :=
  ∀ i, VersionVector.denoteNat v.counters.entries (keys i) = x.1 i

/-- Exact generated evaluation matches the certified target at every selected coordinate. -/
theorem merge_refines_joinTarget (keys : Fin n → VersionVector.Key)
    (left right : minerva.metis.version_vector.VersionVector) (x incoming : Box h)
    (hx : RepresentsBox keys left x) (ha : RepresentsBox keys right incoming) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root left right
      ⦃ result => RepresentsBox keys result (joinTarget incoming x) ⦄ := by
  step with VersionVector.merge_pointwise_max
  intro i
  rw [result_post, hx i, ha i]
  rfl

/-- A full-box representation contract binds the proved envelope to one generated-code family.
The incoming vector is fixed; arbitrary membership or input changes are outside this family. -/
theorem merge_family_certificate (keys : Fin n → VersionVector.Key)
    (encode : Box h → minerva.metis.version_vector.VersionVector)
    (right : minerva.metis.version_vector.VersionVector) (incoming : Box h)
    (hencode : ∀ x, RepresentsBox keys (encode x) x)
    (ha : RepresentsBox keys right incoming) :
    RawCertificate diagonalEnvelope (joinTarget incoming) ∧
      ∀ x, minerva.metis.version_vector.lattice.version_vector_merge_extraction_root (encode x) right
        ⦃ result => RepresentsBox keys result (joinTarget incoming x) ⦄ :=
  ⟨joinTarget_certificate incoming, fun x => merge_refines_joinTarget keys _ _ x incoming (hencode x) ha⟩

/-- Any generated envelope containing the proved diagonal permissions certifies the merge target.
Only graph inclusion remains here; the target's raw containment is already a theorem. -/
theorem admits_merge {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.admits E = ok true)
    (hdiagonal : ∀ i, envelopeOf E hE i i 1) (incoming s : Box h) :
    LeastClosure (unit (joinTarget incoming)) s := by
  have cert := joinTarget_certificate incoming
  apply admits_raw hE hb ⟨cert.inflationary, ?_⟩ s
  intro j i sign ha
  obtain ⟨rfl, rfl⟩ := cert.covers j i sign ha
  exact hdiagonal j

/-- Coordinate writes of the merge target have a separate jump guarantee, from absence
of every negative arc, including self-arcs. Caller scheduling is a separate obligation. -/
theorem merge_jump_leastClosure [Nonempty (Fin n)] (incoming s : Box h) :
    LeastClosure (jump (joinTarget incoming)) s := by
  have cert := joinTarget_certificate incoming
  apply leastClosure_jump_of_noNegative cert.inflationary _ s
  intro j i ha
  have hs := (cert.covers j i (-1) ha).2
  exact (by decide : (-1 : ℤˣ) ≠ 1) hs

/-- Generated evaluations refine the target whose proved raw envelope is admitted by the
generated decision. Both unit and coordinate-jump closure are supplied for that target. -/
theorem admits_generated_merge {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.admits E = ok true)
    (hdiagonal : ∀ i, envelopeOf E hE i i 1)
    (keys : Fin n → VersionVector.Key)
    (encode : Box h → minerva.metis.version_vector.VersionVector)
    (right : minerva.metis.version_vector.VersionVector) (incoming : Box h)
    (hencode : ∀ x, RepresentsBox keys (encode x) x)
    (ha : RepresentsBox keys right incoming) :
    (∀ x, minerva.metis.version_vector.lattice.version_vector_merge_extraction_root (encode x) right
      ⦃ result => RepresentsBox keys result (joinTarget incoming x) ⦄) ∧
      ∀ s, LeastClosure (unit (joinTarget incoming)) s ∧
        LeastClosure (jump (joinTarget incoming)) s := by
  haveI := Admission.nonempty_of_wf hE
  exact ⟨(merge_family_certificate keys encode right incoming hencode ha).2,
    fun s => ⟨admits_merge hE hb hdiagonal incoming s, merge_jump_leastClosure incoming s⟩⟩

end Merge

/-- info: 'Envelope.Certified.admits_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Certified.admits_raw

/-- info: 'Envelope.Certified.admits_operational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Certified.admits_operational

/-- info: 'Envelope.Certified.admits_operational_forkFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Certified.admits_operational_forkFree

/-- info: 'Envelope.Certified.merge_refines_joinTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Certified.merge_refines_joinTarget

/-- info: 'Envelope.Certified.merge_family_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Certified.merge_family_certificate

/-- info: 'Envelope.Certified.admits_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Certified.admits_merge

/-- info: 'Envelope.Certified.merge_jump_leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Certified.merge_jump_leastClosure

/-- info: 'Envelope.Certified.admits_generated_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Certified.admits_generated_merge

end Envelope.Certified
