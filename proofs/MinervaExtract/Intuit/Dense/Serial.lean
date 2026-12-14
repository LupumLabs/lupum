import Intuit.Dense.ExclusionCertificate
import MinervaOrder.IntuitionisticSerialNumbering

/-! Serial producer states refine the existing borrowed exclusion checker boundary. -/

namespace Intuit.Dense.Serial

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

theorem next_rank_fits {layout : dense.DenseLayout} (basis : Basis layout)
    (state : Signature.Serial.State basis.code) (source : Signature.LocalType basis.code)
    (reason : basis.code.Implications) (removable : Signature.Serial.Removable basis.code state.records source reason) :
    state.count + 1 ≤ layout.signatures.val := by
  have bound := (Signature.Serial.count_bound basis.code
    (Signature.Serial.remove basis.code state source reason removable)).trans (Signature.local_card_bound basis.code)
  rw [Signature.Serial.remove_count] at bound
  simpa only [basis.count] using bound

theorem validates (certificate : dense.certificate.DenseCertificate) (basis : Basis certificate.layout)
    (meaning : TableMeaning basis certificate.exclusions) (state : Signature.Serial.State basis.code)
    (represented : meaning.table = CertificateCheck.exclusionTable basis.code state.records)
    (scratch : Slice Bool) (limits : error.Limits) (ready : Inputs certificate limits)
    (capacity : certificate.layout.subject.query.formula.nodes.val.length ≤ scratch.val.length)
    (work : scanCost certificate.layout ≤ limits.work.val) :
    ∃ receipt after, intuit_dense_validate_exclusions_extraction_root certificate scratch limits =
      ok (.Ok (some receipt), after) := by
  apply (sufficient certificate basis meaning scratch limits ready capacity work).mpr
  rw [represented, CertificateCheck.records_exclusionTable]
  exact state.valid

theorem absent_iff (certificate : dense.certificate.DenseCertificate) (basis : Basis certificate.layout)
    (meaning : TableMeaning basis certificate.exclusions) (state : Signature.Serial.State basis.code)
    (represented : meaning.table = CertificateCheck.exclusionTable basis.code state.records)
    (i : Fin certificate.layout.signatures.val) (lawful : Signature.Local basis.code (basis.key i)) :
    certificate.exclusions.val.getD i.val none = none ↔ state.records ⟨basis.key i, lawful⟩ = none := by
  classical
  have slot : meaning.table[(basis.index i).val] = state.records ⟨basis.key i, lawful⟩ := by
    rw [represented]
    simp only [CertificateCheck.exclusionTable, Vector.getElem_ofFn]
    change (if localRules : Signature.Local basis.code (basis.key i) then
      state.records ⟨basis.key i, localRules⟩ else none) = _
    rw [dif_pos lawful]
  have checked := meaning.represents i
  rw [slot] at checked
  cases found : state.records ⟨basis.key i, lawful⟩ with
  | none =>
    simp only [found, Admission.ExclusionRepresents] at checked
    exact ⟨fun _ => rfl, fun _ => checked⟩
  | some entry =>
    simp only [found, Admission.ExclusionRepresents] at checked
    obtain ⟨raw, same, _, _⟩ := checked
    constructor
    · intro absent
      rw [same] at absent
      cases absent
    · intro impossible
      cases impossible

theorem settled_absence (certificate : dense.certificate.DenseCertificate) (basis : Basis certificate.layout)
    (meaning : TableMeaning basis certificate.exclusions) (state : Signature.Serial.State basis.code)
    (represented : meaning.table = CertificateCheck.exclusionTable basis.code state.records)
    (done : Signature.Serial.Settled basis.code state)
    (i : Fin certificate.layout.signatures.val) (lawful : Signature.Local basis.code (basis.key i)) :
    certificate.exclusions.val.getD i.val none = none ↔
      ∃ n ≤ 2 ^ (certificate.layout.subject.observation.atoms.val + basis.code.impCount), ∃ F : Frame n,
        ∃ M : Model F (Fin certificate.layout.subject.observation.atoms.val), ∃ w : Fin n,
          Signature.actual basis.code M.semantic ⟨w⟩ = basis.key i :=
  (absent_iff certificate basis meaning state represented i lawful).trans
    (Signature.Serial.settled_realizable basis.code state done ⟨basis.key i, lawful⟩)

end Intuit.Dense.Serial

/-- info: 'Intuit.Dense.Serial.next_rank_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Serial.next_rank_fits

/-- info: 'Intuit.Dense.Serial.validates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Serial.validates

/-- info: 'Intuit.Dense.Serial.absent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Serial.absent_iff

/-- info: 'Intuit.Dense.Serial.settled_absence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Serial.settled_absence
