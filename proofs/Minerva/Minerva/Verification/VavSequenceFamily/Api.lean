import Minerva.Verification.VavSequenceFamily.Model

/-! Count-selected finite normalization over the exact retained family and witness. -/

open Aeneas Aeneas.Std Result vav_core
open Minerva.Affect.DependentCode

namespace Minerva.Verification.VavSequenceFamily

theorem code_eq (family : sequence_family.Family) (count : Usize) :
    sequence_family.Family.code family count = ok (selectedCode family count) := by
  simp [sequence_family.Family.code, core.num.Usize.is_multiple_of,
    UScalar.is_multiple_of, selectedCode]
  split <;> rfl

theorem family_accessors (family : sequence_family.Family) :
    sequence_family.Family.impl.source family = ok family.source ∧
    sequence_family.Family.rows family =
      ok (alloc.vec.Vec.deref family.even_row, alloc.vec.Vec.deref family.odd_row) ∧
    sequence_family.Family.impl.collapsed family = ok family.collapsed := ⟨rfl, rfl, rfl⟩

theorem bound_accessors {W : Type} (bound : sequence_family.BoundNormal W) :
    sequence_family.BoundNormal.impl.family bound = ok bound.family ∧
    sequence_family.BoundNormal.source bound = ok bound.family.source ∧
    sequence_family.BoundNormal.impl.witness bound = ok bound.witness ∧
    sequence_family.BoundNormal.impl.count bound = ok bound.count ∧
    sequence_family.BoundNormal.impl.normal bound = ok bound.normal :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem normalize_success_iff {W : Type} (family : sequence_family.Family) (witness : W)
    (count : Usize) (raw : finite.Value) (bound : sequence_family.BoundNormal W) :
    sequence_family.Family.normalize family witness count raw = ok (.Ok bound) ↔
      bound.family = family ∧ bound.witness = witness ∧ bound.count = count ∧
        finite_normalize (selectedCode family count) raw = ok (.Ok bound.normal) := by
  obtain ⟨result, returned⟩ := VavFinite.Code.normalize_total (selectedCode family count) raw
  have returned' : finite.Code.normalize (selectedCode family count) raw = ok result := returned
  simp only [sequence_family.Family.normalize, code_eq, returned', bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err error =>
    constructor
    · intro impossible; cases impossible
    · rintro ⟨_, _, _, impossible⟩
      rw [returned] at impossible
      cases impossible
  | Ok normal =>
    constructor
    · intro same
      cases same
      exact ⟨rfl, rfl, rfl, returned⟩
    · rintro ⟨family_eq, witness_eq, count_eq, normal_eq⟩
      have normal_eq : normal = bound.normal := by simpa using returned.symm.trans normal_eq
      cases bound
      simp_all

theorem normalize_total {W : Type} (family : sequence_family.Family) (witness : W)
    (count : Usize) (raw : finite.Value) :
    ∃ result, sequence_family.Family.normalize family witness count raw = ok result := by
  obtain ⟨result, returned⟩ := VavFinite.Code.normalize_total (selectedCode family count) raw
  have returned' : finite.Code.normalize (selectedCode family count) raw = ok result := returned
  cases result with
  | Err error =>
    exact ⟨.Err error, by simp only [sequence_family.Family.normalize, code_eq,
      returned', bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]⟩
  | Ok normal =>
    exact ⟨.Ok ⟨family, witness, count, normal⟩, by
      simp only [sequence_family.Family.normalize, code_eq, returned', bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch]⟩

theorem normalize_refusal_iff {W : Type} (family : sequence_family.Family) (witness : W)
    (count : Usize) (raw : finite.Value) (error : finite.Error) :
    sequence_family.Family.normalize family witness count raw = ok (.Err error) ↔
      finite_normalize (selectedCode family count) raw = ok (.Err error) := by
  obtain ⟨result, returned⟩ := VavFinite.Code.normalize_total (selectedCode family count) raw
  have returned' : finite.Code.normalize (selectedCode family count) raw = ok result := returned
  rw [returned]
  cases result <;> simp only [sequence_family.Family.normalize, code_eq, returned', bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, Result.ok.injEq, core.result.Result.Err.injEq, reduceCtorEq]

theorem normalize_realizes {W : Type} (family : sequence_family.Family) (wf : Family.Wf family)
    (witness : W) (count : Usize) (raw : finite.Value)
    (value : FiniteNormalizers.El (VavFinite.Code.code (selectedCode family count)))
    (realizes : VavFinite.Realizes (selectedCode family count).node raw value) :
    ∃ bound, sequence_family.Family.normalize family witness count raw = ok (.Ok bound) ∧
      bound.family = family ∧ bound.witness = witness ∧ bound.count = count ∧
      VavFinite.Normal.At (selectedCode family count) bound.normal
        (FiniteNormalizers.encode (VavFinite.Code.code (selectedCode family count)) value) := by
  obtain ⟨normal, returned, at_index⟩ :=
    VavFinite.Code.normalize_realizes (selectedCode family count) (wf.selected count) raw value realizes
  exact ⟨⟨family, witness, count, normal⟩,
    (normalize_success_iff family witness count raw _).mpr ⟨rfl, rfl, rfl, returned⟩,
    rfl, rfl, rfl, at_index⟩

theorem decode_eq {W : Type} (bound : sequence_family.BoundNormal W) :
    sequence_family.BoundNormal.decode bound =
      finite_decode (selectedCode bound.family bound.count) bound.normal := by
  simp only [sequence_family.BoundNormal.decode, code_eq, bind_tc_ok, finite_decode]

theorem decode_total {W : Type} (bound : sequence_family.BoundNormal W)
    (wf : Family.Wf bound.family) :
    ∃ result, sequence_family.BoundNormal.decode bound = ok result := by
  rw [decode_eq]
  exact VavFinite.Code.decode_total _ (wf.selected bound.count) _

/-- No count or witness can be silently changed by a successful normalization. -/
theorem normalize_decode {W : Type} (family : sequence_family.Family) (wf : Family.Wf family)
    (witness : W) (count : Usize) (raw : finite.Value) (bound : sequence_family.BoundNormal W)
    (returned : sequence_family.Family.normalize family witness count raw = ok (.Ok bound)) :
    sequence_family.BoundNormal.decode bound = ok (.Ok raw) := by
  obtain ⟨same_family, _, same_count, normalized⟩ :=
    (normalize_success_iff family witness count raw bound).mp returned
  rw [decode_eq, same_family, same_count]
  exact VavFinite.Code.normalize_decode _ (wf.selected count) raw bound.normal normalized

theorem decode_normalize {W : Type} (bound : sequence_family.BoundNormal W)
    (wf : Family.Wf bound.family) (raw : finite.Value)
    (returned : sequence_family.BoundNormal.decode bound = ok (.Ok raw)) :
    sequence_family.Family.normalize bound.family bound.witness bound.count raw = ok (.Ok bound) := by
  apply (normalize_success_iff _ _ _ _ _).mpr
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact VavFinite.Code.decode_normalize _ (wf.selected bound.count) _ _ (by
    simpa only [decode_eq] using returned)

theorem normalize_refusal_reason {W : Type} (family : sequence_family.Family)
    (wf : Family.Wf family) (witness : W) (count : Usize) (raw : finite.Value) (error : finite.Error)
    (refused : sequence_family.Family.normalize family witness count raw = ok (.Err error)) :
    error = .Shape ∨ error = .Index :=
  VavFinite.Code.normalize_refusal_reason _ (wf.selected count) _ _
    ((normalize_refusal_iff family witness count raw error).mp refused)

end Minerva.Verification.VavSequenceFamily

/-- info: 'Minerva.Verification.VavSequenceFamily.code_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.code_eq

/-- info: 'Minerva.Verification.VavSequenceFamily.family_accessors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.family_accessors

/-- info: 'Minerva.Verification.VavSequenceFamily.bound_accessors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.bound_accessors

/-- info: 'Minerva.Verification.VavSequenceFamily.normalize_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.normalize_success_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.normalize_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.normalize_total

/-- info: 'Minerva.Verification.VavSequenceFamily.normalize_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.normalize_refusal_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.normalize_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.normalize_realizes

/-- info: 'Minerva.Verification.VavSequenceFamily.decode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.decode_eq

/-- info: 'Minerva.Verification.VavSequenceFamily.decode_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.decode_total

/-- info: 'Minerva.Verification.VavSequenceFamily.normalize_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.normalize_decode

/-- info: 'Minerva.Verification.VavSequenceFamily.decode_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.decode_normalize

/-- info: 'Minerva.Verification.VavSequenceFamily.normalize_refusal_reason' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.normalize_refusal_reason
