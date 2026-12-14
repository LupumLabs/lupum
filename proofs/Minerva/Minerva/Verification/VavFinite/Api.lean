import Minerva.Verification.VavFinite.Normalization

/-! Correspondence for the public bounded finite-code functions.

The functions are the canonical generated Rust roots. Raw values remain supplied;
outer Aeneas termination and inner Rust refusals are separate conclusions.
-/

open Aeneas Aeneas.Std Result WP vav_core
open Minerva.Affect.DependentCode

namespace Minerva.Verification.VavFinite

private theorem error_residual (α : Type) (error : finite.Error) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      α (core.convert.FromSame finite.Error) (.Err error) = ok (.Err error) := rfl

theorem Code.observations (code : finite.Code) (wf : Code.Wf code) :
    ∃ metrics, finite_width code = ok metrics.width ∧
      finite_nodes code = ok metrics.nodes ∧ finite_depth code = ok metrics.depth ∧
      Metrics.Exact metrics (Code.code code) := by
  obtain ⟨metrics, measured, exact_metrics, _, _⟩ := Node.Wf.metrics wf
  exact ⟨metrics,
    by simp only [finite_width, finite.Code.width, measured, bind_tc_ok],
    by simp only [finite_nodes, finite.Code.nodes, measured, bind_tc_ok],
    by simp only [finite_depth, finite.Code.depth, measured, bind_tc_ok], exact_metrics⟩

theorem Normal.fields (normal : finite.Normal) :
    finite_normal_width normal = ok normal.width ∧ finite_normal_rank normal = ok normal.rank :=
  ⟨rfl, rfl⟩

theorem Code.index_total (code : finite.Code) (rank : Usize) :
    ∃ result, finite_index code rank = ok result := by
  obtain ⟨metrics, measured⟩ := Node.metrics_total code.node
  simp only [finite_index, finite.Code.index, finite.Code.width, measured, bind_tc_ok]
  split <;> exact ⟨_, rfl⟩

theorem Code.index_valid (code : finite.Code) (wf : Code.Wf code) (rank : Usize)
    (valid : rank.val < FiniteNormalizers.card (Code.code code)) :
    ∃ normal, finite_index code rank = ok (.Ok normal) ∧
      Normal.At code normal ⟨rank.val, valid⟩ := by
  obtain ⟨metrics, measured, exact_metrics, _, _⟩ := Node.Wf.metrics wf
  have math_bound : rank.val < metrics.width.val := by rw [exact_metrics.width]; exact valid
  have within : ¬ rank ≥ metrics.width := by scalar_tac
  exact ⟨⟨metrics.width, rank⟩,
    by simp only [finite_index, finite.Code.index, finite.Code.width, measured,
      bind_tc_ok, within, ↓reduceIte],
    exact_metrics.width, rfl⟩

theorem Code.index_refusal (code : finite.Code) (wf : Code.Wf code) (rank : Usize)
    (outside : FiniteNormalizers.card (Code.code code) ≤ rank.val) :
    finite_index code rank = ok (.Err .Index) := by
  obtain ⟨metrics, measured, exact_metrics, _, _⟩ := Node.Wf.metrics wf
  have math_bound : metrics.width.val ≤ rank.val := by rw [exact_metrics.width]; exact outside
  have refused : rank ≥ metrics.width := by scalar_tac
  simp only [finite_index, finite.Code.index, finite.Code.width, measured,
    bind_tc_ok, refused, ↓reduceIte]

theorem Code.normalize_total (code : finite.Code) (raw : finite.Value) :
    ∃ result, finite_normalize code raw = ok result := by
  obtain ⟨rank_result, ranked⟩ := Node.rank_total code.node raw
  cases rank_result with
  | Err error =>
      refine ⟨.Err error, ?_⟩
      simp only [finite_normalize, finite.Code.normalize, ranked, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch, error_residual]
  | Ok rank =>
      obtain ⟨result, indexed⟩ := Code.index_total code rank
      refine ⟨result, ?_⟩
      simpa only [finite_normalize, finite.Code.normalize, ranked, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch, finite_index] using indexed

theorem Code.normalize_realizes (code : finite.Code) (wf : Code.Wf code)
    (raw : finite.Value) (value : FiniteNormalizers.El (Code.code code))
    (realizes : Realizes code.node raw value) :
    ∃ normal, finite_normalize code raw = ok (.Ok normal) ∧
      Normal.At code normal (FiniteNormalizers.encode (Code.code code) value) := by
  obtain ⟨rank, ranked, exact_rank⟩ := Node.rank_realizes wf realizes
  have valid : rank.val < FiniteNormalizers.card (Code.code code) := by
    rw [exact_rank]
    exact (FiniteNormalizers.encode (Code.code code) value).isLt
  obtain ⟨normal, indexed, at_index⟩ := Code.index_valid code wf rank valid
  refine ⟨normal, ?_, at_index.1, at_index.2.trans exact_rank⟩
  simpa only [finite_normalize, finite.Code.normalize, ranked, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, finite_index] using indexed

theorem Code.index_iff (code : finite.Code) (wf : Code.Wf code) (rank : Usize)
    (normal : finite.Normal) :
    finite_index code rank = ok (.Ok normal) ↔
      normal.width.val = FiniteNormalizers.card (Code.code code) ∧
      normal.rank = rank ∧ rank.val < FiniteNormalizers.card (Code.code code) := by
  constructor
  · intro returned
    by_cases valid : rank.val < FiniteNormalizers.card (Code.code code)
    · obtain ⟨actual, actual_returned, at_index⟩ := Code.index_valid code wf rank valid
      have same : actual = normal := by simpa using actual_returned.symm.trans returned
      subst actual
      exact ⟨at_index.1, UScalar.eq_of_val_eq at_index.2, valid⟩
    · have refused := Code.index_refusal code wf rank (by omega)
      rw [returned] at refused
      cases refused
  · intro ⟨width, same_rank, valid⟩
    obtain ⟨actual, returned, at_index⟩ := Code.index_valid code wf rank valid
    have normal_at : Normal.At code normal ⟨rank.val, valid⟩ :=
      ⟨width, congrArg UScalar.val same_rank⟩
    have same := Normal.At.unique at_index normal_at
    exact same ▸ returned

theorem Code.normalize_success (code : finite.Code) (wf : Code.Wf code)
    (raw : finite.Value) (normal : finite.Normal)
    (returned : finite_normalize code raw = ok (.Ok normal)) :
    ∃ value, Realizes code.node raw value ∧
      Normal.At code normal (FiniteNormalizers.encode (Code.code code) value) := by
  obtain ⟨result, ranked⟩ := Node.rank_total code.node raw
  cases result with
  | Err error =>
      simp only [finite_normalize, finite.Code.normalize, ranked, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch, error_residual] at returned
      cases returned
  | Ok rank =>
      obtain ⟨value, realizes, _⟩ := Node.rank_success wf raw rank ranked
      obtain ⟨actual, actual_returned, at_index⟩ := Code.normalize_realizes code wf raw value realizes
      have same : actual = normal := by simpa using actual_returned.symm.trans returned
      exact ⟨value, realizes, same ▸ at_index⟩

theorem Code.normalize_refusal_iff (code : finite.Code) (wf : Code.Wf code)
    (raw : finite.Value) :
    (∃ error, finite_normalize code raw = ok (.Err error)) ↔
      ¬ ∃ value, Realizes code.node raw value := by
  constructor
  · intro ⟨error, refused⟩ ⟨value, realizes⟩
    obtain ⟨normal, accepted, _⟩ := Code.normalize_realizes code wf raw value realizes
    rw [refused] at accepted
    cases accepted
  · intro invalid
    obtain ⟨result, returned⟩ := Code.normalize_total code raw
    cases result with
    | Err error => exact ⟨error, returned⟩
    | Ok normal =>
        obtain ⟨value, realizes, _⟩ := Code.normalize_success code wf raw normal returned
        exact False.elim (invalid ⟨value, realizes⟩)

theorem Code.decode_at (code : finite.Code) (wf : Code.Wf code) (normal : finite.Normal)
    (index : Fin (FiniteNormalizers.card (Code.code code))) (at_index : Normal.At code normal index) :
    ∃ raw, finite_decode code normal = ok (.Ok raw) ∧
      Realizes code.node raw (FiniteNormalizers.decode (Code.code code) index) := by
  obtain ⟨metrics, measured, exact_metrics, _, _⟩ := Node.Wf.metrics wf
  have same_width : normal.width = metrics.width :=
    UScalar.eq_of_val_eq (at_index.1.trans exact_metrics.width.symm)
  have valid : normal.rank.val < FiniteNormalizers.card (Code.code code) := by
    rw [at_index.2]
    exact index.isLt
  have within : ¬ normal.rank ≥ normal.width := by
    have normal_wf := at_index.wf
    change normal.rank.val < normal.width.val at normal_wf
    scalar_tac
  obtain ⟨raw, unranked, realizes⟩ := Node.unrank_total wf normal.rank valid
  have same_index : (⟨normal.rank.val, valid⟩ : Fin (FiniteNormalizers.card (Code.code code))) =
      index := Fin.ext at_index.2
  refine ⟨raw, ?_, same_index ▸ realizes⟩
  simp only [finite_decode, finite.Code.decode, finite.Code.width, measured, bind_tc_ok]
  rw [← same_width]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, within, unranked]

theorem Code.decode_width_refusal (code : finite.Code) (wf : Code.Wf code)
    (normal : finite.Normal)
    (different : normal.width.val ≠ FiniteNormalizers.card (Code.code code)) :
    finite_decode code normal = ok (.Err .WidthMismatch) := by
  obtain ⟨metrics, measured, exact_metrics, _, _⟩ := Node.Wf.metrics wf
  have unequal : normal.width ≠ metrics.width := by
    intro same
    apply different
    exact (congrArg UScalar.val same).trans exact_metrics.width
  have refused : (normal.width != metrics.width) = true := by simpa only [bne_iff_ne] using unequal
  simp only [finite_decode, finite.Code.decode, finite.Code.width, measured,
    bind_tc_ok, refused, ↓reduceIte]

theorem Code.decode_index_refusal (code : finite.Code) (wf : Code.Wf code)
    (normal : finite.Normal)
    (same : normal.width.val = FiniteNormalizers.card (Code.code code))
    (outside : normal.width.val ≤ normal.rank.val) :
    finite_decode code normal = ok (.Err .Index) := by
  obtain ⟨metrics, measured, exact_metrics, _, _⟩ := Node.Wf.metrics wf
  have same_width : normal.width = metrics.width :=
    UScalar.eq_of_val_eq (same.trans exact_metrics.width.symm)
  have refused : normal.rank ≥ normal.width := by scalar_tac
  simp only [finite_decode, finite.Code.decode, finite.Code.width, measured, bind_tc_ok]
  rw [← same_width]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, refused]

theorem Code.decode_total (code : finite.Code) (wf : Code.Wf code) (normal : finite.Normal) :
    ∃ result, finite_decode code normal = ok result := by
  by_cases same : normal.width.val = FiniteNormalizers.card (Code.code code)
  · by_cases valid : normal.rank.val < normal.width.val
    · have index_bound : normal.rank.val < FiniteNormalizers.card (Code.code code) := same ▸ valid
      obtain ⟨raw, returned, _⟩ := Code.decode_at code wf normal ⟨normal.rank.val, index_bound⟩ ⟨same, rfl⟩
      exact ⟨.Ok raw, returned⟩
    · exact ⟨.Err .Index, Code.decode_index_refusal code wf normal same (by omega)⟩
  · exact ⟨.Err .WidthMismatch, Code.decode_width_refusal code wf normal same⟩

theorem Code.decode_success (code : finite.Code) (wf : Code.Wf code)
    (normal : finite.Normal) (raw : finite.Value)
    (returned : finite_decode code normal = ok (.Ok raw)) :
    ∃ index, Normal.At code normal index ∧
      Realizes code.node raw (FiniteNormalizers.decode (Code.code code) index) := by
  by_cases same : normal.width.val = FiniteNormalizers.card (Code.code code)
  · by_cases valid : normal.rank.val < normal.width.val
    · have index_bound : normal.rank.val < FiniteNormalizers.card (Code.code code) := same ▸ valid
      let index : Fin (FiniteNormalizers.card (Code.code code)) := ⟨normal.rank.val, index_bound⟩
      have at_index : Normal.At code normal index := ⟨same, rfl⟩
      obtain ⟨actual, actual_returned, realizes⟩ := Code.decode_at code wf normal index at_index
      have same_raw : actual = raw := by simpa using actual_returned.symm.trans returned
      exact ⟨index, at_index, same_raw ▸ realizes⟩
    · have refused := Code.decode_index_refusal code wf normal same (by omega)
      rw [returned] at refused
      cases refused
  · have refused := Code.decode_width_refusal code wf normal same
    rw [returned] at refused
    cases refused

theorem Code.normalize_iff (code : finite.Code) (wf : Code.Wf code)
    (raw : finite.Value) (normal : finite.Normal) :
    finite_normalize code raw = ok (.Ok normal) ↔
      ∃ value, Realizes code.node raw value ∧
        Normal.At code normal (FiniteNormalizers.encode (Code.code code) value) := by
  constructor
  · exact Code.normalize_success code wf raw normal
  · intro ⟨value, realizes, at_index⟩
    obtain ⟨actual, returned, actual_at⟩ := Code.normalize_realizes code wf raw value realizes
    have same := Normal.At.unique actual_at at_index
    exact same ▸ returned

theorem Code.normalize_rank_refusal (code : finite.Code) (raw : finite.Value)
    (error : finite.Error) (refused : finite.Node.rank code.node raw = ok (.Err error)) :
    finite_normalize code raw = ok (.Err error) := by
  simp only [finite_normalize, finite.Code.normalize, refused, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, error_residual]

theorem Code.normalize_refusal_reason (code : finite.Code) (wf : Code.Wf code)
    (raw : finite.Value) (error : finite.Error)
    (refused : finite_normalize code raw = ok (.Err error)) : error = .Shape ∨ error = .Index := by
  obtain ⟨result, ranked⟩ := Node.rank_total code.node raw
  cases result with
  | Err child_error =>
      have propagated := Code.normalize_rank_refusal code raw child_error ranked
      have same : child_error = error := by simpa using propagated.symm.trans refused
      subst child_error
      exact Node.rank_refusal wf raw error ranked
  | Ok rank =>
      obtain ⟨value, realizes, _⟩ := Node.rank_success wf raw rank ranked
      obtain ⟨normal, accepted, _⟩ := Code.normalize_realizes code wf raw value realizes
      rw [refused] at accepted
      cases accepted

theorem Code.decode_iff (code : finite.Code) (wf : Code.Wf code)
    (normal : finite.Normal) (raw : finite.Value) :
    finite_decode code normal = ok (.Ok raw) ↔
      ∃ index, Normal.At code normal index ∧
        Realizes code.node raw (FiniteNormalizers.decode (Code.code code) index) := by
  constructor
  · exact Code.decode_success code wf normal raw
  · intro ⟨index, at_index, realizes⟩
    obtain ⟨actual, returned, actual_realizes⟩ := Code.decode_at code wf normal index at_index
    have same := Realizes.raw_unique actual_realizes realizes
    exact same ▸ returned

theorem Code.normalize_decode (code : finite.Code) (wf : Code.Wf code)
    (raw : finite.Value) (normal : finite.Normal)
    (returned : finite_normalize code raw = ok (.Ok normal)) :
    finite_decode code normal = ok (.Ok raw) := by
  obtain ⟨value, realizes, at_index⟩ := Code.normalize_success code wf raw normal returned
  apply (Code.decode_iff code wf normal raw).mpr
  exact ⟨FiniteNormalizers.encode (Code.code code) value, at_index,
    by simpa only [FiniteNormalizers.decode_encode] using realizes⟩

theorem Code.decode_normalize (code : finite.Code) (wf : Code.Wf code)
    (normal : finite.Normal) (raw : finite.Value)
    (returned : finite_decode code normal = ok (.Ok raw)) :
    finite_normalize code raw = ok (.Ok normal) := by
  obtain ⟨index, at_index, realizes⟩ := Code.decode_success code wf normal raw returned
  apply (Code.normalize_iff code wf raw normal).mpr
  exact ⟨FiniteNormalizers.decode (Code.code code) index, realizes,
    by simpa only [FiniteNormalizers.encode_decode] using at_index⟩

theorem Code.decode_refusal_reason (code : finite.Code) (wf : Code.Wf code)
    (normal : finite.Normal) (error : finite.Error)
    (refused : finite_decode code normal = ok (.Err error)) :
    (error = .WidthMismatch ∧ normal.width.val ≠ FiniteNormalizers.card (Code.code code)) ∨
      (error = .Index ∧ normal.width.val = FiniteNormalizers.card (Code.code code) ∧
        normal.width.val ≤ normal.rank.val) := by
  by_cases same : normal.width.val = FiniteNormalizers.card (Code.code code)
  · by_cases valid : normal.rank.val < normal.width.val
    · have index_bound : normal.rank.val < FiniteNormalizers.card (Code.code code) := same ▸ valid
      obtain ⟨raw, accepted, _⟩ := Code.decode_at code wf normal ⟨normal.rank.val, index_bound⟩ ⟨same, rfl⟩
      rw [refused] at accepted
      cases accepted
    · have actual := Code.decode_index_refusal code wf normal same (by omega)
      have same_error : error = .Index := by simpa using refused.symm.trans actual
      exact Or.inr ⟨same_error, same, by omega⟩
  · have actual := Code.decode_width_refusal code wf normal same
    have same_error : error = .WidthMismatch := by simpa using refused.symm.trans actual
    exact Or.inl ⟨same_error, same⟩

theorem Code.decode_valid_iff (code : finite.Code) (wf : Code.Wf code) (normal : finite.Normal) :
    (∃ raw, finite_decode code normal = ok (.Ok raw)) ↔
      normal.width.val = FiniteNormalizers.card (Code.code code) ∧ Normal.Wf normal := by
  constructor
  · intro ⟨raw, returned⟩
    obtain ⟨index, at_index, _⟩ := Code.decode_success code wf normal raw returned
    exact ⟨at_index.1, at_index.wf⟩
  · intro ⟨same, normal_wf⟩
    have index_bound : normal.rank.val < FiniteNormalizers.card (Code.code code) := by
      change normal.rank.val < normal.width.val at normal_wf
      exact same ▸ normal_wf
    obtain ⟨raw, returned, _⟩ := Code.decode_at code wf normal ⟨normal.rank.val, index_bound⟩ ⟨same, rfl⟩
    exact ⟨raw, returned⟩

theorem Normal.At.reindex {source target : finite.Code} {normal : finite.Normal}
    {index : Fin (FiniteNormalizers.card (Code.code source))} (at_index : Normal.At source normal index)
    (same : FiniteNormalizers.card (Code.code source) = FiniteNormalizers.card (Code.code target)) :
    Normal.At target normal (Fin.cast same index) :=
  ⟨at_index.1.trans same, at_index.2⟩

/-- Proof-only contact with two actual generated returns, not another executable recoder. -/
def Code.Changes (source target : finite.Code) (before after : finite.Value) : Prop :=
  ∃ normal, finite_normalize source before = ok (.Ok normal) ∧
    finite_decode target normal = ok (.Ok after)

theorem Code.changes_realizes (source : finite.Code) (source_wf : Code.Wf source)
    (target : finite.Code) (target_wf : Code.Wf target)
    (same : FiniteNormalizers.card (Code.code source) = FiniteNormalizers.card (Code.code target))
    (before : finite.Value) (value : FiniteNormalizers.El (Code.code source))
    (realizes : Realizes source.node before value) :
    ∃ after, Code.Changes source target before after ∧
      Realizes target.node after (FiniteNormalizers.change same value) := by
  obtain ⟨normal, normalized, at_index⟩ := Code.normalize_realizes source source_wf before value realizes
  obtain ⟨after, decoded, changed⟩ := Code.decode_at target target_wf normal
    (Fin.cast same (FiniteNormalizers.encode (Code.code source) value)) (at_index.reindex same)
  exact ⟨after, ⟨normal, normalized, decoded⟩, changed⟩

theorem Code.changes_iff (source : finite.Code) (source_wf : Code.Wf source)
    (target : finite.Code) (target_wf : Code.Wf target)
    (same : FiniteNormalizers.card (Code.code source) = FiniteNormalizers.card (Code.code target))
    (before after : finite.Value) :
    Code.Changes source target before after ↔
      ∃ value, Realizes source.node before value ∧
        Realizes target.node after (FiniteNormalizers.change same value) := by
  constructor
  · intro ⟨normal, normalized, decoded⟩
    obtain ⟨value, before_rel, at_index⟩ := Code.normalize_success source source_wf before normal normalized
    obtain ⟨actual, actual_returned, after_rel⟩ := Code.decode_at target target_wf normal
      (Fin.cast same (FiniteNormalizers.encode (Code.code source) value)) (at_index.reindex same)
    have same_raw : actual = after := by simpa using actual_returned.symm.trans decoded
    exact ⟨value, before_rel, same_raw ▸ after_rel⟩
  · intro ⟨value, before_rel, after_rel⟩
    obtain ⟨actual, changed, actual_rel⟩ :=
      Code.changes_realizes source source_wf target target_wf same before value before_rel
    have same_raw := Realizes.raw_unique actual_rel after_rel
    exact same_raw ▸ changed

theorem Code.changes_id (code : finite.Code) (wf : Code.Wf code) (before after : finite.Value)
    (changed : Code.Changes code code before after) : after = before := by
  obtain ⟨normal, normalized, decoded⟩ := changed
  have restored := Code.normalize_decode code wf before normal normalized
  simpa using decoded.symm.trans restored

theorem Code.changes_comp (source : finite.Code) (source_wf : Code.Wf source)
    (middle : finite.Code) (middle_wf : Code.Wf middle) (target : finite.Code) (target_wf : Code.Wf target)
    (first_card : FiniteNormalizers.card (Code.code source) = FiniteNormalizers.card (Code.code middle))
    (second_card : FiniteNormalizers.card (Code.code middle) = FiniteNormalizers.card (Code.code target))
    (before intermediate after : finite.Value)
    (first : Code.Changes source middle before intermediate)
    (second : Code.Changes middle target intermediate after) :
    Code.Changes source target before after := by
  obtain ⟨value, before_rel, intermediate_rel⟩ :=
    (Code.changes_iff source source_wf middle middle_wf first_card before intermediate).mp first
  obtain ⟨middle_value, middle_rel, after_rel⟩ :=
    (Code.changes_iff middle middle_wf target target_wf second_card intermediate after).mp second
  have same_value := Realizes.value_unique intermediate_rel middle_rel
  rw [← same_value] at after_rel
  have composed := FiniteNormalizers.change_comp first_card second_card value
  exact (Code.changes_iff source source_wf target target_wf (first_card.trans second_card)
    before after).mpr ⟨value, before_rel, composed ▸ after_rel⟩

end Minerva.Verification.VavFinite

/-- info: 'Minerva.Verification.VavFinite.Code.observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.observations

/-- info: 'Minerva.Verification.VavFinite.Normal.fields' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Normal.fields

/-- info: 'Minerva.Verification.VavFinite.Code.index_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.index_total

/-- info: 'Minerva.Verification.VavFinite.Code.index_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.index_valid

/-- info: 'Minerva.Verification.VavFinite.Code.index_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.index_refusal

/-- info: 'Minerva.Verification.VavFinite.Code.normalize_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.normalize_total

/-- info: 'Minerva.Verification.VavFinite.Code.normalize_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.normalize_realizes

/-- info: 'Minerva.Verification.VavFinite.Code.index_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.index_iff

/-- info: 'Minerva.Verification.VavFinite.Code.normalize_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.normalize_success

/-- info: 'Minerva.Verification.VavFinite.Code.normalize_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.normalize_refusal_iff

/-- info: 'Minerva.Verification.VavFinite.Code.decode_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.decode_at

/-- info: 'Minerva.Verification.VavFinite.Code.decode_width_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.decode_width_refusal

/-- info: 'Minerva.Verification.VavFinite.Code.decode_index_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.decode_index_refusal

/-- info: 'Minerva.Verification.VavFinite.Code.decode_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.decode_total

/-- info: 'Minerva.Verification.VavFinite.Code.decode_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.decode_success

/-- info: 'Minerva.Verification.VavFinite.Code.normalize_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.normalize_iff

/-- info: 'Minerva.Verification.VavFinite.Code.normalize_rank_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.normalize_rank_refusal

/-- info: 'Minerva.Verification.VavFinite.Code.normalize_refusal_reason' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.normalize_refusal_reason

/-- info: 'Minerva.Verification.VavFinite.Code.decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.decode_iff

/-- info: 'Minerva.Verification.VavFinite.Code.normalize_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.normalize_decode

/-- info: 'Minerva.Verification.VavFinite.Code.decode_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.decode_normalize

/-- info: 'Minerva.Verification.VavFinite.Code.decode_refusal_reason' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.decode_refusal_reason

/-- info: 'Minerva.Verification.VavFinite.Code.decode_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.decode_valid_iff

/-- info: 'Minerva.Verification.VavFinite.Normal.At.reindex' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Normal.At.reindex

/-- info: 'Minerva.Verification.VavFinite.Code.Changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.Changes

/-- info: 'Minerva.Verification.VavFinite.Code.changes_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.changes_realizes

/-- info: 'Minerva.Verification.VavFinite.Code.changes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.changes_iff

/-- info: 'Minerva.Verification.VavFinite.Code.changes_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.changes_id

/-- info: 'Minerva.Verification.VavFinite.Code.changes_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.changes_comp
