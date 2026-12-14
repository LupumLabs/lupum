import Minerva.Verification.VavFinite.Model
import Minerva.Verification.VavFinite.Arithmetic

/-! Correspondence for the actual generated rank/unrank walks.

Values are supplied. Successful Rust results and outer Aeneas termination are
stated separately; no finite inhabitant is inferred at width zero.
-/

open Aeneas Aeneas.Std Result WP vav_core
open Minerva.Affect.DependentCode

namespace Minerva.Verification.VavFinite

private theorem rank_row_lt {first second left right : Nat}
    (first_bound : first < left) (second_bound : second < right) :
    first * right + second < left * right := by
  calc
    first * right + second < first * right + right := Nat.add_lt_add_left second_bound _
    _ = (first + 1) * right := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ left * right := Nat.mul_le_mul_right right first_bound

theorem product_quotient_bounds {rank left right : Nat} (valid : rank < left * right) :
    0 < right ∧ rank / right < left ∧ rank % right < right := by
  have positive : 0 < right := by
    by_contra not_positive
    have zero : right = 0 := by omega
    simp only [zero, Nat.mul_zero] at valid
    omega
  exact ⟨positive, (Nat.div_lt_iff_lt_mul positive).mpr valid, Nat.mod_lt _ positive⟩

theorem Node.rank_realizes {node : finite.Node} {raw : finite.Value}
    {value : FiniteNormalizers.El (Node.code node)}
    (wf : Node.Wf node) (realizes : Realizes node raw value) :
    ∃ rank, finite.Node.rank node raw = ok (.Ok rank) ∧
      rank.val = (FiniteNormalizers.encode (Node.code node) value).val := by
  revert wf
  induction realizes with
  | @index width index value same =>
      intro _
      have within : index < width := by have := value.isLt; scalar_tac
      exact ⟨index, by rw [finite.Node.rank]; simp only [within, if_pos], same⟩
  | @left metrics left right raw value child ih =>
      intro wf
      cases wf with
      | sum left_wf _ _ _ _ =>
          obtain ⟨rank, run, rank_value⟩ := ih left_wf
          exact ⟨rank, by rw [finite.Node.rank]; exact run, rank_value⟩
  | @right metrics left right raw value child ih =>
      intro wf
      have fit := wf.card_fit
      cases wf with
      | sum left_wf right_wf _ _ _ =>
          obtain ⟨rank, run, rank_value⟩ := ih right_wf
          obtain ⟨left_metrics, measured, exact_metrics, _, _⟩ := left_wf.metrics
          have bound : left_metrics.width.val + rank.val ≤ Usize.max := by
            have lt := (FiniteNormalizers.encode (Node.code right) value).isLt
            simp only [Node.code, FiniteNormalizers.card_sum] at fit
            rw [exact_metrics.width, rank_value]
            omega
          obtain ⟨sum, added, sum_value⟩ := checked_add left_metrics.width rank bound
          refine ⟨sum, ?_, ?_⟩
          · rw [finite.Node.rank]
            simp only [measured, run, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
              lift, added]
          · simp only [Node.code, FiniteNormalizers.encode_sum_right_val]
            rw [sum_value, exact_metrics.width, rank_value]
  | @pair metrics left right first second a b first_rel second_rel ih_first ih_second =>
      intro wf
      have fit := wf.card_fit
      cases wf with
      | product left_wf right_wf _ _ _ =>
          obtain ⟨first_rank, first_run, first_value⟩ := ih_first left_wf
          obtain ⟨second_rank, second_run, second_value⟩ := ih_second right_wf
          obtain ⟨right_metrics, measured, exact_metrics, _, _⟩ := right_wf.metrics
          have bounded : first_rank.val * right_metrics.width.val + second_rank.val <
              FiniteNormalizers.card (Node.code left) * FiniteNormalizers.card (Node.code right) := by
            rw [exact_metrics.width, first_value, second_value]
            exact rank_row_lt (FiniteNormalizers.encode _ a).isLt
              (FiniteNormalizers.encode _ b).isLt
          simp only [Node.code, FiniteNormalizers.card_product] at fit
          obtain ⟨row, multiplied, row_value⟩ := checked_mul first_rank right_metrics.width (by omega)
          obtain ⟨rank, added, rank_value⟩ := checked_add row second_rank (by omega)
          refine ⟨rank, ?_, ?_⟩
          · rw [finite.Node.rank]
            simp only [first_run, second_run, measured, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTry.branch, lift, multiplied, added]
          · simp only [Node.code, FiniteNormalizers.encode_product_val]
            rw [rank_value, row_value, exact_metrics.width, first_value, second_value]

theorem Node.unrank_realizes {node : finite.Node} {raw : finite.Value}
    {value : FiniteNormalizers.El (Node.code node)}
    (wf : Node.Wf node) (realizes : Realizes node raw value) (rank : Usize)
    (same : rank.val = (FiniteNormalizers.encode (Node.code node) value).val) :
    finite.Node.unrank node rank = ok (.Ok raw) := by
  revert wf rank
  induction realizes with
  | @index width index value index_value =>
      intro _ rank same
      have rank_eq : rank = index := UScalar.eq_of_val_eq (same.trans index_value.symm)
      subst rank
      have within : ¬ index ≥ width := by have := value.isLt; scalar_tac
      rw [finite.Node.unrank, finite.Node.metrics]
      simp only [bind_tc_ok, within, ↓reduceIte]
  | @left metrics left right raw value child ih =>
      intro wf rank same
      have bound := (FiniteNormalizers.encode (Node.code (.Sum metrics left right))
        (Sum.inl value)).isLt
      cases wf with
      | sum left_wf _ exact_metrics _ _ =>
          have child_same : rank.val = (FiniteNormalizers.encode (Node.code left) value).val := same
          obtain ⟨left_metrics, measured, left_exact, _, _⟩ := left_wf.metrics
          have math_bound : rank.val < metrics.width.val := by
            rw [exact_metrics.width, same]
            exact bound
          have within : ¬ rank ≥ metrics.width := by scalar_tac
          have left_bound : rank < left_metrics.width := by
            have child_bound : rank.val < left_metrics.width.val := by
              rw [left_exact.width, child_same]
              exact (FiniteNormalizers.encode (Node.code left) value).isLt
            scalar_tac
          rw [finite.Node.unrank, finite.Node.metrics]
          simp only [bind_tc_ok, within, ↓reduceIte, measured, left_bound,
            ih left_wf rank child_same, core.result.Result.Insts.CoreOpsTry.branch]
  | @right metrics left right raw value child ih =>
      intro wf rank same
      have bound := (FiniteNormalizers.encode (Node.code (.Sum metrics left right))
        (Sum.inr value)).isLt
      have rank_eq : rank.val = FiniteNormalizers.card (Node.code left) +
          (FiniteNormalizers.encode (Node.code right) value).val := same
      cases wf with
      | sum left_wf right_wf exact_metrics _ _ =>
          obtain ⟨left_metrics, measured, left_exact, _, _⟩ := left_wf.metrics
          have math_bound : rank.val < metrics.width.val := by
            rw [exact_metrics.width, same]
            exact bound
          have within : ¬ rank ≥ metrics.width := by scalar_tac
          have past_left : left_metrics.width.val ≤ rank.val := by
            rw [left_exact.width, rank_eq]
            omega
          have left_bound : ¬ rank < left_metrics.width := by scalar_tac
          obtain ⟨offset, subtracted, offset_value⟩ := WP.spec_imp_exists
            (Usize.sub_spec (x := rank) (y := left_metrics.width) past_left)
          have child_same : offset.val = (FiniteNormalizers.encode (Node.code right) value).val := by
            rw [offset_value.1, left_exact.width]
            omega
          rw [finite.Node.unrank, finite.Node.metrics]
          simp only [bind_tc_ok, within, ↓reduceIte, measured, left_bound, subtracted,
            ih right_wf offset child_same, core.result.Result.Insts.CoreOpsTry.branch]
  | @pair metrics left right first second a b first_rel second_rel ih_first ih_second =>
      intro wf rank same
      have bound := (FiniteNormalizers.encode (Node.code (.Product metrics left right)) (a, b)).isLt
      have rank_eq : rank.val =
          (FiniteNormalizers.encode (Node.code left) a).val * FiniteNormalizers.card (Node.code right) +
            (FiniteNormalizers.encode (Node.code right) b).val := by
        simpa only [Node.code, FiniteNormalizers.encode_product_val] using same
      cases wf with
      | product left_wf right_wf exact_metrics _ _ =>
          obtain ⟨right_metrics, measured, right_exact, _, _⟩ := right_wf.metrics
          have natural_bound : rank.val <
              FiniteNormalizers.card (Node.code left) * FiniteNormalizers.card (Node.code right) := by
            rw [same]
            exact bound
          have natural_bounds := product_quotient_bounds natural_bound
          have positive := natural_bounds.1
          have math_bound : rank.val < metrics.width.val := by
            rw [exact_metrics.width, same]
            exact bound
          have within : ¬ rank ≥ metrics.width := by scalar_tac
          have nonzero : right_metrics.width ≠ 0#usize := by rw [← right_exact.width] at positive; scalar_tac
          obtain ⟨quotient, divided, quotient_value⟩ := WP.spec_imp_exists
            (Usize.div_spec rank (y := right_metrics.width) (by rw [right_exact.width]; omega))
          have first_same : quotient.val = (FiniteNormalizers.encode (Node.code left) a).val := by
            rw [quotient_value, right_exact.width, rank_eq, Nat.add_comm,
              Nat.add_mul_div_right _ _ positive,
              Nat.div_eq_of_lt (FiniteNormalizers.encode (Node.code right) b).isLt, Nat.zero_add]
          obtain ⟨remainder, reduced, remainder_value⟩ := WP.spec_imp_exists
            (Usize.rem_spec rank (y := right_metrics.width) (by rw [right_exact.width]; omega))
          have second_same : remainder.val = (FiniteNormalizers.encode (Node.code right) b).val := by
            rw [remainder_value, right_exact.width, rank_eq,
              Nat.mul_add_mod_of_lt (FiniteNormalizers.encode (Node.code right) b).isLt]
          rw [finite.Node.unrank, finite.Node.metrics]
          simp only [bind_tc_ok, within, ↓reduceIte, measured, nonzero, divided, reduced,
            ih_first left_wf quotient first_same, ih_second right_wf remainder second_same,
            core.result.Result.Insts.CoreOpsTry.branch]

theorem Node.unrank_total {node : finite.Node} (wf : Node.Wf node) (rank : Usize)
    (valid : rank.val < FiniteNormalizers.card (Node.code node)) :
    ∃ raw, finite.Node.unrank node rank = ok (.Ok raw) ∧
      Realizes node raw (FiniteNormalizers.decode (Node.code node) ⟨rank.val, valid⟩) := by
  obtain ⟨raw, realizes⟩ := Realizes.exists_raw wf
    (FiniteNormalizers.decode (Node.code node) ⟨rank.val, valid⟩)
  exact ⟨raw, Node.unrank_realizes wf realizes rank (by rw [FiniteNormalizers.encode_decode]), realizes⟩

private theorem checked_total (value : Option Usize) :
    ∃ result, finite.checked value = ok result := by
  cases value <;> exact ⟨_, rfl⟩

private theorem error_residual (α : Type) (error : finite.Error) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      α (core.convert.FromSame finite.Error) (.Err error) = ok (.Err error) := rfl

/-- Outer termination alone does not validate a forged cache or supplied value. -/
theorem Node.rank_total (node : finite.Node) (raw : finite.Value) :
    ∃ result, finite.Node.rank node raw = ok result := by
  induction node generalizing raw with
  | Fin width =>
      cases raw with
      | Index index =>
          rw [finite.Node.rank]
          split <;> exact ⟨_, rfl⟩
      | Left _ => exact ⟨_, by rw [finite.Node.rank]⟩
      | Right _ => exact ⟨_, by rw [finite.Node.rank]⟩
      | Pair _ _ => exact ⟨_, by rw [finite.Node.rank]⟩
  | Sum metrics left right ih_left ih_right =>
      cases raw with
      | Index _ => exact ⟨_, by rw [finite.Node.rank]⟩
      | Pair _ _ => exact ⟨_, by rw [finite.Node.rank]⟩
      | Left child =>
          obtain ⟨result, run⟩ := ih_left child
          exact ⟨result, by rw [finite.Node.rank]; exact run⟩
      | Right child =>
          obtain ⟨left_metrics, measured⟩ := Node.metrics_total left
          obtain ⟨result, run⟩ := ih_right child
          cases result with
          | Err error =>
              refine ⟨.Err error, ?_⟩
              rw [finite.Node.rank]
              simp only [measured, run, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                error_residual]
          | Ok rank =>
              obtain ⟨result, checked⟩ := checked_total (Usize.checked_add left_metrics.width rank)
              refine ⟨result, ?_⟩
              rw [finite.Node.rank]
              simp only [measured, run, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                lift, checked]
  | Product metrics left right ih_left ih_right =>
      cases raw with
      | Index _ => exact ⟨_, by rw [finite.Node.rank]⟩
      | Left _ => exact ⟨_, by rw [finite.Node.rank]⟩
      | Right _ => exact ⟨_, by rw [finite.Node.rank]⟩
      | Pair first second =>
          obtain ⟨first_result, first_run⟩ := ih_left first
          cases first_result with
          | Err error =>
              refine ⟨.Err error, ?_⟩
              rw [finite.Node.rank]
              simp only [first_run, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                error_residual]
          | Ok first_rank =>
              obtain ⟨second_result, second_run⟩ := ih_right second
              cases second_result with
              | Err error =>
                  refine ⟨.Err error, ?_⟩
                  rw [finite.Node.rank]
                  simp only [first_run, second_run, bind_tc_ok,
                    core.result.Result.Insts.CoreOpsTry.branch, error_residual]
              | Ok second_rank =>
                  obtain ⟨right_metrics, measured⟩ := Node.metrics_total right
                  obtain ⟨row_result, multiplied⟩ :=
                    checked_total (Usize.checked_mul first_rank right_metrics.width)
                  cases row_result with
                  | Err error =>
                      refine ⟨.Err error, ?_⟩
                      rw [finite.Node.rank]
                      simp only [first_run, second_run, measured, multiplied, lift, bind_tc_ok,
                        core.result.Result.Insts.CoreOpsTry.branch, error_residual]
                  | Ok row =>
                      obtain ⟨result, added⟩ := checked_total (Usize.checked_add row second_rank)
                      refine ⟨result, ?_⟩
                      rw [finite.Node.rank]
                      simp only [first_run, second_run, measured, multiplied, added, lift,
                        bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

private theorem rank_success_value {node : finite.Node} (wf : Node.Wf node)
    (raw : finite.Value) (rank : Usize) (run : finite.Node.rank node raw = ok (.Ok rank)) :
    ∃ value, Realizes node raw value := by
  induction wf generalizing raw rank with
  | fin width =>
      cases raw with
      | Index index =>
          have within : index < width := by
            by_contra outside
            rw [finite.Node.rank] at run
            simp only [outside, ↓reduceIte] at run
            cases run
          let value : Fin width.val := ⟨index.val, by scalar_tac⟩
          exact ⟨value, .index rfl⟩
      | Left _ => rw [finite.Node.rank] at run; cases run
      | Right _ => rw [finite.Node.rank] at run; cases run
      | Pair _ _ => rw [finite.Node.rank] at run; cases run
  | @sum metrics left right left_wf right_wf _ _ _ ih_left ih_right =>
      cases raw with
      | Index _ => rw [finite.Node.rank] at run; cases run
      | Pair _ _ => rw [finite.Node.rank] at run; cases run
      | Left child =>
          have child_run : finite.Node.rank left child = ok (.Ok rank) := by
            simpa only [finite.Node.rank] using run
          obtain ⟨value, realizes⟩ := ih_left child rank child_run
          exact ⟨Sum.inl value, .left realizes⟩
      | Right child =>
          obtain ⟨left_metrics, measured⟩ := Node.metrics_total left
          obtain ⟨result, child_run⟩ := Node.rank_total right child
          cases result with
          | Err error =>
              rw [finite.Node.rank] at run
              simp only [measured, child_run, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch, error_residual] at run
              cases run
          | Ok child_rank =>
              obtain ⟨value, realizes⟩ := ih_right child child_rank child_run
              exact ⟨Sum.inr value, .right realizes⟩
  | @product metrics left right left_wf right_wf _ _ _ ih_left ih_right =>
      cases raw with
      | Index _ => rw [finite.Node.rank] at run; cases run
      | Left _ => rw [finite.Node.rank] at run; cases run
      | Right _ => rw [finite.Node.rank] at run; cases run
      | Pair first second =>
          obtain ⟨first_result, first_run⟩ := Node.rank_total left first
          cases first_result with
          | Err error =>
              rw [finite.Node.rank] at run
              simp only [first_run, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                error_residual] at run
              cases run
          | Ok first_rank =>
              obtain ⟨second_result, second_run⟩ := Node.rank_total right second
              cases second_result with
              | Err error =>
                  rw [finite.Node.rank] at run
                  simp only [first_run, second_run, bind_tc_ok,
                    core.result.Result.Insts.CoreOpsTry.branch, error_residual] at run
                  cases run
              | Ok second_rank =>
                  obtain ⟨a, first_rel⟩ := ih_left first first_rank first_run
                  obtain ⟨b, second_rel⟩ := ih_right second second_rank second_run
                  exact ⟨(a, b), .pair first_rel second_rel⟩

theorem Node.rank_success {node : finite.Node} (wf : Node.Wf node)
    (raw : finite.Value) (rank : Usize) (run : finite.Node.rank node raw = ok (.Ok rank)) :
    ∃ value, Realizes node raw value ∧
      rank.val = (FiniteNormalizers.encode (Node.code node) value).val := by
  obtain ⟨value, realizes⟩ := rank_success_value wf raw rank run
  obtain ⟨computed, computed_run, exact_value⟩ := Node.rank_realizes wf realizes
  have same : rank = computed := by simpa using run.symm.trans computed_run
  exact ⟨value, realizes, same ▸ exact_value⟩

/-- Valid caches exclude arithmetic failures during normalization, even for an
arbitrarily malformed raw value. Successful children are bounded chosen ranks. -/
theorem Node.rank_refusal {node : finite.Node} (wf : Node.Wf node)
    (raw : finite.Value) (error : finite.Error)
    (run : finite.Node.rank node raw = ok (.Err error)) :
    error = .Shape ∨ error = .Index := by
  induction wf generalizing raw error with
  | fin width =>
      cases raw with
      | Index index =>
          rw [finite.Node.rank] at run
          split at run
          · cases run
          · cases run; exact Or.inr rfl
      | Left _ => rw [finite.Node.rank] at run; cases run; exact Or.inl rfl
      | Right _ => rw [finite.Node.rank] at run; cases run; exact Or.inl rfl
      | Pair _ _ => rw [finite.Node.rank] at run; cases run; exact Or.inl rfl
  | @sum metrics left right left_wf right_wf exact_metrics nodes depth ih_left ih_right =>
      cases raw with
      | Index _ => rw [finite.Node.rank] at run; cases run; exact Or.inl rfl
      | Pair _ _ => rw [finite.Node.rank] at run; cases run; exact Or.inl rfl
      | Left child =>
          exact ih_left child error (by simpa only [finite.Node.rank] using run)
      | Right child =>
          obtain ⟨left_metrics, measured, exact_left, _, _⟩ := left_wf.metrics
          obtain ⟨result, child_run⟩ := Node.rank_total right child
          cases result with
          | Err child_error =>
              rw [finite.Node.rank] at run
              simp only [measured, child_run, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch, error_residual] at run
              have child_class := ih_right child child_error child_run
              cases run
              exact child_class
          | Ok rank =>
              obtain ⟨value, realizes, exact_rank⟩ := Node.rank_success right_wf child rank child_run
              have fit := (Node.Wf.sum left_wf right_wf exact_metrics nodes depth).card_fit
              have bound : left_metrics.width.val + rank.val ≤ Usize.max := by
                have lt := (FiniteNormalizers.encode (Node.code right) value).isLt
                simp only [Node.code, FiniteNormalizers.card_sum] at fit
                rw [exact_left.width, exact_rank]
                omega
              obtain ⟨sum, added, _⟩ := checked_add left_metrics.width rank bound
              rw [finite.Node.rank] at run
              simp only [measured, child_run, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch, lift, added] at run
              cases run
  | @product metrics left right left_wf right_wf exact_metrics nodes depth ih_left ih_right =>
      cases raw with
      | Index _ => rw [finite.Node.rank] at run; cases run; exact Or.inl rfl
      | Left _ => rw [finite.Node.rank] at run; cases run; exact Or.inl rfl
      | Right _ => rw [finite.Node.rank] at run; cases run; exact Or.inl rfl
      | Pair first second =>
          obtain ⟨first_result, first_run⟩ := Node.rank_total left first
          cases first_result with
          | Err first_error =>
              rw [finite.Node.rank] at run
              simp only [first_run, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch, error_residual] at run
              have first_class := ih_left first first_error first_run
              cases run
              exact first_class
          | Ok first_rank =>
              obtain ⟨second_result, second_run⟩ := Node.rank_total right second
              cases second_result with
              | Err second_error =>
                  rw [finite.Node.rank] at run
                  simp only [first_run, second_run, bind_tc_ok,
                    core.result.Result.Insts.CoreOpsTry.branch, error_residual] at run
                  have second_class := ih_right second second_error second_run
                  cases run
                  exact second_class
              | Ok second_rank =>
                  obtain ⟨a, _, first_value⟩ := Node.rank_success left_wf first first_rank first_run
                  obtain ⟨b, _, second_value⟩ := Node.rank_success right_wf second second_rank second_run
                  obtain ⟨right_metrics, measured, exact_right, _, _⟩ := right_wf.metrics
                  have fit := (Node.Wf.product left_wf right_wf exact_metrics nodes depth).card_fit
                  have bounded : first_rank.val * right_metrics.width.val + second_rank.val <
                      FiniteNormalizers.card (Node.code left) * FiniteNormalizers.card (Node.code right) := by
                    rw [exact_right.width, first_value, second_value]
                    exact rank_row_lt (FiniteNormalizers.encode _ a).isLt
                      (FiniteNormalizers.encode _ b).isLt
                  simp only [Node.code, FiniteNormalizers.card_product] at fit
                  obtain ⟨row, multiplied, row_value⟩ :=
                    checked_mul first_rank right_metrics.width (by omega)
                  obtain ⟨rank, added, _⟩ := checked_add row second_rank (by omega)
                  rw [finite.Node.rank] at run
                  simp only [first_run, second_run, measured, bind_tc_ok,
                    core.result.Result.Insts.CoreOpsTry.branch, multiplied, added, lift] at run
                  cases run

end Minerva.Verification.VavFinite

/-- info: 'Minerva.Verification.VavFinite.product_quotient_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.product_quotient_bounds

/-- info: 'Minerva.Verification.VavFinite.Node.rank_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.rank_realizes

/-- info: 'Minerva.Verification.VavFinite.Node.unrank_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.unrank_realizes

/-- info: 'Minerva.Verification.VavFinite.Node.unrank_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.unrank_total

/-- info: 'Minerva.Verification.VavFinite.Node.rank_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.rank_total

/-- info: 'Minerva.Verification.VavFinite.Node.rank_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.rank_success

/-- info: 'Minerva.Verification.VavFinite.Node.rank_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.rank_refusal
