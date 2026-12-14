import Vav.TelescopeSubstitution

/-! Complete materialization and shared entry accounting for dependent field maps. -/

namespace Vav.TelescopeSubstitution

open Aeneas Aeneas.Std Result vav_core Telescope

attribute [local instance] Classical.propDecidable

private def collectStep {T : Type} (limit : Usize) (produce : Usize → Result T)
    (state : alloc.vec.Vec T × Usize) :
    Result (ControlFlow (alloc.vec.Vec T × Usize) (alloc.vec.Vec T)) := do
  if state.2 < limit then
    let value ← produce state.2
    let values ← alloc.vec.Vec.push state.1 value
    let next ← state.2 + 1#usize
    ok (.cont (values, next))
  else ok (.done state.1)

private theorem collect_spec {T : Type} (limit : Usize) (produce : Usize → Result T)
    (valid : Usize → T → Prop)
    (step : ∀ index : Usize, index.val < limit.val →
      ∃ value, produce index = ok value ∧ valid index value) :
    ∃ output, loop (collectStep limit produce) (alloc.vec.Vec.new T, 0#usize) = ok output ∧
      output.val.length = limit.val ∧
      ∀ index : Usize, (bound : index.val < output.val.length) → valid index output.val[index.val] := by
  apply WP.spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (values, position) => values.val.length = position.val ∧ position.val ≤ limit.val ∧
      ∀ index : Usize, (bound : index.val < values.val.length) → valid index values.val[index.val])
    (measure := fun (_, position) => limit.val - position.val)
  · intro ⟨values, position⟩ ⟨count, bound, prior⟩
    dsimp only
    rw [collectStep]
    by_cases more : position < limit
    · rw [if_pos more]
      obtain ⟨value, produced, good⟩ := step position more
      obtain ⟨pushed, appended, contents⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec values value (by scalar_tac))
      obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
      simp only [produced, bind_tc_ok, appended, advanced, WP.spec_ok]
      refine ⟨⟨by simp [contents]; scalar_tac, by scalar_tac, ?_⟩, by scalar_tac⟩
      intro index inside
      by_cases old : index.val < values.val.length
      · simpa [contents, List.getElem_append_left old] using prior index old
      · have same : index = position := UScalar.eq_of_val_eq (by simp [contents] at inside; scalar_tac)
        subst index
        simpa [contents, ← count] using good
    · simp only [if_neg more, WP.spec_ok]
      exact ⟨by scalar_tac, prior⟩
  · refine ⟨rfl, by scalar_tac, ?_⟩
    intro index impossible
    simp at impossible

private theorem vec_ext {T : Type} (left right : alloc.vec.Vec T)
    (count : left.val.length = right.val.length)
    (same : ∀ index : Usize, (bound : index.val < left.val.length) →
      left.val[index.val] = right.val[index.val]'(by omega)) : left = right := by
  apply Subtype.ext
  apply List.ext_getElem count
  intro index inside other
  have small : index < 2 ^ UScalarTy.Usize.numBits := by
    have := left.property
    scalar_tac
  exact same (Usize.ofNatCore index small) inside

theorem copy_value_spec (value : telescope.Value) :
    telescope.substitution.copy_value value = ok value := by
  cases value with
  | Boolean bit => rfl
  | Length length => rfl
  | Vector entries =>
    obtain ⟨copied, run, count, same⟩ := collect_spec (alloc.vec.Vec.len entries)
      (fun index => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) entries index)
      (fun index value => entries.val[index.val]? = some value)
      (by
        intro index inside
        refine ⟨entries.val[index.val], ?_, List.getElem?_eq_getElem inside⟩
        exact index_slice (alloc.vec.Vec.deref entries) index inside)
    have actual : telescope.substitution.copy_value_loop entries (alloc.vec.Vec.new Bool) 0#usize = ok copied := run
    change copied.val.length = entries.val.length at count
    have identity : copied = entries := vec_ext copied entries count (by
      intro index inside
      have original : index.val < entries.val.length := by omega
      exact Option.some.inj ((same index inside).symm.trans (List.getElem?_eq_getElem original)))
    simp [telescope.substitution.copy_value, actual, identity]

theorem copy_resolved_spec (term : telescope.substitution.Term) (input : Slice telescope.Value)
    (value : telescope.Value) (evaluated : Model.evaluate input.val term = some value) :
    telescope.substitution.copy_resolved term input = ok value := by
  cases term with
  | Parameter index =>
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp evaluated
    simp only [telescope.substitution.copy_resolved, index_slice input index inside, bind_tc_ok,
      copy_value_spec, same]
  | Literal literal =>
    have same : literal = value := Option.some.inj evaluated
    simp [telescope.substitution.copy_resolved, copy_value_spec, same]

theorem materialize_spec (terms : alloc.vec.Vec telescope.substitution.Term)
    (input : alloc.vec.Vec telescope.Value)
    (inScope : ∀ index : Usize, (bound : index.val < terms.val.length) →
      ∃ value, Model.evaluate input.val terms.val[index.val] = some value) :
    ∃ output, telescope.substitution.apply_values_loop1 (alloc.vec.Vec.deref terms)
      (alloc.vec.Vec.deref input) (alloc.vec.Vec.new telescope.Value) 0#usize = ok output ∧
      Model.Evaluates terms input output := by
  obtain ⟨output, run, count, complete⟩ := collect_spec (alloc.vec.Vec.len terms)
    (fun index => do
      let term ← Slice.index_usize (alloc.vec.Vec.deref terms) index
      telescope.substitution.copy_resolved term (alloc.vec.Vec.deref input))
    (fun index value => ∃ bound : index.val < terms.val.length,
      Model.evaluate input.val terms.val[index.val] = some value)
    (by
      intro index inside
      obtain ⟨value, evaluated⟩ := inScope index inside
      refine ⟨value, ?_, inside, evaluated⟩
      rw [index_slice (alloc.vec.Vec.deref terms) index inside]
      exact copy_resolved_spec _ _ value evaluated)
  refine ⟨output, ?_, count, ?_⟩
  · unfold collectStep at run
    simpa only [telescope.substitution.apply_values_loop1,
      telescope.substitution.apply_values_loop1.body, alloc.vec.Vec.deref, alloc.vec.Vec.len, Slice.len, bind_assoc_eq] using run
  · intro index inside
    have outputBound : index.val < output.val.length := by change output.val.length = terms.val.length at count; omega
    exact (complete index outputBound).choose_spec

theorem evaluations_unique (terms : alloc.vec.Vec telescope.substitution.Term)
    (input left right : alloc.vec.Vec telescope.Value)
    (first : Model.Evaluates terms input left) (second : Model.Evaluates terms input right) : left = right := by
  apply vec_ext left right (first.count.trans second.count.symm)
  intro index inside
  have bound : index.val < terms.val.length := by have := first.count; omega
  exact Option.some.inj ((first.field index bound).symm.trans (second.field index bound))

private theorem context_loop_spec (left right : alloc.vec.Vec telescope.Field)
    (count : left.val.length = right.val.length) :
    telescope.substitution.same_context_loop left right 0#usize true = ok (decide (left = right)) := by
  suffices ∃ result, telescope.substitution.same_context_loop left right 0#usize true = ok result ∧
      result = decide (left = right) by
    obtain ⟨result, run, rfl⟩ := this
    exact run
  apply WP.spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (position, same) => ∃ positionBound : position.val ≤ left.val.length,
      (same = true ↔ ∀ index : Usize, (bound : index.val < position.val) →
        left.val[index.val]'(by omega) = right.val[index.val]'(by omega)))
    (measure := fun (position, _) => left.val.length - position.val)
  · intro ⟨position, same⟩ ⟨bound, prior⟩
    dsimp only
    rw [telescope.substitution.same_context_loop.body]
    by_cases more : position < alloc.vec.Vec.len left
    · rw [if_pos more]
      cases same with
      | false =>
        simp only [Bool.false_eq_true, if_false, WP.spec_ok]
        have different : left ≠ right := by
          intro identical
          exact Bool.noConfusion (prior.mpr (by intro index inside; simp [identical]))
        simp [different]
      | true =>
        have previous := prior.mp rfl
        have rightBound : position.val < right.val.length := by change position.val < left.val.length at more; omega
        have fetchedLeft := index_slice (alloc.vec.Vec.deref left) position more
        have fetchedRight := index_slice (alloc.vec.Vec.deref right) position rightBound
        change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice telescope.Field) left position = _ at fetchedLeft
        change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice telescope.Field) right position = _ at fetchedRight
        obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        have agrees : decide (left.val[position.val] = right.val[position.val]) = true ↔
            ∀ index : Usize, (inside : index.val < next.val) →
              left.val[index.val]'(by scalar_tac) = right.val[index.val]'(by scalar_tac) := by
          simp only [decide_eq_true_eq]
          constructor
          · intro current index inside
            by_cases old : index.val < position.val
            · exact previous index old
            · have same : index = position := UScalar.eq_of_val_eq (by scalar_tac)
              subst index
              exact current
          · intro all
            exact all position (by scalar_tac)
        simp only [if_true, fetchedLeft, fetchedRight, bind_tc_ok, alloc.vec.Vec.deref]
        cases lhs : left.val[position.val] <;> cases rhs : right.val[position.val] <;>
          simp only [lift, core.cmp.impls.PartialEqUsize.eq, bind_tc_ok, advanced, WP.spec_ok] <;>
          refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩ <;>
          simpa [lhs, rhs] using agrees
    · simp only [if_neg more, WP.spec_ok]
      have endPosition : position.val = left.val.length := by scalar_tac
      have iff : same = true ↔ left = right := by
        constructor
        · intro yes
          exact vec_ext left right count (fun index inside => prior.mp yes index (by omega))
        · intro identical
          apply prior.mpr
          intro index inside
          simp [identical]
      cases same <;> simp_all
  · refine ⟨by scalar_tac, ?_⟩
    simp

theorem same_context_spec (left right : telescope.Context) :
    telescope.substitution.same_context left right = ok (decide (left = right)) := by
  by_cases count : left.fields.val.length = right.fields.val.length
  · have sameLen : alloc.vec.Vec.len left.fields = alloc.vec.Vec.len right.fields := UScalar.eq_of_val_eq count
    have ext : left.fields = right.fields ↔ left = right := by
      cases left; cases right; simp
    simp [telescope.substitution.same_context, sameLen, context_loop_spec _ _ count, ext]
  · have differentLen : alloc.vec.Vec.len left.fields ≠ alloc.vec.Vec.len right.fields :=
      fun same => count (congrArg UScalar.val same)
    have different : left ≠ right := fun same => count (by simp [same])
    simp [telescope.substitution.same_context, differentLen, different]

namespace Model

def prefixCost {T : Type} (values : List T) (cost : T → Usize) (count : Nat) : Nat :=
  ((values.map (fun value => (cost value).val)).take count).sum

def Spending {T : Type} (values : List T) (cost : T → Usize) (allowance : Usize) (position : Nat) :
    core.result.Result Usize telescope.substitution.ExpansionError → Prop
  | .Ok remaining => prefixCost values cost position + remaining.val = allowance.val
  | .Err (.Entries field required remaining) =>
    ∃ bound : field.val < values.length, field.val < position ∧
      prefixCost values cost field.val + remaining.val = allowance.val ∧
      required = cost values[field.val] ∧ remaining.val < required.val
  | .Err .Context => False

end Model

private theorem prefix_cost_next {T : Type} (values : List T) (cost : T → Usize) (index : Nat)
    (bound : index < values.length) :
    Model.prefixCost values cost (index + 1) = Model.prefixCost values cost index + (cost values[index]).val := by
  simp [Model.prefixCost, List.take_succ_eq_append_getElem (show index < (values.map (fun value => (cost value).val)).length by simpa using bound)]

private def budgetStep (limit : Usize) (charge : Usize → Result Usize)
    (state : Usize × core.result.Result Usize telescope.substitution.ExpansionError) :
    Result (ControlFlow (Usize × core.result.Result Usize telescope.substitution.ExpansionError)
      (core.result.Result Usize telescope.substitution.ExpansionError)) := do
  if state.1 < limit then
    let running ← core.result.Result.is_ok state.2
    if running then
      let required ← charge state.1
      let checked ← telescope.substitution.debit required state.1 state.2
      let next ← state.1 + 1#usize
      ok (.cont (next, checked))
    else ok (.done state.2)
  else ok (.done state.2)

private theorem budget_spec {T : Type} (values : alloc.vec.Vec T) (cost : T → Usize)
    (allowance : Usize) (charge : Usize → Result Usize)
    (charged : ∀ index : Usize, (bound : index.val < values.val.length) →
      charge index = ok (cost values.val[index.val])) :
    ∃ checked, loop (budgetStep (alloc.vec.Vec.len values) charge) (0#usize, .Ok allowance) = ok checked ∧
      Model.Spending values.val cost allowance values.val.length checked := by
  apply WP.spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (position, checked) => position.val ≤ values.val.length ∧
      Model.Spending values.val cost allowance position.val checked)
    (measure := fun (position, _) => values.val.length - position.val)
  · intro ⟨position, checked⟩ ⟨bound, prior⟩
    dsimp only
    rw [budgetStep]
    by_cases more : position < alloc.vec.Vec.len values
    · rw [if_pos more]
      cases checked with
      | Err error =>
        simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false, WP.spec_ok]
        cases error with
        | Context => exact prior
        | Entries field required remaining =>
          obtain ⟨inside, earlier, accounted, actual, refused⟩ := prior
          exact ⟨inside, Nat.lt_of_lt_of_le earlier bound, accounted, actual, refused⟩
      | Ok remaining =>
        have nextCost := prefix_cost_next values.val cost position.val more
        obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        simp only [core.result.Result.is_ok, bind_tc_ok, if_true, charged position more,
          telescope.substitution.debit]
        by_cases refused : cost values.val[position.val] > remaining
        · simp only [if_pos refused, bind_tc_ok, advanced, WP.spec_ok]
          refine ⟨⟨by scalar_tac, more, by scalar_tac, prior, rfl, refused⟩, by scalar_tac⟩
        · obtain ⟨residual, debited, remainder⟩ := WP.spec_imp_exists
            (Usize.sub_spec (x := remaining) (y := cost values.val[position.val]) (by scalar_tac))
          simp only [if_neg refused, debited, bind_tc_ok, advanced, WP.spec_ok]
          refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
          change Model.prefixCost values.val cost next.val + residual.val = allowance.val
          change Model.prefixCost values.val cost position.val + remaining.val = allowance.val at prior
          have nextIndex : next.val = position.val + 1 := by scalar_tac
          rw [nextIndex, nextCost]
          scalar_tac
    · simp only [if_neg more, WP.spec_ok]
      have stopped : position.val = values.val.length := by scalar_tac
      exact stopped ▸ prior
  · exact ⟨by scalar_tac, by simp [Model.Spending, Model.prefixCost]⟩

theorem spending_success {T : Type} (values : alloc.vec.Vec T) (cost : T → Usize)
    (allowance : Usize) (checked : core.result.Result Usize telescope.substitution.ExpansionError)
    (spent : Model.Spending values.val cost allowance values.val.length checked) :
    (∃ remaining, checked = .Ok remaining) ↔ Model.prefixCost values.val cost values.val.length ≤ allowance.val := by
  cases checked with
  | Ok remaining =>
    change Model.prefixCost values.val cost values.val.length + remaining.val = allowance.val at spent
    exact ⟨fun _ => by omega, fun _ => ⟨remaining, rfl⟩⟩
  | Err error =>
    cases error with
    | Context => exact False.elim spent
    | Entries field required remaining =>
      obtain ⟨inside, _, accounted, actual, refused⟩ := spent
      have nextCost := prefix_cost_next values.val cost field.val inside
      have total := List.sum_take_add_sum_drop (values.val.map (fun value => (cost value).val)) (field.val + 1)
      have totalCost : Model.prefixCost values.val cost values.val.length = (values.val.map (fun value => (cost value).val)).sum := by
        unfold Model.prefixCost
        rw [List.take_of_length_le (by simp)]
      change Model.prefixCost values.val cost (field.val + 1) + _ = _ at total
      rw [← totalCost, nextCost, ← actual] at total
      constructor
      · rintro ⟨_, impossible⟩; cases impossible
      · intro enough
        omega

namespace Model

def valueCost : telescope.Value → Usize
  | .Boolean _ | .Length _ => 0#usize
  | .Vector entries => alloc.vec.Vec.len entries

def literalCost : telescope.substitution.Term → Usize
  | .Parameter _ => 0#usize
  | .Literal value => valueCost value

def finish {T : Type} (output : T) :
    core.result.Result Usize telescope.substitution.ExpansionError →
    core.result.Result T telescope.substitution.ExpansionError
  | .Ok _ => .Ok output
  | .Err error => .Err error

end Model

theorem resolved_cost_spec (term : telescope.substitution.Term) (input : Slice telescope.Value)
    (value : telescope.Value) (evaluated : Model.evaluate input.val term = some value) :
    telescope.substitution.resolved_cost term input = ok (Model.valueCost value) := by
  have cost : ∀ value, telescope.substitution.value_cost value = ok (Model.valueCost value) := by
    intro value; cases value <;> rfl
  cases term with
  | Parameter index =>
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp evaluated
    simp [telescope.substitution.resolved_cost, index_slice input index inside, cost, same]
  | Literal literal =>
    have same : literal = value := Option.some.inj evaluated
    simp [telescope.substitution.resolved_cost, cost, same]

theorem apply_values_spec (terms : alloc.vec.Vec telescope.substitution.Term)
    (input output : alloc.vec.Vec telescope.Value) (allowance : Usize)
    (evaluation : Model.Evaluates terms input output) :
    ∃ checked, telescope.substitution.apply_values (alloc.vec.Vec.deref terms)
      (alloc.vec.Vec.deref input) allowance = ok (Model.finish output checked) ∧
      Model.Spending output.val Model.valueCost allowance output.val.length checked := by
  obtain ⟨materialized, materialize, complete⟩ := materialize_spec terms input (by
    intro index inside
    exact ⟨_, evaluation.field index inside⟩)
  have same := evaluations_unique terms input materialized output complete evaluation
  subst materialized
  obtain ⟨checked, run, spent⟩ := budget_spec output Model.valueCost allowance
    (fun index => do
      let term ← Slice.index_usize (alloc.vec.Vec.deref terms) index
      telescope.substitution.resolved_cost term (alloc.vec.Vec.deref input))
    (by
      intro index inside
      have termBound : index.val < terms.val.length := by have := evaluation.count; omega
      rw [index_slice (alloc.vec.Vec.deref terms) index termBound]
      exact resolved_cost_spec _ _ _ (evaluation.field index termBound))
  have actual : telescope.substitution.apply_values_loop0 (alloc.vec.Vec.deref terms)
      (alloc.vec.Vec.deref input) 0#usize (.Ok allowance) = ok checked := by
    unfold budgetStep at run
    simpa only [telescope.substitution.apply_values_loop0, telescope.substitution.apply_values_loop0.body,
      alloc.vec.Vec.deref, alloc.vec.Vec.len, Slice.len, evaluation.count, bind_assoc_eq] using run
  refine ⟨checked, ?_, spent⟩
  cases checked <;>
    simp only [telescope.substitution.apply_values, actual, bind_tc_ok, Model.finish,
      core.result.Result.Insts.CoreOpsTry.branch, materialize, bind_tc_ok]
  rfl

theorem copy_term_spec (term : telescope.substitution.Term) :
    telescope.substitution.copy_term term = ok term := by
  cases term <;> simp [telescope.substitution.copy_term, copy_value_spec]

theorem copy_replaced_spec (term : telescope.substitution.Term) (before : Slice telescope.substitution.Term)
    (replacement : telescope.substitution.Term) (replaced : Model.replace before.val term = some replacement) :
    telescope.substitution.copy_replaced term before = ok replacement := by
  cases term with
  | Parameter index =>
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp replaced
    simp [telescope.substitution.copy_replaced, index_slice before index inside, copy_term_spec, same]
  | Literal value =>
    have same : telescope.substitution.Term.Literal value = replacement := Option.some.inj replaced
    simp [telescope.substitution.copy_replaced, copy_value_spec, same]

theorem replaced_cost_spec (term : telescope.substitution.Term) (before : Slice telescope.substitution.Term)
    (replacement : telescope.substitution.Term) (replaced : Model.replace before.val term = some replacement) :
    telescope.substitution.replaced_cost term before = ok (Model.literalCost replacement) := by
  have cost : ∀ term, telescope.substitution.literal_cost term = ok (Model.literalCost term) := by
    intro term
    cases term with
    | Parameter index => rfl
    | Literal value => cases value <;> rfl
  cases term with
  | Parameter index =>
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp replaced
    simp [telescope.substitution.replaced_cost, index_slice before index inside, cost, same]
  | Literal value =>
    have same : telescope.substitution.Term.Literal value = replacement := Option.some.inj replaced
    subst replacement
    cases value <;> rfl

theorem replace_terms_spec (after before : alloc.vec.Vec telescope.substitution.Term)
    (inScope : ∀ index : Usize, (bound : index.val < after.val.length) →
      ∃ replacement, Model.replace before.val after.val[index.val] = some replacement) :
    ∃ output, telescope.substitution.compose_terms_loop1 (alloc.vec.Vec.deref after)
      (alloc.vec.Vec.deref before) (alloc.vec.Vec.new telescope.substitution.Term) 0#usize = ok output ∧
      Model.Composes after before output := by
  obtain ⟨output, run, count, complete⟩ := collect_spec (alloc.vec.Vec.len after)
    (fun index => do
      let term ← Slice.index_usize (alloc.vec.Vec.deref after) index
      telescope.substitution.copy_replaced term (alloc.vec.Vec.deref before))
    (fun index value => ∃ bound : index.val < after.val.length,
      Model.replace before.val after.val[index.val] = some value)
    (by
      intro index inside
      obtain ⟨value, replaced⟩ := inScope index inside
      refine ⟨value, ?_, inside, replaced⟩
      rw [index_slice (alloc.vec.Vec.deref after) index inside]
      exact copy_replaced_spec _ _ value replaced)
  refine ⟨output, ?_, count, ?_⟩
  · unfold collectStep at run
    simpa only [telescope.substitution.compose_terms_loop1, telescope.substitution.compose_terms_loop1.body,
      alloc.vec.Vec.deref, alloc.vec.Vec.len, Slice.len, bind_assoc_eq] using run
  · intro index inside
    have outputBound : index.val < output.val.length := by change output.val.length = after.val.length at count; omega
    exact (complete index outputBound).choose_spec

theorem compose_terms_spec (after before output : alloc.vec.Vec telescope.substitution.Term)
    (allowance : Usize) (composition : Model.Composes after before output) :
    ∃ checked, telescope.substitution.compose_terms (alloc.vec.Vec.deref after)
      (alloc.vec.Vec.deref before) allowance = ok (Model.finish output checked) ∧
      Model.Spending output.val Model.literalCost allowance output.val.length checked := by
  obtain ⟨materialized, materialize, complete⟩ := replace_terms_spec after before (by
    intro index inside
    exact ⟨_, composition.field index inside⟩)
  have same : materialized = output := vec_ext materialized output (complete.count.trans composition.count.symm) (by
    intro index inside
    have bound : index.val < after.val.length := by have := complete.count; omega
    exact Option.some.inj ((complete.field index bound).symm.trans (composition.field index bound)))
  subst materialized
  obtain ⟨checked, run, spent⟩ := budget_spec output Model.literalCost allowance
    (fun index => do
      let term ← Slice.index_usize (alloc.vec.Vec.deref after) index
      telescope.substitution.replaced_cost term (alloc.vec.Vec.deref before))
    (by
      intro index inside
      have termBound : index.val < after.val.length := by have := composition.count; omega
      rw [index_slice (alloc.vec.Vec.deref after) index termBound]
      exact replaced_cost_spec _ _ _ (composition.field index termBound))
  have actual : telescope.substitution.compose_terms_loop0 (alloc.vec.Vec.deref after)
      (alloc.vec.Vec.deref before) 0#usize (.Ok allowance) = ok checked := by
    unfold budgetStep at run
    simpa only [telescope.substitution.compose_terms_loop0, telescope.substitution.compose_terms_loop0.body,
      alloc.vec.Vec.deref, alloc.vec.Vec.len, Slice.len, composition.count, bind_assoc_eq] using run
  refine ⟨checked, ?_, spent⟩
  cases checked <;>
    simp only [telescope.substitution.compose_terms, actual, bind_tc_ok, Model.finish,
      core.result.Result.Insts.CoreOpsTry.branch, materialize, bind_tc_ok]
  rfl

theorem inspect_spec (substitution : telescope.substitution.Substitution) :
    inspect_telescope_substitution substitution =
      ok (substitution.source, substitution.target, alloc.vec.Vec.deref substitution.terms) := rfl

theorem application_context_refusal (substitution : telescope.substitution.Substitution)
    (input : telescope.Environment) (allowance : Usize) (different : substitution.source ≠ input.context) :
    apply_telescope_substitution substitution input allowance = ok (.Err .Context) := by
  simp [apply_telescope_substitution, telescope.substitution.Substitution.apply, same_context_spec, different]

theorem application_spec (substitution : telescope.substitution.Substitution)
    (admitted : Model.Admitted substitution) (input : telescope.Environment)
    (sameContext : substitution.source = input.context) (inputFits : Telescope.Fits input.context input.values)
    (allowance : Usize) :
    ∃ output checked, apply_telescope_substitution substitution input allowance =
      ok (Model.finish (telescope.Environment.mk substitution.target output) checked) ∧
      Model.Evaluates substitution.terms input.values output ∧ Telescope.Fits substitution.target output ∧
      Model.Spending output.val Model.valueCost allowance output.val.length checked := by
  have sourceFits : Telescope.Fits substitution.source input.values := sameContext ▸ inputFits
  obtain ⟨output, _, evaluation⟩ := materialize_spec substitution.terms input.values (by
    intro index inside
    have targetBound : index.val < substitution.target.fields.val.length := by have := admitted.2.2.count; omega
    obtain ⟨type, inferred, _⟩ := admitted.2.2.field index targetBound
    obtain ⟨value, evaluated, _⟩ := inferred_evaluates substitution.source input.values sourceFits _ type inferred
    exact ⟨value, evaluated⟩)
  obtain ⟨checked, run, spent⟩ := apply_values_spec substitution.terms input.values output allowance evaluation
  refine ⟨output, checked, ?_, evaluation,
    reconstruct _ _ admitted.2.1 _ admitted.2.2 _ _ sourceFits evaluation, spent⟩
  cases checked <;>
    simp only [apply_telescope_substitution, telescope.substitution.Substitution.apply, same_context_spec,
      sameContext, decide_true, bind_tc_ok, if_true, run, Model.finish,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  rfl

theorem composition_context_refusal (after before : telescope.substitution.Substitution)
    (allowance : Usize) (different : after.source ≠ before.target) :
    compose_telescope_substitution after before allowance = ok (.Err .Context) := by
  simp [compose_telescope_substitution, telescope.substitution.Substitution.compose, same_context_spec, different]

theorem composition_spec (after before : telescope.substitution.Substitution)
    (afterAdmitted : Model.Admitted after) (beforeAdmitted : Model.Admitted before)
    (sameContext : after.source = before.target) (allowance : Usize) :
    ∃ terms checked, compose_telescope_substitution after before allowance =
      ok (Model.finish (telescope.substitution.Substitution.mk before.source after.target terms) checked) ∧
      Model.Composes after.terms before.terms terms ∧
      Model.Admitted ⟨before.source, after.target, terms⟩ ∧
      Model.Spending terms.val Model.literalCost allowance terms.val.length checked := by
  have beforeFits : Model.Fits before.source after.source before.terms := sameContext ▸ beforeAdmitted.2.2
  obtain ⟨terms, _, composition⟩ := replace_terms_spec after.terms before.terms (by
    intro index inside
    have targetBound : index.val < after.target.fields.val.length := by have := afterAdmitted.2.2.count; omega
    obtain ⟨type, inferred, _⟩ := afterAdmitted.2.2.field index targetBound
    cases selected : after.terms.val[index.val] with
    | Literal value => exact ⟨.Literal value, rfl⟩
    | Parameter parameter =>
      have sourceBound := inferred_parameter_bound after.source.fields.val parameter type (by simpa [selected] using inferred)
      have termBound : parameter.val < before.terms.val.length := by have := beforeFits.count; omega
      exact ⟨before.terms.val[parameter.val], List.getElem?_eq_getElem termBound⟩)
  obtain ⟨checked, run, spent⟩ := compose_terms_spec after.terms before.terms terms allowance composition
  refine ⟨terms, checked, ?_, composition, ⟨beforeAdmitted.1, afterAdmitted.2.1,
    composition_fits _ _ _ afterAdmitted.2.1 _ _ _ beforeFits afterAdmitted.2.2 composition⟩, spent⟩
  cases checked <;>
    simp only [compose_telescope_substitution, telescope.substitution.Substitution.compose, same_context_spec,
      sameContext, decide_true, bind_tc_ok, if_true, run, Model.finish,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  rfl

theorem identity_spec (context : telescope.Context) (formed : Formed context) :
    ∃ identity, identity_telescope_substitution context = ok identity ∧
      identity.source = context ∧ identity.target = context ∧ Model.Admitted identity ∧
      ∀ index : Usize, (bound : index.val < identity.terms.val.length) →
        identity.terms.val[index.val] = .Parameter index := by
  obtain ⟨terms, run, count, parameters⟩ := collect_spec (alloc.vec.Vec.len context.fields)
    (fun index => ok (.Parameter index : telescope.substitution.Term))
    (fun index term => term = .Parameter index) (by intro index inside; exact ⟨_, rfl, rfl⟩)
  have actual : telescope.substitution.identity_terms (alloc.vec.Vec.len context.fields) = ok terms := run
  change terms.val.length = context.fields.val.length at count
  refine ⟨⟨context, context, terms⟩, ?_, rfl, rfl, ⟨formed, formed, ⟨count, ?_⟩⟩, parameters⟩
  · simp [identity_telescope_substitution, telescope.substitution.Substitution.identity, actual]
  · intro index inside
    change index.val < context.fields.val.length at inside
    have termBound : index.val < terms.val.length := by omega
    refine ⟨Model.fieldType context.fields.val[index.val], ?_, ?_⟩
    · simp [parameters index termBound, Model.infer, List.getElem?_eq_getElem inside]
    · cases field : context.fields.val[index.val] with
      | Boolean => rfl
      | Length => rfl
      | Vector length =>
        have valid := formed index inside
        simp only [FieldValid, List.getElem?_eq_getElem inside, field] at valid
        have lengthBound : length.val < terms.val.length := by omega
        simp [Model.expected, Model.fieldType, List.getElem?_eq_getElem lengthBound,
          parameters length lengthBound, Model.lengthTerm]

theorem identity_evaluates (terms : alloc.vec.Vec telescope.substitution.Term)
    (input : alloc.vec.Vec telescope.Value) (count : terms.val.length = input.val.length)
    (parameters : ∀ index : Usize, (bound : index.val < terms.val.length) →
      terms.val[index.val] = .Parameter index) : Model.Evaluates terms input input := by
  refine ⟨count.symm, ?_⟩
  intro index inside
  have inputBound : index.val < input.val.length := by omega
  simp [parameters index inside, Model.evaluate, List.getElem?_eq_getElem inputBound]

theorem application_success (substitution : telescope.substitution.Substitution)
    (admitted : Model.Admitted substitution) (input output : telescope.Environment)
    (sameContext : substitution.source = input.context) (inputFits : Telescope.Fits input.context input.values)
    (allowance : Usize) (call : apply_telescope_substitution substitution input allowance = ok (.Ok output)) :
    output.context = substitution.target ∧ Model.Evaluates substitution.terms input.values output.values ∧
      Telescope.Fits output.context output.values ∧
      Model.prefixCost output.values.val Model.valueCost output.values.val.length ≤ allowance.val := by
  obtain ⟨values, checked, run, evaluation, fits, spent⟩ := application_spec substitution admitted input sameContext inputFits allowance
  have same := Result.ok.inj (run.symm.trans call)
  cases checked with
  | Err error => cases same
  | Ok remaining =>
    have outputSame : telescope.Environment.mk substitution.target values = output := core.result.Result.Ok.inj same
    subst output
    exact ⟨rfl, evaluation, fits, (spending_success values Model.valueCost allowance (.Ok remaining) spent).mp ⟨_, rfl⟩⟩

theorem composition_success (after before output : telescope.substitution.Substitution)
    (afterAdmitted : Model.Admitted after) (beforeAdmitted : Model.Admitted before)
    (sameContext : after.source = before.target) (allowance : Usize)
    (call : compose_telescope_substitution after before allowance = ok (.Ok output)) :
    output.source = before.source ∧ output.target = after.target ∧
      Model.Composes after.terms before.terms output.terms ∧ Model.Admitted output ∧
      Model.prefixCost output.terms.val Model.literalCost output.terms.val.length ≤ allowance.val := by
  obtain ⟨terms, checked, run, composition, admitted, spent⟩ := composition_spec after before afterAdmitted beforeAdmitted sameContext allowance
  have same := Result.ok.inj (run.symm.trans call)
  cases checked with
  | Err error => cases same
  | Ok remaining =>
    have outputSame : telescope.substitution.Substitution.mk before.source after.target terms = output := core.result.Result.Ok.inj same
    subst output
    exact ⟨rfl, rfl, composition, admitted,
      (spending_success terms Model.literalCost allowance (.Ok remaining) spent).mp ⟨_, rfl⟩⟩

theorem applications_compose (after before composed : telescope.substitution.Substitution)
    (afterAdmitted : Model.Admitted after) (beforeAdmitted : Model.Admitted before)
    (sameContext : after.source = before.target) (input middle sequential direct : telescope.Environment)
    (sourceContext : before.source = input.context) (inputFits : Telescope.Fits input.context input.values)
    (composeAllowance firstAllowance secondAllowance directAllowance : Usize)
    (composeCall : compose_telescope_substitution after before composeAllowance = ok (.Ok composed))
    (firstCall : apply_telescope_substitution before input firstAllowance = ok (.Ok middle))
    (secondCall : apply_telescope_substitution after middle secondAllowance = ok (.Ok sequential))
    (directCall : apply_telescope_substitution composed input directAllowance = ok (.Ok direct)) : direct = sequential := by
  obtain ⟨composedSource, composedTarget, composition, composedAdmitted, _⟩ := composition_success after before composed afterAdmitted beforeAdmitted sameContext composeAllowance composeCall
  obtain ⟨middleContext, first, middleFits, _⟩ := application_success before beforeAdmitted input middle sourceContext inputFits firstAllowance firstCall
  obtain ⟨sequentialContext, second, _, _⟩ := application_success after afterAdmitted middle sequential (sameContext.trans middleContext.symm) middleFits secondAllowance secondCall
  obtain ⟨directContext, actual, _, _⟩ := application_success composed composedAdmitted input direct (composedSource.trans sourceContext) inputFits directAllowance directCall
  have valuesSame := evaluations_unique composed.terms input.values direct.values sequential.values actual
    (composition_evaluates before.terms after.terms composed.terms input.values middle.values sequential.values composition first second)
  cases direct; cases sequential
  simp_all

theorem application_identity (context : telescope.Context) (formed : Formed context)
    (identity : telescope.substitution.Substitution) (identityCall : identity_telescope_substitution context = ok identity)
    (input output : telescope.Environment) (inputContext : input.context = context)
    (inputFits : Telescope.Fits input.context input.values) (allowance : Usize)
    (call : apply_telescope_substitution identity input allowance = ok (.Ok output)) : output = input := by
  obtain ⟨selected, run, sourceContext, targetContext, admitted, parameters⟩ := identity_spec context formed
  have same := Result.ok.inj (run.symm.trans identityCall)
  subst selected
  obtain ⟨outputContext, evaluation, _, _⟩ := application_success identity admitted input output (sourceContext.trans inputContext.symm) inputFits allowance call
  have count : identity.terms.val.length = input.values.val.length := by
    have termCount := admitted.2.2.count
    have valueCount := inputFits.1
    rw [targetContext] at termCount
    rw [inputContext] at valueCount
    omega
  have valuesSame := evaluations_unique identity.terms input.values output.values input.values evaluation
    (identity_evaluates identity.terms input.values count parameters)
  cases output; cases input
  simp_all

end Vav.TelescopeSubstitution

/-- info: 'Vav.TelescopeSubstitution.copy_value_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.copy_value_spec

/-- info: 'Vav.TelescopeSubstitution.copy_resolved_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.copy_resolved_spec

/-- info: 'Vav.TelescopeSubstitution.materialize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.materialize_spec

/-- info: 'Vav.TelescopeSubstitution.evaluations_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.evaluations_unique

/-- info: 'Vav.TelescopeSubstitution.same_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.same_context_spec

/-- info: 'Vav.TelescopeSubstitution.Model.prefixCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.prefixCost

/-- info: 'Vav.TelescopeSubstitution.Model.Spending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.Spending

/-- info: 'Vav.TelescopeSubstitution.spending_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.spending_success

/-- info: 'Vav.TelescopeSubstitution.Model.valueCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.valueCost

/-- info: 'Vav.TelescopeSubstitution.Model.literalCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.literalCost

/-- info: 'Vav.TelescopeSubstitution.Model.finish' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.finish

/-- info: 'Vav.TelescopeSubstitution.resolved_cost_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.resolved_cost_spec

/-- info: 'Vav.TelescopeSubstitution.apply_values_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.apply_values_spec

/-- info: 'Vav.TelescopeSubstitution.copy_term_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.copy_term_spec

/-- info: 'Vav.TelescopeSubstitution.copy_replaced_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.copy_replaced_spec

/-- info: 'Vav.TelescopeSubstitution.replaced_cost_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.replaced_cost_spec

/-- info: 'Vav.TelescopeSubstitution.replace_terms_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.replace_terms_spec

/-- info: 'Vav.TelescopeSubstitution.compose_terms_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.compose_terms_spec

/-- info: 'Vav.TelescopeSubstitution.inspect_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.inspect_spec

/-- info: 'Vav.TelescopeSubstitution.application_context_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.application_context_refusal

/-- info: 'Vav.TelescopeSubstitution.application_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.application_spec

/-- info: 'Vav.TelescopeSubstitution.composition_context_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.composition_context_refusal

/-- info: 'Vav.TelescopeSubstitution.composition_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.composition_spec

/-- info: 'Vav.TelescopeSubstitution.identity_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.identity_spec

/-- info: 'Vav.TelescopeSubstitution.identity_evaluates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.identity_evaluates

/-- info: 'Vav.TelescopeSubstitution.application_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.application_success

/-- info: 'Vav.TelescopeSubstitution.composition_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.composition_success

/-- info: 'Vav.TelescopeSubstitution.applications_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.applications_compose

/-- info: 'Vav.TelescopeSubstitution.application_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.application_identity
