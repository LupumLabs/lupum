import Vav.TelescopeExpansion

/-! Exact entry accounting for the actual generated native-private charger.
Owner checks, context formation and the complete interpretation fold are separate. -/
namespace Minerva.Verification.VavTelescopeCharging
open Aeneas Aeneas.Std Result vav_core Vav.Telescope
open Vav.TelescopeSubstitution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem prefix_cost_next {T : Type} (values : List T) (cost : T → Usize) (index : Nat)
    (bound : index < values.length) :
    Model.prefixCost values cost (index+1) =
      Model.prefixCost values cost index + (cost values[index]).val := by
  simp [Model.prefixCost, List.take_succ_eq_append_getElem
    (show index < (values.map (fun value => (cost value).val)).length by simpa using bound)]

private theorem literal_cost_bind {T : Type} (term : telescope.substitution.Term)
    (next : Usize → Result T) :
    (do
      let required ←
        match term with
        | .Parameter _ => ok 0#usize
        | .Literal value =>
          match value with
          | .Boolean _ => ok 0#usize
          | .Length _ => ok 0#usize
          | .Vector entries => ok (alloc.vec.Vec.len entries)
      next required) = next (Model.literalCost term) := by
  cases term with
  | Parameter _ => rfl
  | Literal value => cases value <;> rfl

/-- Every raw slice returns a checked value with the canonical complete spending invariant. -/
theorem charge_literal_entries_total (terms : Slice telescope.substitution.Term) (allowance : Usize) :
    ∃ checked, quiver_charging.charge_literal_entries terms allowance = ok checked ∧
      Model.Spending terms.val Model.literalCost allowance terms.val.length checked := by
  change ∃ checked,
    loop (fun (field, checked) => quiver_charging.charge_literal_entries_loop.body terms field checked)
      (0#usize, .Ok allowance) = ok checked ∧ _
  apply WP.spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (field, checked) => field.val ≤ terms.val.length ∧
      Model.Spending terms.val Model.literalCost allowance field.val checked)
    (measure := fun (field, _) => terms.val.length - field.val)
  · intro ⟨field, checked⟩ ⟨bound, prior⟩
    dsimp only
    rw [quiver_charging.charge_literal_entries_loop.body]
    by_cases more : field < Slice.len terms
    · rw [if_pos more]
      cases checked with
      | Err error =>
        simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false, WP.spec_ok]
        cases error with
        | Context => exact prior
        | Entries failed required remaining =>
          obtain ⟨inside, earlier, accounted, actual, refused⟩ := prior
          exact ⟨inside, Nat.lt_of_lt_of_le earlier bound, accounted, actual, refused⟩
      | Ok remaining =>
        have inside : field.val < terms.val.length := more
        have nextCost := prefix_cost_next terms.val Model.literalCost field.val inside
        obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := field) (y := 1#usize) (by scalar_tac))
        simp only [core.result.Result.is_ok, bind_tc_ok, if_true,
          index_slice terms field inside]
        erw [literal_cost_bind]
        have subSpec := Usize.checked_sub_bv_spec remaining (Model.literalCost terms.val[field.val])
        cases hs : Usize.checked_sub remaining (Model.literalCost terms.val[field.val]) with
        | none =>
          simp only [hs] at subSpec
          simp only [lift, bind_tc_ok, advanced, WP.spec_ok]
          refine ⟨⟨by scalar_tac, inside, by scalar_tac, prior, rfl, subSpec⟩, by scalar_tac⟩
        | some residual =>
          simp only [hs] at subSpec
          simp only [lift, bind_tc_ok, advanced, WP.spec_ok]
          refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
          change Model.prefixCost terms.val Model.literalCost next.val + residual.val = allowance.val
          change Model.prefixCost terms.val Model.literalCost field.val + remaining.val = allowance.val at prior
          have nextIndex : next.val = field.val + 1 := by scalar_tac
          rw [nextIndex, nextCost]
          omega
    · simp only [if_neg more, WP.spec_ok]
      have stopped : field.val = terms.val.length := by scalar_tac
      exact stopped ▸ prior
  · exact ⟨by scalar_tac, by simp [Model.Spending, Model.prefixCost]⟩


private theorem prefix_cost_mono {T : Type} (values : List T) (cost : T → Usize)
    {first next : Nat} (order : first ≤ next) :
    Model.prefixCost values cost first ≤ Model.prefixCost values cost next := by
  have parts := List.sum_take_add_sum_drop
    ((values.map (fun value => (cost value).val)).take next) first
  have nested : ((values.map (fun value => (cost value).val)).take next).take first =
      (values.map (fun value => (cost value).val)).take first := by
    rw [List.take_take, Nat.min_eq_left order]
  rw [nested] at parts
  unfold Model.prefixCost
  omega

private theorem spending_channels_disjoint {T : Type} (values : List T) (cost : T → Usize)
    (allowance remaining : Usize) (error : telescope.substitution.ExpansionError)
    (accepted : Model.Spending values cost allowance values.length (.Ok remaining))
    (refused : Model.Spending values cost allowance values.length (.Err error)) : False := by
  cases error with
  | Context => exact refused
  | Entries field required prior =>
    obtain ⟨inside, _, accounted, actual, short⟩ := refused
    have nextCost := prefix_cost_next values cost field.val inside
    have monotone := prefix_cost_mono values cost (first := field.val+1) (next := values.length) (by omega)
    change Model.prefixCost values cost values.length + remaining.val = allowance.val at accepted
    rw [← actual] at nextCost
    omega

private theorem spending_unique {T : Type} (values : List T) (cost : T → Usize)
    (allowance : Usize) (left right : core.result.Result Usize telescope.substitution.ExpansionError)
    (leftSpent : Model.Spending values cost allowance values.length left)
    (rightSpent : Model.Spending values cost allowance values.length right) : left = right := by
  cases left with
  | Ok left =>
    cases right with
    | Ok right =>
      have same : left = right := UScalar.eq_of_val_eq (by
        change Model.prefixCost values cost values.length + left.val = allowance.val at leftSpent
        change Model.prefixCost values cost values.length + right.val = allowance.val at rightSpent
        omega)
      exact same ▸ rfl
    | Err error => exact False.elim (spending_channels_disjoint values cost allowance left error leftSpent rightSpent)
  | Err left =>
    cases right with
    | Ok right => exact False.elim (spending_channels_disjoint values cost allowance right left rightSpent leftSpent)
    | Err right =>
      cases left with
      | Context => exact False.elim leftSpent
      | Entries leftField leftRequired leftRemaining =>
        cases right with
        | Context => exact False.elim rightSpent
        | Entries rightField rightRequired rightRemaining =>
          obtain ⟨leftInside, _, leftAccounted, leftActual, leftShort⟩ := leftSpent
          obtain ⟨rightInside, _, rightAccounted, rightActual, rightShort⟩ := rightSpent
          have leftNext := prefix_cost_next values cost leftField.val leftInside
          have rightNext := prefix_cost_next values cost rightField.val rightInside
          rw [← leftActual] at leftNext
          rw [← rightActual] at rightNext
          have fields : leftField.val = rightField.val := by
            by_cases earlier : leftField.val < rightField.val
            · have monotone := prefix_cost_mono values cost
                (first := leftField.val+1) (next := rightField.val) (by omega)
              omega
            · by_cases later : rightField.val < leftField.val
              · have monotone := prefix_cost_mono values cost
                  (first := rightField.val+1) (next := leftField.val) (by omega)
                omega
              · omega
          have sameField : leftField = rightField := UScalar.eq_of_val_eq fields
          subst rightField
          have sameRequired : leftRequired = rightRequired := leftActual.trans rightActual.symm
          have sameRemaining : leftRemaining = rightRemaining := UScalar.eq_of_val_eq (by omega)
          simp only [sameRequired, sameRemaining]

/-- The actual return is exactly the unique canonical spending outcome, including refusal payloads. -/
theorem charge_literal_entries_iff (terms : Slice telescope.substitution.Term) (allowance : Usize)
    (checked : core.result.Result Usize telescope.substitution.ExpansionError) :
    quiver_charging.charge_literal_entries terms allowance = ok checked ↔
      Model.Spending terms.val Model.literalCost allowance terms.val.length checked := by
  obtain ⟨actual, returned, spent⟩ := charge_literal_entries_total terms allowance
  constructor
  · intro supplied
    have same : actual = checked := Result.ok.inj (returned.symm.trans supplied)
    exact same ▸ spent
  · intro specified
    have same := spending_unique terms.val Model.literalCost allowance actual checked spent specified
    exact same ▸ returned

/-- Normal success holds exactly when the complete Nat cost fits the machine allowance. -/
theorem charge_literal_entries_success_iff (terms : Slice telescope.substitution.Term) (allowance : Usize) :
    (∃ remaining, quiver_charging.charge_literal_entries terms allowance = ok (.Ok remaining)) ↔
      Model.prefixCost terms.val Model.literalCost terms.val.length ≤ allowance.val := by
  obtain ⟨checked, returned, spent⟩ := charge_literal_entries_total terms allowance
  let values : alloc.vec.Vec telescope.substitution.Term := ⟨terms.val, terms.property⟩
  have fitting := spending_success values Model.literalCost allowance checked spent
  constructor
  · rintro ⟨remaining, run⟩
    have same : checked = .Ok remaining := Result.ok.inj (returned.symm.trans run)
    exact fitting.mp ⟨remaining, same⟩
  · intro enough
    obtain ⟨remaining, same⟩ := fitting.mpr enough
    exact ⟨remaining, same ▸ returned⟩

/-- Every actual successful return conserves the allowance and has the exact residual value. -/
theorem charge_literal_entries_remaining (terms : Slice telescope.substitution.Term)
    (allowance remaining : Usize)
    (returned : quiver_charging.charge_literal_entries terms allowance = ok (.Ok remaining)) :
    Model.prefixCost terms.val Model.literalCost terms.val.length + remaining.val = allowance.val ∧
    remaining.val = allowance.val - Model.prefixCost terms.val Model.literalCost terms.val.length := by
  have spent := (charge_literal_entries_iff terms allowance (.Ok remaining)).mp returned
  change Model.prefixCost terms.val Model.literalCost terms.val.length + remaining.val = allowance.val at spent
  exact ⟨spent, by omega⟩

/-- The returned field is the least over-budget prefix; required and remaining stay exact. -/
theorem charge_literal_entries_first_failure (terms : Slice telescope.substitution.Term)
    (allowance field required remaining : Usize)
    (returned : quiver_charging.charge_literal_entries terms allowance =
      ok (.Err (.Entries field required remaining))) :
    ∃ inside : field.val < terms.val.length,
      Model.prefixCost terms.val Model.literalCost field.val + remaining.val = allowance.val ∧
      required = Model.literalCost terms.val[field.val] ∧ remaining.val < required.val ∧
      allowance.val < Model.prefixCost terms.val Model.literalCost (field.val+1) ∧
      ∀ position, position ≤ field.val →
        Model.prefixCost terms.val Model.literalCost position ≤ allowance.val := by
  have spent := (charge_literal_entries_iff terms allowance (.Err (.Entries field required remaining))).mp returned
  obtain ⟨inside, _, accounted, actual, short⟩ := spent
  refine ⟨inside, accounted, actual, short, ?_, ?_⟩
  · have nextCost := prefix_cost_next terms.val Model.literalCost field.val inside
    rw [← actual] at nextCost
    omega
  · intro position earlier
    have monotone := prefix_cost_mono terms.val Model.literalCost earlier
    omega

/-- The public extraction root invokes the same native-private helper without changing its result. -/
theorem charge_telescope_literal_entries_eq (terms : Slice telescope.substitution.Term) (allowance : Usize) :
    charge_telescope_literal_entries terms allowance =
      quiver_charging.charge_literal_entries terms allowance := rfl

/-- The actual caller root returns the same complete checked outcome and spending evidence. -/
theorem charge_telescope_literal_entries_total (terms : Slice telescope.substitution.Term) (allowance : Usize) :
    ∃ checked, charge_telescope_literal_entries terms allowance = ok checked ∧
      Model.Spending terms.val Model.literalCost allowance terms.val.length checked := by
  rw [charge_telescope_literal_entries_eq]
  exact charge_literal_entries_total terms allowance

end Minerva.Verification.VavTelescopeCharging

/-- info: 'Minerva.Verification.VavTelescopeCharging.charge_literal_entries_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.charge_literal_entries_total

/-- info: 'Minerva.Verification.VavTelescopeCharging.charge_literal_entries_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.charge_literal_entries_iff

/-- info: 'Minerva.Verification.VavTelescopeCharging.charge_literal_entries_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.charge_literal_entries_success_iff

/-- info: 'Minerva.Verification.VavTelescopeCharging.charge_literal_entries_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.charge_literal_entries_remaining

/-- info: 'Minerva.Verification.VavTelescopeCharging.charge_literal_entries_first_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.charge_literal_entries_first_failure

/-- info: 'Minerva.Verification.VavTelescopeCharging.charge_telescope_literal_entries_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.charge_telescope_literal_entries_eq

/-- info: 'Minerva.Verification.VavTelescopeCharging.charge_telescope_literal_entries_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCharging.charge_telescope_literal_entries_total

/-- info: 'vav_core.quiver_charging.charge_literal_entries_loop.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.quiver_charging.charge_literal_entries_loop.body

/-- info: 'vav_core.quiver_charging.charge_literal_entries_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.quiver_charging.charge_literal_entries_loop

/-- info: 'vav_core.quiver_charging.charge_literal_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.quiver_charging.charge_literal_entries

/-- info: 'vav_core.charge_telescope_literal_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.charge_telescope_literal_entries
