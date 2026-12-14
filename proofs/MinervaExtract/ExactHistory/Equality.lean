import ExactHistory.Validation

/-! Generated bounded scans decide full fact-set equality. -/

namespace ExactHistory

open Aeneas Aeneas.Std Result ControlFlow WP
open exact_history

def containsModel : List Fact → Fact → ℕ → Bool → Except CompareError (Bool × ℕ)
  | [], _, remaining, found => .ok (found, remaining)
  | f :: rest, needle, remaining, found =>
      if remaining = 0 then .error .WorkBudget
      else containsModel rest needle (remaining - 1) (found || decide (f = needle))

def subsetModel : List Fact → List Fact → ℕ → Bool → Except CompareError (Bool × ℕ)
  | [], _, remaining, included => .ok (included, remaining)
  | f :: rest, right, remaining, included =>
      if remaining = 0 then .error .WorkBudget
      else match containsModel right f (remaining - 1) false with
        | .error e => .error e
        | .ok (found, budget) => subsetModel rest right budget (included && found)

theorem contains (facts : Slice Fact) (needle : Fact) (remaining : Std.Usize) :
    ∃ r, Checked.contains facts needle remaining = ok r ∧
      erase (fun p => (p.1, p.2.val)) r = containsModel facts.val needle remaining.val false := by
  let target := containsModel facts.val needle remaining.val false
  let inv := fun p : Std.Usize × Bool × Std.Usize => p.2.2.val ≤ facts.val.length ∧
    containsModel (facts.val.drop p.2.2.val) needle p.1.val p.2.1 = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => facts.val.length - p.2.2.val)
  · rintro ⟨remaining, found, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [Checked.contains_loop.body]
    by_cases hlt : i.val < facts.val.length
    · have hi' : i < Slice.len facts := by simpa using hlt
      simp only [hi', ite_true]
      rw [List.drop_eq_getElem_cons hlt, containsModel] at hm
      by_cases hz : remaining = 0#usize
      · simp only [hz, ite_true, spec_ok]
        simpa [hz, erase] using hm
      · have hz' : remaining.val ≠ 0 := by simpa using hz
        simp only [hz, ite_false]
        simp only [hz', ite_false] at hm
        obtain ⟨rem, hrem, hv⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have hv' : rem.val = remaining.val - 1 := by simpa using hv.1
        rw [hrem]
        simp only [bind_tc_ok, slice_index facts i hlt, fact_eq]
        obtain ⟨next, hnext, hn⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := i) (y := 1#usize)
            (by have := Slice.length_ineq facts; scalar_tac))
        have hn' : next.val = i.val + 1 := by simpa using hn
        rw [hnext]
        simp only [bind_tc_ok, spec_ok]
        dsimp! only [inv]
        exact ⟨⟨by omega, by simpa only [hn', hv'] using hm⟩, by omega⟩
    · have hi' : ¬i < Slice.len facts := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have he : i.val = facts.val.length := by omega
      simpa only [he, List.drop_length, containsModel, erase] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem subset (left right : Slice Fact) (remaining : Std.Usize) :
    ∃ r, Checked.subset left right remaining = ok r ∧
      erase (fun p => (p.1, p.2.val)) r = subsetModel left.val right.val remaining.val true := by
  let target := subsetModel left.val right.val remaining.val true
  let inv := fun p : Std.Usize × Bool × Std.Usize => p.2.2.val ≤ left.val.length ∧
    subsetModel (left.val.drop p.2.2.val) right.val p.1.val p.2.1 = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => left.val.length - p.2.2.val)
  · rintro ⟨remaining, included, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [Checked.subset_loop.body]
    by_cases hlt : i.val < left.val.length
    · have hi' : i < Slice.len left := by simpa using hlt
      simp only [hi', ite_true]
      rw [List.drop_eq_getElem_cons hlt, subsetModel] at hm
      by_cases hz : remaining = 0#usize
      · simp only [hz, ite_true, spec_ok]
        simpa [hz, erase] using hm
      · have hz' : remaining.val ≠ 0 := by simpa using hz
        simp only [hz, ite_false]
        simp only [hz', ite_false] at hm
        obtain ⟨rem, hrem, hv⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have hv' : rem.val = remaining.val - 1 := by simpa using hv.1
        obtain ⟨r, hr, hp⟩ := contains right left.val[i.val] rem
        rw [hrem]
        simp only [bind_tc_ok, slice_index left i hlt]
        erw [hr]
        simp only [bind_tc_ok]
        have hp' : erase (fun p => (p.1, p.2.val)) r =
            containsModel right.val left.val[i.val] (remaining.val - 1) false := by
          simpa only [hv'] using hp
        erw [← hp'] at hm
        cases r with
        | Err e =>
            simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, spec_ok, erase] using hm
        | Ok pair =>
            rcases pair with ⟨found, rest⟩
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
            dsimp!
            obtain ⟨next, hnext, hn⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := i) (y := 1#usize)
                (by have := Slice.length_ineq left; scalar_tac))
            have hn' : next.val = i.val + 1 := by simpa using hn
            rw [hnext]
            simp only [bind_tc_ok, spec_ok]
            dsimp! only [inv]
            exact ⟨⟨by omega, by simpa only [hn', erase] using hm⟩, by omega⟩
    · have hi' : ¬i < Slice.len left := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have he : i.val = left.val.length := by omega
      simpa only [he, List.drop_length, subsetModel, erase] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem contains_model (facts : List Fact) (needle : Fact) (remaining : ℕ) (found : Bool) :
    containsModel facts needle remaining found =
      if facts.length ≤ remaining then
        .ok (found || decide (needle ∈ facts), remaining - facts.length)
      else .error .WorkBudget := by
  induction facts generalizing remaining found with
  | nil => simp [containsModel]
  | cons f rest ih =>
      by_cases hz : remaining = 0
      · simp [hz, containsModel]
      · have hlen : rest.length + 1 ≤ remaining ↔ rest.length ≤ remaining - 1 := by omega
        have hsub : remaining - 1 - rest.length = remaining - (rest.length + 1) := by omega
        simp only [containsModel, hz, ite_false, ih, List.length_cons, hlen]
        split <;> simp [List.mem_cons, Bool.or_assoc, eq_comm, hsub]

theorem subset_model (left right : List Fact) (remaining : ℕ) (included : Bool) :
    subsetModel left right remaining included =
      if left.length * (right.length + 1) ≤ remaining then
        .ok (included && decide (left.toFinset ⊆ right.toFinset),
          remaining - left.length * (right.length + 1))
      else .error .WorkBudget := by
  induction left generalizing remaining included with
  | nil => simp [subsetModel]
  | cons f rest ih =>
      by_cases hz : remaining = 0
      · simp [hz, subsetModel]
      · simp only [subsetModel, hz, ite_false, contains_model, Bool.false_or]
        by_cases hc : right.length ≤ remaining - 1
        · simp only [hc, ite_true, ih]
          have hlen : (rest.length + 1) * (right.length + 1) ≤ remaining ↔
              rest.length * (right.length + 1) ≤ remaining - 1 - right.length := by
            rw [Nat.add_mul]; omega
          have hsub : remaining - 1 - right.length - rest.length * (right.length + 1) =
              remaining - (rest.length + 1) * (right.length + 1) := by
            rw [Nat.add_mul]; omega
          simp only [List.length_cons, hlen]
          split <;> simp [Finset.insert_subset_iff, Bool.and_assoc, hsub]
        · have hlen : ¬(rest.length + 1) * (right.length + 1) ≤ remaining := by
            rw [Nat.add_mul]; omega
          simp [hc, hlen]

def equalityModel (left right : List Fact) (remaining : ℕ) : Except CompareError (Bool × ℕ) :=
  match subsetModel left right remaining true with
  | .error e => .error e
  | .ok (forward, rest) =>
      match subsetModel right left rest true with
      | .error e => .error e
      | .ok (backward, rest) => .ok (forward && backward, rest)

theorem equal_facts (left right : Checked) (remaining : Std.Usize) :
    ∃ r, Checked.equal_facts left right remaining = ok r ∧
      erase (fun p => (p.1, p.2.val)) r = equalityModel left.facts.val right.facts.val remaining.val := by
  obtain ⟨r, hr, hp⟩ := subset left.facts right.facts remaining
  rw [Checked.equal_facts, hr]
  simp only [bind_tc_ok]
  unfold equalityModel
  rw [← hp]
  cases r with
  | Err e => exact ⟨.Err e, rfl, rfl⟩
  | Ok pair =>
      rcases pair with ⟨forward, rest⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, erase]
      dsimp! only
      obtain ⟨r, hr, hp⟩ := subset right.facts left.facts rest
      rw [hr]
      simp only [bind_tc_ok]
      rw [← hp]
      cases r with
      | Err e => exact ⟨.Err e, rfl, rfl⟩
      | Ok pair =>
          rcases pair with ⟨backward, rest⟩
          cases forward <;> exact ⟨.Ok (_, rest), rfl, rfl⟩

def comparisonWork (left right : List Fact) : ℕ :=
  left.length * (right.length + 1) + right.length * (left.length + 1)

theorem comparison_work (left right : List Fact) :
    comparisonWork left right = left.length + right.length + 2 * left.length * right.length := by
  unfold comparisonWork
  ring

theorem equality_model (left right : List Fact) (remaining : ℕ) :
    equalityModel left right remaining =
      if comparisonWork left right ≤ remaining then
        .ok (decide (left.toFinset = right.toFinset), remaining - comparisonWork left right)
      else .error .WorkBudget := by
  have same : (decide (left.toFinset ⊆ right.toFinset) &&
      decide (right.toFinset ⊆ left.toFinset)) = decide (left.toFinset = right.toFinset) := by
    by_cases h : left.toFinset = right.toFinset
    · simp [h]
    · by_cases hl : left.toFinset ⊆ right.toFinset
      · have hr : ¬right.toFinset ⊆ left.toFinset := fun hr => h (Finset.Subset.antisymm hl hr)
        simp [h, hl, hr]
      · simp [h, hl]
  simp only [equalityModel, subset_model, Bool.true_and]
  by_cases hl : left.length * (right.length + 1) ≤ remaining
  · simp only [hl, ite_true]
    by_cases hr : right.length * (left.length + 1) ≤ remaining - left.length * (right.length + 1)
    · have enough : comparisonWork left right ≤ remaining := by unfold comparisonWork; omega
      simp only [hr, ite_true, enough]
      simp only [same, comparisonWork, Nat.sub_sub]
    · have exhausted : ¬comparisonWork left right ≤ remaining := by unfold comparisonWork; omega
      simp [hr, exhausted]
  · have exhausted : ¬comparisonWork left right ≤ remaining := by unfold comparisonWork; omega
    simp [hl, exhausted]

theorem equal_facts_exact (left right : Checked) (remaining : Std.Usize) :
    ∃ r, Checked.equal_facts left right remaining = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.facts.val right.facts.val ≤ remaining.val then
          .ok (decide (left.facts.val.toFinset = right.facts.val.toFinset),
            remaining.val - comparisonWork left.facts.val right.facts.val)
        else .error .WorkBudget := by
  obtain ⟨r, hr, hp⟩ := equal_facts left right remaining
  exact ⟨r, hr, hp.trans (equality_model _ _ _)⟩

end ExactHistory

/-- info: 'ExactHistory.contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.contains

/-- info: 'ExactHistory.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.subset

/-- info: 'ExactHistory.contains_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.contains_model

/-- info: 'ExactHistory.subset_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.subset_model

/-- info: 'ExactHistory.equal_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.equal_facts

/-- info: 'ExactHistory.comparison_work' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExactHistory.comparison_work

/-- info: 'ExactHistory.equality_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.equality_model

/-- info: 'ExactHistory.equal_facts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.equal_facts_exact
