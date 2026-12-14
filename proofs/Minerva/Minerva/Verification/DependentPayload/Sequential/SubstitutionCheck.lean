import Minerva.Verification.DependentPayload.Sequential.SubstitutionModel

/-! Replacement validation terminates, preserves its allowance, and establishes scope. -/

namespace DependentPayload.Sequential.Substitution

open Aeneas Aeneas.Std Result ControlFlow WP dependent_sequential

theorem guard_bounded (g : vav_core.core.Term) (captures depth remaining : Usize) :
    (Dispatcher.guardModel g captures depth remaining).2.val ≤ remaining.val := by
  induction g generalizing depth remaining with
  | Literal | Parameter =>
      rw [Dispatcher.guardModel]
      by_cases hd : depth.val = 0
      · simp [Dispatcher.enterModel, hd, Dispatcher.andThen]
      · by_cases hr : remaining.val = 0
        · simp [Dispatcher.enterModel, hd, hr, Dispatcher.andThen]
        · simp only [Dispatcher.enterModel, hd, hr, ↓reduceIte, Dispatcher.andThen]
          try split
          all_goals simp only [Dispatcher.next_val]; omega
  | Choose c y n ihc ihy ihn =>
      rw [Dispatcher.guardModel]
      by_cases hd : depth.val = 0
      · simp [Dispatcher.enterModel, hd, Dispatcher.andThen]
      · by_cases hr : remaining.val = 0
        · simp [Dispatcher.enterModel, hd, hr, Dispatcher.andThen]
        · simp only [Dispatcher.enterModel, hd, hr, ↓reduceIte, Dispatcher.andThen]
          rcases hc : Dispatcher.guardModel c captures (Dispatcher.next depth) (Dispatcher.next remaining) with ⟨rc, sc⟩
          rcases hy : Dispatcher.guardModel y captures (Dispatcher.next depth) sc with ⟨ry, sy⟩
          rcases hn : Dispatcher.guardModel n captures (Dispatcher.next depth) sy with ⟨rn, sn⟩
          have bc := ihc (Dispatcher.next depth) (Dispatcher.next remaining)
          have by' := ihy (Dispatcher.next depth) sc
          have bn := ihn (Dispatcher.next depth) sy
          simp only [hc, hy, hn, Dispatcher.next_val] at bc by' bn
          cases rc <;> cases ry <;> simp only [hy, hn] <;> omega

theorem check_total (replacements : Slice vav_core.core.Term) (captures remaining : Usize) :
    ∃ r after, substitution.check_replacements replacements captures remaining = ok (r, after) ∧
      after.val ≤ remaining.val ∧
      (r = .Ok () → ∀ g ∈ replacements.val, Vav.targetScoped (captures.val + 1) g) := by
  have spec : substitution.check_replacements replacements captures remaining ⦃ fun result =>
      result.2.val ≤ remaining.val ∧
        (result.1 = .Ok () → ∀ g ∈ replacements.val, Vav.targetScoped (captures.val + 1) g) ⦄ := by
    unfold substitution.check_replacements substitution.check_replacements_loop
    apply loop.spec_decr_nat
      (inv := fun (work, index) => work.val ≤ remaining.val ∧ index.val ≤ replacements.val.length ∧
        ∀ j (hj : j < replacements.val.length), j < index.val →
          Vav.targetScoped (captures.val + 1) replacements.val[j])
      (measure := fun (_, index) => replacements.val.length - index.val)
    · rintro ⟨work, index⟩ ⟨budget, hi, prior⟩
      unfold substitution.check_replacements_loop.body
      by_cases hlt : index.val < replacements.val.length
      · have hn : index < Slice.len replacements := by simpa using hlt
        obtain ⟨g, fetched, value⟩ := spec_imp_exists (Slice.index_usize_spec replacements index hlt)
        simp only [if_pos hn, fetched, bind_tc_ok, dispatcher.guard, Dispatcher.guard_exact]
        subst g
        rcases checked : Dispatcher.guardModel replacements.val[index.val] captures 32#usize work with ⟨r, after⟩
        have bound := guard_bounded replacements.val[index.val] captures 32#usize work
        rw [checked] at bound
        change after.val ≤ work.val at bound
        cases r with
        | Err e =>
            change (ok (done (.Err (.Replacement index e), after)) :
              Result (ControlFlow (Usize × Usize) (Build Unit))) ⦃ _ ⦄
            simp only [spec_ok, reduceCtorEq, false_implies, and_true]
            omega
        | Ok u =>
            cases u
            change (do let next ← index + 1#usize; ok (cont (after, next)) :
              Result (ControlFlow (Usize × Usize) (Build Unit))) ⦃ _ ⦄
            have valid := Dispatcher.guard_scoped _ captures 32#usize work after checked
            obtain ⟨next, advanced, nextval⟩ := spec_imp_exists
              (Usize.add_spec (x := index) (y := 1#usize) (by have := replacements.property; scalar_tac))
            rw [advanced, bind_tc_ok]
            simp only [spec_ok]
            have nv : next.val = index.val + 1 := by simpa using nextval
            refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
            intro j hj before
            by_cases old : j < index.val
            · exact prior j hj old
            · have same : j = index.val := by omega
              subst j
              exact valid
      · have hn : ¬ index < Slice.len replacements := by simpa using hlt
        simp only [if_neg hn, spec_ok]
        refine ⟨budget, ?_⟩
        intro _ g member
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp member
        exact prior j hj (by omega)
    · exact ⟨Nat.le_refl _, by simp, by simp⟩
  obtain ⟨⟨r, after⟩, equation, post⟩ := spec_imp_exists spec
  exact ⟨r, after, equation, post⟩

end DependentPayload.Sequential.Substitution

/-- info: 'DependentPayload.Sequential.Substitution.guard_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.guard_bounded
/-- info: 'DependentPayload.Sequential.Substitution.check_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.check_total
