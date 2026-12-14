import Minerva.Transition.WeightedFiniteDerivation

set_option autoImplicit false

namespace Minerva.Transition.WeightedFiniteDerivation.Examples

/-- A zero-cost self-loop, with no leaf. -/
def loop : System Unit where
  Rule _ := Unit
  choices _ := [()]
  arity _ := 1
  target _ _ := ()
  weight _ _ := 0
  localCost _ := 0

theorem loop_has_no_tree (q : Unit) : ¬ Nonempty (Tree loop q) := by
  rintro ⟨t⟩
  induction t with
  | step r _ _ ih => exact ih ⟨0, Nat.zero_lt_succ 0⟩

theorem loop_spurious_fixed_point :
    update loop (fun _ => 0) = (fun _ => 0) ∧ optimum loop () = ⊤ := by
  exact ⟨by funext q; cases q; decide, (optimum_eq_top_iff loop ()).2 (loop_has_no_tree ())⟩

private def loopIndex : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv q := by cases q; rfl
  right_inv i := Fin.eq_of_val_eq (Nat.lt_one_iff.mp i.isLt).symm

-- The finite value satisfies the fixed-point equation and fails rank descent.
#guard !(check loop loopIndex (⟨#v[0], #v[0], #v[0]⟩ : Packet 1))

/-- Controls 0,1,2 stand for q,b,c. The mandatory edge q→b accompanies a
local requirement 10. Control b can stop for 9 or continue to c for zero. -/
def masked : System (Fin 3) where
  Rule _ := Bool
  choices q := if q = 0 then [true] else if q = 1 then [false, true] else [false]
  arity r := if r then 1 else 0
  target {q} _ _ := if q = 0 then 1 else 2
  weight _ _ := 0
  localCost {q} r := if q = 0 then 10 else if q = 1 ∧ r = false then 9 else 0

theorem masked_values : optimum masked 0 = 10 ∧ optimum masked 1 = 0 ∧ optimum masked 2 = 0 := by
  simp only [← computed_eq masked (Equiv.refl (Fin 3))]
  decide

theorem masked_first_rounds :
    firstFinal masked 0 = 2 ∧ firstFinal masked 1 = 2 ∧ firstFinal masked 2 = 1 := by
  have first {q : Fin 3} {n : Nat} (hv : layer masked n q = optimum masked q)
      (hf : optimum masked q ≠ ⊤) (prev : ∀ k < n, layer masked k q ≠ optimum masked q) :
      firstFinal masked q = n := by
    apply le_antisymm (firstFinal_min masked hf hv)
    by_contra! lt
    exact prev _ lt (firstFinal_spec masked hf)
  obtain ⟨hq, hb, hc⟩ := masked_values
  refine ⟨first (hq ▸ ?_) (hq ▸ ?_) ?_, first (hb ▸ ?_) (hb ▸ ?_) ?_,
    first (hc ▸ ?_) (hc ▸ ?_) ?_⟩ <;> try decide
  · intro k hk; rw [hq]; rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide
  · intro k hk; rw [hb]; rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide
  · intro k hk
    rw [hc]
    obtain rfl : k = 0 := by omega
    decide

theorem masked_no_iteration_rank :
    ¬ ∃ c : Certificate masked (optimum masked), c.rank = firstFinal masked := by
  obtain ⟨hq, _, _⟩ := masked_values
  obtain ⟨tq, tb, _⟩ := masked_first_rounds
  rintro ⟨c, e⟩
  have hf : optimum masked 0 ≠ ⊤ := by rw [hq]; decide
  have sel : c.select 0 hf = true := List.mem_singleton.mp (c.listed 0 hf)
  have i : Fin (masked.arity (c.select 0 hf)) := ⟨0, by rw [sel]; decide⟩
  have bad := c.decrease 0 hf i
  change c.rank 1 < c.rank 0 at bad
  rw [e, tb, tq] at bad
  omega

/-- On the masked example the full producer returns the two optimal continuations
and the terminal rule. Both the compressed ranks and their concrete indices are checked. -/
theorem masked_packet :
    let index := Equiv.refl (Fin 3)
    let p := produce masked index
    p.values.toList = [10, 0, 0] ∧ p.ranks.toList = [2, 1, 0] ∧
      p.choices.toList = [0, 1, 0] ∧ check masked index p = true := by
  decide +kernel

/-- The first-final stamps alone fail the independent packet checker. -/
theorem masked_bad_packet :
    let index := Equiv.refl (Fin 3)
    let p : Packet 3 := ⟨#v[10, 0, 0], #v[2, 2, 1], #v[0, 1, 0]⟩
    check masked index p = false := by decide

/-- Two tagged positions can demand the same child with different increments. -/
def repeatedTarget : System Bool where
  Rule _ := Unit
  choices _ := [()]
  arity {q} _ := if q then 2 else 0
  target _ _ := false
  weight _ i := if i.val = 0 then 2 else 6
  localCost {q} _ := if q then 1 else 3

theorem repeatedTarget_costs : layer repeatedTarget 1 true = ⊤ ∧
    layer repeatedTarget 1 false = 3 ∧ layer repeatedTarget 2 true = 9 := by decide

private def sharedSelf (n : Nat) : System (Fin (n + 1)) where
  Rule _ := Bool
  choices q := if q = 0 then [true, false] else []
  arity flag := if flag then 2 else 0
  target {q} _ _ := q
  weight _ _ := 0
  localCost flag := if flag then 0 else 4

-- Two self-premises share each preceding layer. The finite leaf costs four.
#guard
  let values := computed (sharedSelf 29) (Equiv.refl (Fin 30))
  values 0 == (4 : Value) && values 29 == ⊤

#guard
  let row := table (sharedSelf 0) (Equiv.refl (Fin 1)) 100000
  row[0].value == (4 : Value) && row[0].first == 1

end Minerva.Transition.WeightedFiniteDerivation.Examples

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Examples.loop_has_no_tree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Examples.loop_has_no_tree

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Examples.loop_spurious_fixed_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Examples.loop_spurious_fixed_point

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Examples.masked_bad_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Examples.masked_bad_packet

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Examples.masked_first_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Examples.masked_first_rounds

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Examples.masked_no_iteration_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Examples.masked_no_iteration_rank

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Examples.masked_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Examples.masked_packet

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Examples.masked_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Examples.masked_values

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Examples.repeatedTarget_costs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Examples.repeatedTarget_costs
