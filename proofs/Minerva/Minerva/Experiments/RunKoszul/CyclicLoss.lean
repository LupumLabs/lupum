import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Minerva.Experiments.RunKoszul.MinimalLoss
import Minerva.Experiments.RunKoszul.LossResidues

/-!
# Translation weights at a globally minimal lost square

Actual prefix states in a translation action are sums of named weights.
Removing any nonempty subset of the extreme names of a globally minimal
lost square can neither preserve its state nor reach its hidden-shifted state.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

open scoped BigOperators

universe u v

variable {State : Type u} {Event : Type v}

/-- Every transition acts by adding the weight of its occurrence. -/
def ActsByTranslations [Add State] (A : Automaton State Event) (weight : Event → State) : Prop :=
  ∀ state event, A.step state event = some (state + weight event)

theorem execute_of_translations [AddMonoid State]
    {A : Automaton State Event} {weight : Event → State}
    (translation : ActsByTranslations A weight) (state : State) (word : List Event) :
    A.execute state word = some (state + (word.map weight).sum) := by
  induction word generalizing state with
  | nil => simp [Automaton.execute]
  | cons event rest ih =>
    rw [Automaton.execute, translation]
    simp [ih, add_assoc]

theorem target_eq_add_of_snoc [Add State] {A : Automaton State Event}
    {source : State} {weight : Event → State} {base raised : RunClass A source} {event : Event}
    (translation : ActsByTranslations A weight) (ending : Snoc base event raised) :
    raised.target = base.target + weight event :=
  Option.some.inj (ending.target.symm.trans (translation base.target event))

variable [DecidableEq Event]

/-- A named prefix with distinct occurrences has the sum of their weights as
its displacement, independently of the chosen representative. -/
theorem target_eq_sum_of_translations [AddCommMonoid State] {A : Automaton State Event}
    {source : State} {weight : Event → State} {head : RunClass A source}
    (translation : ActsByTranslations A weight) (distinct : Distinct head) :
    head.target = source + ∑ x ∈ occurrences head, weight x := by
  obtain ⟨run, rfl⟩ := Quotient.exists_rep head
  have target := Option.some.inj
    (run.executed.symm.trans (execute_of_translations translation source run.word))
  change run.target = source + ∑ x ∈ run.word.toFinset, weight x
  rw [List.sum_toFinset weight (distinct run rfl)]
  exact target

/-- Weight zero is the identity transition at every base. -/
theorem safe_of_zero_translation [AddMonoid State] {A : Automaton State Event}
    {source : State} {weight : Event → State} {total residual : RunClass A source} {hidden : Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total) (zero : weight hidden = 0) :
    Safe total residual hidden := by
  classical
  apply safe_of_hidden_identity inverse distinct ending
  intro base next actual
  have stays : A.step base.target hidden = some base.target := by
    rw [translation, zero, add_zero]
  exact Option.some.inj (actual.symm.trans stays)

/-- A nonempty deletion of extreme names at a globally minimal loss cannot
have weight zero or the negative of the hidden occurrence's weight. -/
theorem MinimalLostContext.deletion_weight_avoids [AddCommGroup State]
    {A : Automaton State Event} {source : State} {weight : Event → State}
    {total residual raised : RunClass A source} {hidden a b : Event} {K S : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (loss : MinimalLostContext total residual hidden K a b raised)
    (selected : S ⊆ contextExtremes total residual hidden K a b) (nonempty : S.Nonempty) :
    (∑ x ∈ S, weight x) ≠ 0 ∧ (∑ x ∈ S, weight x) ≠ -weight hidden := by
  classical
  have included : S ⊆ K := fun _ member => (mem_contextExtremes.mp (selected member)).1
  obtain ⟨x, member⟩ := nonempty
  have proper : K \ S ⊂ K := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset, fun same => (Finset.mem_sdiff.mp (same.symm ▸ included member)).2 member⟩
  obtain ⟨smallerRaised, smaller⟩ := loss.feasible_sdiff_extremes inverse distinct ending selected
  obtain ⟨base, before, baseNames, raise⟩ := loss.context.base_ending inverse distinct ending
  obtain ⟨smallerBase, smallerBefore, smallerNames, smallerRaise⟩ :=
    smaller.base_ending inverse distinct ending
  have residualDistinct := distinct_of_snoc distinct ending
  have baseSum := target_eq_sum_of_translations translation (before.distinct residualDistinct)
  have smallerSum :=
    target_eq_sum_of_translations translation (smallerBefore.distinct residualDistinct)
  rw [baseNames] at baseSum
  rw [smallerNames] at smallerSum
  have split :
      (∑ x ∈ K \ S, weight x) + (∑ x ∈ S, weight x) = ∑ x ∈ K, weight x :=
    Finset.sum_sdiff included
  constructor
  · intro zero
    have same : smallerBase.target = base.target := by
      rw [smallerSum, baseSum, ← split, zero, add_zero]
    have preserved := loss.minimal proper smaller
    rw [target_eq_add_of_snoc translation smallerRaise, same,
      ← target_eq_add_of_snoc translation raise] at preserved
    exact loss.lost preserved
  · intro negative
    have same : smallerBase.target = raised.target := by
      rw [smallerSum, target_eq_add_of_snoc translation raise, baseSum, ← split, negative]
      simp [add_assoc]
    have declaration := smaller.square.declared_at inverse residualDistinct smallerBefore smallerNames
    exact loss.lost (same ▸ declaration)

section SixStates

variable {A : Automaton (ZMod 6) Event} {source : ZMod 6} {weight : Event → ZMod 6}

/-- The extreme generators of a globally minimal loss obey the cap for the
hidden translation. -/
theorem MinimalLostContext.extremes_card_le_cap
    {total residual raised : RunClass A source} {hidden a b : Event} {K : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (loss : MinimalLostContext total residual hidden K a b raised) :
    (contextExtremes total residual hidden K a b).card ≤ LossResidues.cap (weight hidden) := by
  classical
  have nonzero : weight hidden ≠ 0 := by
    intro zero
    exact (not_safe_of_lost_declaration inverse distinct ending loss.context loss.lost)
      (safe_of_zero_translation translation inverse distinct ending zero)
  exact LossResidues.card_le_cap (weight hidden) nonzero
    (contextExtremes total residual hidden K a b) weight
    (fun _ selected nonempty =>
      loss.deletion_weight_avoids translation inverse distinct ending selected nonempty)

/-- Unsafety gives a globally minimal losing pair and an actual base and raised
prefix, with a generating seed and their translation states. -/
theorem exists_bounded_cyclic_loss {total residual : RunClass A source} {hidden : Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (failed : ¬ Safe total residual hidden) :
    ∃ K a b base raised,
      MinimalLostContext total residual hidden K a b raised ∧
      ContextClosure total residual hidden a b (contextExtremes total residual hidden K a b) K ∧
      (contextExtremes total residual hidden K a b).card ≤ LossResidues.cap (weight hidden) ∧
      Prefix residual base ∧ occurrences base = K ∧ Snoc base hidden raised ∧
      base.target = source + (∑ x ∈ K, weight x) ∧
      raised.target = base.target + weight hidden ∧
      A.declared base.target a b := by
  classical
  obtain ⟨K, a, b, raised, loss⟩ := exists_minimal_lost_context inverse distinct ending failed
  obtain ⟨base, before, names, raise⟩ := loss.context.base_ending inverse distinct ending
  have residualDistinct := distinct_of_snoc distinct ending
  have baseSum := target_eq_sum_of_translations translation (before.distinct residualDistinct)
  rw [names] at baseSum
  exact ⟨K, a, b, base, raised, loss, loss.extremes_close inverse distinct ending,
    loss.extremes_card_le_cap translation inverse distinct ending, before, names, raise, baseSum,
    target_eq_add_of_snoc translation raise,
    loss.context.square.declared_at inverse residualDistinct before names⟩

/-- A bounded search need only find some pair and seed with an actual lost
closure. The existence bound ranges over pairs in the whole history. -/
theorem not_safe_iff_bounded_cyclic_loss {total residual : RunClass A source} {hidden : Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total) :
    ¬ Safe total residual hidden ↔
      ∃ K a b raised S, SquareContext total residual hidden K a b raised ∧
        ¬ A.declared raised.target a b ∧ ContextClosure total residual hidden a b S K ∧
        S.card ≤ LossResidues.cap (weight hidden) := by
  classical
  constructor
  · intro failed
    obtain ⟨K, a, b, _, raised, loss, closure, small, _⟩ :=
      exists_bounded_cyclic_loss translation inverse distinct ending failed
    exact ⟨K, a, b, raised, contextExtremes total residual hidden K a b, loss.context,
      loss.lost, closure, small⟩
  · rintro ⟨K, a, b, raised, _, context, lost, _⟩
    exact not_safe_of_lost_declaration inverse distinct ending context lost

end SixStates

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.execute_of_translations' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.execute_of_translations

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.target_eq_add_of_snoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.target_eq_add_of_snoc

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.target_eq_sum_of_translations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.target_eq_sum_of_translations

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_zero_translation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_zero_translation

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.deletion_weight_avoids' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.deletion_weight_avoids

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.extremes_card_le_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.extremes_card_le_cap

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_bounded_cyclic_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_bounded_cyclic_loss

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_iff_bounded_cyclic_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_iff_bounded_cyclic_loss
