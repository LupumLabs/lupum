import Minerva.Experiments.RunKoszul.CyclicLoss

/-!
# Pair-top envelopes for prescribed lost squares

The pair-top cuts below a feasible reference form an intersection-closed
family with one-name extensions between comparable members. This structure
persists when the simultaneous hidden-face and pair-top tests have gaps.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

open scoped BigOperators

universe u v

section Cuts

variable {State : Type u} {Event : Type v} [DecidableEq Event]
variable {A : Automaton State Event} {source : State}

/-- Contexts below the reference whose extensions by the prescribed pair are
actual residual cuts. An actual hidden face is only required for feasibility. -/
def PairFaceEnvelope (residual : RunClass A source) (reference : Finset Event)
    (a b : Event) (K : Finset Event) : Prop :=
  K ⊆ reference ∧ IsCut residual (insert b (insert a K))

theorem FeasibleContext.pairFaceEnvelope {total residual : RunClass A source}
    {hidden a b : Event} {K reference : Finset Event}
    (feasible : FeasibleContext total residual hidden K a b) (included : K ⊆ reference) :
    PairFaceEnvelope residual reference a b K := by
  obtain ⟨_, context⟩ := feasible
  exact ⟨included, context.square.top⟩

variable [∀ state a b, Decidable (A.declared state a b)]

theorem PairFaceEnvelope.inter (inverse : InverseCube A source)
    {residual : RunClass A source} {reference H K : Finset Event} {a b : Event}
    (distinct : Distinct residual) (left : PairFaceEnvelope residual reference a b H)
    (right : PairFaceEnvelope residual reference a b K) :
    PairFaceEnvelope residual reference a b (H ∩ K) := by
  refine ⟨Finset.inter_subset_left.trans left.1, ?_⟩
  rw [Finset.insert_inter_distrib, Finset.insert_inter_distrib]
  exact cut_inter inverse distinct left.2 right.2

/-- Intersect the pair top with the corresponding reference faces. This
recovers the entire actual base square, even if the hidden face is absent. -/
theorem PairFaceEnvelope.actualSquare (inverse : InverseCube A source)
    {residual : RunClass A source} {reference K : Finset Event} {a b : Event}
    (distinct : Distinct residual) (referenceSquare : ActualSquare residual reference a b)
    (member : PairFaceEnvelope residual reference a b K) : ActualSquare residual K a b := by
  obtain ⟨included, top⟩ := member
  have base := cut_inter inverse distinct top referenceSquare.base
  rw [Finset.insert_inter_of_notMem referenceSquare.rightFresh,
    Finset.insert_inter_of_notMem referenceSquare.leftFresh, Finset.inter_eq_left.mpr included]
    at base
  have bNotLeft : b ∉ insert a reference := by
    simp [referenceSquare.distinct.symm, referenceSquare.rightFresh]
  have aNotRight : a ∉ insert b reference := by
    simp [referenceSquare.distinct, referenceSquare.leftFresh]
  have left := cut_inter inverse distinct top referenceSquare.left
  rw [Finset.insert_inter_of_notMem bNotLeft,
    Finset.inter_eq_left.mpr (Finset.insert_subset_insert a included)] at left
  have right := cut_inter inverse distinct top referenceSquare.right
  rw [Finset.insert_comm b a K, Finset.insert_inter_of_notMem aNotRight,
    Finset.inter_eq_left.mpr (Finset.insert_subset_insert b included)] at right
  exact ⟨referenceSquare.distinct, fun h => referenceSquare.leftFresh (included h),
    fun h => referenceSquare.rightFresh (included h), base, left, right, top⟩

/-- Within the reference, adding the hidden-face test to envelope membership
recovers precisely the simultaneous feasibility condition. -/
theorem PairFaceEnvelope.feasible_iff (inverse : InverseCube A source)
    {total residual : RunClass A source} {reference K : Finset Event} {hidden a b : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (referenceSquare : ActualSquare residual reference a b) (included : K ⊆ reference) :
    FeasibleContext total residual hidden K a b ↔
      PairFaceEnvelope residual reference a b K ∧ IsCut total (insert hidden K) := by
  constructor
  · intro feasible
    have member := feasible.pairFaceEnvelope included
    obtain ⟨_, context⟩ := feasible
    exact ⟨member, context.raisedNames ▸ context.raisedPrefix.isCut distinct⟩
  · rintro ⟨member, raised⟩
    obtain ⟨_, raisedPrefix, names⟩ := exists_prefix_of_cut raised
    exact ⟨_, ⟨member.actualSquare inverse (distinct_of_snoc distinct ending) referenceSquare,
      raisedPrefix, names⟩⟩

/-- The last step of a witnessed division between two pair tops adds a
contextual name, since both pair names already occur at the lower top. -/
theorem PairFaceEnvelope.exists_erase (inverse : InverseCube A source)
    {residual : RunClass A source} {reference H K : Finset Event} {a b : Event}
    (distinct : Distinct residual) (referenceSquare : ActualSquare residual reference a b)
    (lower : PairFaceEnvelope residual reference a b H)
    (upper : PairFaceEnvelope residual reference a b K) (proper : H ⊂ K) :
    ∃ x ∈ K, x ∉ H ∧ PairFaceEnvelope residual reference a b (K.erase x) := by
  have included := (Finset.ssubset_iff_subset_ne.mp proper).1
  have different : insert b (insert a K) ≠ insert b (insert a H) := by
    intro same
    obtain ⟨x, present, absent⟩ := Finset.exists_of_ssubset proper
    have notA : x ≠ a := fun equal => referenceSquare.leftFresh (upper.1 (equal ▸ present))
    have notB : x ≠ b := fun equal => referenceSquare.rightFresh (upper.1 (equal ▸ present))
    have inside : x ∈ insert b (insert a H) :=
      same ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem present)
    simp [notA, notB, absent] at inside
  have path := append_path_of_subset inverse distinct lower.2 upper.2
    (Finset.insert_subset_insert b (Finset.insert_subset_insert a included))
  obtain ⟨prior, before, x, step⟩ := path.cases_tail.resolve_left different
  have kept : insert b (insert a H) ⊆ prior := by
    clear step
    induction before with
    | refl => exact Finset.Subset.rfl
    | tail _ edge ih =>
      obtain ⟨event, append⟩ := edge
      exact ih.trans (append.added.symm ▸ Finset.subset_insert event _)
  have aNe : a ≠ x := fun same => step.fresh
    (same ▸ kept (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have bNe : b ≠ x := fun same => step.fresh (same ▸ kept (Finset.mem_insert_self _ _))
  have inTop : x ∈ insert b (insert a K) := step.added.symm ▸ Finset.mem_insert_self _ _
  have present : x ∈ K := by simpa [aNe.symm, bNe.symm] using inTop
  have absent : x ∉ H := fun inside =>
    step.fresh (kept (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem inside)))
  have priorNames : prior = insert b (insert a (K.erase x)) := by
    have erased := congrArg (fun Y : Finset Event => Y.erase x) step.added
    simpa only [Finset.erase_insert_of_ne bNe, Finset.erase_insert_of_ne aNe,
      Finset.erase_insert step.fresh] using erased.symm
  exact ⟨x, present, absent, (Finset.erase_subset x K).trans upper.1, priorNames ▸ step.source⟩

/-- The base declaration holds throughout the envelope, including at bases
outside the simultaneous feasible family. -/
theorem PairFaceEnvelope.declared_sum [AddCommMonoid State] (inverse : InverseCube A source)
    {weight : Event → State} (translation : ActsByTranslations A weight)
    {residual : RunClass A source} {reference K : Finset Event} {a b : Event}
    (distinct : Distinct residual) (referenceSquare : ActualSquare residual reference a b)
    (member : PairFaceEnvelope residual reference a b K) :
    A.declared (source + (∑ x ∈ K, weight x)) a b := by
  have square := member.actualSquare inverse distinct referenceSquare
  obtain ⟨_, headPrefix, names⟩ := exists_prefix_of_cut square.base
  have declared := square.declared_at inverse distinct headPrefix names
  rwa [target_eq_sum_of_translations translation (headPrefix.distinct distinct), names] at declared

end Cuts

/-- Under the prescribed mask, residue two is forbidden at every envelope
member. No assumption on the hidden translation is needed for this step. -/
theorem PairFaceEnvelope.avoids_two {Event : Type v} [DecidableEq Event]
    {A : Automaton (ZMod 6) Event} {source : ZMod 6} {weight : Event → ZMod 6}
    [∀ state a b, Decidable (A.declared state a b)]
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    {residual : RunClass A source} {reference K : Finset Event} {a b : Event}
    (distinct : Distinct residual) (referenceSquare : ActualSquare residual reference a b)
    (mask : ∀ state, A.declared state a b ↔ state ≠ 2)
    (member : PairFaceEnvelope residual reference a b K) :
    source + (∑ x ∈ K, weight x) ≠ 2 :=
  (mask _).mp (member.declared_sum inverse translation distinct referenceSquare)

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.FeasibleContext.pairFaceEnvelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.FeasibleContext.pairFaceEnvelope

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.inter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.inter

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.actualSquare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.actualSquare

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.feasible_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.feasible_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.exists_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.exists_erase

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.declared_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.declared_sum

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.avoids_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.PairFaceEnvelope.avoids_two
