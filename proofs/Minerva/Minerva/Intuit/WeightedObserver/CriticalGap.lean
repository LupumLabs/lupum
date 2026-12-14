import Minerva.Intuit.WeightedObserver.Cost
import Lean.Elab.Tactic.Omega

/-! Adjacent gaps use distinct subset sums. Empty atom types have no gap. -/

namespace Minerva.Intuit.WeightedObserver.Cost

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom] (w : Cost Atom)

theorem critical_subset_empty (S : Finset Atom) : w.critical S ⊆ w.critical ∅ := by
  intro t member
  obtain ⟨A, included, value⟩ := w.mem_critical_iff.mp member
  exact w.mem_critical_iff.mpr ⟨A, by simp, value⟩

def gaps : Finset Nat :=
  ((w.critical ∅).filter (0 < ·)).image (fun t => t - w.floor ∅ (t - 1))

theorem mem_gaps_iff {gap : Nat} : gap ∈ w.gaps ↔
    ∃ t, t ∈ w.critical ∅ ∧ 0 < t ∧ t - w.floor ∅ (t - 1) = gap := by
  simp only [gaps, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨t, ⟨member, positive⟩, value⟩
    exact ⟨t, member, positive, value⟩
  · rintro ⟨t, member, positive, value⟩
    exact ⟨t, ⟨member, positive⟩, value⟩

theorem gaps_positive {gap : Nat} (member : gap ∈ w.gaps) : 0 < gap := by
  obtain ⟨t, _, positive, rfl⟩ := w.mem_gaps_iff.mp member
  have below := w.floor_le ∅ (t - 1)
  omega

theorem gaps_nonempty [Nonempty Atom] : w.gaps.Nonempty := by
  obtain ⟨atom⟩ := ‹Nonempty Atom›
  have member : w.weight atom ∈ w.critical ∅ := by
    apply w.mem_critical_iff.mpr
    exact ⟨{atom}, by simp, by simp [sum]⟩
  exact ⟨_, w.mem_gaps_iff.mpr ⟨_, member, w.positive atom, rfl⟩⟩

def minimumGap [Nonempty Atom] : Nat := w.gaps.min' w.gaps_nonempty

theorem minimumGap_mem [Nonempty Atom] : w.minimumGap ∈ w.gaps :=
  Finset.min'_mem _ _

theorem minimumGap_positive [Nonempty Atom] : 0 < w.minimumGap :=
  w.gaps_positive w.minimumGap_mem

theorem minimumGap_le_local [Nonempty Atom] {S : Finset Atom} {t : Nat}
    (member : t ∈ w.critical S) (positive : 0 < t) :
    w.minimumGap ≤ t - w.floor S (t - 1) := by
  have globalMember := w.critical_subset_empty S member
  have gapMember : t - w.floor ∅ (t - 1) ∈ w.gaps :=
    w.mem_gaps_iff.mpr ⟨t, globalMember, positive, rfl⟩
  have least : w.minimumGap ≤ t - w.floor ∅ (t - 1) :=
    Finset.min'_le _ _ gapMember
  have localMember := w.critical_subset_empty S (w.floor_mem S (t - 1))
  have floors : w.floor S (t - 1) ≤ w.floor ∅ (t - 1) :=
    (w.floor_critical_iff localMember).mpr (w.floor_le S (t - 1))
  omega

theorem floor_eq_on_predecessor {S : Finset Atom} {t k : Nat}
    (below : k < t) (above : w.floor S (t - 1) ≤ k) :
    w.floor S k = w.floor S (t - 1) := by
  apply le_antisymm
  · exact (w.floor_critical_iff (w.floor_mem S k)).mpr
      ((w.floor_le S k).trans (by omega))
  · exact (w.floor_critical_iff (w.floor_mem S (t - 1))).mpr above

theorem floor_of_isEmpty [IsEmpty Atom] (S : Finset Atom) (k : Nat) :
    w.floor S k = 0 := by
  have member := w.floor_mem S k
  obtain ⟨A, _, value⟩ := w.mem_critical_iff.mp member
  have empty : A = ∅ := by ext a; exact isEmptyElim a
  simpa [empty] using value.symm

end Minerva.Intuit.WeightedObserver.Cost

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.critical_subset_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.critical_subset_empty
/-- info: 'Minerva.Intuit.WeightedObserver.Cost.mem_gaps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.mem_gaps_iff
/-- info: 'Minerva.Intuit.WeightedObserver.Cost.gaps_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.gaps_positive
/-- info: 'Minerva.Intuit.WeightedObserver.Cost.gaps_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.gaps_nonempty
/-- info: 'Minerva.Intuit.WeightedObserver.Cost.minimumGap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.minimumGap_mem
/-- info: 'Minerva.Intuit.WeightedObserver.Cost.minimumGap_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.minimumGap_positive
/-- info: 'Minerva.Intuit.WeightedObserver.Cost.minimumGap_le_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.minimumGap_le_local
/--
info: 'Minerva.Intuit.WeightedObserver.Cost.floor_eq_on_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.floor_eq_on_predecessor
/-- info: 'Minerva.Intuit.WeightedObserver.Cost.floor_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.floor_of_isEmpty
