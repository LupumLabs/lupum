import MinervaOrder.FutureEvidenceMembership
import MinervaOrder.FutureEvidenceSeeds
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin

/-!
# Monic native restriction need not preserve finite seed representation

The source has one immediate seed. Its inverse image is empty now and
inhabited at every nonempty world, requiring a distinct birth at every atom.
-/

namespace MinervaOrder.FutureEvidence.Membership.Examples

open CategoryTheory RestrictedEvidence Seeds

private abbrev payload : Finset Nat ⥤ Type := (Functor.const _).obj Unit

private def late : Computation payload where
  app V := if V.Nonempty then {()} else ∅
  transport := by
    intro V W f a member
    by_cases active : V.Nonempty
    · have later : W.Nonempty := active.mono (leOfHom f)
      change payload.map f a ∈ (if W.Nonempty then {()} else ∅)
      rw [if_pos later]
      apply Finset.mem_singleton.mpr
      change (a : Unit) = ()
      exact @Subsingleton.elim Unit _ a ()
    · simp only [if_neg active, Finset.notMem_empty] at member

private noncomputable def input : Behavior payload ∅ := Behavior.pure ()

private noncomputable def restricted : Behavior late.support ∅ :=
  input.preimage late.supportInclusion (inclusion_injective late)

set_option backward.isDefEq.respectTransparency false in
theorem input_one_seed :
    denote [Seed.mk (B := payload) (root := ∅) ∅ (Finset.Subset.refl _) ()] = input := by
  apply Behavior.ext
  intro V f
  simp only [denote, Behavior.union, Behavior.empty, Seed.trajectory, input,
    Behavior.pure, Finset.union_empty]
  rw [dif_pos (show (∅ : Finset Nat) ≤ V from Finset.empty_subset V)]
  rfl

theorem restricted_current_empty : restricted.app (𝟙 _) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a _
  have impossible := a.property
  change a.val ∈ (if (∅ : Finset Nat).Nonempty then {()} else ∅) at impossible
  rw [if_neg Finset.not_nonempty_empty] at impossible
  exact Finset.notMem_empty _ impossible

theorem restricted_future_inhabited (V : Finset Nat) (active : V.Nonempty) :
    (restricted.app (homOfLE (Finset.empty_subset V))).Nonempty := by
  have member : () ∈ late.app V := by
    change () ∈ (if V.Nonempty then {()} else ∅ : Finset Unit)
    rw [if_pos active]
    exact Finset.mem_singleton_self _
  refine ⟨⟨(), member⟩, ?_⟩
  apply (Behavior.mem_preimage _ _ input _ _).mpr
  change () ∈ ({()} : Finset Unit)
  exact Finset.mem_singleton_self _

/-- Finite endpoint fibers do not supply finite global births for inverse-image transport. -/
theorem restricted_not_finitely_represented (p : List (Seed late.support ∅)) :
    denote p ≠ restricted := by
  classical
  intro same
  let named := p.toFinset.biUnion fun s => s.birth
  obtain ⟨atom, fresh⟩ := Infinite.exists_notMem_finset named
  obtain ⟨a, member⟩ := restricted_future_inhabited {atom} (Finset.singleton_nonempty atom)
  rw [← same] at member
  obtain ⟨s, hs, reaches, _⟩ := (mem_denote p _ a).mp member
  have birth_nonempty : s.birth.Nonempty := by
    by_contra inactive
    have impossible := s.value.property
    change s.value.val ∈ (if s.birth.Nonempty then {()} else ∅) at impossible
    rw [if_neg inactive] at impossible
    exact Finset.notMem_empty _ impossible
  obtain ⟨b, hb⟩ := birth_nonempty
  have equal : b = atom := Finset.mem_singleton.mp (reaches hb)
  subst b
  apply fresh
  exact Finset.mem_biUnion.mpr ⟨s, List.mem_toFinset.mpr hs, hb⟩

end MinervaOrder.FutureEvidence.Membership.Examples

/-- info: 'MinervaOrder.FutureEvidence.Membership.Examples.input_one_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.Examples.input_one_seed

/-- info: 'MinervaOrder.FutureEvidence.Membership.Examples.restricted_current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.Examples.restricted_current_empty

/-- info: 'MinervaOrder.FutureEvidence.Membership.Examples.restricted_future_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.Examples.restricted_future_inhabited

/-- info: 'MinervaOrder.FutureEvidence.Membership.Examples.restricted_not_finitely_represented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.Examples.restricted_not_finitely_represented
