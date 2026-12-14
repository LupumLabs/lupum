import Lupum.Order.CheckpointCritical
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-! # Projecting a refusal back to the original axes -/

namespace Lupum.Order.Checkpoint

variable {α ι : Type}

/-- Each selected axis must accept the same block. -/
def joint (F : ι → α → α → Prop) (S : Finset ι) (i j : α) : Prop :=
  ∀ a ∈ S, F a i j

variable [LinearOrder α] {O : α → Prop} {G H : α → α → Prop}
  {F : ι → α → α → Prop} {S : Finset ι} {x y : α} {b : ℕ}

theorem legal_joint (legal : ∀ a ∈ S, Legal O (F a)) : Legal O (joint F S) := by
  intro s t i j lt cover edge a ha
  exact legal a ha lt cover (edge a ha)

/-- Maximize on a fixed chain. Only increasing pairs are compared. -/
theorem Refuses.completion [Finite α] (refused : Refuses G x y b) (legal : Legal O G) :
    ∃ H, MaximalRefusal O H x y b ∧ ∀ i j, i < j → G i j → H i j := by
  let candidates : Set (Set (α × α)) := {e |
    Legal O (fun i j => (i,j) ∈ e) ∧ Refuses (fun i j => (i,j) ∈ e) x y b ∧
    ∀ i j, i < j → G i j → (i,j) ∈ e}
  obtain ⟨e, ⟨closed, noPath, sub⟩, largest⟩ := candidates.toFinite.exists_maximal
    ⟨{p | G p.1 p.2}, legal, refused, fun _ _ _ edge => edge⟩
  refine ⟨_, ⟨closed, noPath, ?_⟩, sub⟩
  intro H valid refuses ext i j lt edge
  let f : Set (α × α) := {p | p ∈ e ∨ H p.1 p.2}
  have mem : f ∈ candidates := by
    refine ⟨?_, ?_, fun u v uv ok => Or.inl (sub u v uv ok)⟩
    · intro s t u v st cover accepted
      exact Or.imp (closed st cover) (valid st cover) accepted
    · intro k le path
      exact refuses k le (path.mono fun u v uv ok => Or.elim ok (ext u v uv) id)
  exact largest mem (fun _ h => Or.inl h) (show (i,j) ∈ f from Or.inr edge)

/-- Choose one veto per minimal root. The image deduplicates shared owners. -/
theorem MaximalRefusal.project [Fintype α] (m : MaximalRefusal O H x y b)
    (legal : ∀ a ∈ S, Legal O (F a)) (sub : ∀ i j, i < j → joint F S i j → H i j) :
    ∃ T ⊆ S, Refuses (joint F T) x y b ∧
      T.card ≤ Nat.card {e : α × α // MinimalForbidden O H e.1 e.2} := by
  classical
  let Root := {e : α × α // MinimalForbidden O H e.1 e.2}
  have owner (r : Root) : ∃ a ∈ S, ¬ F a r.val.1 r.val.2 := by
    by_contra! all
    exact r.property.forbidden (sub _ _ r.property.lt all)
  choose pick picked veto using owner
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
    exact picked r
  · intro k le path
    apply m.refuses k le
    apply path.mono
    intro i j lt edge
    by_contra bad
    obtain ⟨s, t, root, cover⟩ := exists_minimalForbidden O lt bad
    let r : Root := ⟨(s,t), root⟩
    exact veto r (legal _ (picked r) root.lt cover
      (edge _ (Finset.mem_image_of_mem pick (Finset.mem_univ r))))
  · change _ ≤ Nat.card Root
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_image_le

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.joint

/-- info: 'Lupum.Order.Checkpoint.legal_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.legal_joint

/-- info: 'Lupum.Order.Checkpoint.Refuses.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Refuses.completion

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal.project
