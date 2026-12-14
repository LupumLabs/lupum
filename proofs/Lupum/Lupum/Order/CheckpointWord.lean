import Lupum.Order.CheckpointBalanced
import Lupum.Order.CheckpointCertificate
import Lupum.Order.CheckpointGap
import Lupum.Order.CheckpointSorting
import Mathlib.Data.Fintype.EquivFin

/-!
# Reducing owner budgets to ordered words

Compare universal upper bounds. This avoids defining a maximum over
unbounded chain lengths or assuming any cutoff for the search.
-/

namespace Lupum.Order.Checkpoint

variable {α : Type} [LinearOrder α] [Fintype α] [BoundedOrder α]
  {O : α → Prop} {G : α → α → Prop} {b h c n : ℕ}

/-- Every root of a maximal refusal can be given a separate owner.
Inserting that root supplies a private plan against all the other owners. -/
theorem MaximalRefusal.realize (m : MaximalRefusal O G ⊥ ⊤ b)
    (count : Nat.card {e : α × α // MinimalForbidden O G e.1 e.2} = n) :
    ∃ F : Fin n → α → α → Prop, (∀ a, Legal O (F a)) ∧
      ∀ S, Refuses (joint F S) ⊥ ⊤ b ↔ S = Finset.univ := by
  classical
  let Root := {e : α × α // MinimalForbidden O G e.1 e.2}
  let root : Fin n ≃ Root :=
    (Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α := Root)).symm.trans count)).symm
  let F (a : Fin n) (i j : α) := ¬ Covers O (root a).val.1 (root a).val.2 i j
  refine ⟨F, fun _ _ _ _ _ _ cov ok inner => ok (inner.trans cov), fun S => ?_⟩
  constructor
  · intro refused
    apply Finset.eq_univ_of_forall
    intro a
    by_contra missing
    have r := (root a).property
    apply (m.critical r).not_refuses r.lt _ _ refused
    · intro i j _ edge u _ cov
      have q := (root u).property
      exact q.forbidden (m.legal q.lt cov edge)
    · intro u mem cov
      have q := (root u).property
      obtain ⟨left, right⟩ := r.minimal q.lt cov q.forbidden
      have eq : u = a := root.injective (Subtype.ext (Prod.ext left right))
      exact missing (eq ▸ mem)
  · rintro rfl k le plan
    apply m.refuses k le
    apply plan.mono
    intro i j lt edge
    by_contra bad
    obtain ⟨s, t, r, cov⟩ := exists_minimalForbidden O lt bad
    obtain ⟨a, ha⟩ := root.surjective ⟨(s,t), r⟩
    apply edge a (Finset.mem_univ _)
    rw [ha]
    exact cov

/-- Uniform certificate size over finite chains and arbitrary legal owners. -/
def OwnerBound (b h c : ℕ) : Prop :=
  ∀ {α ι : Type} [LinearOrder α] [Fintype α] [BoundedOrder α]
    {O : α → Prop} {F : ι → α → α → Prop} {S : Finset ι},
    O ⊥ → O ⊤ → Nat.card {v // ¬ O v} ≤ h →
    (∀ a ∈ S, Legal O (F a)) → Refuses (joint F S) ⊥ ⊤ b →
    ∃ T ⊆ S, Refuses (joint F T) ⊥ ⊤ b ∧ T.card ≤ c

/-- Uniform root count over ordered words with every level present. -/
def WordBound (b h c : ℕ) : Prop :=
  ∀ {α : Type} [LinearOrder α] [Finite α] [BoundedOrder α]
    {O : α → Prop} {d : α → ℕ},
    O ⊥ → O ⊤ → Nat.card {v // ¬ O v} ≤ h → FullLevels d b →
    Nat.card {e : α × α // MinimalForbidden O (gain d) e.1 e.2} ≤ c

theorem OwnerBound.word (bound : OwnerBound b h c) : WordBound b h c := by
  intro β _ _ _ P d bot top exceptions word
  letI := Fintype.ofFinite β
  obtain ⟨F, legal, law⟩ := (word.maximal P).realize rfl
  obtain ⟨S, _, noPlan, size⟩ := bound bot top exceptions (fun a _ => legal a)
    ((law Finset.univ).mpr rfl)
  simpa only [(law S).mp noPlan, Finset.card_univ, Fintype.card_fin] using size

theorem WordBound.owners (bound : WordBound b h c) (pos : 0 < b)
    (gap : h + 1 + h ^ 2 / 4 ≤ c) : OwnerBound b h c := by
  intro β ι _ _ _ P F S bot top exceptions legal noPlan
  obtain ⟨H, m, sub⟩ := noPlan.completion (legal_joint legal)
  obtain ⟨T, listed, refused, size⟩ := m.project legal sub
  refine ⟨T, listed, refused, size.trans ?_⟩
  let d := potential P H b
  by_cases full : ∀ k, 0 < k → k ≤ b → ∃ i, d i = k
  · refine m.sorted_bound.trans (bound (O := P ∘ (stable d).symm) ?_ ?_ ?_
      (m.refuses.sorted_full pos full))
    · rw [← stable_bot]
      exact bot
    · rw [← m.refuses.stable_top]
      exact top
    · exact (sorted_exceptions P d).trans_le exceptions
  · push Not at full
    obtain ⟨k, lo, hi, miss⟩ := full
    exact (m.gap_bound bot top exceptions potential_bot m.refuses.potential_top
      (potential_compatible m.legal b) (fun _ _ => potential_mono m.legal) lo hi miss).trans gap

/--. For every candidate threshold, ordered words and arbitrary
legal families have exactly the same uniform bounds. -/
theorem ownerBound_iff_wordBound (hb : 3 ≤ b) :
    OwnerBound b h c ↔ WordBound b h c := by
  refine ⟨OwnerBound.word, fun bound => bound.owners (by omega) ?_⟩
  obtain ⟨_, _, _, bot, top, count, full, lower⟩ := balanced_word hb h
  have := lower.trans (bound bot top count.le full)
  omega

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal.realize

/-- info: 'Lupum.Order.Checkpoint.OwnerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.OwnerBound

/-- info: 'Lupum.Order.Checkpoint.WordBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.WordBound

/-- info: 'Lupum.Order.Checkpoint.OwnerBound.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.OwnerBound.word

/-- info: 'Lupum.Order.Checkpoint.WordBound.owners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.WordBound.owners

/-- info: 'Lupum.Order.Checkpoint.ownerBound_iff_wordBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.ownerBound_iff_wordBound
