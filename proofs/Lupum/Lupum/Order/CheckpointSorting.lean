import Lupum.Order.CheckpointPotential
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Prod.Lex
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Stable sorting preserves minimal checkpoint jumps

, H1. Keep every vertex identity and compare first by level, then
by the original order. Only comparisons between exceptions can reverse.
-/

namespace Lupum.Order.Checkpoint

variable {α : Type} {O : α → Prop} {G : α → α → Prop} {d : α → ℕ}
  {i j s t x y : α} {b : ℕ}

/-- The original sites with a new order. -/
def Sorted (_d : α → ℕ) := α

def stable (d : α → ℕ) : α ≃ Sorted d := Equiv.refl α

instance sortedFinite [Finite α] (d : α → ℕ) : Finite (Sorted d) :=
  Finite.of_equiv α (stable d)

theorem sorted_exceptions (O : α → Prop) (d : α → ℕ) :
    Nat.card {v : Sorted d // ¬ O ((stable d).symm v)} = Nat.card {v // ¬ O v} :=
  Nat.card_congr (Equiv.subtypeEquiv (stable d).symm (fun _ => Iff.rfl))

/-- The graph tests the level gain. Paths supply strict increase of the sites. -/
def gain (d : α → ℕ) (i j : α) : Prop := d j ≤ d i + 1

variable [LinearOrder α]

theorem gain_legal (O : α → Prop) (mono : Monotone d) : Legal O (gain d) := by
  intro s t i j _ cov edge
  have left : i ≤ s := cov.1.elim le_of_eq (fun h => h.1.le)
  have right : t ≤ j := cov.2.elim ge_of_eq (fun h => h.1.le)
  exact (mono right).trans (edge.trans (Nat.succ_le_succ (mono left)))

theorem gain_refuses (start : d x = 0) (finish : d y = b + 1) :
    Refuses (gain d) x y b :=
  refuses_iff_potential.mpr ⟨d, start, finish, fun _ _ _ edge => edge⟩

instance sortedOrder (d : α → ℕ) : LinearOrder (Sorted d) :=
  LinearOrder.lift' (fun v => toLex (d ((stable d).symm v), (stable d).symm v))
    (fun _ _ eq => (stable d).symm.injective (congrArg (fun p => (ofLex p).2) eq))

theorem stable_lt : stable d i < stable d j ↔ d i < d j ∨ d i = d j ∧ i < j :=
  Prod.Lex.toLex_lt_toLex (x := (d i, i)) (y := (d j, j))

theorem sorted_mono (d : α → ℕ) : Monotone (d ∘ (stable d).symm) := by
  intro u v uv
  exact Prod.Lex.monotone_fst (toLex (d ((stable d).symm u), (stable d).symm u))
    (toLex (d ((stable d).symm v), (stable d).symm v)) uv

/-- Stability resolves ties in the original order. -/
theorem stable_lt_iff (mono : ∀ ⦃i j⦄, i ≤ j → O i ∨ O j → d i ≤ d j)
    (ord : O i ∨ O j) : stable d i < stable d j ↔ i < j := by
  rw [stable_lt]
  constructor
  · rintro (lt | ⟨_, lt⟩)
    · exact lt_of_not_ge (fun ji => lt.not_ge (mono ji ord.symm))
    · exact lt
  · exact fun ij => (mono ij.le ord).lt_or_eq.imp_right (fun eq => ⟨eq, ij⟩)

/-- A sorted shortening pulls back whenever the original endpoints were
increasing. If neither endpoint changes, use the original comparison. -/
private theorem pullback (mono : ∀ ⦃i j⦄, i ≤ j → O i ∨ O j → d i ≤ d j)
    (st : s < t) (lt : stable d i < stable d j)
    (cov : Covers (O ∘ (stable d).symm) (stable d i) (stable d j) (stable d s) (stable d t)) :
    i < j ∧ Covers O i j s t := by
  have left : s = i ∨ s < i ∧ O i := cov.1.imp (fun eq => (stable d).injective eq)
    (fun h => ⟨(stable_lt_iff mono (.inr h.2)).mp h.1, h.2⟩)
  have right : t = j ∨ j < t ∧ O j := cov.2.imp (fun eq => (stable d).injective eq)
    (fun h => ⟨(stable_lt_iff mono (.inl h.2)).mp h.1, h.2⟩)
  refine ⟨?_, left, right⟩
  rcases left with rfl | ⟨_, oi⟩
  · rcases right with rfl | ⟨_, oj⟩
    · exact st
    · exact (stable_lt_iff mono (.inr oj)).mp lt
  · exact (stable_lt_iff mono (.inl oi)).mp lt

theorem MinimalForbidden.sorted (root : MinimalForbidden O G s t)
    (compat : Compatible G d) (mono : ∀ ⦃i j⦄, i ≤ j → O i ∨ O j → d i ≤ d j)
    (jump : d s + 2 ≤ d t) :
    MinimalForbidden (O ∘ (stable d).symm) (gain (d ∘ (stable d).symm))
      (stable d s) (stable d t) := by
  refine ⟨stable_lt.mpr (.inl (by omega)), Nat.not_le.mpr jump, ?_⟩
  intro u v lt cov bad
  obtain ⟨i, rfl⟩ := (stable d).surjective u
  obtain ⟨j, rfl⟩ := (stable d).surjective v
  obtain ⟨ij, sub⟩ := pullback mono root.lt lt cov
  obtain ⟨rfl, rfl⟩ := root.minimal ij sub (fun edge => bad (compat ij edge))
  exact ⟨rfl, rfl⟩

variable [BoundedOrder α]

theorem MaximalRefusal.sorted_root (h : MaximalRefusal O G ⊥ ⊤ b)
    (root : MinimalForbidden O G s t) :
    let d := potential O G b
    MinimalForbidden (O ∘ (stable d).symm) (gain (d ∘ (stable d).symm))
      (stable d s) (stable d t) :=
  root.sorted (potential_compatible h.legal b) (fun _ _ => potential_mono h.legal)
    ((h.critical root).potential_jump h.legal h.refuses)

theorem MaximalRefusal.sorted_bound [Finite α] (h : MaximalRefusal O G ⊥ ⊤ b) :
    let d := potential O G b
    Nat.card {e : α × α // MinimalForbidden O G e.1 e.2} ≤
      Nat.card {e : Sorted d × Sorted d // MinimalForbidden
        (O ∘ (stable d).symm) (gain (d ∘ (stable d).symm)) e.1 e.2} := by
  let d := potential O G b
  let f := Equiv.prodCongr (stable d) (stable d)
  exact Nat.card_le_card_of_injective (fun r => ⟨f r.val, h.sorted_root r.property⟩)
    (fun _ _ eq => by
      have heq := congrArg Subtype.val eq
      exact Subtype.ext (f.injective heq))

/-- An ordered word realizes every interior level, with singleton terminal levels. -/
structure FullLevels (d : α → ℕ) (b : ℕ) : Prop where
  mono : Monotone d
  start : ∀ i, d i = 0 ↔ i = ⊥
  finish : ∀ i, d i = b + 1 ↔ i = ⊤
  full : ∀ k, 0 < k → k ≤ b → ∃ i, d i = k

/-- Visit one site of each intermediate level. -/
theorem FullLevels.path (h : FullLevels d b) (le : d x ≤ d y) (tie : d x = d y → x = y) :
    Path (gain d) x y (d y - d x) := by
  have max := (h.mono (show y ≤ ⊤ from le_top)).trans_eq ((h.finish ⊤).mpr rfl)
  have up {u v : α} (lt : d u < d v) : u < v := lt_of_not_ge (fun vu => lt.not_ge (h.mono vu))
  suffices ∀ n, d x + n = d y → Path (gain d) x y n from this _ (by omega)
  intro n
  induction n generalizing x with
  | zero =>
    intro eq
    obtain rfl := tie (by omega)
    exact .nil _
  | succ n ih =>
    intro eq
    cases n with
    | zero =>
      exact .cons (up (by omega)) (show d y ≤ d x + 1 by omega) (.nil _)
    | succ n =>
      obtain ⟨v, hv⟩ := h.full (d x + 1) (by omega) (by omega)
      exact .cons (up (show d x < d v by omega)) hv.le
        (ih (by omega) (fun e => by omega) (by omega))

theorem FullLevels.prefix (h : FullLevels d b) (v : α) : Path (gain d) ⊥ v (d v) := by
  have start := (h.start ⊥).mpr rfl
  have path := h.path (show d ⊥ ≤ d v by omega)
    (fun eq => ((h.start v).mp (eq.symm.trans start)).symm)
  simpa only [start, Nat.sub_zero] using path

theorem FullLevels.suffix (h : FullLevels d b) (v : α) :
    Path (gain d) v ⊤ (b + 1 - d v) := by
  have finish := (h.finish ⊤).mpr rfl
  rw [← finish]
  exact h.path (h.mono le_top) (fun eq => (h.finish v).mp (eq.trans finish))

theorem FullLevels.realized (h : FullLevels d b) : distance (gain d) ⊥ b = d := by
  funext v
  refine le_antisymm (distance_le (.inr (h.prefix v))) ?_
  rcases distance_spec (gain d) ⊥ b v with eq | path
  · exact (h.mono le_top).trans_eq (((h.finish ⊤).mpr rfl).trans eq.symm)
  · simpa only [(h.start ⊥).mpr rfl, Nat.zero_add] using
      path.bound (show Compatible (gain d) d from fun _ _ _ edge => edge)

theorem FullLevels.critical (h : FullLevels d b) (bad : ¬ gain d s t) :
    Critical (gain d) ⊥ ⊤ b s t := by
  have max := (h.mono (show t ≤ ⊤ from le_top)).trans_eq ((h.finish ⊤).mpr rfl)
  unfold gain at bad
  exact ⟨_, _, h.prefix s, h.suffix t, by omega⟩

theorem FullLevels.maximal [Finite α] (h : FullLevels d b) (O : α → Prop) :
    MaximalRefusal O (gain d) ⊥ ⊤ b :=
  maximalRefusal_iff_critical.mpr ⟨gain_legal O h.mono,
    gain_refuses ((h.start ⊥).mpr rfl) ((h.finish ⊤).mpr rfl),
    fun _ _ root => h.critical root.forbidden⟩

variable [Finite α]

noncomputable instance sortedBounds (d : α → ℕ) : BoundedOrder (Sorted d) := by
  letI := Fintype.ofFinite (Sorted d)
  letI : Nonempty (Sorted d) := ⟨stable d ⊥⟩
  exact Fintype.toBoundedOrder (Sorted d)

theorem stable_bot : stable (potential O G b) ⊥ = ⊥ := by
  let d := potential O G b
  obtain ⟨i, hi⟩ := (stable d).surjective ⊥
  apply le_antisymm _ bot_le
  rw [← hi]
  have le : d ⊥ ≤ d i := (show d ⊥ = 0 from potential_bot).trans_le (Nat.zero_le _)
  exact (Prod.Lex.toLex_le_toLex (x := (d ⊥, ⊥)) (y := (d i, i))).mpr
    (le.lt_or_eq.imp_right (fun eq => ⟨eq, bot_le⟩))

theorem Refuses.stable_top (h : Refuses G ⊥ ⊤ b) : stable (potential O G b) ⊤ = ⊤ := by
  let d := potential O G b
  obtain ⟨i, hi⟩ := (stable d).surjective ⊤
  apply le_antisymm le_top
  rw [← hi]
  have le : d i ≤ d ⊤ :=
    potential_le_distance.trans ((distance_le (.inl rfl)).trans_eq h.potential_top.symm)
  exact (Prod.Lex.toLex_le_toLex (x := (d i, i)) (y := (d ⊤, ⊤))).mpr
    (le.lt_or_eq.imp_right (fun eq => ⟨eq, le_top⟩))

/-- Sorting preserves the terminals and the full unit-gain graph still refuses. -/
theorem Refuses.sorted (h : Refuses G ⊥ ⊤ b) (O : α → Prop) :
    let d := potential O G b
    Refuses (gain (d ∘ (stable d).symm)) ⊥ ⊤ b := by
  apply gain_refuses
  · rw [← stable_bot]
    exact potential_bot
  · rw [← h.stable_top]
    exact h.potential_top

theorem Refuses.sorted_full (h : Refuses G ⊥ ⊤ b) (pos : 0 < b)
    (full : ∀ k, 0 < k → k ≤ b → ∃ i, potential O G b i = k) :
    let d := potential O G b
    FullLevels (d ∘ (stable d).symm) b := by
  let d := potential O G b
  refine ⟨sorted_mono d, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨i, rfl⟩ := (stable d).surjective v
    rw [← stable_bot, Equiv.apply_eq_iff_eq]
    change d i = 0 ↔ i = ⊥
    refine ⟨fun eq => le_bot_iff.mp (le_of_not_gt ?_), ?_⟩
    · exact fun lo => (potential_pos (O := O) (G := G) pos lo).ne' eq
    · rintro rfl
      exact potential_bot
  · intro v
    obtain ⟨i, rfl⟩ := (stable d).surjective v
    rw [← h.stable_top, Equiv.apply_eq_iff_eq]
    change d i = b + 1 ↔ i = ⊤
    refine ⟨fun eq => top_le_iff.mp (le_of_not_gt ?_), ?_⟩
    · intro hi
      have small : d i ≤ b := potential_le_budget hi
      omega
    · rintro rfl
      exact h.potential_top
  · intro k lo hi
    obtain ⟨i, eq⟩ := full k lo hi
    exact ⟨stable d i, eq⟩

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.Sorted' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Sorted

/-- info: 'Lupum.Order.Checkpoint.stable' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.stable

/-- info: 'Lupum.Order.Checkpoint.sortedFinite' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.sortedFinite

/-- info: 'Lupum.Order.Checkpoint.sorted_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.sorted_exceptions

/-- info: 'Lupum.Order.Checkpoint.gain' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.gain

/-- info: 'Lupum.Order.Checkpoint.gain_legal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.gain_legal

/-- info: 'Lupum.Order.Checkpoint.gain_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.gain_refuses

/-- info: 'Lupum.Order.Checkpoint.sortedOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.sortedOrder

/-- info: 'Lupum.Order.Checkpoint.stable_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.stable_lt

/-- info: 'Lupum.Order.Checkpoint.sorted_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.sorted_mono

/-- info: 'Lupum.Order.Checkpoint.stable_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.stable_lt_iff

/-- info: 'Lupum.Order.Checkpoint.MinimalForbidden.sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MinimalForbidden.sorted

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal.sorted_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal.sorted_root

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal.sorted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal.sorted_bound

/-- info: 'Lupum.Order.Checkpoint.FullLevels' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.FullLevels

/-- info: 'Lupum.Order.Checkpoint.FullLevels.path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.FullLevels.path

/-- info: 'Lupum.Order.Checkpoint.FullLevels.prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.FullLevels.prefix

/-- info: 'Lupum.Order.Checkpoint.FullLevels.suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.FullLevels.suffix

/-- info: 'Lupum.Order.Checkpoint.FullLevels.realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.FullLevels.realized

/-- info: 'Lupum.Order.Checkpoint.FullLevels.critical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.FullLevels.critical

/-- info: 'Lupum.Order.Checkpoint.FullLevels.maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.FullLevels.maximal

/-- info: 'Lupum.Order.Checkpoint.sortedBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.sortedBounds

/-- info: 'Lupum.Order.Checkpoint.stable_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.stable_bot

/-- info: 'Lupum.Order.Checkpoint.Refuses.stable_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Refuses.stable_top

/-- info: 'Lupum.Order.Checkpoint.Refuses.sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Refuses.sorted

/-- info: 'Lupum.Order.Checkpoint.Refuses.sorted_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Refuses.sorted_full
