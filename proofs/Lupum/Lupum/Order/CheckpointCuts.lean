import Lupum.Order.Checkpoint
import Mathlib.Data.Finset.Max

/-!
# Checkpoint paths and exceptional cuts

. The interior cuts determine the consecutive blocks and their exact
count. Once the exceptional cuts are fixed, the ordinary cuts must hit the
open interior of each active root.
-/

namespace Lupum.Order.Checkpoint

open Finset

variable {α : Type} [LinearOrder α]

/-- A cut strictly between the endpoints. -/
def Hits (C : Finset α) (s t : α) : Prop :=
  ∃ v ∈ C, s < v ∧ v < t

/-- Consecutive sites after adjoining the terminals to the interior cuts. -/
structure Block (x y : α) (C : Finset α) (i j : α) : Prop where
  left : i ∈ insert x C
  right : j ∈ insert y C
  lt : i < j
  gap : ¬ Hits C i j

variable {G R : α → α → Prop} {O : α → Prop} {x y s t : α} {C P D : Finset α} {k b : ℕ}

private theorem Path.cuts (path : Path G x y k) :
    (x = y ∧ k = 0) ∨ x < y ∧ ∃ C : Finset α, (∀ v ∈ C, x < v ∧ v < y) ∧
      C.card + 1 = k ∧ ∀ ⦃i j⦄, Block x y C i j → G i j := by
  induction path with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a c z n ac edge _ ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨cz, C, inside, count, edges⟩
    · refine ⟨ac, ∅, by simp, rfl, ?_⟩
      intro i j block
      have hi : i = a := by simpa using block.left
      have hj : j = c := by simpa using block.right
      exact hi.symm ▸ hj.symm ▸ edge
    refine ⟨ac.trans cz, insert c C, ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | h
      · exact ⟨ac, cz⟩
      exact ⟨ac.trans (inside v h).1, (inside v h).2⟩
    · rw [card_insert_of_notMem fun h => (inside c h).1.false, count]
    intro i j block
    have hj := mem_insert.mp block.right
    rcases mem_insert.mp block.left with rfl | hi
    · have eq : j = c := by
        rcases hj with rfl | h
        · exact (block.gap ⟨c, mem_insert_self .., ac, cz⟩).elim
        rcases mem_insert.mp h with eq | h
        · exact eq
        exact (block.gap ⟨c, mem_insert_self .., ac, (inside j h).1⟩).elim
      exact eq.symm ▸ edge
    apply edges
    refine ⟨hi, ?_, block.lt, ?_⟩
    · rcases hj with eq | h
      · exact mem_insert.mpr (.inl eq)
      rcases mem_insert.mp h with rfl | h
      · have ci : j ≤ i := (mem_insert.mp hi).elim ge_of_eq fun h => (inside i h).1.le
        exact (block.lt.not_ge ci).elim
      exact mem_insert_of_mem h
    · rintro ⟨v, hv, iv, vj⟩
      exact block.gap ⟨v, mem_insert_of_mem hv, iv, vj⟩

private theorem path_of_cuts (lt : x < y) (inside : ∀ v ∈ C, x < v ∧ v < y)
    (edges : ∀ ⦃i j⦄, Block x y C i j → G i j) : Path G x y (C.card + 1) := by
  induction C using Finset.induction_on_min generalizing x with
  | empty =>
    exact .cons lt (edges ⟨mem_insert_self .., mem_insert_self .., lt, by simp [Hits]⟩) (.nil y)
  | insert c C first ih =>
    obtain ⟨xc, cy⟩ := inside c (mem_insert_self ..)
    rw [card_insert_of_notMem fun h => (first c h).false]
    refine .cons xc (edges ⟨mem_insert_self .., mem_insert_of_mem (mem_insert_self ..), xc, ?_⟩)
      (ih cy (fun v h => ⟨first v h, (inside v (mem_insert_of_mem h)).2⟩) ?_)
    · rintro ⟨v, hv, _, vc⟩
      exact vc.not_ge ((mem_insert.mp hv).elim ge_of_eq fun h => (first v h).le)
    intro i j block
    apply edges
    refine ⟨mem_insert_of_mem block.left, ?_, block.lt, ?_⟩
    · rcases mem_insert.mp block.right with rfl | h
      · exact mem_insert_self ..
      exact mem_insert_of_mem (mem_insert_of_mem h)
    · rintro ⟨v, hv, iv, vj⟩
      rcases mem_insert.mp hv with rfl | h
      · exact iv.not_ge ((mem_insert.mp block.left).elim ge_of_eq fun h => (first i h).le)
      exact block.gap ⟨v, h, iv, vj⟩

/-- Consecutive cuts between distinct terminals give exactly one more edge than cuts. -/
theorem path_iff_cuts (lt : x < y) :
    Path G x y k ↔ ∃ C : Finset α, (∀ v ∈ C, x < v ∧ v < y) ∧
      C.card + 1 = k ∧ ∀ ⦃i j⦄, Block x y C i j → G i j := by
  constructor
  · exact fun path => (path.cuts.resolve_left fun h => lt.ne h.1).2
  · rintro ⟨C, inside, rfl, edges⟩
    exact path_of_cuts lt inside edges

/-- The graph accepted by all selected roots. -/
def avoids (O : α → Prop) (R : α → α → Prop) (i j : α) : Prop :=
  ∀ ⦃s t⦄, R s t → ¬ Covers O s t i j

/-- Exceptional endpoints must be visited, with no exceptional cut between them. -/
def Active (O : α → Prop) (P : Finset α) (s t : α) : Prop :=
  (O s ∨ s ∈ P) ∧ (O t ∨ t ∈ P) ∧ ¬ Hits P s t

/-- A prescribed set of exceptional cuts and an ordinary hitting set. -/
structure Scenario (O : α → Prop) (R : α → α → Prop) (x y : α) (P D : Finset α) : Prop where
  exceptional : ∀ v ∈ P, x < v ∧ v < y ∧ ¬ O v
  ordinary : ∀ v ∈ D, x < v ∧ v < y ∧ O v
  hit : ∀ ⦃s t⦄, R s t → Active O P s t → Hits D s t

/-- Bracket a missed open interval by the last visit before it and the first after it. -/
private theorem bracket (xs : x ≤ s) (st : s < t) (ty : t ≤ y) (miss : ¬ Hits C s t) :
    ∃ i j, Block x y C i j ∧ i ≤ s ∧ t ≤ j := by
  let L := (insert x C).filter (· ≤ s)
  let U := (insert y C).filter (t ≤ ·)
  obtain ⟨i, hi, last⟩ := L.exists_max_image id ⟨x, mem_filter.mpr ⟨mem_insert_self .., xs⟩⟩
  obtain ⟨j, hj, first⟩ := U.exists_min_image id ⟨y, mem_filter.mpr ⟨mem_insert_self .., ty⟩⟩
  obtain ⟨left, is⟩ := mem_filter.mp hi
  obtain ⟨right, tj⟩ := mem_filter.mp hj
  refine ⟨i, j, ⟨left, right, is.trans_lt (st.trans_le tj), ?_⟩, is, tj⟩
  rintro ⟨v, hv, iv, vj⟩
  rcases le_or_gt v s with vs | sv
  · exact iv.not_ge (last v (mem_filter.mpr ⟨mem_insert_of_mem hv, vs⟩))
  rcases le_or_gt t v with tv | vt
  · exact vj.not_ge (first v (mem_filter.mpr ⟨mem_insert_of_mem hv, tv⟩))
  exact miss ⟨v, hv, sv, vt⟩

/-- A root vetoes a block exactly when it is active and misses every ordinary cut. -/
theorem veto_iff_active_miss (start : O x) (finish : O y) (ord : ∀ v ∈ D, O v)
    (xs : x ≤ s) (st : s < t) (ty : t ≤ y) :
    (∃ i j, Block x y (P ∪ D) i j ∧ Covers O s t i j) ↔ Active O P s t ∧ ¬ Hits D s t := by
  constructor
  · rintro ⟨i, j, block, left, right⟩
    have is : i ≤ s := left.elim le_of_eq fun h => h.1.le
    have tj : t ≤ j := right.elim ge_of_eq fun h => h.1.le
    have miss : ¬ Hits (P ∪ D) s t := by
      rintro ⟨v, hv, sv, vt⟩
      exact block.gap ⟨v, hv, is.trans_lt sv, vt.trans_le tj⟩
    have endpoint {v a : α} (ha : O a) (hv : v ∈ insert a (P ∪ D)) : O v ∨ v ∈ P := by
      rcases mem_insert.mp hv with rfl | h
      · exact .inl ha
      exact (mem_union.mp h).elim Or.inr fun h => .inl (ord v h)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact left.elim (fun e => e ▸ endpoint start block.left) fun h => .inl h.2
    · exact right.elim (fun e => e ▸ endpoint finish block.right) fun h => .inl h.2
    · rintro ⟨v, hv, sv, vt⟩
      exact miss ⟨v, mem_union_left _ hv, sv, vt⟩
    · rintro ⟨v, hv, sv, vt⟩
      exact miss ⟨v, mem_union_right _ hv, sv, vt⟩
  · rintro ⟨⟨left, right, ep⟩, od⟩
    have miss : ¬ Hits (P ∪ D) s t := by
      rintro ⟨v, hv, sv, vt⟩
      exact (mem_union.mp hv).elim (fun h => ep ⟨v, h, sv, vt⟩) fun h => od ⟨v, h, sv, vt⟩
    obtain ⟨i, j, block, is, tj⟩ := bracket xs st ty miss
    refine ⟨i, j, block, ?_, ?_⟩
    · rcases is.eq_or_lt with eq | lt
      · exact .inl eq
      exact .inr ⟨lt, left.resolve_right fun h =>
        block.gap ⟨s, mem_union_left _ h, lt, st.trans_le tj⟩⟩
    · rcases tj.eq_or_lt with eq | lt
      · exact .inl eq.symm
      exact .inr ⟨lt, right.resolve_right fun h =>
        block.gap ⟨t, mem_union_left _ h, is.trans_lt st, lt⟩⟩

/-- For fixed cuts, the hitting condition checks every block against every root. -/
theorem scenario_iff_blocks (start : O x) (finish : O y)
    (roots : ∀ ⦃s t⦄, R s t → x ≤ s ∧ s < t ∧ t ≤ y)
    (ep : ∀ v ∈ P, x < v ∧ v < y ∧ ¬ O v) (od : ∀ v ∈ D, x < v ∧ v < y ∧ O v) :
    Scenario O R x y P D ↔ ∀ ⦃i j⦄, Block x y (P ∪ D) i j → avoids O R i j := by
  have veto {s t : α} (r : R s t) :=
    veto_iff_active_miss (P := P) start finish (fun v h => (od v h).2.2)
      (roots r).1 (roots r).2.1 (roots r).2.2
  constructor
  · intro plan i j block s t r cover
    obtain ⟨active, miss⟩ := (veto r).mp ⟨i, j, block, cover⟩
    exact miss (plan.hit r active)
  · intro edges
    refine ⟨ep, od, ?_⟩
    intro s t r active
    by_contra miss
    obtain ⟨i, j, block, cover⟩ := (veto r).mpr ⟨active, miss⟩
    exact edges block r cover

/-- Exact edge accounting, including the direct edge when both cut sets are empty. -/
theorem path_iff_scenario (lt : x < y) (start : O x) (finish : O y)
    (roots : ∀ ⦃s t⦄, R s t → x ≤ s ∧ s < t ∧ t ≤ y) :
    Path (avoids O R) x y k ↔ ∃ P D, Scenario O R x y P D ∧ P.card + D.card + 1 = k := by
  classical
  rw [path_iff_cuts lt]
  constructor
  · rintro ⟨C, inside, count, edges⟩
    let P := C.filter fun v => ¬ O v
    let D := C.filter O
    have union : P ∪ D = C := by
      rw [union_comm]
      exact filter_union_filter_not_eq ..
    have ep : ∀ v ∈ P, x < v ∧ v < y ∧ ¬ O v := by
      intro v hv
      obtain ⟨h, exc⟩ := mem_filter.mp hv
      exact ⟨(inside v h).1, (inside v h).2, exc⟩
    have od : ∀ v ∈ D, x < v ∧ v < y ∧ O v := by
      intro v hv
      obtain ⟨h, ord⟩ := mem_filter.mp hv
      exact ⟨(inside v h).1, (inside v h).2, ord⟩
    refine ⟨P, D, (scenario_iff_blocks start finish roots ep od).mpr ?_, ?_⟩
    · rw [union]
      exact edges
    · rw [Nat.add_comm P.card, show D.card + P.card = C.card from
        card_filter_add_card_filter_not O, count]
  · rintro ⟨P, D, plan, rfl⟩
    have disj : Disjoint P D :=
      disjoint_left.mpr fun v hp hd => (plan.exceptional v hp).2.2 (plan.ordinary v hd).2.2
    refine ⟨P ∪ D, ?_, by rw [card_union_of_disjoint disj],
      (scenario_iff_blocks start finish roots plan.exceptional plan.ordinary).mp plan⟩
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact ⟨(plan.exceptional v h).1, (plan.exceptional v h).2.1⟩
    · exact ⟨(plan.ordinary v h).1, (plan.ordinary v h).2.1⟩

/-- Refusal excludes every scenario within the edge budget. -/
theorem refuses_iff_scenarios (lt : x < y) (start : O x) (finish : O y)
    (roots : ∀ ⦃s t⦄, R s t → x ≤ s ∧ s < t ∧ t ≤ y) :
    Refuses (avoids O R) x y b ↔ ∀ P D, Scenario O R x y P D → b < P.card + D.card + 1 := by
  constructor
  · exact fun refuse P D plan => lt_of_not_ge fun le => refuse _ le
      ((path_iff_scenario lt start finish roots).mpr ⟨P, D, plan, rfl⟩)
  · intro all k le path
    obtain ⟨P, D, plan, rfl⟩ := (path_iff_scenario lt start finish roots).mp path
    exact (all P D plan).not_ge le

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.Hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Hits

/-- info: 'Lupum.Order.Checkpoint.Block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Block

/-- info: 'Lupum.Order.Checkpoint.path_iff_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.path_iff_cuts

/-- info: 'Lupum.Order.Checkpoint.avoids' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.avoids

/-- info: 'Lupum.Order.Checkpoint.Active' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Active

/-- info: 'Lupum.Order.Checkpoint.Scenario' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Scenario

/-- info: 'Lupum.Order.Checkpoint.veto_iff_active_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.veto_iff_active_miss

/-- info: 'Lupum.Order.Checkpoint.scenario_iff_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.scenario_iff_blocks

/-- info: 'Lupum.Order.Checkpoint.path_iff_scenario' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.path_iff_scenario

/-- info: 'Lupum.Order.Checkpoint.refuses_iff_scenarios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.refuses_iff_scenarios
