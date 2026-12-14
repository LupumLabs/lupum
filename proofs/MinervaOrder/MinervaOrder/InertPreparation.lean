import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Set.Lattice

/-!
# Inert preparation at one fixed cut

Finite support is exact. Observations may include complete traces or partial
executions; preparation order, cost, and provenance are not observations.
-/

namespace MinervaOrder.InertPreparation

universe u v w

variable {I : Type u} {A : I → Type v} {O : Type w}

/-- Empty support produces one preparation rejection. Bodies run only at leaves. -/
noncomputable def materialize {X : Type u} (s : Finset X) (reject : O)
    (body : X → Set O) : Set O := by
  classical
  exact if s = ∅ then {reject} else {o | ∃ x ∈ s, o ∈ body x}

theorem mem_materialize {X : Type u} (s : Finset X) (reject : O)
    (body : X → Set O) (o : O) :
    o ∈ materialize s reject body ↔
      (s = ∅ ∧ o = reject) ∨ ∃ x ∈ s, o ∈ body x := by
  classical
  by_cases empty : s = ∅ <;> simp [materialize, empty]

theorem materialize_empty {X : Type u} (reject : O) (body : X → Set O) :
    materialize ∅ reject body = {reject} := by
  classical
  simp [materialize]

theorem materialize_nonempty {X : Type u} (s : Finset X) (reject : O)
    (body : X → Set O) (live : s.Nonempty) :
    materialize s reject body = {o | ∃ x ∈ s, o ∈ body x} := by
  classical
  simp [materialize, live.ne_empty]

/-- The dependent graph retains the input on which each leaf's type depends. -/
def graph (outer : Finset I) (inner : ∀ i, Finset (A i)) : Finset (Sigma A) :=
  outer.sigma inner

theorem mem_graph (outer : Finset I) (inner : ∀ i, Finset (A i)) (x : Sigma A) :
    x ∈ graph outer inner ↔ x.1 ∈ outer ∧ x.2 ∈ inner x.1 :=
  Finset.mem_sigma

theorem graph_nonempty (outer : Finset I) (inner : ∀ i, Finset (A i)) :
    (graph outer inner).Nonempty ↔ ∃ i ∈ outer, (inner i).Nonempty :=
  Finset.sigma_nonempty

/-- Nested enumeration delays rejection until every branch has been examined. -/
noncomputable def planned (outer : Finset I) (inner : ∀ i, Finset (A i))
    (reject : O) (body : Sigma A → Set O) : Set O :=
  if ∃ i ∈ outer, (inner i).Nonempty then
    {o | ∃ i ∈ outer, ∃ a ∈ inner i, o ∈ body ⟨i, a⟩}
  else {reject}

theorem inert_fusion (outer : Finset I) (inner : ∀ i, Finset (A i))
    (reject : O) (body : Sigma A → Set O) :
    materialize (graph outer inner) reject body = planned outer inner reject body := by
  classical
  by_cases live : (graph outer inner).Nonempty
  · rw [materialize_nonempty _ _ _ live]
    simp only [planned, if_pos ((graph_nonempty _ _).mp live)]
    ext o
    simp only [Set.mem_setOf_eq, Sigma.exists, mem_graph]
    aesop
  · have empty := Finset.not_nonempty_iff_eq_empty.mp live
    rw [empty, materialize_empty]
    simp [planned, ← graph_nonempty, live]

/-- Erasure is valid only when the body's observations factor through the projection. -/
theorem materialize_image {X : Type u} {Y : Type v} [DecidableEq Y]
    (s : Finset X) (f : X → Y) (reject : O) (body : Y → Set O) :
    materialize (s.image f) reject body = materialize s reject (fun x => body (f x)) := by
  ext o
  simp only [mem_materialize, Finset.image_eq_empty, Finset.mem_image]
  aesop

theorem flatten_eq_graph_image {X : Type v} [DecidableEq X]
    (outer : Finset I) (inner : I → Finset X) :
    outer.biUnion inner = (graph outer inner).image Sigma.snd := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_image, Sigma.exists, mem_graph]
  aesop

theorem flat_fusion {X : Type v} [DecidableEq X]
    (outer : Finset I) (inner : I → Finset X) (reject : O) (body : X → Set O) :
    materialize (outer.biUnion inner) reject body =
      planned outer inner reject (fun x => body x.2) := by
  rw [flatten_eq_graph_image, materialize_image, inert_fusion]

/-- Selecting an outer branch commits its empty result to an observable rejection. -/
noncomputable def naive (outer : Finset I) (inner : ∀ i, Finset (A i))
    (reject : O) (body : Sigma A → Set O) : Set O :=
  materialize outer reject (fun i => materialize (inner i) reject (fun a => body ⟨i, a⟩))

theorem naive_all_empty (outer : Finset I) (inner : ∀ i, Finset (A i))
    (reject : O) (body : Sigma A → Set O) (empty : graph outer inner = ∅) :
    naive outer inner reject body = {reject} := by
  classical
  have absent : ∀ i ∈ outer, inner i = ∅ := by
    intro i member
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a leaf
    have : Sigma.mk i a ∈ graph outer inner := (mem_graph _ _ _).mpr ⟨member, leaf⟩
    simp [empty] at this
  ext o
  simp only [naive, mem_materialize, Set.mem_singleton_iff]
  by_cases outerEmpty : outer = ∅
  · simp [outerEmpty]
  · obtain ⟨i, member⟩ := Finset.nonempty_iff_ne_empty.mpr outerEmpty
    constructor
    · rintro (⟨h, _⟩ | ⟨j, hj, h⟩)
      · exact (outerEmpty h).elim
      · simpa [absent j hj] using h
    · intro h
      exact Or.inr ⟨i, member, Or.inl ⟨absent i member, h⟩⟩

theorem naive_difference (outer : Finset I) (inner : ∀ i, Finset (A i))
    (reject : O) (body : Sigma A → Set O) (live : (graph outer inner).Nonempty) :
    naive outer inner reject body = materialize (graph outer inner) reject body ∪
      {o | (∃ i ∈ outer, inner i = ∅) ∧ o = reject} := by
  classical
  have outerLive : outer.Nonempty := by
    obtain ⟨i, member, _⟩ := (graph_nonempty _ _).mp live
    exact ⟨i, member⟩
  ext o
  simp only [naive, mem_materialize, outerLive.ne_empty, live.ne_empty,
    false_and, false_or, Set.mem_union, Sigma.exists, mem_graph]
  simp only [Set.mem_setOf_eq]
  aesop

theorem fused_subset_naive (outer : Finset I) (inner : ∀ i, Finset (A i))
    (reject : O) (body : Sigma A → Set O) :
    materialize (graph outer inner) reject body ⊆ naive outer inner reject body := by
  classical
  by_cases live : (graph outer inner).Nonempty
  · rw [naive_difference _ _ _ _ live]
    exact Set.subset_union_left
  · have empty := Finset.not_nonempty_iff_eq_empty.mp live
    rw [naive_all_empty _ _ _ _ empty, empty, materialize_empty]

theorem naive_eq_iff (outer : Finset I) (inner : ∀ i, Finset (A i))
    (reject : O) (body : Sigma A → Set O) (live : (graph outer inner).Nonempty) :
    naive outer inner reject body = materialize (graph outer inner) reject body ↔
      (¬∃ i ∈ outer, inner i = ∅) ∨ reject ∈ materialize (graph outer inner) reject body := by
  classical
  rw [naive_difference _ _ _ _ live]
  by_cases emptyInner : ∃ i ∈ outer, inner i = ∅
  · simp [emptyInner]
  · simp [emptyInner]

/-- Preparation rejection has a different tag from every body observation. -/
noncomputable def commit {X : Type u} (s : Finset X) (body : X → Set O) : Set (Option O) :=
  materialize s none (fun x => some '' body x)

theorem reject_mem_commit_iff {X : Type u} (s : Finset X) (body : X → Set O) :
    none ∈ commit s body ↔ s = ∅ := by
  simp [commit, mem_materialize]

theorem mixed_empty_strict (outer : Finset I) (inner : ∀ i, Finset (A i))
    (body : Sigma A → Set O) (live : (graph outer inner).Nonempty)
    (emptyInner : ∃ i ∈ outer, inner i = ∅) :
    commit (graph outer inner) body ⊂
      naive outer inner none (fun x => some '' body x) := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨fused_subset_naive _ _ _ _, ?_⟩
  intro equal
  have rejected : none ∈ naive outer inner none (fun x => some '' body x) := by
    rw [naive_difference _ _ _ _ live]
    exact Or.inr ⟨emptyInner, rfl⟩
  rw [← equal, reject_mem_commit_iff] at rejected
  exact live.ne_empty rejected

end MinervaOrder.InertPreparation

/-- info: 'MinervaOrder.InertPreparation.materialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.materialize

/-- info: 'MinervaOrder.InertPreparation.mem_materialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.mem_materialize

/-- info: 'MinervaOrder.InertPreparation.materialize_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.materialize_empty

/-- info: 'MinervaOrder.InertPreparation.materialize_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.materialize_nonempty

/-- info: 'MinervaOrder.InertPreparation.graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.graph

/-- info: 'MinervaOrder.InertPreparation.mem_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.mem_graph

/-- info: 'MinervaOrder.InertPreparation.graph_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.graph_nonempty

/-- info: 'MinervaOrder.InertPreparation.planned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.planned

/-- info: 'MinervaOrder.InertPreparation.inert_fusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.inert_fusion

/-- info: 'MinervaOrder.InertPreparation.materialize_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.materialize_image

/-- info: 'MinervaOrder.InertPreparation.flatten_eq_graph_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.flatten_eq_graph_image

/-- info: 'MinervaOrder.InertPreparation.flat_fusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.flat_fusion

/-- info: 'MinervaOrder.InertPreparation.naive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.naive

/-- info: 'MinervaOrder.InertPreparation.naive_all_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.naive_all_empty

/-- info: 'MinervaOrder.InertPreparation.naive_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.naive_difference

/-- info: 'MinervaOrder.InertPreparation.fused_subset_naive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.fused_subset_naive

/-- info: 'MinervaOrder.InertPreparation.naive_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.naive_eq_iff

/-- info: 'MinervaOrder.InertPreparation.commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.commit

/-- info: 'MinervaOrder.InertPreparation.reject_mem_commit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.reject_mem_commit_iff

/-- info: 'MinervaOrder.InertPreparation.mixed_empty_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.InertPreparation.mixed_empty_strict
