import Minerva.Verification.DependentPayload.OccurrenceSharedWeights
import Minerva.Affect.DependentCode.SharedSourcePrefixCounts

/-! Successful local constructions supply source-bound factors for mathematical
anchored products. This does not execute multiplication or combine raw meters. -/

namespace Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts

open Aeneas Aeneas.Std Result dependent_occurrence_shared
open Minerva.Affect.DependentCode
open Minerva.Affect.ScheduleBank

set_option backward.isDefEq.respectTransparency false

/-- A mathematical product of exact local counts, with no machine multiplication. -/
def localProduct (source : SharedSource.Source) (mode : weights.CountMode) (depth span : Nat) : Nat :=
  match mode with
  | .Full => source.multiplicityProduct depth span
  | .At endpoint => source.activeProduct depth span endpoint.val

/-- Each actual successful local result is a factor of this same mapped source. -/
theorem successful_factor (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (level : Usize) (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) (budget : Usize)
    (index : weights.LocalWeights)
    (returned : weights.build_local source level mode cells budget = ok (.Ok index)) :
    index.source = source ∧ index.level = level ∧ index.mode = mode ∧
      index.total.val = Weights.rowCount ((Maps.source source.source).levelRecord level.val) mode := by
  obtain ⟨sameSource, sameLevel, sameMode, _, _, _, _, row, located, _, _, count⟩ :=
    Weights.build_local_sound source formed level mode cells budget index returned
  refine ⟨sameSource, sameLevel, sameMode, ?_⟩
  have mapped : (Maps.source source.source).levels[level.val]? = some (Maps.level row) := by
    simp only [Maps.source, List.getElem?_map, located, Option.map_some]
  have sameRow : (Maps.source source.source).levelRecord level.val = Maps.level row := by
    simp only [SharedSource.Source.levelRecord, mapped, Option.getD_some]
  exact count.trans (congrArg (fun row => Weights.rowCount row mode) sameRow.symm)

private theorem row_product (source : SharedSource.Source) (mode : weights.CountMode)
    (depth span : Nat) (covered : depth + span ≤ source.levels.length)
    (values : Fin span → Nat)
    (exactFactor : ∀ i, values i = Weights.rowCount (source.levelRecord (depth + i.val)) mode) :
    (List.ofFn values).prod = localProduct source mode depth span := by
  induction span generalizing depth with
  | zero => cases mode <;> simp [localProduct, SharedSource.Source.multiplicityProduct, SharedSource.Source.activeProduct]
  | succ span ih =>
      have live : depth < source.levels.length := by omega
      rw [List.ofFn_succ, List.prod_cons]
      have head := exactFactor 0
      simp only [Fin.val_zero, Nat.add_zero] at head
      have tail := ih (depth + 1) (by omega) (fun i => values i.succ) (by
        intro i
        have same := exactFactor i.succ
        simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using same)
      cases mode with
      | Full =>
          simp only [localProduct] at tail ⊢
          rw [source.multiplicityProduct_succ depth span live, head, tail]
          rfl
      | At endpoint =>
          simp only [localProduct] at tail ⊢
          rw [source.activeProduct_succ depth span endpoint.val live, head, tail]
          rfl

/-- Arbitrary initial cells and individual budgets remain in every actual-call premise. -/
theorem successful_product (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (depth span : Nat) (covered : depth + span ≤ (Maps.source source.source).levels.length)
    (mode : weights.CountMode) (levels : Fin span → Usize)
    (cells : Fin span → alloc.vec.Vec Usize) (budgets : Fin span → Usize)
    (indices : Fin span → weights.LocalWeights)
    (absolute : ∀ i, (levels i).val = depth + i.val)
    (returned : ∀ i, weights.build_local source (levels i) mode (cells i) (budgets i) = ok (.Ok (indices i))) :
    (∀ i, (indices i).source = source ∧ (indices i).level = levels i ∧ (indices i).mode = mode) ∧
    (List.ofFn (fun i => (indices i).total.val)).prod =
      localProduct (Maps.source source.source) mode depth span := by
  have facts := fun i => successful_factor source formed (levels i) mode (cells i) (budgets i) (indices i) (returned i)
  constructor
  · intro i
    exact ⟨(facts i).1, (facts i).2.1, (facts i).2.2.1⟩
  · apply row_product _ mode depth span covered
    intro i
    simpa only [absolute i] using (facts i).2.2.2

/-- Full descendant counts use only actual successful factors at the covered absolute levels. -/
theorem anchored_full (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (depth : Nat) (within : depth ≤ (Maps.source source.source).levels.length)
    (parent : (((Maps.source source.source).denote formed).take depth).Token) (target : Nat)
    (levels : Fin (min target (Maps.source source.source).levels.length - depth) → Usize)
    (cells : Fin (min target (Maps.source source.source).levels.length - depth) → alloc.vec.Vec Usize)
    (budgets : Fin (min target (Maps.source source.source).levels.length - depth) → Usize)
    (indices : Fin (min target (Maps.source source.source).levels.length - depth) → weights.LocalWeights)
    (absolute : ∀ i, (levels i).val = depth + i.val)
    (returned : ∀ i, weights.build_local source (levels i) .Full (cells i) (budgets i) = ok (.Ok (indices i))) :
    (((Maps.source source.source).denote formed).descendants depth
      (min target (Maps.source source.source).levels.length) parent).length =
      if min target (Maps.source source.source).levels.length < depth then 0 else
        (List.ofFn (fun i => (indices i).total.val)).prod := by
  rw [SharedSource.Source.anchored_length _ formed depth within parent target]
  split
  · rfl
  · exact (successful_product source formed depth _ (by omega) .Full levels cells budgets indices absolute returned).2.symm

/-- The same endpoint is used by every local call and by the actual prefix-release mask. -/
theorem anchored_endpoint (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (depth : Nat) (within : depth ≤ (Maps.source source.source).levels.length)
    (parent : (((Maps.source source.source).denote formed).take depth).Token) (target : Nat) (endpoint : Usize)
    (levels : Fin (min target (Maps.source source.source).levels.length - depth) → Usize)
    (cells : Fin (min target (Maps.source source.source).levels.length - depth) → alloc.vec.Vec Usize)
    (budgets : Fin (min target (Maps.source source.source).levels.length - depth) → Usize)
    (indices : Fin (min target (Maps.source source.source).levels.length - depth) → weights.LocalWeights)
    (absolute : ∀ i, (levels i).val = depth + i.val)
    (returned : ∀ i, weights.build_local source (levels i) (.At endpoint) (cells i) (budgets i) = ok (.Ok (indices i))) :
    (((Maps.source source.source).denote formed).timedDescendants depth
      (min target (Maps.source source.source).levels.length) endpoint.val parent).length =
      if min target (Maps.source source.source).levels.length < depth then 0 else
        if (((Maps.source source.source).denote formed).take depth).release parent ≤ endpoint.val then
          (List.ofFn (fun i => (indices i).total.val)).prod else 0 := by
  rw [SharedSource.Source.anchored_active_length _ formed depth within parent target endpoint.val]
  split
  · rfl
  · split
    · exact (successful_product source formed depth _ (by omega) (.At endpoint)
        levels cells budgets indices absolute returned).2.symm
    · rfl

end Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts

/- Exact public declaration axiom guards. -/

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts.localProduct' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts.localProduct

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts.successful_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts.successful_factor

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts.successful_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts.successful_product

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts.anchored_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts.anchored_full

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts.anchored_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.PrefixCounts.anchored_endpoint
