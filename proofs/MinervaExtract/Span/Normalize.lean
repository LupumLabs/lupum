import Mathlib.Data.List.SplitBy
import Span.Rows
import ListChain

/-!
Canonical normalization of ordered exceptional dots.

The input carries every fact needed to construct bounded runs. Normalization only
groups the exceptional list; the compact prefix remains represented by `floor`.
-/
namespace MinervaExtract.CanonicalRows

/-- Ordered exceptional dots above a compact prefix. -/
structure OrderedExceptions (ceiling : ℕ) where
  floor : {floor : ℕ // floor ≤ ceiling}
  values : List ℕ
  ordered : values.Pairwise (fun left right => left < right)
  aboveFloor : ∀ value ∈ values, floor.val + 1 < value
  bounded : ∀ value ∈ values, value ≤ ceiling

namespace OrderedExceptions

/-- Adjacent values belong to the same maximal run. -/
def Consecutive (left right : ℕ) : Bool :=
  decide (right = left + 1)

/-- One nonempty consecutive group with legal endpoints. -/
def GroupValid {ceiling : ℕ} (exceptions : OrderedExceptions ceiling)
    (group : List ℕ) : Prop :=
  group ≠ [] ∧
    group.IsChain (fun left right => right = left + 1) ∧
    ∀ value ∈ group,
      exceptions.floor.val + 1 < value ∧ value ≤ ceiling

private theorem group_mem_values {ceiling : ℕ}
    (exceptions : OrderedExceptions ceiling) {group : List ℕ}
    (groupMember : group ∈ exceptions.values.splitBy Consecutive)
    {value : ℕ} (valueMember : value ∈ group) :
    value ∈ exceptions.values := by
  rw [← List.flatten_splitBy Consecutive exceptions.values]
  exact List.mem_flatten.mpr ⟨group, groupMember, valueMember⟩

/-- Every group emitted by `splitBy` has the endpoint obligations needed by a run. -/
theorem group_valid {ceiling : ℕ} (exceptions : OrderedExceptions ceiling)
    {group : List ℕ}
    (groupMember : group ∈ exceptions.values.splitBy Consecutive) :
    exceptions.GroupValid group := by
  refine ⟨List.ne_nil_of_mem_splitBy groupMember, ?_, ?_⟩
  · have chain := List.isChain_of_mem_splitBy groupMember
    simpa [Consecutive, decide_eq_true_eq] using chain
  · intro value valueMember
    have member := group_mem_values exceptions groupMember valueMember
    exact ⟨exceptions.aboveFloor value member,
      exceptions.bounded value member⟩

private theorem head_le_getLast_of_consecutive {group : List ℕ}
    (nonempty : group ≠ [])
    (chain : group.IsChain (fun left right => right = left + 1)) :
    group.head nonempty ≤ group.getLast nonempty := by
  have increasing : group.IsChain (fun left right => left < right) :=
    chain.imp fun _ _ consecutive => by omega
  cases group with
  | nil => contradiction
  | cons head tail =>
      cases tail with
      | nil => simp
      | cons next rest =>
          have lastMember : (next :: rest).getLast (by simp) ∈ next :: rest :=
            List.getLast_mem _
          have beforeLast := MinervaExtract.ListChain.relCons increasing lastMember
          simpa using Nat.le_of_lt beforeLast

/-- Refine one consecutive group into a bounded closed run. -/
def groupRun {ceiling : ℕ} (exceptions : OrderedExceptions ceiling)
    (group : List ℕ) (valid : exceptions.GroupValid group) : Run ceiling :=
  ⟨{ lo := group.head valid.1, hi := group.getLast valid.1 }, by
    refine ⟨?_, head_le_getLast_of_consecutive valid.1 valid.2.1, ?_⟩
    · have above := (valid.2.2 _ (List.head_mem valid.1)).1
      exact Nat.zero_lt_of_lt (Nat.lt_trans (Nat.zero_lt_succ _) above)
    · exact (valid.2.2 _ (List.getLast_mem valid.1)).2⟩

/-- Maximal consecutive groups refined into canonical bounded runs. -/
def runs {ceiling : ℕ} (exceptions : OrderedExceptions ceiling) :
    List (Run ceiling) :=
  (exceptions.values.splitBy Consecutive).pmap
    (P := exceptions.GroupValid)
    (exceptions.groupRun)
    (fun _group groupMember => exceptions.group_valid groupMember)

private theorem mem_group_iff_between {group : List ℕ}
    (nonempty : group ≠ [])
    (chain : group.IsChain (fun left right => right = left + 1))
    (value : ℕ) :
    value ∈ group ↔ group.head nonempty ≤ value ∧
      value ≤ group.getLast nonempty := by
  induction group generalizing value with
  | nil => contradiction
  | cons head tail ih =>
      cases tail with
      | nil =>
          simp only [List.mem_singleton, List.head_cons, List.getLast_singleton]
          omega
      | cons next rest =>
          have nextValue : next = head + 1 := chain.rel
          have tailChain : (next :: rest).IsChain
              (fun left right => right = left + 1) :=
            MinervaExtract.ListChain.tail chain
          have tailNonempty : next :: rest ≠ [] := by simp
          rw [List.mem_cons]
          constructor
          · intro member
            rcases member with equal | member
            · subst value
              have increasing : (head :: next :: rest).IsChain
                  (fun left right => left < right) :=
                chain.imp fun _ _ consecutive => by omega
              have beforeLast := MinervaExtract.ListChain.relCons increasing
                (List.getLast_mem tailNonempty)
              constructor
              · exact Nat.le_refl _
              · rw [List.getLast_cons tailNonempty]
                exact Nat.le_of_lt beforeLast
            · have bounds := (ih tailNonempty tailChain value).mp member
              constructor
              · simpa only [List.head_cons] using
                  le_trans (by omega : head ≤ next) bounds.1
              · rw [List.getLast_cons tailNonempty]
                exact bounds.2
          · rintro ⟨lower, upper⟩
            by_cases equal : value = head
            · exact Or.inl equal
            · apply Or.inr
              apply (ih tailNonempty tailChain value).mpr
              constructor
              · simp only [List.head_cons] at lower
                simp only [List.head_cons]
                omega
              · rw [← List.getLast_cons tailNonempty]
                exact upper

/-- A refined group denotes exactly the values assigned to that group. -/
theorem groupRun_dots {ceiling : ℕ}
    (exceptions : OrderedExceptions ceiling) (group : List ℕ)
    (valid : exceptions.GroupValid group) :
    (exceptions.groupRun group valid).val.dots = group.toFinset := by
  ext value
  simp only [groupRun, ClosedRun.dots, Finset.mem_Icc, List.mem_toFinset]
  exact (mem_group_iff_between valid.1 valid.2.1 value).symm

private theorem groups_ordered {ceiling : ℕ}
    (exceptions : OrderedExceptions ceiling) :
    (exceptions.values.splitBy Consecutive).IsChain
      (fun left right =>
        ∀ x ∈ left.getLast?, ∀ y ∈ right.head?, x < y) := by
  have decomposition := (List.isChain_flatten
    (R := fun left right : ℕ => left < right)
    (List.nil_notMem_splitBy Consecutive exceptions.values)).mp (by
      rw [List.flatten_splitBy]
      exact MinervaExtract.ListChain.ofPairwise exceptions.ordered)
  exact decomposition.2

private theorem groups_separated {ceiling : ℕ}
    (exceptions : OrderedExceptions ceiling) :
    (exceptions.values.splitBy Consecutive).IsChain
      (fun left right =>
        (∃ hleft hright,
          Consecutive (left.getLast hleft) (right.head hright) = false) ∧
        ∀ x ∈ left.getLast?, ∀ y ∈ right.head?, x < y) := by
  have notAdjacent :=
    List.isChain_getLast_head_splitBy Consecutive exceptions.values
  have ordered := groups_ordered exceptions
  rw [List.isChain_iff_getElem] at notAdjacent ordered ⊢
  intro index inBounds
  exact ⟨notAdjacent index inBounds, ordered index inBounds⟩

/-- Normalized groups form the row carrier's separated-run chain. -/
theorem runs_chain {ceiling : ℕ}
    (exceptions : OrderedExceptions ceiling) :
    exceptions.runs.IsChain Run.Separated := by
  unfold runs
  apply MinervaExtract.ListChain.pmap
    (R := fun left right =>
      (∃ hleft hright,
        Consecutive (left.getLast hleft) (right.head hright) = false) ∧
      ∀ x ∈ left.getLast?, ∀ y ∈ right.head?, x < y)
    (S := Run.Separated)
  · intro left right leftValid rightValid boundary
    rcases boundary.1 with ⟨leftNonempty, rightNonempty, notAdjacent⟩
    have ordered := boundary.2
      (left.getLast leftValid.1) (List.getLast_mem_getLast? leftValid.1)
      (right.head rightValid.1) (List.head_mem_head? rightValid.1)
    unfold Run.Separated groupRun
    simp only [Consecutive, decide_eq_false_iff_not] at notAdjacent
    simpa only using (by omega :
      left.getLast leftValid.1 + 2 ≤ right.head rightValid.1)
  · exact groups_separated exceptions

private theorem run_member_iff_group {ceiling : ℕ}
    (exceptions : OrderedExceptions ceiling) {run : Run ceiling} :
    run ∈ exceptions.runs ↔
      ∃ group, ∃ groupMember :
        group ∈ exceptions.values.splitBy Consecutive,
        exceptions.groupRun group (exceptions.group_valid groupMember) = run := by
  unfold runs
  exact List.mem_pmap

/-- Normalized runs denote exactly the ordered exceptional values. -/
theorem exceptionDots_runs {ceiling : ℕ}
    (exceptions : OrderedExceptions ceiling) :
    Row.exceptionDots exceptions.runs = exceptions.values.toFinset := by
  ext value
  rw [Row.mem_exceptionDots, List.mem_toFinset]
  constructor
  · rintro ⟨run, runMember, lower, upper⟩
    rw [run_member_iff_group] at runMember
    obtain ⟨group, groupMember, rfl⟩ := runMember
    apply group_mem_values exceptions groupMember
    apply (mem_group_iff_between
      (exceptions.group_valid groupMember).1
      (exceptions.group_valid groupMember).2.1 value).mpr
    exact ⟨lower, upper⟩
  · intro valueMember
    rw [← List.flatten_splitBy Consecutive exceptions.values] at valueMember
    obtain ⟨group, groupMember, valueMember⟩ :=
      List.mem_flatten.mp valueMember
    let valid := exceptions.group_valid groupMember
    refine ⟨exceptions.groupRun group valid, ?_, ?_⟩
    · rw [run_member_iff_group]
      exact ⟨group, groupMember, rfl⟩
    · exact (mem_group_iff_between valid.1 valid.2.1 value).mp valueMember

/-- The canonical row represented by an ordered exception list. -/
def toRow {ceiling : ℕ} (exceptions : OrderedExceptions ceiling) : Row ceiling where
  floor := exceptions.floor
  runs := exceptions.runs

/-- Normalization discharges every relational row invariant. -/
theorem toRow_canonical {ceiling : ℕ}
    (exceptions : OrderedExceptions ceiling) :
    exceptions.toRow.Canonical := by
  constructor
  · intro run headMember
    have runMember : run ∈ exceptions.runs :=
      List.mem_of_mem_head? headMember
    rw [run_member_iff_group] at runMember
    obtain ⟨group, groupMember, rfl⟩ := runMember
    exact (exceptions.group_valid groupMember).2.2 _
      (List.head_mem (exceptions.group_valid groupMember).1) |>.1
  · exact exceptions.runs_chain

/-- Normalization preserves the compact prefix and every exceptional dot. -/
theorem toRow_dots {ceiling : ℕ}
    (exceptions : OrderedExceptions ceiling) :
    exceptions.toRow.dots =
      Finset.Icc 1 exceptions.floor.val ∪ exceptions.values.toFinset := by
  simp only [toRow, Row.dots]
  rw [exceptionDots_runs]

end OrderedExceptions
end MinervaExtract.CanonicalRows

/-! Normalization is theorem-only and adds no project axioms. -/

/-- info: 'MinervaExtract.CanonicalRows.OrderedExceptions.group_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.OrderedExceptions.group_valid

/-- info: 'MinervaExtract.CanonicalRows.OrderedExceptions.groupRun_dots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.OrderedExceptions.groupRun_dots

/-- info: 'MinervaExtract.CanonicalRows.OrderedExceptions.runs_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.OrderedExceptions.runs_chain

/-- info: 'MinervaExtract.CanonicalRows.OrderedExceptions.exceptionDots_runs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.OrderedExceptions.exceptionDots_runs

/-- info: 'MinervaExtract.CanonicalRows.OrderedExceptions.toRow_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.OrderedExceptions.toRow_canonical

/-- info: 'MinervaExtract.CanonicalRows.OrderedExceptions.toRow_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.OrderedExceptions.toRow_dots
