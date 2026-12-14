import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! A recurrence on finite sets for the stabilized false tail. The input
at each step is a finite set of positive indices and the preceding output. The
current output is one more than the first positive gap. Inserting the preceding
output gives the next input set. Applications to frames must establish this
recurrence for their chosen observation and starting potential. -/

namespace Minerva.Experiments.WeightedFrames.DelayedMex

/-- The positive indices strictly below `m`. -/
def positivePrefix (m : ℕ) : Finset ℕ := Finset.Ico 1 m

@[simp] theorem mem_prefix {m k : ℕ} : k ∈ positivePrefix m ↔ 0 < k ∧ k < m := Finset.mem_Ico

private theorem insert_prefix {m : ℕ} (positive : 0 < m) :
    insert m (positivePrefix m) = positivePrefix (m + 1) := by
  ext k
  simp only [Finset.mem_insert, mem_prefix]
  omega

private def candidates (P : Finset ℕ) : Finset ℕ := Finset.Icc 1 (P.card + 1) \ P

private theorem candidates_nonempty (P : Finset ℕ) : (candidates P).Nonempty := by
  apply Finset.sdiff_nonempty.mpr
  intro included
  have card := Finset.card_le_card included
  rw [Nat.card_Icc] at card
  omega

/-- The least positive natural not in `P`. Among the first `P.card + 1`
positive naturals, at least one is absent. -/
def positiveMex (P : Finset ℕ) : ℕ := (candidates P).min' (candidates_nonempty P)

private theorem positiveMex_mem_candidates (P : Finset ℕ) :
    positiveMex P ∈ candidates P := Finset.min'_mem _ _

theorem positiveMex_pos (P : Finset ℕ) : 0 < positiveMex P :=
  (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (positiveMex_mem_candidates P)).1).1

theorem positiveMex_not_mem (P : Finset ℕ) : positiveMex P ∉ P :=
  (Finset.mem_sdiff.mp (positiveMex_mem_candidates P)).2

theorem positiveMex_le_card_succ (P : Finset ℕ) : positiveMex P ≤ P.card + 1 :=
  (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (positiveMex_mem_candidates P)).1).2

theorem mem_of_pos_lt_positiveMex {P : Finset ℕ} {k : ℕ} (positive : 0 < k)
    (smaller : k < positiveMex P) : k ∈ P := by
  by_cases member : k ∈ P
  · exact member
  · have candidate : k ∈ candidates P := Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨positive, smaller.le.trans (positiveMex_le_card_succ P)⟩, member⟩
    exact (smaller.not_ge (Finset.min'_le _ _ candidate)).elim

/-- A missing positive index with every smaller positive index present is the mex. -/
theorem positiveMex_eq_of_gap {P : Finset ℕ} {m : ℕ} (positive : 0 < m)
    (missing : m ∉ P) (below : ∀ k, 0 < k → k < m → k ∈ P) : positiveMex P = m := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun smaller => missing (mem_of_pos_lt_positiveMex positive smaller)
  · exact Nat.le_of_not_gt fun smaller =>
      positiveMex_not_mem P (below _ (positiveMex_pos P) smaller)

theorem positiveMex_prefix {m : ℕ} (positive : 0 < m) : positiveMex (positivePrefix m) = m :=
  positiveMex_eq_of_gap positive (fun member => m.lt_irrefl (mem_prefix.mp member).2)
    (fun _ pos smaller => mem_prefix.mpr ⟨pos, smaller⟩)

theorem positiveMex_mono {P Q : Finset ℕ} (included : P ⊆ Q) : positiveMex P ≤ positiveMex Q :=
  Nat.le_of_not_gt fun smaller =>
    positiveMex_not_mem Q (included (mem_of_pos_lt_positiveMex (positiveMex_pos Q) smaller))

/-- `present` is the current input set and `delayed` is the preceding output. -/
@[ext] structure State where
  present : Finset ℕ
  delayed : ℕ
  present_pos : ∀ k ∈ present, 0 < k
  delayed_pos : 0 < delayed

namespace State

def mex (s : State) : ℕ := positiveMex s.present

def emit (s : State) : ℕ := s.mex + 1

theorem mex_pos (s : State) : 0 < s.mex := positiveMex_pos _

theorem mex_not_mem (s : State) : s.mex ∉ s.present := positiveMex_not_mem _

theorem prefix_subset_present (s : State) : positivePrefix s.mex ⊆ s.present := by
  intro k member
  obtain ⟨positive, smaller⟩ := mem_prefix.mp member
  exact mem_of_pos_lt_positiveMex positive smaller

/-- Insert the delayed value and carry the current output to the next step. -/
def step (s : State) : State where
  present := insert s.delayed s.present
  delayed := s.emit
  present_pos := by
    intro k member
    rcases Finset.mem_insert.mp member with rfl | old
    · exact s.delayed_pos
    · exact s.present_pos _ old
  delayed_pos := Nat.succ_pos _

@[simp] theorem step_present (s : State) : s.step.present = insert s.delayed s.present := rfl

@[simp] theorem step_delayed (s : State) : s.step.delayed = s.emit := rfl

/-- The state after `n` stabilized updates. -/
def run (s : State) : ℕ → State
  | 0 => s
  | n + 1 => (s.run n).step

@[simp] theorem run_zero (s : State) : s.run 0 = s := rfl

@[simp] theorem run_succ (s : State) (n : ℕ) : s.run (n + 1) = (s.run n).step := rfl

theorem run_add (s : State) (i j : ℕ) : s.run (i + j) = (s.run i).run j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, run_succ, run_succ, ih]

private theorem run_succ_eq_run_step (s : State) (n : ℕ) : s.run (n + 1) = s.step.run n := by
  rw [Nat.add_comm, run_add]
  rfl

/-- The output at offset `n` from the selected stabilized state. -/
def emitted (s : State) (n : ℕ) : ℕ := (s.run n).emit

theorem emitted_mono (s : State) : Monotone s.emitted :=
  monotone_nat_of_le_succ fun n =>
    Nat.succ_le_succ (positiveMex_mono (Finset.subset_insert (s.run n).delayed _))

/-- The delayed value fills the first gap, and the input is exactly the positive
prefix below the gap. -/
def TailTest (s : State) : Prop := s.delayed = s.mex ∧ s.present = positivePrefix s.mex

instance (s : State) : Decidable s.TailTest := by
  unfold TailTest
  infer_instance

def Unbounded (s : State) : Prop := ∀ bound : ℕ, ∃ n : ℕ, bound < s.emitted n

def EventuallyConstant (s : State) : Prop :=
  ∃ start : ℕ, ∀ n : ℕ, s.emitted (start + n) = s.emitted start

variable {s : State}

private theorem mex_step_eq_of_delayed_ne_mex (missed : s.delayed ≠ s.mex) :
    s.step.mex = s.mex := by
  apply positiveMex_eq_of_gap s.mex_pos
  · intro member
    rcases Finset.mem_insert.mp member with equal | old
    · exact missed equal.symm
    · exact s.mex_not_mem old
  · intro k positive smaller
    exact Finset.mem_insert_of_mem (s.prefix_subset_present (mem_prefix.mpr ⟨positive, smaller⟩))

/-- If the delayed insertion misses the first gap, all outputs equal the current
one. From the next state the same output is also the delayed value. -/
theorem emitted_eq_of_delayed_ne_mex (missed : s.delayed ≠ s.mex) (n : ℕ) :
    s.emitted n = s.emit := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have same := mex_step_eq_of_delayed_ne_mex missed
    have nextMissed : s.step.delayed ≠ s.step.mex := by
      rw [step_delayed, same, emit]
      exact Nat.succ_ne_self _
    rw [emitted, run_succ_eq_run_step, ← emitted, ih nextMissed, emit, same]
    rfl

private theorem mex_step_eq_add_one (fills : s.delayed = s.mex)
    (nextMissing : s.mex + 1 ∉ s.present) : s.step.mex = s.mex + 1 := by
  apply positiveMex_eq_of_gap (Nat.succ_pos _)
  · rw [step_present, fills, Finset.mem_insert]
    exact fun h => h.elim (fun equal => Nat.succ_ne_self _ equal) nextMissing
  · intro k positive smaller
    by_cases equal : k = s.mex
    · rw [step_present, fills, equal]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (s.prefix_subset_present (mem_prefix.mpr ⟨positive, by omega⟩))

-- Each successful step before an occupied index advances the gap by one.
-- When the next index is occupied, the new delayed value is already present.
private theorem mismatch_by_offset (s : State) (n : ℕ) (barrier : s.mex + n ∈ s.present) :
    ∃ k ≤ n, (s.run k).delayed ≠ (s.run k).mex := by
  induction n generalizing s with
  | zero => exact (s.mex_not_mem (by simpa only [Nat.add_zero] using barrier)).elim
  | succ n ih =>
    by_cases encountered : s.mex + 1 ∈ s.present
    · refine ⟨1, Nat.succ_pos n, ?_⟩
      change s.step.delayed ≠ s.step.mex
      intro same
      have member : s.step.delayed ∈ s.step.present := Finset.mem_insert_of_mem encountered
      exact s.step.mex_not_mem (same ▸ member)
    by_cases fills : s.delayed = s.mex
    · have nextBarrier : s.step.mex + n ∈ s.step.present := by
        rw [mex_step_eq_add_one fills encountered, Nat.add_right_comm]
        exact Finset.mem_insert_of_mem barrier
      obtain ⟨k, within, missed⟩ := ih s.step nextBarrier
      exact ⟨k + 1, Nat.succ_le_succ within, by simpa only [run_succ_eq_run_step] using missed⟩
    · exact ⟨0, Nat.zero_le _, fills⟩

/-- Any occupied index `b` above the gap forces the outputs to become constant
within `b - s.mex` updates. -/
theorem eventuallyConstant_of_mem_above_mex {b : ℕ} (member : b ∈ s.present)
    (above : s.mex < b) : ∃ start ≤ b - s.mex, ∀ n, s.emitted (start + n) = s.emitted start := by
  have barrier : s.mex + (b - s.mex) ∈ s.present := by
    simpa only [Nat.add_sub_of_le above.le] using member
  obtain ⟨start, within, missed⟩ := s.mismatch_by_offset _ barrier
  refine ⟨start, within, fun n => ?_⟩
  simpa only [emitted, run_add] using emitted_eq_of_delayed_ne_mex missed n

private theorem tailTest_step (passes : s.TailTest) :
    s.step.TailTest ∧ s.step.mex = s.mex + 1 := by
  obtain ⟨fills, shape⟩ := passes
  have nextShape : s.step.present = positivePrefix (s.mex + 1) := by
    rw [step_present, fills, shape, insert_prefix s.mex_pos]
  have nextMex : s.step.mex = s.mex + 1 := by
    rw [mex, nextShape, positiveMex_prefix (Nat.succ_pos _)]
  exact ⟨⟨by rw [step_delayed, emit, nextMex], by rw [nextMex, nextShape]⟩, nextMex⟩

/-- A state passing the tail test emits consecutive values from the current
output onward. -/
theorem emitted_eq_add_of_tailTest (passes : s.TailTest) (n : ℕ) :
    s.emitted n = s.mex + 1 + n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨nextPasses, nextMex⟩ := tailTest_step passes
    rw [emitted, run_succ_eq_run_step, ← emitted, ih nextPasses, nextMex]
    omega

private theorem eventuallyConstant_of_not_tailTest (fails : ¬ s.TailTest) :
    s.EventuallyConstant := by
  by_cases fills : s.delayed = s.mex
  · have beyond : ¬ s.present ⊆ positivePrefix s.mex := fun included =>
      fails ⟨fills, Finset.Subset.antisymm included s.prefix_subset_present⟩
    obtain ⟨b, member, outside⟩ := Finset.not_subset.mp beyond
    have positive := s.present_pos b member
    have different : b ≠ s.mex := fun equal => s.mex_not_mem (equal ▸ member)
    have above : s.mex < b := by
      rw [mem_prefix] at outside
      omega
    obtain ⟨start, _, constant⟩ := eventuallyConstant_of_mem_above_mex member above
    exact ⟨start, constant⟩
  · refine ⟨0, fun n => ?_⟩
    simpa only [Nat.zero_add, emitted, run_zero] using emitted_eq_of_delayed_ne_mex fills n

private theorem not_unbounded_of_eventuallyConstant (fixed : s.EventuallyConstant) :
    ¬ s.Unbounded := by
  obtain ⟨start, constant⟩ := fixed
  intro unbounded
  obtain ⟨n, bigger⟩ := unbounded (s.emitted start)
  rcases Nat.le_total n start with before | after
  · exact bigger.not_ge (s.emitted_mono before)
  · obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le after
    exact bigger.not_ge (constant offset).le

/-- Exact unboundedness test for every admissible stabilized state. -/
theorem unbounded_iff_tailTest (s : State) : s.Unbounded ↔ s.TailTest := by
  constructor
  · intro unbounded
    by_cases passes : s.TailTest
    · exact passes
    · exact (not_unbounded_of_eventuallyConstant (eventuallyConstant_of_not_tailTest passes)
        unbounded).elim
  · intro passes bound
    refine ⟨bound, ?_⟩
    rw [emitted_eq_add_of_tailTest passes]
    omega

/-- Failure of the tail test is equivalent to eventual constancy. -/
theorem eventuallyConstant_iff_not_tailTest (s : State) : s.EventuallyConstant ↔ ¬ s.TailTest :=
  ⟨fun fixed passes => not_unbounded_of_eventuallyConstant fixed (s.unbounded_iff_tailTest.mpr passes),
    eventuallyConstant_of_not_tailTest⟩

private theorem not_tailTest_step (fails : ¬ s.TailTest) : ¬ s.step.TailTest := by
  intro passes
  apply fails (s.unbounded_iff_tailTest.mp ?_)
  intro bound
  obtain ⟨n, bigger⟩ := s.step.unbounded_iff_tailTest.mpr passes bound
  exact ⟨n + 1, by simpa only [emitted, run_succ_eq_run_step] using bigger⟩

private theorem emit_le_of_present_le {M : ℕ} (bounded : ∀ k ∈ s.present, k ≤ M) :
    s.emit ≤ M + 2 := by
  have mexBound : s.mex ≤ M + 1 := Nat.le_of_not_gt fun above =>
    Nat.not_succ_le_self M (bounded _ (mem_of_pos_lt_positiveMex (Nat.succ_pos M) above))
  exact Nat.succ_le_succ mexBound

/-- If the tail test fails and all initially present indices are at most `M`,
every emitted index is at most `M + 2`. -/
theorem emitted_le_of_not_tailTest {M : ℕ} (bounded : ∀ k ∈ s.present, k ≤ M)
    (fails : ¬ s.TailTest) (n : ℕ) : s.emitted n ≤ M + 2 := by
  induction n generalizing s with
  | zero => exact emit_le_of_present_le bounded
  | succ n ih =>
    by_cases fills : s.delayed = s.mex
    · have delayedBound : s.delayed ≤ M := by
        rw [fills]
        apply Nat.le_of_not_gt
        intro above
        have included : s.present ⊆ positivePrefix s.mex := fun k member =>
          mem_prefix.mpr ⟨s.present_pos k member, (bounded k member).trans_lt above⟩
        exact fails ⟨fills, Finset.Subset.antisymm included s.prefix_subset_present⟩
      have nextBound : ∀ k ∈ s.step.present, k ≤ M := by
        intro k member
        rcases Finset.mem_insert.mp member with rfl | old
        · exact delayedBound
        · exact bounded _ old
      simpa only [emitted, run_succ_eq_run_step] using ih nextBound (not_tailTest_step fails)
    · rw [emitted_eq_of_delayed_ne_mex fills]
      exact emit_le_of_present_le bounded

end State

end Minerva.Experiments.WeightedFrames.DelayedMex

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedMex.positiveMex_eq_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedMex.positiveMex_eq_of_gap

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedMex.State.emitted_eq_of_delayed_ne_mex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedMex.State.emitted_eq_of_delayed_ne_mex

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedMex.State.eventuallyConstant_of_mem_above_mex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedMex.State.eventuallyConstant_of_mem_above_mex

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedMex.State.emitted_eq_add_of_tailTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedMex.State.emitted_eq_add_of_tailTest

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedMex.State.unbounded_iff_tailTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedMex.State.unbounded_iff_tailTest

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedMex.State.eventuallyConstant_iff_not_tailTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedMex.State.eventuallyConstant_iff_not_tailTest

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedMex.State.emitted_le_of_not_tailTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedMex.State.emitted_le_of_not_tailTest
