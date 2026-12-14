import Minerva.Experiments.WeightedFrames.DelayedMex

/-! # The delayed empty row from first arrivals

At potential `q`, strict empty futures have potentials `v` with `v + 2 ≤ q`.
Nonempty future indices enter through an external set. A finite ledger records
each rank together with its first potential. The original-frame obligation is
to identify its nonempty future indices with this external set.

The launch theorem checks two successive inputs. In the report's printed
launch test, the input at `t + 1` may also receive the delayed value at
`t - 1`. The second seed accounts for that value.
-/

namespace Minerva.Experiments.WeightedFrames.DelayedLedger

open DelayedMex

/-- The indices whose first arrivals are at most the current potential. -/
def arrivals (ledger : Finset (ℕ × ℕ)) (q : ℕ) : Finset ℕ :=
  (ledger.filter fun entry => entry.2 ≤ q).image Prod.fst

theorem arrivals_mono (ledger : Finset (ℕ × ℕ)) : Monotone (arrivals ledger) := by
  intro v q h k member
  obtain ⟨entry, seen, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨listed, eligible⟩ := Finset.mem_filter.mp seen
  exact Finset.mem_image.mpr ⟨entry, Finset.mem_filter.mpr ⟨listed, eligible.trans h⟩, rfl⟩

/-- The past with a strict delay of two, including at potentials zero and one. -/
def emptyPast (J : ℕ → ℕ) (q : ℕ) : Finset ℕ :=
  (Finset.range (q - 1)).image J

theorem mem_emptyPast {J : ℕ → ℕ} {q k : ℕ} :
    k ∈ emptyPast J q ↔ ∃ v, v + 2 ≤ q ∧ J v = k := by
  simp only [emptyPast, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨v, low, value⟩ => ⟨v, by omega, value⟩,
    fun ⟨v, low, value⟩ => ⟨v, by omega, value⟩⟩

/-- The complete strict-future input at an empty point. -/
def input (external : ℕ → Finset ℕ) (J : ℕ → ℕ) (q : ℕ) : Finset ℕ :=
  external q ∪ emptyPast J q

/-- The empty-row equation, with the true case retained during the prefix. -/
def IndexAt (external : ℕ → Finset ℕ) (holds : ℕ → Prop) (J : ℕ → ℕ) (q : ℕ) : Prop :=
  (holds q → J q = 1) ∧ (¬ holds q → J q = positiveMex (input external J q) + 1)

private theorem emptyPast_succ (J : ℕ → ℕ) {q : ℕ} (positive : 0 < q) :
    emptyPast J (q + 1) = insert (J (q - 1)) (emptyPast J q) := by
  simp only [emptyPast, show q + 1 - 1 = (q - 1) + 1 by omega, Finset.range_add_one,
    Finset.image_insert]

private theorem input_congr_before {external : ℕ → Finset ℕ} {J K : ℕ → ℕ} {q : ℕ}
    (agree : ∀ v < q, J v = K v) : input external J q = input external K q := by
  suffices emptyPast J q = emptyPast K q by rw [input, input, this]
  apply Finset.image_congr
  intro v member
  exact agree v (by have := Finset.mem_range.mp member; omega)

/-- A verified finite trace agrees with every row obeying the same equations,
including a prefix on which the observation may be true. -/
theorem agree_through {external : ℕ → Finset ℕ} {holds : ℕ → Prop} {J K : ℕ → ℕ}
    {cutoff : ℕ} (actual : ∀ q ≤ cutoff, IndexAt external holds J q)
    (trace : ∀ q ≤ cutoff, IndexAt external holds K q) :
    ∀ q ≤ cutoff, J q = K q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro bounded
    by_cases yes : holds q
    · rw [(actual q bounded).1 yes, (trace q bounded).1 yes]
    · rw [(actual q bounded).2 yes, (trace q bounded).2 yes,
        input_congr_before (fun v low => ih v low (low.le.trans bounded))]

/-- A stabilized state reads the complete accessible past and the one
still-delayed index. Its emissions agree with the original row at every later
potential. Only the suffix from `cutoff` must be false. -/
theorem frozen_emitted {external : ℕ → Finset ℕ} {holds : ℕ → Prop} {J : ℕ → ℕ}
    {cutoff : ℕ} (cutoff_pos : 0 < cutoff) (s : State)
    (rule : ∀ q, IndexAt external holds J q)
    (stable : ∀ q, cutoff ≤ q → external q = external cutoff)
    (false_tail : ∀ q, cutoff ≤ q → ¬ holds q)
    (seen : s.present = input external J cutoff)
    (pending : s.delayed = J (cutoff - 1)) (n : ℕ) :
    J (cutoff + n) = s.emitted n := by
  have orbit : ∀ i, (s.run i).present = input external J (cutoff + i) ∧
      (s.run i).delayed = J (cutoff + i - 1) := by
    intro i
    induction i with
    | zero =>
      simpa only [State.run_zero, Nat.add_zero] using And.intro seen pending
    | succ i ih =>
      rw [State.run_succ, State.step_present, State.step_delayed]
      have pos : 0 < cutoff + i := by omega
      have now : cutoff ≤ cutoff + i := by omega
      have next : cutoff ≤ cutoff + i + 1 := by omega
      constructor
      · rw [ih.1, ih.2, show cutoff + (i + 1) = cutoff + i + 1 by omega]
        simp only [input, emptyPast_succ J pos, stable _ next, stable _ now]
        ext k
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      · rw [show cutoff + (i + 1) - 1 = cutoff + i by omega,
          (rule _).2 (false_tail _ now)]
        simp only [State.emit, State.mex, ih.1]
  rw [(rule _).2 (false_tail _ (by omega))]
  simp only [State.emitted, State.emit, State.mex, (orbit n).1]

/-- Two adjacent seed inputs launch consecutive growth. The deadline prevents
later arrivals from going above the prefix before the empty row reaches them. -/
theorem launch {external : ℕ → Finset ℕ} {J : ℕ → ℕ} {t L : ℕ}
    (large : 2 ≤ L) (monotone : Monotone external)
    (rule : ∀ q, t ≤ q → J q = positiveMex (input external J q) + 1)
    (seed : input external J t = positivePrefix (L - 1))
    (next_seed : input external J (t + 1) = positivePrefix L)
    (deadline : ∀ n k, 2 ≤ n → k ∈ external (t + n) → 0 < k ∧ k ≤ L + n - 2) :
    ∀ n, J (t + n) = L + n := by
  have input_at (n : ℕ) : input external J (t + n) = positivePrefix (L + n - 1) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases early : n < 2
      · have cases : n = 0 ∨ n = 1 := by omega
        rcases cases with rfl | rfl
        · simpa using seed
        · simpa using next_seed
      · let q := t + n - 1
        have prev := ih (n - 1) (by omega)
        have prevprev := ih (n - 2) (by omega)
        have qeq : q = t + (n - 1) := by dsimp [q]; omega
        have next : q + 1 = t + n := by dsimp [q]; omega
        have delay : q - 1 = t + (n - 2) := by dsimp [q]; omega
        have rank : J (q - 1) = L + n - 2 := by
          rw [delay, rule _ (by omega), prevprev, positiveMex_prefix (by omega)]
          omega
        rw [← next, input, emptyPast_succ _ (by dsimp [q]; omega), rank]
        ext k
        simp only [Finset.mem_union, Finset.mem_insert, mem_prefix]
        constructor
        · rintro (arrived | delayed | past)
          · rw [next] at arrived
            have := deadline n k (by omega) arrived
            omega
          · omega
          · have old : k ∈ input external J q := Finset.mem_union_right _ past
            rw [qeq, prev, mem_prefix] at old
            omega
        · intro bounded
          by_cases last : k = L + n - 2
          · exact Or.inr (Or.inl last)
          · have old : k ∈ input external J q := by
              rw [qeq, prev, mem_prefix]
              omega
            rcases Finset.mem_union.mp old with arrived | past
            · exact Or.inl (monotone (by omega : q ≤ q + 1) arrived)
            · exact Or.inr (Or.inr past)
  intro n
  rw [rule _ (by omega), input_at n, positiveMex_prefix (by omega)]
  omega

private theorem image_fin_eq_emptyPast (J : ℕ → ℕ) (q : ℕ) :
    (Finset.univ : Finset (Fin (q - 1))).image (fun v => J v.val) = emptyPast J q := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_emptyPast]
  exact ⟨fun ⟨v, value⟩ => ⟨v, by have := v.isLt; omega, value⟩,
    fun ⟨v, low, value⟩ => ⟨⟨v, by omega⟩, value⟩⟩

open Classical in
/-- The row generated by the arrivals and the empty observation, by recursion
on potential. A finite trace can be checked independently of this recursion. -/
noncomputable def row (external : ℕ → Finset ℕ) (holds : ℕ → Prop) (q : ℕ) : ℕ :=
  if holds q then 1 else positiveMex (external q ∪
    ((Finset.univ : Finset (Fin (q - 1))).image (fun v => row external holds v.val))) + 1
termination_by q
decreasing_by have := v.isLt; omega

theorem row_rule (external : ℕ → Finset ℕ) (holds : ℕ → Prop) (q : ℕ) :
    IndexAt external holds (row external holds) q := by
  constructor
  · intro yes
    conv_lhs => rw [row, if_pos yes]
  · intro no
    conv_lhs => rw [row, if_neg no]
    rw [image_fin_eq_emptyPast]
    rfl

/-! ## The two ledgers

The pairs are (rank, threshold) from `.typ`, lines 307–322 and 407–426.
The report's `verify.py` reconstructs the finite nonempty quotient from the
weights and principal generators and checks the rank of every class against
`certificates/primary.json` and `certificates/control.json`. The Lean checks
below start from those first arrivals and check the delayed empty row.
-/

def primaryArrivals : Finset (ℕ × ℕ) :=
  {(1, 2), (2, 11), (3, 30), (4, 13), (5, 38), (6, 30), (7, 38), (8, 39), (9, 41), (10, 41)}

def controlArrivals : Finset (ℕ × ℕ) :=
  {(1, 2), (2, 7), (3, 9), (4, 9), (5, 20), (6, 11), (7, 20), (8, 21), (10, 23)}

def primaryIndex (q : ℕ) : ℕ :=
  if q < 2 then 2 else if q < 30 then 4 else if q < 38 then 6 else q - 29

def controlIndex (q : ℕ) : ℕ :=
  if q < 2 then 2 else if q < 9 then 4 else if q < 20 then 6 else q - 11

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem primary_checks : ∀ q : Fin 42,
    primaryIndex q = positiveMex (input (arrivals primaryArrivals) primaryIndex q) + 1 := by
  decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem control_checks : ∀ q : Fin 24,
    controlIndex q = positiveMex (input (arrivals controlArrivals) controlIndex q) + 1 := by
  decide

theorem primary_launch_checks :
    input (arrivals primaryArrivals) primaryIndex 38 = positivePrefix 8 ∧
    input (arrivals primaryArrivals) primaryIndex 39 = positivePrefix 9 ∧
    primaryIndex 37 = 6 ∧
    10 ∉ arrivals primaryArrivals 40 ∧ 10 ∈ arrivals primaryArrivals 41 := by
  decide

theorem control_launch_checks :
    input (arrivals controlArrivals) controlIndex 20 = positivePrefix 8 ∧
    input (arrivals controlArrivals) controlIndex 21 = positivePrefix 9 ∧
    controlIndex 19 = 6 ∧
    10 ∉ arrivals controlArrivals 22 ∧ 10 ∈ arrivals controlArrivals 23 := by
  decide

private theorem primary_deadline (n k : ℕ) (late : 2 ≤ n)
    (member : k ∈ arrivals primaryArrivals (38 + n)) : 0 < k ∧ k ≤ 9 + n - 2 := by
  obtain ⟨⟨rank, time⟩, visible, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨listed, ready⟩ := Finset.mem_filter.mp visible
  simp only [primaryArrivals, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at listed
  dsimp at ready ⊢
  omega

private theorem control_deadline (n k : ℕ) (late : 2 ≤ n)
    (member : k ∈ arrivals controlArrivals (20 + n)) : 0 < k ∧ k ≤ 9 + n - 2 := by
  obtain ⟨⟨rank, time⟩, visible, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨listed, ready⟩ := Finset.mem_filter.mp visible
  simp only [controlArrivals, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at listed
  dsimp at ready ⊢
  omega

theorem primary_eq {J : ℕ → ℕ}
    (rule : ∀ q, IndexAt (arrivals primaryArrivals) (fun _ => False) J q) (q : ℕ) :
    J q = primaryIndex q := by
  have agree := agree_through (cutoff := 41) (fun v _ => rule v) (J := J) (K := primaryIndex)
    (fun v hv => ⟨False.elim, fun _ => primary_checks ⟨v, by omega⟩⟩)
  by_cases early : q < 38
  · exact agree q (by omega)
  · have seed : input (arrivals primaryArrivals) J 38 = positivePrefix (9 - 1) :=
      (input_congr_before (fun v low => agree v (by omega))).trans primary_launch_checks.1
    have next_seed : input (arrivals primaryArrivals) J 39 = positivePrefix 9 :=
      (input_congr_before (fun v low => agree v (by omega))).trans primary_launch_checks.2.1
    have value := launch (by decide) (arrivals_mono primaryArrivals)
      (fun v _ => (rule v).2 id) seed next_seed primary_deadline (q - 38)
    rw [show 38 + (q - 38) = q by omega] at value
    simp only [primaryIndex, if_neg (show ¬ q < 2 by omega),
      if_neg (show ¬ q < 30 by omega), if_neg early]
    omega

theorem control_eq {J : ℕ → ℕ}
    (rule : ∀ q, IndexAt (arrivals controlArrivals) (fun _ => False) J q) (q : ℕ) :
    J q = controlIndex q := by
  have agree := agree_through (cutoff := 23) (fun v _ => rule v) (J := J) (K := controlIndex)
    (fun v hv => ⟨False.elim, fun _ => control_checks ⟨v, by omega⟩⟩)
  by_cases early : q < 20
  · exact agree q (by omega)
  · have seed : input (arrivals controlArrivals) J 20 = positivePrefix (9 - 1) :=
      (input_congr_before (fun v low => agree v (by omega))).trans control_launch_checks.1
    have next_seed : input (arrivals controlArrivals) J 21 = positivePrefix 9 :=
      (input_congr_before (fun v low => agree v (by omega))).trans control_launch_checks.2.1
    have value := launch (by decide) (arrivals_mono controlArrivals)
      (fun v _ => (rule v).2 id) seed next_seed control_deadline (q - 20)
    rw [show 20 + (q - 20) = q by omega] at value
    simp only [controlIndex, if_neg (show ¬ q < 2 by omega),
      if_neg (show ¬ q < 9 by omega), if_neg early]
    omega

/-- The generated primary row has the checked prefix and linear tail. -/
theorem primary_row_eq (q : ℕ) :
    row (arrivals primaryArrivals) (fun _ => False) q = primaryIndex q :=
  primary_eq (row_rule _ _) q

/-- The generated control row has the checked prefix and linear tail. -/
theorem control_row_eq (q : ℕ) :
    row (arrivals controlArrivals) (fun _ => False) q = controlIndex q :=
  control_eq (row_rule _ _) q

private def barrier : State where
  present := {1, 3}
  delayed := 2
  present_pos := by
    intro k member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    omega
  delayed_pos := by decide

/-- The delayed value can equal the current mex while an existing larger
value prevents indefinite growth on the frozen recurrence. -/
theorem barrier_breaks_gap_only :
    ∃ s : State, s.delayed = s.mex ∧ ¬ s.Unbounded := by
  have fills : barrier.delayed = barrier.mex := by decide
  refine ⟨barrier, fills, fun unbounded => ?_⟩
  have test := (State.unbounded_iff_tailTest barrier).mp unbounded
  have prefix_shape : barrier.present = positivePrefix 2 :=
    test.2.trans (congrArg positivePrefix fills.symm)
  have barrier_member : 3 ∈ barrier.present := by decide
  rw [prefix_shape] at barrier_member
  exact (by decide : 3 ∉ positivePrefix 2) barrier_member

/-- The primary row repeats index six immediately before a late external
arrival restarts it. This plateau occurs before stabilization. -/
theorem primary_restarts_before_stabilization :
    let J := row (arrivals primaryArrivals) (fun _ => False)
    J 36 = 6 ∧ J 37 = 6 ∧ J 38 = 9 ∧ ∀ n, J (38 + n) = 9 + n := by
  dsimp only
  simp only [primary_row_eq]
  refine ⟨by decide, by decide, by decide, fun n => ?_⟩
  simp only [primaryIndex, if_neg (show ¬ 38 + n < 2 by omega),
    if_neg (show ¬ 38 + n < 30 by omega), if_neg (show ¬ 38 + n < 38 by omega)]
  omega

end Minerva.Experiments.WeightedFrames.DelayedLedger

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.arrivals_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.arrivals_mono

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.mem_emptyPast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.mem_emptyPast

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.agree_through' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.agree_through

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.frozen_emitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.frozen_emitted

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.launch

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.row_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.row_rule

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.primary_launch_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.primary_launch_checks

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.control_launch_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.control_launch_checks

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.primary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.primary_eq

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.control_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.control_eq

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.primary_row_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.primary_row_eq

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.control_row_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.control_row_eq

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.barrier_breaks_gap_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.barrier_breaks_gap_only

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.primary_restarts_before_stabilization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.primary_restarts_before_stabilization
