import Minerva.Experiments.RunKoszul.ResourceProfile

/-!
# Credit summaries of a single helper chain

A retained point consists of an activation bound and the load at one actual
prefix. A valid cover retains a point below each actual prefix point.
Threshold queries and concatenation use only the stored summary. For named
replay, an index identifies a prefix of the original helper word.
-/

namespace Minerva.Experiments.RunKoszul.ResourceCredit

def PrefixPoint.Within (point : PrefixPoint) (slack threshold : Load) : Prop :=
  point.activation ≤ slack ∧ point.load ≤ threshold

instance (point : PrefixPoint) (slack threshold : Load) :
    Decidable (point.Within slack threshold) :=
  inferInstanceAs (Decidable (point.activation ≤ slack ∧ point.load ≤ threshold))

theorem PrefixPoint.Within.mono {point : PrefixPoint} {slack threshold slack' threshold' : Load}
    (within : point.Within slack threshold) (activation : slack ≤ slack')
    (load : threshold ≤ threshold') : point.Within slack' threshold' :=
  ⟨within.1.trans activation, within.2.trans load⟩

/-- The right chain starts with the left chain's total and its accumulated peak. -/
def PrefixPoint.shift (point : PrefixPoint) (total previousPeak : Load) : PrefixPoint :=
  ⟨previousPeak ⊔ (total + point.activation), total + point.load⟩

theorem PrefixPoint.shift_within (point : PrefixPoint) (total previousPeak slack threshold : Load) :
    (point.shift total previousPeak).Within slack threshold ↔
      previousPeak ≤ slack ∧ point.Within (slack - total) (threshold - total) := by
  simp only [shift, Within, sup_le_iff, add_le_iff_le_sub, and_assoc]

theorem PrefixPoint.shift_mono {point upper : PrefixPoint} {total previousPeak : Load}
    (dominated : point.Within upper.activation upper.load) :
    (point.shift total previousPeak).Within
      (upper.shift total previousPeak).activation (upper.shift total previousPeak).load := by
  have addMono {a b : Load} (bound : a ≤ b) : total + a ≤ total + b := by
    apply add_le_iff_le_sub.mpr
    simpa [add_comm total b] using bound
  exact ⟨sup_le_sup_left (addMono dominated.1) previousPeak, addMono dominated.2⟩

theorem prefixPoint_append_left (left right : List Load) {i : Nat}
    (bound : i ≤ left.length) : prefixPoint (left ++ right) i = prefixPoint left i := by
  simp only [prefixPoint, prefixLoad, List.take_append_of_le_length bound]

theorem prefixPoint_append_right (left right : List Load) (j : Nat) :
    prefixPoint (left ++ right) (left.length + j) =
      (prefixPoint right j).shift left.sum (peak left) := by
  simp only [prefixPoint, PrefixPoint.shift, prefixLoad, List.take_length_add_append,
    peak_append, List.sum_append]

/-- The threshold criterion over all actual prefix indices, including zero. -/
def PrefixCredit (charges : List Load) (slack threshold : Load) : Prop :=
  ∃ i ≤ charges.length, (prefixPoint charges i).Within slack threshold

theorem PrefixCredit.mono {charges : List Load} {slack threshold slack' threshold' : Load}
    (credit : PrefixCredit charges slack threshold) (activation : slack ≤ slack')
    (load : threshold ≤ threshold') : PrefixCredit charges slack' threshold' := by
  obtain ⟨i, bound, within⟩ := credit
  exact ⟨i, bound, within.mono activation load⟩

structure RetainedPrefix where
  index : Nat
  point : PrefixPoint
  deriving DecidableEq

structure CreditSummary where
  length : Nat
  total : Load
  peak : Load
  points : List RetainedPrefix

namespace CreditSummary

/-- Every stored point is real and the points cover the actual profile by dominance. -/
structure ValidFor (summary : CreditSummary) (charges : List Load) : Prop where
  length_eq : summary.length = charges.length
  total_eq : summary.total = charges.sum
  peak_eq : summary.peak = ResourceCredit.peak charges
  realizes : ∀ witness ∈ summary.points,
    witness.index ≤ charges.length ∧ witness.point = prefixPoint charges witness.index
  covers : ∀ i ≤ charges.length, ∃ witness ∈ summary.points,
    witness.point.Within (prefixPoint charges i).activation (prefixPoint charges i).load

/-- The entire profile is a valid cover and a reference input for pruning. -/
def ofCharges (charges : List Load) : CreditSummary where
  length := charges.length
  total := charges.sum
  peak := ResourceCredit.peak charges
  points := (List.range (charges.length + 1)).map fun i => ⟨i, prefixPoint charges i⟩

theorem ofCharges_valid (charges : List Load) : (ofCharges charges).ValidFor charges where
  length_eq := rfl
  total_eq := rfl
  peak_eq := rfl
  realizes := by
    intro witness member
    obtain ⟨i, bound, rfl⟩ := List.mem_map.mp member
    exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp bound), rfl⟩
  covers := by
    intro i bound
    exact ⟨⟨i, prefixPoint charges i⟩,
      List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_iff.mpr bound), rfl⟩, le_rfl, le_rfl⟩

def HasCredit (summary : CreditSummary) (slack threshold : Load) : Prop :=
  ∃ witness ∈ summary.points, witness.point.Within slack threshold

theorem ValidFor.hasCredit_iff {summary : CreditSummary} {charges : List Load}
    (valid : summary.ValidFor charges) (slack threshold : Load) :
    summary.HasCredit slack threshold ↔ PrefixCredit charges slack threshold := by
  constructor
  · rintro ⟨witness, member, within⟩
    obtain ⟨bound, same⟩ := valid.realizes witness member
    exact ⟨witness.index, bound, same ▸ within⟩
  · rintro ⟨i, bound, within⟩
    obtain ⟨witness, member, dominated⟩ := valid.covers i bound
    exact ⟨witness, member, dominated.mono within.1 within.2⟩

/-- The summary can return a numeric witness without reading the original helper. -/
def findCredit? (summary : CreditSummary) (slack threshold : Load) : Option RetainedPrefix :=
  summary.points.find? fun witness => decide (witness.point.Within slack threshold)

theorem ValidFor.findCredit_isSome_iff {summary : CreditSummary} {charges : List Load}
    (valid : summary.ValidFor charges) (slack threshold : Load) :
    (summary.findCredit? slack threshold).isSome ↔ PrefixCredit charges slack threshold := by
  simpa only [findCredit?, List.find?_isSome, decide_eq_true_eq, HasCredit]
    using valid.hasCredit_iff slack threshold

/-- Given the original named chain, a returned index recovers its exact prefix
and the two charge statistics of that same prefix. -/
theorem ValidFor.findCredit_named_prefix {Name : Type*} (charge : Name → Load)
    {word : List Name} {summary : CreditSummary} {slack threshold : Load}
    (valid : summary.ValidFor (word.map charge)) {witness : RetainedPrefix}
    (found : summary.findCredit? slack threshold = some witness) :
    witness.index ≤ word.length ∧
      witness.point.activation = ResourceCredit.peak ((word.take witness.index).map charge) ∧
      witness.point.load = ((word.take witness.index).map charge).sum ∧
      witness.point.Within slack threshold := by
  obtain ⟨bound, same⟩ := valid.realizes witness (List.mem_of_find?_eq_some found)
  have checked := List.find?_some
    (p := fun entry : RetainedPrefix => decide (entry.point.Within slack threshold)) found
  have within : witness.point.Within slack threshold := of_decide_eq_true checked
  rw [List.length_map] at bound
  refine ⟨bound, ?_, ?_, within⟩
  · simpa only [prefixPoint, ← List.map_take] using congrArg PrefixPoint.activation same
  · simpa only [prefixPoint, prefixLoad, ← List.map_take] using congrArg PrefixPoint.load same

private def shiftWitness (left : CreditSummary) (witness : RetainedPrefix) : RetainedPrefix :=
  ⟨left.length + witness.index, witness.point.shift left.total left.peak⟩

/-- Concatenate two helpers into one chain and offset the right witness indices. -/
def concat (left right : CreditSummary) : CreditSummary where
  length := left.length + right.length
  total := left.total + right.total
  peak := left.peak ⊔ (left.total + right.peak)
  points := left.points ++ right.points.map (shiftWitness left)

theorem ValidFor.concat {left right : CreditSummary} {first second : List Load}
    (leftValid : left.ValidFor first) (rightValid : right.ValidFor second) :
    (left.concat right).ValidFor (first ++ second) where
  length_eq := by
    simp only [CreditSummary.concat, leftValid.length_eq, rightValid.length_eq, List.length_append]
  total_eq := by
    simp only [CreditSummary.concat, leftValid.total_eq, rightValid.total_eq, List.sum_append]
  peak_eq := by
    simp only [CreditSummary.concat, leftValid.total_eq, leftValid.peak_eq, rightValid.peak_eq,
      peak_append]
  realizes := by
    intro witness member
    rcases List.mem_append.mp member with leftMember | rightMember
    · obtain ⟨bound, same⟩ := leftValid.realizes witness leftMember
      exact ⟨by simp only [List.length_append]; omega,
        same.trans (prefixPoint_append_left first second bound).symm⟩
    · obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp rightMember
      obtain ⟨bound, same⟩ := rightValid.realizes original originalMember
      refine ⟨?_, ?_⟩
      · simpa only [shiftWitness, leftValid.length_eq, List.length_append]
          using Nat.add_le_add_left bound first.length
      · simp only [shiftWitness, leftValid.length_eq, leftValid.total_eq, leftValid.peak_eq,
          prefixPoint_append_right, same]
  covers := by
    intro i bound
    by_cases before : i ≤ first.length
    · obtain ⟨witness, member, dominated⟩ := leftValid.covers i before
      exact ⟨witness, List.mem_append_left _ member,
        by simpa only [prefixPoint_append_left first second before] using dominated⟩
    · let j := i - first.length
      have index : i = first.length + j := by omega
      have rightBound : j ≤ second.length := by
        simp only [List.length_append] at bound
        omega
      obtain ⟨witness, member, dominated⟩ := rightValid.covers j rightBound
      exact ⟨shiftWitness left witness,
        List.mem_append_right _ (List.mem_map.mpr ⟨witness, member, rfl⟩),
        by simpa only [shiftWitness, leftValid.total_eq, leftValid.peak_eq, index,
          prefixPoint_append_right] using
            (PrefixPoint.shift_mono (total := first.sum)
              (previousPeak := ResourceCredit.peak first) dominated)⟩

theorem concat_hasCredit_iff (left right : CreditSummary) (slack threshold : Load) :
    (left.concat right).HasCredit slack threshold ↔
      left.HasCredit slack threshold ∨
        (left.peak ≤ slack ∧ right.HasCredit (slack - left.total) (threshold - left.total)) := by
  constructor
  · rintro ⟨witness, member, within⟩
    rcases List.mem_append.mp member with leftMember | rightMember
    · exact .inl ⟨witness, leftMember, within⟩
    · obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp rightMember
      obtain ⟨leftPeak, shiftedWithin⟩ :=
        (PrefixPoint.shift_within original.point left.total left.peak slack threshold).mp within
      exact .inr ⟨leftPeak, original, originalMember, shiftedWithin⟩
  · rintro (⟨witness, member, within⟩ | ⟨leftPeak, witness, member, within⟩)
    · exact ⟨witness, List.mem_append_left _ member, within⟩
    · exact ⟨shiftWitness left witness, List.mem_append_right _ (List.mem_map.mpr
        ⟨witness, member, rfl⟩),
        (PrefixPoint.shift_within witness.point left.total left.peak slack threshold).mpr
          ⟨leftPeak, within⟩⟩

/-- Peak and all threshold decisions are the numeric information for the two-job test. -/
def DecisionEquivalent (left right : CreditSummary) : Prop :=
  left.peak = right.peak ∧
    ∀ slack threshold, left.HasCredit slack threshold ↔ right.HasCredit slack threshold

/-- Total, peak, and all threshold decisions give the numeric quotient for concatenation.
Witness indices are local to each actual helper. -/
def Equivalent (left right : CreditSummary) : Prop :=
  left.total = right.total ∧ left.DecisionEquivalent right

theorem Equivalent.concat {left left' right right' : CreditSummary}
    (leftEq : left.Equivalent left') (rightEq : right.Equivalent right') :
    (left.concat right).Equivalent (left'.concat right') := by
  obtain ⟨leftTotal, leftPeak, leftCredit⟩ := leftEq
  obtain ⟨rightTotal, rightPeak, rightCredit⟩ := rightEq
  refine ⟨by simp only [CreditSummary.concat, leftTotal, rightTotal],
    by simp only [CreditSummary.concat, leftTotal, leftPeak, rightPeak], ?_⟩
  intro slack threshold
  simp only [concat_hasCredit_iff, leftCredit, leftTotal, leftPeak, rightCredit]

theorem ValidFor.equivalent {left right : CreditSummary} {charges : List Load}
    (leftValid : left.ValidFor charges) (rightValid : right.ValidFor charges) :
    left.Equivalent right := by
  exact ⟨leftValid.total_eq.trans rightValid.total_eq.symm,
    leftValid.peak_eq.trans rightValid.peak_eq.symm,
    fun slack threshold =>
      (leftValid.hasCredit_iff slack threshold).trans (rightValid.hasCredit_iff slack threshold).symm⟩

theorem concat_assoc_equivalent {left middle right : CreditSummary}
    {first second third : List Load} (leftValid : left.ValidFor first)
    (middleValid : middle.ValidFor second) (rightValid : right.ValidFor third) :
    ((left.concat middle).concat right).Equivalent (left.concat (middle.concat right)) := by
  have valid := (leftValid.concat middleValid).concat rightValid
  rw [List.append_assoc] at valid
  exact valid.equivalent (leftValid.concat (middleValid.concat rightValid))

end CreditSummary

/-- The threshold query used by two reserve-and-return jobs at a common cap. -/
def TwoJobCredit (charges : List Load) (a b cap : Load) : Prop :=
  PrefixCredit charges (cap - (a ⊔ b)) (cap - a - b)

/-- Every real prefix pair can be used as the exact two-job thresholds.
The cap can be increased to admit both helper tails. -/
theorem realizeTwoJobThresholds {slack threshold cap : Load}
    (slackNonnegative : 0 ≤ slack) (loadBound : threshold ≤ slack)
    (capBound : slack + slack - threshold ≤ cap) :
    let a := slack - threshold
    let b := cap - slack
    0 ≤ a ∧ 0 ≤ b ∧ a ≤ b ∧ a ⊔ b ≤ cap ∧
      cap - (a ⊔ b) = slack ∧ cap - a - b = threshold := by
  dsimp only
  have aNonnegative : 0 ≤ slack - threshold := by
    apply add_le_iff_le_sub.mp
    simpa only [add_zero] using loadBound
  have aLeB : slack - threshold ≤ cap - slack := by
    apply add_le_iff_le_sub.mp
    simpa only [add_sub_assoc] using capBound
  rw [sup_eq_right.mpr aLeB]
  refine ⟨aNonnegative, aNonnegative.trans aLeB, aLeB, ?_, sub_sub_cancel _ _, ?_⟩
  · change cap.1 - slack.1 ≤ cap.1 ∧ cap.2 - slack.2 ≤ cap.2
    have first : 0 ≤ slack.1 := slackNonnegative.1
    have second : 0 ≤ slack.2 := slackNonnegative.2
    omega
  · apply Prod.ext
    · change cap.1 - (slack.1 - threshold.1) - (cap.1 - slack.1) = threshold.1
      omega
    · change cap.2 - (slack.2 - threshold.2) - (cap.2 - slack.2) = threshold.2
      omega

private theorem prefixCredit_transfer {first second : List Load}
    (agrees : ∀ (a b cap : Load), 0 ≤ a → 0 ≤ b → a ⊔ b ≤ cap →
      peak first ≤ cap → peak second ≤ cap →
      TwoJobCredit first a b cap → TwoJobCredit second a b cap)
    {slack threshold : Load} (credit : PrefixCredit first slack threshold) :
    PrefixCredit second slack threshold := by
  obtain ⟨i, bound, within⟩ := credit
  let point := prefixPoint first i
  let cap := peak first ⊔ peak second ⊔ (point.activation + point.activation - point.load)
  have loadBound : point.load ≤ point.activation := by
    simpa only [point, prefixPoint, prefixLoad, List.take_length] using
      prefixLoad_le_peak (first.take i) (i := (first.take i).length) le_rfl
  obtain ⟨aNonnegative, bNonnegative, _, baseAdmits, activationEq, loadEq⟩ :=
    realizeTwoJobThresholds (slack := point.activation) (cap := cap)
      (peak_nonnegative (first.take i)) loadBound le_sup_right
  have creditAtPoint : TwoJobCredit first (point.activation - point.load) (cap - point.activation) cap := by
    rw [TwoJobCredit, activationEq, loadEq]
    exact ⟨i, bound, le_rfl, le_rfl⟩
  have transferred := agrees _ _ _ aNonnegative bNonnegative baseAdmits
    (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left) creditAtPoint
  rw [TwoJobCredit, activationEq, loadEq] at transferred
  exact transferred.mono within.1 within.2

/-- Under common endpoint admission, agreement on two-job credit is equivalent
to agreement on every threshold query. -/
theorem prefixCredit_equiv_iff_twoJobCredit (first second : List Load) :
    (∀ slack threshold, PrefixCredit first slack threshold ↔ PrefixCredit second slack threshold) ↔
      ∀ (a b cap : Load), 0 ≤ a → 0 ≤ b → a ⊔ b ≤ cap →
        peak first ≤ cap → peak second ≤ cap →
        (TwoJobCredit first a b cap ↔ TwoJobCredit second a b cap) := by
  refine ⟨fun agree _ _ _ _ _ _ _ _ => agree _ _, ?_⟩
  intro agree slack threshold
  exact ⟨prefixCredit_transfer (fun a b cap ha hb base left right =>
      (agree a b cap ha hb base left right).mp),
    prefixCredit_transfer (fun a b cap ha hb base right left =>
      (agree a b cap ha hb base left right).mpr)⟩

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummary.ofCharges_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CreditSummary.ofCharges_valid

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummary.ValidFor.hasCredit_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CreditSummary.ValidFor.hasCredit_iff

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummary.ValidFor.findCredit_isSome_iff' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms CreditSummary.ValidFor.findCredit_isSome_iff

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummary.ValidFor.findCredit_named_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CreditSummary.ValidFor.findCredit_named_prefix

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummary.ValidFor.concat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CreditSummary.ValidFor.concat

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummary.Equivalent.concat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CreditSummary.Equivalent.concat

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummary.concat_assoc_equivalent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CreditSummary.concat_assoc_equivalent

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.realizeTwoJobThresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realizeTwoJobThresholds

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.prefixCredit_equiv_iff_twoJobCredit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prefixCredit_equiv_iff_twoJobCredit

end Minerva.Experiments.RunKoszul.ResourceCredit
