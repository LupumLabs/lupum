/-
Information lower bounds for exact causal-prefix labels.

The theorem isolates the common-probe argument from any clock representation.
`ProbeView` contains every fixed decoder input supplied by a probe event. Only
the distinguished label varies with the independently selected frontier. Fixed
and externally framed variable-width alphabets are counted exactly.
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

namespace MinervaOrder

namespace CausalLabels

/-- Authors other than the distinguished event's author. -/
abbrev OtherAuthor {Author : Type} (p : Author) := {q : Author // q ≠ p}

/-- One independently selectable prefix length, including the empty prefix. -/
abbrev Prefix (m : Nat) := Fin (m + 1)

/-- An externally framed binary word of at most `maxBits` bits.

The length is part of the value, so leading zeroes remain observable. -/
abbrev FramedBitString (maxBits : Nat) :=
  Σ length : Fin (maxBits + 1), Fin (2 ^ length.val)

/-- A nonempty externally framed binary word of at most `maxBits` bits. -/
abbrev NonemptyFramedBitString (maxBits : Nat) :=
  Σ length : Fin maxBits, Fin (2 ^ (length.val + 1))

/-- Cross-author causal knowledge for one distinguished event. -/
abbrev CrossFrontier {Author : Type} (p : Author) (m : Nat) :=
  OtherAuthor p → Prefix m

/-- Whether the `k`th one-based probe event lies in a selected prefix. -/
def thresholdBefore {Author : Type} {p : Author} {m : Nat}
    (frontier : CrossFrontier p m) (q : OtherAuthor p) (k : Fin m) : Prop :=
  k.val < (frontier q).val

/-- Equal threshold answers determine the complete cross frontier. -/
theorem crossFrontier_eq_of_thresholds {Author : Type} {p : Author} {m : Nat}
    {left right : CrossFrontier p m}
    (thresholds : ∀ q k,
      thresholdBefore left q k ↔ thresholdBefore right q k) :
    left = right := by
  funext q
  apply Fin.ext
  by_contra unequal
  rcases lt_or_gt_of_ne unequal with leftLess | rightLess
  · let k : Fin m := ⟨(left q).val, by omega⟩
    have rightHolds : thresholdBefore right q k := by
      simpa [thresholdBefore, k] using leftLess
    have leftHolds := (thresholds q k).mpr rightHolds
    simp [thresholdBefore, k] at leftHolds
  · let k : Fin m := ⟨(right q).val, by omega⟩
    have leftHolds : thresholdBefore left q k := by
      simpa [thresholdBefore, k] using rightLess
    have rightHolds := (thresholds q k).mp leftHolds
    simp [thresholdBefore, k] at rightHolds

/-- Exact comparison against one common immutable probe family.

`ProbeView` may include a probe's public identity, author, and immutable label.
It is fixed before the frontier family branches. The theorem therefore charges
only the distinguished event's label and permits an arbitrary decoder. The
`before` predicate is the relevant projection of a four-valued exact decoder.
-/
structure ExactProbeFamily {Author : Type} (p : Author) (m : Nat)
    (Label ProbeView : Type) where
  distinguishedLabel : CrossFrontier p m → Label
  probeView : OtherAuthor p → Fin m → ProbeView
  before : ProbeView → Label → Prop
  exact : ∀ frontier q k,
    before (probeView q k) (distinguishedLabel frontier) ↔
      thresholdBefore frontier q k

/-- Exact common-probe comparison forces distinct labels for distinct causal
frontiers. -/
theorem ExactProbeFamily.distinguishedLabel_injective
    {Author Label ProbeView : Type} {p : Author} {m : Nat}
    (scheme : ExactProbeFamily p m Label ProbeView) :
    Function.Injective scheme.distinguishedLabel := by
  intro left right labelsEqual
  apply crossFrontier_eq_of_thresholds
  intro q k
  calc
    thresholdBefore left q k ↔
        scheme.before (scheme.probeView q k)
          (scheme.distinguishedLabel left) :=
      (scheme.exact left q k).symm
    _ ↔ scheme.before (scheme.probeView q k)
          (scheme.distinguishedLabel right) := by rw [labelsEqual]
    _ ↔ thresholdBefore right q k := scheme.exact right q k

/-- The exact number of independently selectable cross frontiers. -/
theorem card_crossFrontier {Author : Type} [Fintype Author]
    [DecidableEq Author] (p : Author) (m : Nat) :
    Fintype.card (CrossFrontier p m) =
      (m + 1) ^ Fintype.card (OtherAuthor p) := by
  simp [CrossFrontier, Prefix]

/-- Exact capacity of externally framed binary words when the empty word is
admissible. -/
theorem card_framedBitString (maxBits : Nat) :
    Fintype.card (FramedBitString maxBits) =
      2 ^ (maxBits + 1) - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range]
  simpa using Nat.geomSum_eq (m := 2) (by omega) (maxBits + 1)

/-- Exact capacity of nonempty externally framed binary words. -/
theorem card_nonemptyFramedBitString (maxBits : Nat) :
    Fintype.card (NonemptyFramedBitString maxBits) =
      2 ^ (maxBits + 1) - 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ i : Fin maxBits, (fun j : Nat => 2 ^ (j + 1)) i) = _
  have sumAsRange :=
    Fin.sum_univ_eq_sum_range (fun j : Nat => 2 ^ (j + 1)) maxBits
  rw [sumAsRange]
  have geometric : ∑ i ∈ Finset.range maxBits, 2 ^ i = 2 ^ maxBits - 1 := by
    simpa using Nat.geomSum_eq (m := 2) (by omega) maxBits
  calc
    ∑ i ∈ Finset.range maxBits, 2 ^ (i + 1) =
        2 * ∑ i ∈ Finset.range maxBits, 2 ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [pow_succ, Nat.mul_comm]
    _ = 2 * (2 ^ maxBits - 1) := by rw [geometric]
    _ = 2 ^ (maxBits + 1) - 2 := by omega

/-- Any finite exact label alphabet contains at least one value per cross
frontier. -/
theorem ExactProbeFamily.label_card_lower_bound
    {Author Label ProbeView : Type} [Fintype Author] [DecidableEq Author]
    [Fintype Label] (p : Author) (m : Nat)
    (scheme : ExactProbeFamily p m Label ProbeView) :
    (m + 1) ^ Fintype.card (OtherAuthor p) ≤ Fintype.card Label := by
  rw [← card_crossFrontier p m]
  exact Fintype.card_le_of_injective scheme.distinguishedLabel
    scheme.distinguishedLabel_injective

/-- A fixed-width binary label needs enough bit patterns for every cross
frontier. -/
theorem fixedWidth_label_count_lower_bound
    {Author ProbeView : Type} [Fintype Author] [DecidableEq Author]
    (p : Author) (m bits : Nat)
    (scheme : ExactProbeFamily p m (Fin (2 ^ bits)) ProbeView) :
    (m + 1) ^ Fintype.card (OtherAuthor p) ≤ 2 ^ bits := by
  simpa using scheme.label_card_lower_bound p m

/-- A variable-width binary label admitting the empty word needs enough words
through its maximum length for every cross frontier. -/
theorem variableWidth_label_count_lower_bound
    {Author ProbeView : Type} [Fintype Author] [DecidableEq Author]
    (p : Author) (m maxBits : Nat)
    (scheme : ExactProbeFamily p m (FramedBitString maxBits) ProbeView) :
    (m + 1) ^ Fintype.card (OtherAuthor p) ≤
      2 ^ (maxBits + 1) - 1 := by
  rw [← card_framedBitString maxBits]
  exact scheme.label_card_lower_bound p m

/-- A nonempty variable-width binary label needs enough words through its
maximum length for every cross frontier. -/
theorem nonemptyVariableWidth_label_count_lower_bound
    {Author ProbeView : Type} [Fintype Author] [DecidableEq Author]
    (p : Author) (m maxBits : Nat)
    (scheme : ExactProbeFamily p m (NonemptyFramedBitString maxBits) ProbeView) :
    (m + 1) ^ Fintype.card (OtherAuthor p) ≤
      2 ^ (maxBits + 1) - 2 := by
  rw [← card_nonemptyFramedBitString maxBits]
  exact scheme.label_card_lower_bound p m

/-- Threshold signatures attain the lower bound for the common-probe
interface. This is not yet the full two-event split-dot construction. -/
def thresholdScheme {Author : Type} (p : Author) (m : Nat) :
    ExactProbeFamily p m (CrossFrontier p m) (OtherAuthor p × Fin m) where
  distinguishedLabel := id
  probeView q k := (q, k)
  before probe frontier := thresholdBefore frontier probe.1 probe.2
  exact := by intros; rfl

/-- info: 'MinervaOrder.CausalLabels.crossFrontier_eq_of_thresholds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CausalLabels.crossFrontier_eq_of_thresholds

/-- info: 'MinervaOrder.CausalLabels.ExactProbeFamily.distinguishedLabel_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CausalLabels.ExactProbeFamily.distinguishedLabel_injective

/-- info: 'MinervaOrder.CausalLabels.card_crossFrontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CausalLabels.card_crossFrontier

/-- info: 'MinervaOrder.CausalLabels.card_framedBitString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CausalLabels.card_framedBitString

/-- info: 'MinervaOrder.CausalLabels.card_nonemptyFramedBitString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CausalLabels.card_nonemptyFramedBitString

/-- info: 'MinervaOrder.CausalLabels.ExactProbeFamily.label_card_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CausalLabels.ExactProbeFamily.label_card_lower_bound

/-- info: 'MinervaOrder.CausalLabels.fixedWidth_label_count_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CausalLabels.fixedWidth_label_count_lower_bound

/-- info: 'MinervaOrder.CausalLabels.variableWidth_label_count_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CausalLabels.variableWidth_label_count_lower_bound

/-- info: 'MinervaOrder.CausalLabels.nonemptyVariableWidth_label_count_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CausalLabels.nonemptyVariableWidth_label_count_lower_bound

end CausalLabels

end MinervaOrder
