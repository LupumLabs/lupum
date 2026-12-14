import Minerva.Verification.DeliveryAuditCost
import Minerva.Verification.DeliveryAuditReports
import Mathlib.Algebra.BigOperators.Fin

/-! Exact width for byte agreement with one missed failure and one false
alarm. These are errors in the whole-order verdicts, not in the frames. -/

open Aeneas Aeneas.Std

noncomputable section

namespace Minerva.Verification.DeliveryAudit

open DotFunCausalMerge

private def flip {n : Nat} (x : Fin n → Bool) (atIndex : Option (Fin n)) (i : Fin n) :=
  if some i = atIndex then !x i else x i

private theorem flip_dist {n : Nat} (x : Fin n → Bool) (atIndex : Option (Fin n)) :
    hammingDist x (flip x atIndex) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hit (k) (h : x k ≠ flip x atIndex k) : some k = atIndex := by
    by_contra miss
    exact h (by simp [flip, miss])
  exact Option.some.inj ((hit i (Finset.mem_filter.mp hi).2).trans
    (hit j (Finset.mem_filter.mp hj).2).symm)

private theorem flip_injective {n : Nat} (x : Fin n → Bool) : Function.Injective (flip x) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => simpa [flip] using congrFun h j
  | some i =>
    by_contra ne
    simpa [flip, ne] using congrFun h i

/-- Radius-one balls around the 256 projected bytes at one dot must be disjoint. -/
theorem width_lower {n : Nat} {p : Fin n → Flag} {accept : Finset (Fin n) → Prop}
    (correct : Correct p 1 1 accept) : 12 ≤ n := by
  let d : Dot := ⟨0#u32, ⟨1#u64, by decide⟩⟩
  let word (v : Fin 256) (i : Fin n) := p i d (byteEquiv v)
  let send (m : Fin 256 × Option (Fin n)) := flip (word m.1) m.2
  have distance := (decoder_iff p 1 1).mp ⟨accept, correct⟩
  have injective : Function.Injective send := by
    rintro ⟨v, i⟩ ⟨w, j⟩ same
    change flip (word v) i = flip (word w) j at same
    have equal : v = w := by
      by_contra ne
      have far : 2 < hammingDist (word v) (word w) :=
        distance d _ _ (fun h => ne (byteEquiv.injective h))
      have near := hammingDist_triangle (word v) (flip (word v) i) (word w)
      have left := flip_dist (word v) i
      rw [same, hammingDist_comm (flip (word w) j) (word w)] at near
      rw [same] at left
      exact far.not_ge (near.trans (Nat.add_le_add left (flip_dist (word w) j)))
    subst w
    exact Prod.ext rfl (flip_injective _ same)
  have volume : 256 * (n + 1) ≤ 2 ^ n := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective send injective
  by_contra! lt
  have small : ∀ k : Fin 12, 2 ^ k.val < 256 * (k.val + 1) := by decide
  exact (small ⟨n, lt⟩).not_ge volume

private abbrev Label := Fin 4 → Fin 2
private abbrev Word := Fin 12 → Bool

private theorem cancel (x : Label) : x + x = 0 := by
  funext i
  exact (show ∀ b : Fin 2, b + b = 0 by decide) (x i)

private def syndrome (label : Fin 12 → Label) (x : Word) : Label :=
  ∑ i, if x i then label i else 0

private theorem far_apart (label : Fin 12 → Label) (nonzero : ∀ i, label i ≠ 0)
    (inj : Function.Injective label) {x y : Word} (same : syndrome label x = syndrome label y)
    (ne : x ≠ y) : 2 < hammingDist x y := by
  let diff := Finset.univ.filter fun i => x i ≠ y i
  have zero : ∑ i ∈ diff, label i = 0 := by
    calc
      _ = syndrome label x + syndrome label y := by
        rw [syndrome, syndrome, ← Finset.sum_add_distrib, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        cases x i <;> cases y i <;> simp [cancel]
      _ = 0 := by rw [same, cancel]
  have pos : 0 < diff.card := hammingDist_pos.mpr ne
  change 2 < diff.card
  by_contra! small
  rcases (show diff.card = 1 ∨ diff.card = 2 by omega) with single | pair
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp single
    rw [hi, Finset.sum_singleton] at zero
    exact nonzero i zero
  · obtain ⟨i, j, unequal, hij⟩ := Finset.card_eq_two.mp pair
    rw [hij, Finset.sum_pair unequal] at zero
    exact unequal (inj (add_right_cancel (zero.trans (cancel (label j)).symm)))

private def dataLabel (i : Fin 8) : Label :=
  let mask : Nat := match i.val with
    | 0 => 3 | 1 => 5 | 2 => 6 | 3 => 7
    | 4 => 9 | 5 => 10 | 6 => 11 | _ => 12
  fun j => if mask.testBit j then 1 else 0

private def unitLabel (i : Fin 4) : Label := fun j => if i = j then 1 else 0

private def labels : Fin 12 → Label := Fin.append dataLabel unitLabel

private def checks (v : Std.U8) : Label :=
  ∑ i : Fin 8, if v.val.testBit i then dataLabel i else 0

/-- Low eight bits are the input byte. High four bits are the XOR of
the labels of its set bits, in increasing bit order. -/
def protectedByte (v : Std.U8) : Fin 12 → Bool :=
  Fin.append (fun i : Fin 8 => v.val.testBit i)
    (fun j : Fin 4 => decide (checks v j = 1))

private theorem zero_syndrome (v : Std.U8) : syndrome labels (protectedByte v) = 0 := by
  rw [syndrome, Fin.sum_univ_add (a := 8) (b := 4)]
  simp only [labels, protectedByte, Fin.append_left, Fin.append_right, decide_eq_true_eq]
  have restore (x : Label) : (∑ i, if x i = 1 then unitLabel i else 0) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · by_cases h : x j = 1
      · simp [unitLabel, h]
      · have z : x j = 0 := by omega
        simp [z]
    · intro i _ ne
      split <;> simp [unitLabel, ne]
    · simp
  rw [restore]
  exact cancel (checks v)

private theorem systematic : Function.Injective protectedByte := by
  intro x y h
  apply UScalar.eq_of_val_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < 8
  · simpa only [protectedByte, Fin.append_left] using congrFun h (Fin.castAdd 4 (⟨i, lt⟩ : Fin 8))
  · have bound := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 8 ≤ i by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.hmax bound),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.hmax bound)]

/-- A concrete twelve-check family attaining the lower bound. -/
theorem width_attained :
    Correct (fun i _ v => protectedByte v i) 1 1 (fun report => report.card ≤ 1) := by
  have nonzero : ∀ i, labels i ≠ 0 := by decide
  have distinct : ∀ i j, labels i = labels j → i = j := by decide
  apply threshold_correct
  intro _ v w ne
  exact far_apart labels nonzero (fun i j => distinct i j)
    ((zero_syndrome v).trans (zero_syndrome w).symm) (fun eq => ne (systematic eq))

end Minerva.Verification.DeliveryAudit

/-- info: 'Minerva.Verification.DeliveryAudit.width_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.width_lower

/-- info: 'Minerva.Verification.DeliveryAudit.width_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.width_attained
