import Minerva.Verification.DeliveryAudit
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite

/-! The migration already fixes one Boolean check. How many additional
checks decide order independence, even after losing one known result? -/

open Aeneas Aeneas.Std

noncomputable section

namespace Minerva.Verification.DeliveryAudit

open DotFunCausalMerge

/-- Slot zero is the migration already in use. -/
def Enough (f : Flag) (extra : Nat) : Prop :=
  ∃ p : Fin (extra + 1) → Flag, p 0 = f ∧ CompleteOn p (fun _ => True)

/-- Any one result can be missing, including the original migration's. -/
def ToleratesLoss (f : Flag) (extra : Nat) : Prop :=
  ∃ p : Fin (extra + 1) → Flag, p 0 = f ∧ ∀ lost, CompleteOn p (· ≠ lost)

def Fits (f : Flag) (extra : Nat) : Prop :=
  ∀ d b, Nat.card {v : Std.U8 // f d v = b} ≤ 2 ^ extra

def byteEquiv : Fin 256 ≃ Std.U8 where
  toFun x := U8.ofNatCore x.val x.isLt
  invFun x := ⟨x.val, x.hmax⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Different dots can use different encodings. Within each fiber the
additional bits must encode the original byte injectively. -/
theorem enough_iff (f : Flag) (n : Nat) : Enough f n ↔ Fits f n := by
  letI := Fintype.ofEquiv (Fin 256) byteEquiv
  constructor
  · rintro ⟨p, fixed, complete⟩ d b
    let code (v : {v : Std.U8 // f d v = b}) (i : Fin n) := p i.succ d v.val
    have inj : Function.Injective code := by
      intro v w same
      apply Subtype.ext
      apply (complete_iff p _).mp complete d
      intro i _
      cases i using Fin.cases with
      | zero => rw [fixed, v.property, w.property]
      | succ j => exact congrFun same j
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Fintype.card_le_of_injective code inj
  · intro fits
    have encodable (d : Dot) (b : Bool) :
        Nonempty ({v : Std.U8 // f d v = b} ↪ (Fin n → Bool)) := by
      apply Function.Embedding.nonempty_of_card_le
      simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using fits d b
    let code (d : Dot) (b : Bool) := Classical.choice (encodable d b)
    let aux (i : Fin n) : Flag := fun d v => code d (f d v) ⟨v, rfl⟩ i
    let p : Fin (n + 1) → Flag := Fin.cons f aux
    refine ⟨p, rfl, (complete_iff _ _).mpr ?_⟩
    intro d v w same
    have bit : f d v = f d w := same 0 trivial
    have coded (v : Std.U8) (b : Bool) (hb : f d v = b) (i : Fin n) :
        p i.succ d v = code d b ⟨v, hb⟩ i := by
      subst b
      simp only [p, Fin.cons_succ, aux]
    have equal : code d (f d w) ⟨v, bit⟩ = code d (f d w) ⟨w, rfl⟩ := by
      funext i
      rw [← coded v _ bit, ← coded w _ rfl]
      exact same i.succ trivial
    exact congrArg Subtype.val ((code d _).injective equal)

private def parity : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, bits => bits 0 ^^ parity (fun i => bits i.succ)

private theorem recover {n : Nat} (x y : Fin n → Bool) (lost : Fin n)
    (other : ∀ i, i ≠ lost → x i = y i) (same : parity x = parity y) : x = y := by
  induction n with
  | zero => exact Fin.elim0 lost
  | succ n ih =>
    rw [parity, parity] at same
    have missing : x lost = y lost := by
      cases lost using Fin.cases with
      | zero =>
        have tail : (fun i : Fin n => x i.succ) = (fun i : Fin n => y i.succ) :=
          funext fun i => other i.succ (Fin.succ_ne_zero i)
        rw [tail] at same
        exact Bool.xor_left_inj.mp same
      | succ j =>
        rw [other 0 (Ne.symm (Fin.succ_ne_zero j))] at same
        have tail := ih (fun i => x i.succ) (fun i => y i.succ) j
          (fun i h => other i.succ (fun eq => h (Fin.succ_injective _ eq)))
          (Bool.xor_right_inj.mp same)
        exact congrFun tail j
    funext i
    by_cases h : i = lost
    · subst i; exact missing
    · exact other i h

/-- Compute parity per binding before running either delivery order. -/
def redundant {n : Nat} (p : Fin n → Flag) : Fin (n + 1) → Flag :=
  Fin.snoc p (fun d v => parity (fun i => p i d v))

theorem redundant_complete {n : Nat} {p : Fin n → Flag}
    (complete : CompleteOn p (fun _ => True)) (lost : Fin (n + 1)) :
    CompleteOn (redundant p) (· ≠ lost) := by
  apply (complete_iff _ _).mpr
  intro d v w same
  apply (complete_iff _ _).mp complete d
  intro i _
  cases lost using Fin.lastCases with
  | last => simpa only [redundant, Fin.snoc_castSucc] using same i.castSucc (Fin.castSucc_ne_last i)
  | cast j =>
    have check := same (Fin.last n) (Ne.symm (Fin.castSucc_ne_last j))
    simp only [redundant, Fin.snoc_last] at check
    have restored := recover (fun k => p k d v) (fun k => p k d w) j (by
      intro k h
      simpa only [redundant, Fin.snoc_castSucc] using
        same k.castSucc (fun eq => h (Fin.castSucc_injective _ eq))) check
    exact congrFun restored i

/-- The cost of one known erasure is exactly one extra Boolean check. -/
theorem loss_iff (f : Flag) (n : Nat) : ToleratesLoss f (n + 1) ↔ Fits f n := by
  rw [← enough_iff]
  constructor
  · rintro ⟨p, fixed, robust⟩
    refine ⟨fun i => p i.castSucc, fixed, (complete_iff _ _).mpr ?_⟩
    intro d v w same
    apply (complete_iff p _).mp (robust (Fin.last (n+1))) d
    intro i hi
    cases i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast j => exact same j trivial
  · rintro ⟨p, fixed, complete⟩
    refine ⟨redundant p, ?_, redundant_complete complete⟩
    change redundant p (Fin.castSucc (0 : Fin (n + 1))) = _
    rw [redundant, Fin.snoc_castSucc, fixed]

end Minerva.Verification.DeliveryAudit

/-- info: 'Minerva.Verification.DeliveryAudit.enough_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.enough_iff

/-- info: 'Minerva.Verification.DeliveryAudit.redundant_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.redundant_complete

/-- info: 'Minerva.Verification.DeliveryAudit.loss_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.loss_iff
