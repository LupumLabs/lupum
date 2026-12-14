import Minerva.Verification.DeliveryAuditDistance

open Aeneas Aeneas.Std

noncomputable section

namespace Minerva.Verification.DeliveryAudit.Controls

open DotFunCausalMerge CapturedDelivery DeliveryProjection EffectTransport

private def one : Dot := ⟨1#u32, ⟨1#u64, by decide⟩⟩

private def planes (i : Fin 8) : Flag := fun _ v => v.val.testBit i

private theorem planes_complete : CompleteOn planes (fun _ => True) := by
  apply (complete_iff _ _).mpr
  intro d v w same
  apply UScalar.eq_of_val_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < 8
  · exact same ⟨i, lt⟩ trivial
  · have bound := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 8 ≤ i by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le v.hmax bound),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le w.hmax bound)]

/-- The low bit carries one full bit of the eight needed. -/
theorem balanced :
    Enough (planes 0) 7 ∧ ToleratesLoss (planes 0) 8 ∧ ∀ f, ¬Enough f 6 := by
  have exactWidth : Enough (planes 0) 7 := ⟨planes, rfl, planes_complete⟩
  refine ⟨exactWidth, (loss_iff _ 7).mpr ((enough_iff _ _).mp exactWidth), ?_⟩
  rintro f ⟨p, _, complete⟩
  let encode (x : Fin 256) (i : Fin 7) := p i one (byteEquiv x)
  have inj : Function.Injective encode := fun _ _ h =>
    byteEquiv.injective ((complete_iff _ _).mp complete one _ _ fun i _ => congrFun h i)
  have size := Fintype.card_le_of_injective encode inj
  simp at size

private def isZero : Flag := fun _ v => decide (v.val = 0)

/-- Nonconstant is insufficient. All nonzero bytes occupy one fiber. -/
theorem unbalanced :
    ¬ Enough isZero 7 ∧ Enough isZero 8 ∧
    ¬ ToleratesLoss isZero 8 ∧ ToleratesLoss isZero 9 := by
  letI := Fintype.ofEquiv (Fin 256) byteEquiv
  have large : ¬ Fits isZero 7 := by
    intro fits
    let nonzero (i : Fin 255) : {v : Std.U8 // isZero one v = false} :=
      ⟨byteEquiv ⟨i.val + 1, by omega⟩, by
        change decide (i.val + 1 = 0) = false
        simp⟩
    have inj : Function.Injective nonzero := by
      intro i j h
      have equal := congrArg (fun x => (x : Std.U8).val) (congrArg Subtype.val h)
      change i.val + 1 = j.val + 1 at equal
      exact Fin.ext (Nat.succ.inj equal)
    have size := (Nat.card_le_card_of_injective nonzero inj).trans (fits one false)
    rw [Nat.card_fin] at size
    omega
  have fits : Fits isZero 8 := by
    intro d b
    rw [Nat.card_eq_fintype_card]
    have card := Fintype.card_congr byteEquiv
    rw [Fintype.card_fin] at card
    exact (Fintype.card_subtype_le _).trans card.ge
  exact ⟨mt (enough_iff _ _).mp large, (enough_iff _ _).mpr fits,
    mt (loss_iff _ 7).mp large, (loss_iff _ 8).mpr fits⟩

private def check (i : Fin 12) : Flag := fun _ v => protectedByte v i

private def passes (i : Fin 12) (v : Std.U8) : Prop :=
  SameResult flags (project (check i) (probe one 0#u8)) (project (check i) (probe one v))

/-- Without a common source pair every check can truthfully report success
even though neither pair passes. No reporting errors are needed. -/
theorem mixed_sources :
    ¬ SameResult bytes (probe one 0#u8) (probe one 1#u8) ∧
    ¬ SameResult bytes (probe one 0#u8) (probe one 128#u8) ∧
    ∀ i, passes i 1#u8 ∨ passes i 128#u8 := by
  have disjoint : ∀ i, protectedByte 0#u8 i = protectedByte 1#u8 i ∨
      protectedByte 0#u8 i = protectedByte 128#u8 i := by decide
  refine ⟨mt (singleton_iff one _ _ isZero).1.mp (by decide),
    mt (singleton_iff one _ _ isZero).1.mp (by decide), fun i => ?_⟩
  exact (disjoint i).imp (singleton_iff one _ _ (check i)).2.mpr
    (singleton_iff one _ _ (check i)).2.mpr

end Minerva.Verification.DeliveryAudit.Controls

/-- info: 'Minerva.Verification.DeliveryAudit.Controls.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.Controls.balanced

/-- info: 'Minerva.Verification.DeliveryAudit.Controls.unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.Controls.unbalanced

/-- info: 'Minerva.Verification.DeliveryAudit.Controls.mixed_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.Controls.mixed_sources
