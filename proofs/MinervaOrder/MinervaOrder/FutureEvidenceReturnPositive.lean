import MinervaOrder.FutureEvidenceReturnDisplay

/-!
# Exact return as the identity display

The displayed return kernel specializes to the original exact-return family.
All future components, including delayed singleton recovery, are retained.
-/

namespace MinervaOrder.FutureEvidence.ReturnAdmission

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] (A : C ⥤ Type u)

abbrev tail := ReturnDisplay.tail A

def negative := ReturnDisplay.negative A

noncomputable abbrev totalFamily := ReturnDisplay.totalFamily (𝟙 A)

noncomputable abbrev positiveMotive := ReturnDisplay.positiveMotive (𝟙 A)

noncomputable abbrev lowerFamily := ReturnDisplay.lowerFamily (𝟙 A)

noncomputable abbrev upperFamily := ReturnDisplay.upperFamily (𝟙 A)

noncomputable abbrev transferProfile := ReturnDisplay.transferProfile (𝟙 A)

noncomputable abbrev witnessTransfer := ReturnDisplay.witnessTransfer (𝟙 A)

noncomputable abbrev positiveTransport := ReturnDisplay.positiveTransport (𝟙 A)

noncomputable abbrev positiveFamily := ReturnDisplay.positiveFamily (𝟙 A)

theorem mem_transferProfile (x : (tailContext (tail A)).Elements)
    (w : (lowerFamily A).obj x) {y : (tailContext (tail A)).Elements}
    (f : x ⟶ y) (b : (upperFamily A).obj y) :
    b ∈ (transferProfile A x w).app f ↔ b.val = A.map f.val w.val :=
  ReturnDisplay.mem_transferProfile (𝟙 A) x w f b

theorem positiveTransport_precompose (x : (tailContext (tail A)).Elements)
    (v : (positiveMotive A).A.obj ((CategoryOfElements.map (smallerTail (tail A) (negative A))).obj x)) :
    ((positiveTransport A).f.app x v).precompose (CategoryOfElements.map (largerTail (tail A))) =
      ((v.precompose (CategoryOfElements.map (smallerTail (tail A) (negative A)))).map
        (witnessTransfer A)).join :=
  ReturnDisplay.positiveTransport_precompose (𝟙 A) x v

theorem positiveTransport_mem (x : (tailContext (tail A)).Elements)
    (v : (positiveMotive A).A.obj ((CategoryOfElements.map (smallerTail (tail A) (negative A))).obj x))
    (b : (upperFamily A).obj x) :
    b ∈ ((positiveTransport A).f.app x v).app
        (𝟙 ((CategoryOfElements.map (largerTail (tail A))).obj x)) ↔
      ∃ w ∈ v.app (𝟙 ((CategoryOfElements.map (smallerTail (tail A) (negative A))).obj x)),
        (w : (lowerFamily A).obj x).val = b.val :=
  ReturnDisplay.positiveTransport_mem (𝟙 A) x v b

theorem positiveTransport_future {x y : (tailContext (tail A)).Elements} (f : x ⟶ y)
    (v : (positiveMotive A).A.obj ((CategoryOfElements.map (smallerTail (tail A) (negative A))).obj x))
    (b : (upperFamily A).obj y) :
    b ∈ ((positiveTransport A).f.app x v).app ((CategoryOfElements.map (largerTail (tail A))).map f) ↔
      ∃ w ∈ v.app ((CategoryOfElements.map (smallerTail (tail A) (negative A))).map f),
        (w : (lowerFamily A).obj y).val = b.val :=
  ReturnDisplay.positiveTransport_future (𝟙 A) f v b

theorem positiveTransport_identity_pure (x : (totalFunctor (tail A)).Elements)
    (a : (totalFamily A).obj x) :
    (positiveTransport A).f.app ((CategoryOfElements.map (diagonalTail (tail A))).obj x)
      (Behavior.pure a) = Behavior.pure a :=
  ReturnDisplay.positiveTransport_identity_pure (𝟙 A) x a

theorem positiveTransport_composition_apply (x : (chainTailContext (tail A)).Elements)
    (v : (positiveMotive A).A.obj ((CategoryOfElements.map
      (firstTail (tail A) (negative A) ≫ smallerTail (tail A) (negative A))).obj x)) :
    (positiveTransport A).f.app ((CategoryOfElements.map (lastTail (tail A))).obj x)
        ((positiveTransport A).f.app ((CategoryOfElements.map (firstTail (tail A) (negative A))).obj x) v) =
      (positiveTransport A).f.app ((CategoryOfElements.map (compositeTail (tail A))).obj x)
        ((eqToHom (congrArg (fun f => (Algebra.reindex f).obj (positiveMotive A))
          (chainTail_lower (tail A) (negative A)))).f.app x v) :=
  ReturnDisplay.positiveTransport_composition_apply (𝟙 A) x v

end MinervaOrder.FutureEvidence.ReturnAdmission

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.tail

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.negative

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.totalFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.totalFamily

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.positiveMotive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.positiveMotive

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.lowerFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.lowerFamily

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.upperFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.upperFamily

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.transferProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.transferProfile

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.mem_transferProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.mem_transferProfile

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.witnessTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.witnessTransfer

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport_precompose

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport_mem

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport_future

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport_identity_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport_identity_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport_composition_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.positiveTransport_composition_apply

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.positiveFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.positiveFamily
