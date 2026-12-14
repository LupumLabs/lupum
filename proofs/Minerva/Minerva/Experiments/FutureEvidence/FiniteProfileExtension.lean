import Minerva.Experiments.FutureEvidence.ProfileExtension
import Minerva.Experiments.FutureEvidence.FutureEvidencePrincipal

/-! Finite-outgoing extensions from least lifts and the exact common-square law. -/

namespace Minerva.Experiments.FutureEvidence.FiniteProfileExtension

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension

universe u

variable {C : Type u} [Category.{u} C] [FiniteFutures C]

private noncomputable def outgoing (c : C) : Finset (Σ d : C, c ⟶ d) :=
  (Set.toFinite (Set.univ : Set (Σ d : C, c ⟶ d))).toFinset

private theorem mem_outgoing {c d : C} (f : c ⟶ d) : (⟨d, f⟩ : Σ d, c ⟶ d) ∈ outgoing c := by
  simp [outgoing]

noncomputable def principalSum {X : C ⥤ Type u} (J : Joins X)
    (δ : ∀ {c d : C}, (c ⟶ d) → X.obj d → X.obj c) {c : C} (R : Behavior X c) : X.obj c :=
  J.finiteSup (outgoing c) (fun f => J.finiteSup (R.app f.2) (δ f.2))

theorem principalSum_values_le_iff {X : C ⥤ Type u} (J : Joins X)
    (δ : ∀ {c d : C}, (c ⟶ d) → X.obj d → X.obj c) {c : C}
    (R : Behavior X c) (y : X.obj c) :
    J.le (principalSum J δ R) y ↔ ∀ d (f : c ⟶ d) a, a ∈ R.app f → J.le (δ f a) y := by
  unfold principalSum
  rw [J.finiteSup_le_iff]
  constructor
  · intro bound d f a member
    exact (J.finiteSup_le_iff _ _ _).mp (bound ⟨d, f⟩ (mem_outgoing f)) a member
  · intro bound f _
    apply (J.finiteSup_le_iff _ _ _).mpr
    exact fun a member => bound f.1 f.2 a member

theorem principalSum_le_iff {X : C ⥤ Type u} (J : Joins X)
    (δ : ∀ {c d : C}, (c ⟶ d) → X.obj d → X.obj c)
    (adjunction : ∀ {c d} (f : c ⟶ d) (a : X.obj d) (y : X.obj c),
      J.le (δ f a) y ↔ J.le a (X.map f y)) {c : C} (R : Behavior X c) (y : X.obj c) :
    J.le (principalSum J δ R) y ↔ J.ordered.UpperBound R y := by
  unfold principalSum
  rw [J.finiteSup_le_iff]
  constructor
  · intro bound d f a member
    exact (adjunction f a y).mp
      ((J.finiteSup_le_iff _ _ _).mp (bound ⟨d, f⟩ (mem_outgoing f)) a member)
  · intro bound f _
    apply (J.finiteSup_le_iff _ _ _).mpr
    intro a member
    exact (adjunction f.2 a y).mpr (bound f.1 f.2 a member)

theorem principal_upperBound_iff {X : C ⥤ Type u} (J : Joins X) {c d : C}
    (f : c ⟶ d) (a : X.obj d) (y : X.obj c) :
    J.ordered.UpperBound (Behavior.principal f a) y ↔ J.le a (X.map f y) := by
  constructor
  · intro bound
    exact bound d f a ((Behavior.mem_principal _ _ _ _).mpr
      ⟨𝟙 d, Category.comp_id _, X.map_id_apply d a⟩)
  · intro below e h b member
    obtain ⟨g, factor, rfl⟩ := (Behavior.mem_principal _ _ _ _).mp member
    have moved := J.map_mono g below
    rw [← X.map_comp_apply f g y, factor] at moved
    exact moved

omit [FiniteFutures C] in
theorem upperBound_finUnion (Q : OrderedDiagram C) {c : C} {I : Type u}
    (F : Finset I) (R : I → Behavior Q.P c) (y : Q.P.obj c) :
    Q.UpperBound (FreeTransport.finUnion F R) y ↔ ∀ i ∈ F, Q.UpperBound (R i) y := by
  constructor
  · intro bound i member d f a ha
    exact bound d f a ((CurrentGenerated.mem_finUnion_iff F R f a).mpr ⟨i, member, ha⟩)
  · intro bounds d f a member
    obtain ⟨i, hi, ha⟩ := (CurrentGenerated.mem_finUnion_iff F R f a).mp member
    exact bounds i hi d f a ha

noncomputable def squareSup {X : C ⥤ Type u} (J : Joins X)
    (δ : ∀ {c d : C}, (c ⟶ d) → X.obj d → X.obj c)
    {c d b : C} (f : c ⟶ d) (h : c ⟶ b) (a : X.obj d) : X.obj b :=
  J.finiteSup (Set.toFinite (Set.univ : Set (FutureSquare f h))).toFinset
    (fun s => δ s.bottom (X.map s.right a))

/-- The criterion contains actual least lifts and a square equation, not an action. -/
structure Lifts {X : C ⥤ Type u} (J : Joins X) where
  delta : ∀ {c d : C}, (c ⟶ d) → X.obj d → X.obj c
  adjunction : ∀ {c d : C} (f : c ⟶ d) (a : X.obj d) (x : X.obj c),
    J.le (delta f a) x ↔ J.le a (X.map f x)
  square : ∀ {c d b : C} (f : c ⟶ d) (h : c ⟶ b) (a : X.obj d),
    X.map h (delta f a) = squareSup J delta f h a

namespace Lifts

variable {X : C ⥤ Type u} {J : Joins X} (K : Lifts J)

noncomputable def evaluate {c : C} (R : Behavior X c) : X.obj c :=
  principalSum J K.delta R

theorem evaluate_le_iff {c : C} (R : Behavior X c) (y : X.obj c) :
    J.le (K.evaluate R) y ↔ J.ordered.UpperBound R y :=
  principalSum_le_iff J K.delta K.adjunction R y

theorem evaluate_upper {c : C} (R : Behavior X c) :
    J.ordered.UpperBound R (K.evaluate R) :=
  (K.evaluate_le_iff R _).mp (J.refl _)

theorem evaluate_principal {c d : C} (f : c ⟶ d) (a : X.obj d) :
    K.evaluate (Behavior.principal f a) = K.delta f a := by
  apply J.antisymm
  · exact (K.evaluate_le_iff _ _).mpr
      ((principal_upperBound_iff J f a _).mpr ((K.adjunction f a _).mp (J.refl _)))
  · exact (K.adjunction f a _).mpr
      ((principal_upperBound_iff J f a _).mp (K.evaluate_upper (Behavior.principal f a)))

theorem evaluate_stable {c b : C} (h : c ⟶ b) (R : Behavior X c) :
    X.map h (K.evaluate R) = K.evaluate (R.restrict h) := by
  apply J.antisymm
  · change J.le (X.map h (J.finiteSup (outgoing c)
      (fun f => J.finiteSup (R.app f.2) (K.delta f.2)))) _
    rw [J.map_finiteSup]
    apply (J.finiteSup_le_iff _ _ _).mpr
    intro f _
    rw [J.map_finiteSup]
    apply (J.finiteSup_le_iff _ _ _).mpr
    intro a member
    rw [K.square]
    apply (J.finiteSup_le_iff _ _ _).mpr
    intro s _
    apply (K.adjunction _ _ _).mpr
    have moved := R.transport f.2 s.right member
    rw [s.commutes] at moved
    exact K.evaluate_upper (R.restrict h) s.target s.bottom _ moved
  · apply (K.evaluate_le_iff _ _).mpr
    exact J.ordered.upperBound_restrict R _ h (K.evaluate_upper R)

noncomputable def suprema : OrderedDiagram.StableSuprema J.ordered where
  sup := K.evaluate
  upper := K.evaluate_upper
  least R y := (K.evaluate_le_iff R y).mpr
  stable := K.evaluate_stable

theorem evaluate_pure_union {c : C} (x y : X.obj c) :
    K.evaluate ((Behavior.pure x).union (Behavior.pure y)) = J.sup x y := by
  apply J.antisymm
  · apply (K.evaluate_le_iff _ _).mpr
    apply (J.ordered.upperBound_union _ _ _).mpr
    exact ⟨(J.ordered.upperBound_pure _ _).mpr ((J.order c).le_sup_left x y),
      (J.ordered.upperBound_pure _ _).mpr ((J.order c).le_sup_right x y)⟩
  · apply (J.sup_le_iff _ _ _).mpr
    have bounds := (J.ordered.upperBound_union _ _ _).mp
      (K.evaluate_upper ((Behavior.pure x).union (Behavior.pure y)))
    exact ⟨(J.ordered.upperBound_pure _ _).mp bounds.1,
      (J.ordered.upperBound_pure _ _).mp bounds.2⟩

@[ext]
theorem ext {K N : Lifts J} (same : @K.delta = @N.delta) : K = N := by
  cases K
  cases N
  cases same
  rfl

theorem unique (N : Lifts J) : K = N := by
  apply ext
  funext c d f a
  apply J.antisymm
  · exact (K.adjunction _ _ _).mpr ((N.adjunction _ _ _).mp (J.refl _))
  · exact (N.adjunction _ _ _).mpr ((K.adjunction _ _ _).mp (J.refl _))

end Lifts

instance lifts_subsingleton {X : C ⥤ Type u} (J : Joins X) : Subsingleton (Lifts J) :=
  ⟨fun K N => K.unique N⟩

structure Criterion (τ : ThinAlgebra C) (J : Joins τ.A) where
  compatible : CutCompatible τ J
  lifts : Lifts J

namespace Criterion

variable {τ : ThinAlgebra C} {J : Joins τ.A} (K : Criterion τ J)

noncomputable def extension : Extension τ where
  action := K.lifts.suprema.action
  unit := K.lifts.suprema.algebra.unit
  assoc := K.lifts.suprema.algebra.assoc
  thin := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro R
    change K.lifts.evaluate R.1 = τ.a.app c R
    apply J.antisymm
    · exact (K.lifts.evaluate_le_iff _ _).mpr
        ((thin_le_iff τ J K.compatible R _).mp (J.refl _))
    · exact (thin_le_iff τ J K.compatible R _).mpr (K.lifts.evaluate_upper R.1)

theorem extension_joins : K.extension.PreservesJoins J :=
  fun _ x y => K.lifts.evaluate_pure_union x y

noncomputable def fixedExtension : FixedExtension τ J := ⟨K.extension, K.extension_joins⟩

end Criterion

omit [FiniteFutures C] in
theorem action_finUnion {τ : ThinAlgebra C} (E : Extension τ) (J : Joins τ.A)
    (preserves : E.PreservesJoins J) {c : C} {I : Type u} (F : Finset I)
    (R : I → Behavior τ.A c) :
    E.action.app c (FreeTransport.finUnion F R) = J.finiteSup F (fun i => E.action.app c (R i)) := by
  apply J.antisymm
  · apply (E.action_le_iff J preserves _ _).mpr
    apply (upperBound_finUnion J.ordered F R _).mpr
    intro i member
    apply (E.action_le_iff J preserves _ _).mp
    exact (J.finiteSup_le_iff F (fun i => E.action.app c (R i)) _).mp (J.refl _) i member
  · apply (J.finiteSup_le_iff _ _ _).mpr
    intro i member
    apply (E.action_le_iff J preserves _ _).mpr
    apply (upperBound_finUnion J.ordered F R _).mp _ i member
    exact (E.action_le_iff J preserves _ _).mp (J.refl _)

noncomputable def liftsOfExtension {τ : ThinAlgebra C} (E : Extension τ) (J : Joins τ.A)
    (preserves : E.PreservesJoins J) : Lifts J where
  delta {c d} (f : c ⟶ d) (a : τ.A.obj d) :=
    E.action.app c (Behavior.principal (B := τ.A) f a)
  adjunction f a y := (E.action_le_iff J preserves _ y).trans (principal_upperBound_iff J f a y)
  square {c d b} (f : c ⟶ d) (h : c ⟶ b) (a : τ.A.obj d) := by
    have natural := E.action.naturality_apply h (Behavior.principal (B := τ.A) f a)
    change E.action.app b ((Behavior.principal (B := τ.A) f a).restrict h) =
      τ.A.map h (E.action.app c (Behavior.principal (B := τ.A) f a)) at natural
    exact natural.symm.trans
      ((congrArg (fun R => E.action.app b R) (Behavior.principal_restrict f h a)).trans
        (action_finUnion E J preserves _ _))

noncomputable def ofExtension {τ : ThinAlgebra C} (E : Extension τ) (J : Joins τ.A)
    (preserves : E.PreservesJoins J) : Criterion τ J where
  compatible := E.compatible J preserves
  lifts := liftsOfExtension E J preserves

instance criterion_subsingleton (τ : ThinAlgebra C) (J : Joins τ.A) :
    Subsingleton (Criterion τ J) := by
  constructor
  intro K N
  cases K with
  | mk compatibleK liftsK =>
    cases N with
    | mk compatibleN liftsN =>
      have same : liftsK = liftsN := Subsingleton.elim _ _
      cases same
      rfl

/-- This is the fixed-join equivalence; existence over some joins is a separate statement. -/
noncomputable def fixedEquiv (τ : ThinAlgebra C) (J : Joins τ.A) :
    Criterion τ J ≃ FixedExtension τ J where
  toFun K := K.fixedExtension
  invFun E := ofExtension E.1 J E.2
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

theorem reconstruct_ofExtension {τ : ThinAlgebra C} (E : Extension τ) (J : Joins τ.A)
    (preserves : E.PreservesJoins J) : (ofExtension E J preserves).extension = E :=
  (ofExtension E J preserves).extension.fixed_join_unique E J
    (ofExtension E J preserves).extension_joins preserves

/-- Variant A quantifies over join choices on the original diagram. -/
theorem nonempty_extension_iff (τ : ThinAlgebra C) :
    Nonempty (Extension τ) ↔ ∃ J : Joins τ.A, Nonempty (Criterion τ J) := by
  constructor
  · rintro ⟨E⟩
    exact ⟨Joins.ofAlgebra E.algebra, ⟨ofExtension E _ (fun _ _ _ => rfl)⟩⟩
  · rintro ⟨_, ⟨K⟩⟩
    exact ⟨K.extension⟩

omit [FiniteFutures C] in
theorem thin_action_finUnion (τ : ThinAlgebra C) (J : Joins τ.A)
    (compatible : CutCompatible τ J) {c : C} {I : Type u} (F : Finset I)
    (R : I → Behavior τ.A c) (thin : ∀ i, (R i).Sub)
    (whole : (FreeTransport.finUnion F R).Sub) :
    τ.a.app c ⟨FreeTransport.finUnion F R, whole⟩ =
      J.finiteSup F (fun i => τ.a.app c ⟨R i, thin i⟩) := by
  apply J.antisymm
  · apply (thin_le_iff τ J compatible _ _).mpr
    apply (upperBound_finUnion J.ordered F R _).mpr
    intro i member
    apply (thin_le_iff τ J compatible ⟨R i, thin i⟩ _).mp
    exact (J.finiteSup_le_iff F (fun i => τ.a.app c ⟨R i, thin i⟩) _).mp
      (J.refl _) i member
  · apply (J.finiteSup_le_iff _ _ _).mpr
    intro i member
    apply (thin_le_iff τ J compatible _ _).mpr
    apply (upperBound_finUnion J.ordered F R _).mp _ i member
    exact (thin_le_iff τ J compatible ⟨FreeTransport.finUnion F R, whole⟩ _).mp (J.refl _)

theorem principal_sub_of_epi {X : C ⥤ Type u} {c d : C} (f : c ⟶ d) [Epi f]
    (a : X.obj d) : (Behavior.principal f a).Sub := by
  intro e h
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨g, hg, rfl⟩ := (Behavior.mem_principal f a h x).mp hx
  obtain ⟨k, hk, rfl⟩ := (Behavior.mem_principal f a h y).mp hy
  have same : g = k := (cancel_epi f).mp (hg.trans hk.symm)
  rw [same]

noncomputable def epiDelta (τ : ThinAlgebra C) {c d : C} (f : c ⟶ d) (epic : Epi f)
    (a : τ.A.obj d) : τ.A.obj c :=
  τ.a.app c ⟨Behavior.principal f a, by letI := epic; exact principal_sub_of_epi f a⟩

theorem epiDelta_adjunction (τ : ThinAlgebra C) (J : Joins τ.A)
    (compatible : CutCompatible τ J) {c d : C} (f : c ⟶ d) (epic : Epi f)
    (a : τ.A.obj d) (y : τ.A.obj c) :
    J.le (epiDelta τ f epic a) y ↔ J.le a (τ.A.map f y) := by
  letI := epic
  exact (thin_le_iff τ J compatible ⟨Behavior.principal f a, principal_sub_of_epi f a⟩ y).trans
    (principal_upperBound_iff J f a y)

/-- Epic arrows make every principal thin; compatibility then supplies all lifts and squares. -/
noncomputable def epiLifts (τ : ThinAlgebra C) (J : Joins τ.A)
    (compatible : CutCompatible τ J) (epic : ∀ {c d : C} (f : c ⟶ d), Epi f) : Lifts J where
  delta f a := epiDelta τ f (epic f) a
  adjunction f a y := epiDelta_adjunction τ J compatible f (epic f) a y
  square {c d b} (f : c ⟶ d) (h : c ⟶ b) (a : τ.A.obj d) := by
    letI := epic f
    let R : ProfilePartialElements.ThinProfile τ.A c :=
      ⟨Behavior.principal f a, principal_sub_of_epi f a⟩
    let F := (Set.toFinite (Set.univ : Set (FutureSquare f h))).toFinset
    let pieces := fun s : FutureSquare f h =>
      Behavior.principal (B := τ.A) s.bottom (τ.A.map s.right a)
    have thin : ∀ s, (pieces s).Sub := by
      intro s
      letI := epic s.bottom
      exact principal_sub_of_epi _ _
    have whole : (FreeTransport.finUnion F pieces).Sub := by
      rw [← Behavior.principal_restrict]
      exact R.2.restrict h
    have split : (ProfilePartialElements.diagram τ.A).map h R =
        ⟨FreeTransport.finUnion F pieces, whole⟩ :=
      Subtype.ext (Behavior.principal_restrict f h a)
    have natural := τ.a.naturality_apply h R
    change τ.a.app b ((ProfilePartialElements.diagram τ.A).map h R) =
      τ.A.map h (epiDelta τ f (epic f) a) at natural
    exact natural.symm.trans ((congrArg (fun q => τ.a.app b q) split).trans
      (thin_action_finUnion τ J compatible F pieces thin whole))

theorem epi_fixed_nonempty_iff (τ : ThinAlgebra C) (J : Joins τ.A)
    (epic : ∀ {c d : C} (f : c ⟶ d), Epi f) :
    Nonempty (FixedExtension τ J) ↔ CutCompatible τ J := by
  constructor
  · rintro ⟨E⟩
    exact E.1.compatible J E.2
  · intro compatible
    exact ⟨(Criterion.mk compatible (epiLifts τ J compatible epic)).fixedExtension⟩

end Minerva.Experiments.FutureEvidence.FiniteProfileExtension

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.principalSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.principalSum

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.principalSum_values_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.principalSum_values_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.principalSum_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.principalSum_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.principal_upperBound_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.principal_upperBound_iff

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.upperBound_finUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.upperBound_finUnion

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.squareSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.squareSup

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate_upper

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate_principal

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate_stable

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.suprema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.suprema

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate_pure_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.evaluate_pure_union

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.ext

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Lifts.unique

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.lifts_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.lifts_subsingleton

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Criterion

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Criterion.extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Criterion.extension

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Criterion.extension_joins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Criterion.extension_joins

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Criterion.fixedExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.Criterion.fixedExtension

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.action_finUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.action_finUnion

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.liftsOfExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.liftsOfExtension

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.ofExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.ofExtension

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.criterion_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.criterion_subsingleton

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.fixedEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.fixedEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.reconstruct_ofExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.reconstruct_ofExtension

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.nonempty_extension_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.nonempty_extension_iff

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.thin_action_finUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.thin_action_finUnion

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.principal_sub_of_epi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.principal_sub_of_epi

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.epiDelta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.epiDelta

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.epiDelta_adjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.epiDelta_adjunction

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.epiLifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.epiLifts

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtension.epi_fixed_nonempty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtension.epi_fixed_nonempty_iff
