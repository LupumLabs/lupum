import Minerva.Experiments.FutureEvidence.ProfileAdmissible

/-!
Finite selected actual arrows detect all future bounds when their cofinal
continuations reflect the chosen join order. Lifts and square equations remain
separate data. No finite-outgoing or all-profile completeness premise is used.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileCofinalExtension

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension ProfileAdmissible

universe u

variable {C : Type u} [Category.{u} C]

structure Selection (C : Type u) [Category.{u} C] where
  arrows : ∀ c : C, Finset (Σ d : C, c ⟶ d)

abbrev Selected (E : Selection C) (c : C) := { e // e ∈ E.arrows c }

variable {X : C ⥤ Type u}

/-- Reflection is with respect to the chosen order, not just monotonicity. -/
structure Factor (J : Joins X) (E : Selection C) {c d : C} (f : c ⟶ d) where
  selected : Selected E c
  continuation : d ⟶ selected.1.1
  equation : f ≫ continuation = selected.1.2
  reflects : ∀ {a b : X.obj d},
    J.le (X.map continuation a) (X.map continuation b) → J.le a b

def Cofinal (J : Joins X) (E : Selection C) : Prop :=
  ∀ ⦃c d : C⦄ (f : c ⟶ d), Nonempty (Factor J E f)

theorem selected_upperBound_iff (J : Joins X) (E : Selection C) (cover : Cofinal J E)
    {c : C} (R : Behavior X c) (y : X.obj c) :
    J.ordered.UpperBound R y ↔
      ∀ e ∈ E.arrows c, ∀ a ∈ R.app e.2, J.le a (X.map e.2 y) := by
  constructor
  · intro bound e _ a member
    exact bound e.1 e.2 a member
  · intro selected d f a member
    obtain ⟨w⟩ := cover f
    apply w.reflects
    change J.le (X.map w.continuation a) (X.map w.continuation (X.map f y))
    rw [← X.map_comp_apply f w.continuation y, w.equation]
    have moved := R.transport f w.continuation member
    rw [w.equation] at moved
    exact selected w.selected.1 w.selected.2 _ moved

/-- Injectivity reflects a join order because the transport preserves binary
joins. An arbitrary injective monotone function would not justify this lemma. -/
theorem reflects_of_injective (J : Joins X) {c d : C} (f : c ⟶ d)
    (injective : Function.Injective (X.map f)) {a b : X.obj c}
    (below : J.le (X.map f a) (X.map f b)) : J.le a b := by
  apply (J.sup_eq_right_iff a b).mp
  apply injective
  rw [J.map_sup]
  exact (J.sup_eq_right_iff _ _).mpr below

/-- This certificate is independent of J; it is only a convenience sufficient
condition for the genuinely order-indexed cofinal hypothesis. -/
def InjectiveCofinal (X : C ⥤ Type u) (E : Selection C) : Prop :=
  ∀ ⦃c d : C⦄ (f : c ⟶ d), ∃ e ∈ E.arrows c,
    ∃ g : d ⟶ e.1, f ≫ g = e.2 ∧ Function.Injective (X.map g)

theorem InjectiveCofinal.cofinal {E : Selection C} (cover : InjectiveCofinal X E) (J : Joins X) :
    Cofinal J E := by
  intro c d f
  obtain ⟨e, member, g, factor, injective⟩ := cover f
  exact ⟨⟨⟨e, member⟩, g, factor, fun h => reflects_of_injective J g injective h⟩⟩

def factorAtom {J : Joins X} {E : Selection C} {c d : C} {f : c ⟶ d}
    (w : Factor J E f) (a : Atom X f) : Atom X w.selected.1.2 :=
  ⟨X.map w.continuation a.1, by
    rw [← w.equation]
    exact transport_admissible a.2 w.continuation⟩

/-- Only selected adjoints are additional operations. -/
structure Adjoints (J : Joins X) (E : Selection C) where
  delta : ∀ {c : C} (e : Selected E c), Atom X e.1.2 → X.obj c
  adjunction : ∀ {c : C} (e : Selected E c) (a : Atom X e.1.2) (x : X.obj c),
    J.le (delta e a) x ↔ J.le a.1 (X.map e.1.2 x)

namespace Adjoints

variable {J : Joins X} {E : Selection C} (K : Adjoints J E)

theorem via_factor_iff {c d : C} {f : c ⟶ d} (w : Factor J E f) (a : Atom X f)
    (x : X.obj c) : J.le (K.delta w.selected (factorAtom w a)) x ↔ J.le a.1 (X.map f x) := by
  rw [K.adjunction]
  change J.le (X.map w.continuation a.1) (X.map w.selected.1.2 x) ↔ _
  rw [← w.equation, X.map_comp_apply]
  exact ⟨w.reflects, J.map_mono w.continuation⟩

noncomputable def lift (cover : Cofinal J E) {c d : C} (f : c ⟶ d) (a : Atom X f) : X.obj c :=
  let w := Classical.choice (cover f)
  K.delta w.selected (factorAtom w a)

theorem lift_adjunction (cover : Cofinal J E) {c d : C} (f : c ⟶ d) (a : Atom X f)
    (x : X.obj c) : J.le (K.lift cover f a) x ↔ J.le a.1 (X.map f x) :=
  K.via_factor_iff (Classical.choice (cover f)) a x

/-- No natural choice of factorizations is assumed; adjunction forces agreement. -/
theorem lift_eq_of_factor (cover : Cofinal J E) {c d : C} {f : c ⟶ d}
    (w : Factor J E f) (a : Atom X f) :
    K.lift cover f a = K.delta w.selected (factorAtom w a) := by
  apply J.antisymm
  · exact (K.lift_adjunction cover f a _).mpr
      ((K.via_factor_iff w a _).mp (J.refl _))
  · exact (K.via_factor_iff w a _).mpr
      ((K.lift_adjunction cover f a _).mp (J.refl _))

noncomputable def evaluate {c : C} (R : Behavior X c) : X.obj c :=
  J.finiteSup (E.arrows c).attach (fun e => J.finiteSup (R.app e.1.2).attach
    (fun a => K.delta e ⟨a.1, occurrence_admissible R e.1.2 a.2⟩))

theorem evaluate_le_iff (cover : Cofinal J E) {c : C} (R : Behavior X c) (y : X.obj c) :
    J.le (K.evaluate R) y ↔ J.ordered.UpperBound R y := by
  rw [selected_upperBound_iff J E cover R y]
  unfold evaluate
  rw [J.finiteSup_le_iff]
  constructor
  · intro bound e member a ha
    exact (K.adjunction ⟨e, member⟩ ⟨a, occurrence_admissible R e.2 ha⟩ y).mp
      ((J.finiteSup_le_iff _ _ _).mp (bound ⟨e, member⟩ (Finset.mem_attach _ _))
        ⟨a, ha⟩ (Finset.mem_attach _ _))
  · intro bound e _
    apply (J.finiteSup_le_iff _ _ _).mpr
    intro a _
    exact (K.adjunction e ⟨a.1, occurrence_admissible R e.1.2 a.2⟩ y).mpr
      (bound e.1 e.2 a.1 a.2)

theorem evaluate_upper (cover : Cofinal J E) {c : C} (R : Behavior X c) :
    J.ordered.UpperBound R (K.evaluate R) :=
  (K.evaluate_le_iff cover R _).mp (J.refl _)

theorem evaluate_principal (cover : Cofinal J E) {c d : C} (f : c ⟶ d) (a : Atom X f) :
    K.evaluate (principal f a.1 a.2) = K.lift cover f a := by
  apply J.antisymm
  · exact (K.evaluate_le_iff cover _ _).mpr
      ((principal_upperBound_iff J f a.1 a.2 _).mpr
        ((K.lift_adjunction cover f a _).mp (J.refl _)))
  · exact (K.lift_adjunction cover f a _).mpr
      ((principal_upperBound_iff J f a.1 a.2 _).mp (K.evaluate_upper cover _))

theorem evaluate_selected (cover : Cofinal J E) {c : C} (e : Selected E c)
    (a : Atom X e.1.2) : K.evaluate (principal e.1.2 a.1 a.2) = K.delta e a := by
  apply J.antisymm
  · exact (K.evaluate_le_iff cover _ _).mpr
      ((principal_upperBound_iff J e.1.2 a.1 a.2 _).mpr
        ((K.adjunction e a _).mp (J.refl _)))
  · exact (K.adjunction e a _).mpr
      ((principal_upperBound_iff J e.1.2 a.1 a.2 _).mp (K.evaluate_upper cover _))

/-- Finite endpoint values, retaining all parallel factorization witnesses in
their membership condition before equal values are merged by the finset. -/
noncomputable def squareSup {c b : C} (e : Selected E c) (h : c ⟶ b)
    (a : Atom X e.1.2) : X.obj b :=
  J.finiteSup (E.arrows b).attach (fun k =>
    J.finiteSup (squareValues e.1.2 h a.1 a.2 k.1.2).attach (fun z =>
      K.delta k ⟨z.1, square_value_admissible a.2 z.2⟩))

theorem evaluate_restrict_principal {c b : C} (e : Selected E c) (h : c ⟶ b)
    (a : Atom X e.1.2) :
    K.evaluate ((principal e.1.2 a.1 a.2).restrict h) = K.squareSup e h a := rfl

@[ext] theorem ext {K N : Adjoints J E} (same : @K.delta = @N.delta) : K = N := by
  cases K
  cases N
  cases same
  rfl

theorem unique (N : Adjoints J E) : K = N := by
  apply ext
  funext c e a
  apply J.antisymm
  · exact (K.adjunction e a _).mpr ((N.adjunction e a _).mp (J.refl _))
  · exact (N.adjunction e a _).mpr ((K.adjunction e a _).mp (J.refl _))

end Adjoints

/-- Adjunction gives least bounds; only the selected square equations add
stability. Neither field assumes an evaluator for arbitrary profiles. -/
structure Lifts (J : Joins X) (E : Selection C) where
  adjoints : Adjoints J E
  square : ∀ {c b : C} (e : Selected E c) (h : c ⟶ b) (a : Atom X e.1.2),
    X.map h (adjoints.delta e a) = adjoints.squareSup e h a

namespace Lifts

variable {J : Joins X} {E : Selection C} (K : Lifts J E)

theorem evaluate_stable (cover : Cofinal J E) {c b : C} (h : c ⟶ b) (R : Behavior X c) :
    X.map h (K.adjoints.evaluate R) = K.adjoints.evaluate (R.restrict h) := by
  apply J.antisymm
  · change J.le (X.map h (J.finiteSup (E.arrows c).attach _)) _
    rw [J.map_finiteSup]
    apply (J.finiteSup_le_iff _ _ _).mpr
    intro e _
    rw [J.map_finiteSup]
    apply (J.finiteSup_le_iff _ _ _).mpr
    intro a _
    rw [K.square]
    unfold Adjoints.squareSup
    apply (J.finiteSup_le_iff _ _ _).mpr
    intro k _
    apply (J.finiteSup_le_iff _ _ _).mpr
    intro z _
    apply (K.adjoints.adjunction _ _ _).mpr
    obtain ⟨g, factor, value⟩ := (mem_squareValues _ _ _ _ _ _).mp z.2
    have moved := R.transport e.1.2 g a.2
    rw [factor, value] at moved
    exact K.adjoints.evaluate_upper cover (R.restrict h) k.1.1 k.1.2 z.1 moved
  · apply (K.adjoints.evaluate_le_iff cover _ _).mpr
    exact J.ordered.upperBound_restrict R _ h (K.adjoints.evaluate_upper cover R)

noncomputable def suprema (cover : Cofinal J E) : OrderedDiagram.StableSuprema J.ordered where
  sup := K.adjoints.evaluate
  upper := K.adjoints.evaluate_upper cover
  least R y := (K.adjoints.evaluate_le_iff cover R y).mpr
  stable := K.evaluate_stable cover

theorem evaluate_pure_union (cover : Cofinal J E) {c : C} (x y : X.obj c) :
    K.adjoints.evaluate ((Behavior.pure x).union (Behavior.pure y)) = J.sup x y := by
  apply J.antisymm
  · apply (K.adjoints.evaluate_le_iff cover _ _).mpr
    apply (J.ordered.upperBound_union _ _ _).mpr
    exact ⟨(J.ordered.upperBound_pure _ _).mpr ((J.order c).le_sup_left x y),
      (J.ordered.upperBound_pure _ _).mpr ((J.order c).le_sup_right x y)⟩
  · apply (J.sup_le_iff _ _ _).mpr
    have bounds := (J.ordered.upperBound_union _ _ _).mp
      (K.adjoints.evaluate_upper cover ((Behavior.pure x).union (Behavior.pure y)))
    exact ⟨(J.ordered.upperBound_pure _ _).mp bounds.1,
      (J.ordered.upperBound_pure _ _).mp bounds.2⟩

theorem unique (N : Lifts J E) : K = N := by
  cases K with
  | mk adjK squareK =>
    cases N with
    | mk adjN squareN =>
      have same := adjK.unique adjN
      cases same
      rfl

end Lifts

/-- A fixed-join certificate. Cofinality is explicitly indexed by that J. -/
structure CofinalCriterion (τ : ThinAlgebra C) (J : Joins τ.A) (E : Selection C) where
  cofinal : Cofinal J E
  compatible : CutCompatible τ J
  lifts : Lifts J E

namespace CofinalCriterion

variable {τ : ThinAlgebra C} {J : Joins τ.A} {E : Selection C} (K : CofinalCriterion τ J E)

noncomputable def extension : Extension τ where
  action := (K.lifts.suprema K.cofinal).action
  unit := (K.lifts.suprema K.cofinal).algebra.unit
  assoc := (K.lifts.suprema K.cofinal).algebra.assoc
  thin := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro R
    change K.lifts.adjoints.evaluate R.1 = τ.a.app c R
    apply J.antisymm
    · exact (K.lifts.adjoints.evaluate_le_iff K.cofinal _ _).mpr
        ((thin_le_iff τ J K.compatible R _).mp (J.refl _))
    · exact (thin_le_iff τ J K.compatible R _).mpr
        (K.lifts.adjoints.evaluate_upper K.cofinal R.1)

theorem extension_joins : K.extension.PreservesJoins J :=
  fun _ x y => K.lifts.evaluate_pure_union K.cofinal x y

noncomputable def fixedExtension : FixedExtension τ J := ⟨K.extension, K.extension_joins⟩

theorem extension_order {c : C} (x y : τ.A.obj c) :
    AlgebraOrder.Le K.extension.algebra x y ↔ J.le x y :=
  K.extension.le_iff J K.extension_joins x y

end CofinalCriterion

/-- Recovery first uses only leastness of the actual action on admissible
principals. No stability equation is assumed to recover these adjoints. -/
noncomputable def adjointsOfExtension {τ : ThinAlgebra C} (F : Extension τ)
    (J : Joins τ.A) (preserves : F.PreservesJoins J) (E : Selection C) : Adjoints J E where
  delta e a := F.action.app _ (principal e.1.2 a.1 a.2)
  adjunction e a y :=
    (F.action_le_iff J preserves _ y).trans (principal_upperBound_iff J e.1.2 a.1 a.2 y)

theorem adjointsOfExtension_evaluate {τ : ThinAlgebra C} (F : Extension τ)
    (J : Joins τ.A) (preserves : F.PreservesJoins J) (E : Selection C)
    (cover : Cofinal J E) {c : C} (R : Behavior τ.A c) :
    (adjointsOfExtension F J preserves E).evaluate R = F.action.app c R := by
  apply J.antisymm
  · exact ((adjointsOfExtension F J preserves E).evaluate_le_iff cover _ _).mpr
      ((F.action_le_iff J preserves _ _).mp (J.refl _))
  · exact (F.action_le_iff J preserves _ _).mpr
      ((adjointsOfExtension F J preserves E).evaluate_upper cover R)

/-- Only after evaluation has been identified by leastness does naturality
recover the selected square equations. -/
noncomputable def liftsOfExtension {τ : ThinAlgebra C} (F : Extension τ)
    (J : Joins τ.A) (preserves : F.PreservesJoins J) (E : Selection C)
    (cover : Cofinal J E) : Lifts J E where
  adjoints := adjointsOfExtension F J preserves E
  square e h a := by
    have natural := F.action.naturality_apply h (principal (X := τ.A) e.1.2 a.1 a.2)
    change F.action.app _ ((principal (X := τ.A) e.1.2 a.1 a.2).restrict h) =
      τ.A.map h (F.action.app _ (principal (X := τ.A) e.1.2 a.1 a.2)) at natural
    exact natural.symm.trans
      ((adjointsOfExtension_evaluate F J preserves E cover _).symm.trans
        ((adjointsOfExtension F J preserves E).evaluate_restrict_principal e h a))

noncomputable def ofExtension {τ : ThinAlgebra C} (F : Extension τ)
    (J : Joins τ.A) (preserves : F.PreservesJoins J) (E : Selection C)
    (cover : Cofinal J E) : CofinalCriterion τ J E where
  cofinal := cover
  compatible := F.compatible J preserves
  lifts := liftsOfExtension F J preserves E cover

instance criterion_subsingleton (τ : ThinAlgebra C) (J : Joins τ.A) (E : Selection C) :
    Subsingleton (CofinalCriterion τ J E) := by
  constructor
  intro K N
  cases K with
  | mk coverK compatibleK liftsK =>
    cases N with
    | mk coverN compatibleN liftsN =>
      have same := liftsK.unique liftsN
      cases same
      rfl

/-- E is supplied with a certificate for this fixed J. Existence over J is a
separate theorem and requires a cover available for the join choice in use. -/
noncomputable def fixedEquiv (τ : ThinAlgebra C) (J : Joins τ.A) (E : Selection C)
    (cover : Cofinal J E) : CofinalCriterion τ J E ≃ FixedExtension τ J where
  toFun K := K.fixedExtension
  invFun F := ofExtension F.1 J F.2 E cover
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

theorem reconstruct_ofExtension {τ : ThinAlgebra C} (F : Extension τ)
    (J : Joins τ.A) (preserves : F.PreservesJoins J) (E : Selection C)
    (cover : Cofinal J E) : (ofExtension F J preserves E cover).extension = F :=
  (ofExtension F J preserves E cover).extension.fixed_join_unique F J
    (ofExtension F J preserves E cover).extension_joins preserves

/-- Exact existential version: only the join choice being witnessed needs
coverage. It does not strengthen that condition to coverage for every J. -/
theorem exists_fixedExtension_iff (τ : ThinAlgebra C) (E : Selection C) :
    (∃ J : Joins τ.A, Cofinal J E ∧ Nonempty (FixedExtension τ J)) ↔
      ∃ J : Joins τ.A, Nonempty (CofinalCriterion τ J E) := by
  constructor
  · rintro ⟨J, cover, ⟨F⟩⟩
    exact ⟨J, ⟨ofExtension F.1 J F.2 E cover⟩⟩
  · rintro ⟨J, ⟨K⟩⟩
    exact ⟨J, K.cofinal, ⟨K.fixedExtension⟩⟩

/-- Variant A under a uniform cover. In particular, an injective-factor
certificate supplies this hypothesis using join preservation, not monotonicity
alone. This does not identify distinct possible join choices. -/
theorem nonempty_extension_iff {τ : ThinAlgebra C} (E : Selection C)
    (cover : ∀ J : Joins τ.A, Cofinal J E) :
    Nonempty (Extension τ) ↔ ∃ J : Joins τ.A, Nonempty (CofinalCriterion τ J E) := by
  constructor
  · rintro ⟨F⟩
    exact ⟨Joins.ofAlgebra F.algebra,
      ⟨ofExtension F _ (fun _ _ _ => rfl) E (cover _)⟩⟩
  · rintro ⟨_, ⟨K⟩⟩
    exact ⟨K.extension⟩

theorem nonempty_extension_iff_of_injective {τ : ThinAlgebra C} (E : Selection C)
    (cover : InjectiveCofinal τ.A E) :
    Nonempty (Extension τ) ↔ ∃ J : Joins τ.A, Nonempty (CofinalCriterion τ J E) :=
  nonempty_extension_iff E cover.cofinal

end Minerva.Experiments.FutureEvidence.ProfileCofinalExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Selection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Selection

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Selected

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Factor

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Cofinal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Cofinal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.selected_upperBound_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.selected_upperBound_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.reflects_of_injective' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.reflects_of_injective

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.InjectiveCofinal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.InjectiveCofinal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.InjectiveCofinal.cofinal' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.InjectiveCofinal.cofinal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.factorAtom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.factorAtom

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.via_factor_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.via_factor_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.lift

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.lift_adjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.lift_adjunction

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.lift_eq_of_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.lift_eq_of_factor

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate_upper

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate_principal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate_selected

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.squareSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.squareSup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate_restrict_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.evaluate_restrict_principal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.ext

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Adjoints.unique

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Lifts

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Lifts.evaluate_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Lifts.evaluate_stable

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Lifts.suprema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Lifts.suprema

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Lifts.evaluate_pure_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Lifts.evaluate_pure_union

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Lifts.unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.Lifts.unique

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.CofinalCriterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.CofinalCriterion

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.CofinalCriterion.extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.CofinalCriterion.extension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.CofinalCriterion.extension_joins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.CofinalCriterion.extension_joins

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.CofinalCriterion.fixedExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.CofinalCriterion.fixedExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.CofinalCriterion.extension_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.CofinalCriterion.extension_order

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.adjointsOfExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.adjointsOfExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.adjointsOfExtension_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.adjointsOfExtension_evaluate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.liftsOfExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.liftsOfExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.ofExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.ofExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.criterion_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.criterion_subsingleton

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.fixedEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.fixedEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.reconstruct_ofExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.reconstruct_ofExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.exists_fixedExtension_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.exists_fixedExtension_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.nonempty_extension_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.nonempty_extension_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.nonempty_extension_iff_of_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtension.nonempty_extension_iff_of_injective
