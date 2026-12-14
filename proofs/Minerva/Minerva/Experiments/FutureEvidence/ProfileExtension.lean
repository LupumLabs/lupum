import Minerva.Experiments.FutureEvidence.ProfilePartialElements
import MinervaOrder.FutureEvidenceStableSuprema
import MinervaOrder.FutureEvidenceLateAggregate

/-! Same-carrier extensions of a fixed thin action and compatibility with chosen joins. -/

namespace Minerva.Experiments.FutureEvidence.ProfileExtension

open CategoryTheory
open MinervaOrder.FutureEvidence

universe u

variable {C : Type u} [Category.{u} C]

abbrev ThinAlgebra (C : Type u) [Category.{u} C] :=
  (ProfilePartialElements.monad (C := C)).Algebra

/-- The existing monad inclusion restricts a full action without changing its carrier. -/
noncomputable def restrict (X : Algebra C) : ThinAlgebra C :=
  (Monad.algebraFunctorOfMonadHom ProfilePartialElements.inclusionMonadHom).obj X

/-- The target object includes the actual full action and its laws. -/
structure Extension (τ : ThinAlgebra C) where
  action : diagram τ.A ⟶ τ.A
  unit : MinervaOrder.FutureEvidence.unit τ.A ≫ action = 𝟙 τ.A
  assoc : multiplication τ.A ≫ action = map action ≫ action
  thin : ProfilePartialElements.inclusion τ.A ≫ action = τ.a

namespace Extension

variable {τ : ThinAlgebra C}

noncomputable def algebra (E : Extension τ) : Algebra C where
  A := τ.A
  a := E.action
  unit := E.unit
  assoc := E.assoc

noncomputable def ofAlgebra (X : Algebra C) : Extension (restrict X) where
  action := X.a
  unit := X.unit
  assoc := X.assoc
  thin := rfl

@[ext]
theorem ext {E F : Extension τ} (actions : E.action = F.action) : E = F := by
  cases E
  cases F
  cases actions
  rfl

theorem thin_action (E : Extension τ) (c : C)
    (R : ProfilePartialElements.ThinProfile τ.A c) :
    E.action.app c R.1 = τ.a.app c R :=
  congrArg (fun θ => θ.app c R) E.thin

end Extension

theorem thin_pure (τ : ThinAlgebra C) {c : C} (x : τ.A.obj c) :
    τ.a.app c (ProfilePartialElements.pure x) = x :=
  congrArg (fun θ => θ.app c x) τ.unit

theorem thin_restrict_value (τ : ThinAlgebra C) {c d : C}
    (R : ProfilePartialElements.ThinProfile τ.A c) (f : c ⟶ d) {a : τ.A.obj d}
    (member : a ∈ R.1.app f) : τ.A.map f (τ.a.app c R) = a := by
  have same : (ProfilePartialElements.diagram τ.A).map f R = ProfilePartialElements.pure a :=
    Subtype.ext (Behavior.restrict_eq_pure_of_sub R.2 f member)
  have natural := τ.a.naturality_apply f R
  change τ.a.app d ((ProfilePartialElements.diagram τ.A).map f R) =
    τ.A.map f (τ.a.app c R) at natural
  rw [same, thin_pure] at natural
  exact natural.symm

/-- This reconstruction needs only the given thin algebra. -/
theorem thin_reconstruction (τ : ThinAlgebra C) {c : C}
    (R : ProfilePartialElements.ThinProfile τ.A c) :
    R.1 = (Behavior.pure (τ.a.app c R)).mask (ProfilePartialElements.support R.1) := by
  apply Behavior.ext_mem
  intro d f a
  rw [Behavior.mem_mask, Behavior.pure_app_mem]
  constructor
  · intro member
    exact ⟨⟨a, member⟩, (thin_restrict_value τ R f member).symm⟩
  · rintro ⟨⟨b, member⟩, same⟩
    rw [same, thin_restrict_value τ R f member]
    exact member

/-- The subtype reuses the existing mask and thin predicate. -/
noncomputable def masked (X : C ⥤ Type u) {c : C} (S : Cosieve c) (x : X.obj c) :
    ProfilePartialElements.ThinProfile X c := by
  refine ⟨(Behavior.pure x).mask S, ?_⟩
  intro d f
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨_, ha⟩ := (Behavior.mem_mask _ S f a).mp ha
  obtain ⟨_, hb⟩ := (Behavior.mem_mask _ S f b).mp hb
  exact ((Behavior.pure_app_mem x f a).mp ha).trans
    ((Behavior.pure_app_mem x f b).mp hb).symm

noncomputable def cut (τ : ThinAlgebra C) {c : C} (S : Cosieve c) (x : τ.A.obj c) : τ.A.obj c :=
  τ.a.app c (masked τ.A S x)

theorem cut_value (τ : ThinAlgebra C) {c d : C} (S : Cosieve c) (x : τ.A.obj c)
    (f : c ⟶ d) (inside : S.arrows f) :
    τ.A.map f (cut τ S x) = τ.A.map f x := by
  apply thin_restrict_value τ (masked τ.A S x) f
  exact (Behavior.mem_mask _ S f _).mpr
    ⟨inside, (Behavior.pure_app_mem x f _).mpr rfl⟩

theorem cut_support (τ : ThinAlgebra C) {c : C}
    (R : ProfilePartialElements.ThinProfile τ.A c) :
    cut τ (ProfilePartialElements.support R.1) (τ.a.app c R) = τ.a.app c R := by
  apply congrArg (fun q => τ.a.app c q)
  exact Subtype.ext (thin_reconstruction τ R).symm

theorem masked_congr (X : C ⥤ Type u) {c : C} (S : Cosieve c) (x y : X.obj c)
    (agree : ∀ d (f : c ⟶ d), S.arrows f → X.map f x = X.map f y) :
    masked X S x = masked X S y := by
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f a
  change a ∈ ((Behavior.pure x).mask S).app f ↔ a ∈ ((Behavior.pure y).mask S).app f
  simp only [Behavior.mem_mask, Behavior.pure_app_mem]
  exact ⟨fun h => ⟨h.1, h.2.trans (agree d f h.1)⟩,
    fun h => ⟨h.1, h.2.trans (agree d f h.1).symm⟩⟩

/-- A chosen natural bounded-join structure on the unchanged diagram. -/
structure Joins (X : C ⥤ Type u) where
  order : ∀ c, SemilatticeSup (X.obj c)
  bottom : ∀ c, X.obj c
  bottom_le : ∀ c x, (order c).le (bottom c) x
  map_bottom : ∀ {c d} (f : c ⟶ d), X.map f (bottom c) = bottom d
  map_sup : ∀ {c d} (f : c ⟶ d) (x y : X.obj c),
    X.map f ((order c).sup x y) = (order d).sup (X.map f x) (X.map f y)

namespace Joins

variable {X : C ⥤ Type u} (J : Joins X)

def le {c : C} (x y : X.obj c) : Prop := (J.order c).le x y

abbrev sup {c : C} (x y : X.obj c) : X.obj c := (J.order c).sup x y

theorem refl {c : C} (x : X.obj c) : J.le x x := (J.order c).le_refl x

theorem trans {c : C} {x y z : X.obj c} (first : J.le x y) (last : J.le y z) : J.le x z :=
  (J.order c).le_trans x y z first last

theorem antisymm {c : C} {x y : X.obj c} (first : J.le x y) (last : J.le y x) : x = y :=
  (J.order c).le_antisymm x y first last

theorem sup_le_iff {c : C} (x y z : X.obj c) :
    J.le (J.sup x y) z ↔ J.le x z ∧ J.le y z := by
  letI := J.order c
  exact _root_.sup_le_iff

theorem sup_eq_right_iff {c : C} (x y : X.obj c) : J.sup x y = y ↔ J.le x y := by
  letI := J.order c
  exact sup_eq_right

theorem map_mono {c d : C} (f : c ⟶ d) {x y : X.obj c} (below : J.le x y) :
    J.le (X.map f x) (X.map f y) := by
  apply (J.sup_eq_right_iff _ _).mp
  exact (J.map_sup f x y).symm.trans
    (congrArg (fun a => X.map f a) ((J.sup_eq_right_iff _ _).mpr below))

def ordered : OrderedDiagram C where
  P := X
  le := J.le
  refl := J.refl
  trans := J.trans
  antisymm := J.antisymm
  map_mono := J.map_mono

noncomputable def finiteSup {c : C} {I : Type u} (F : Finset I) (g : I → X.obj c) : X.obj c := by
  letI := J.order c
  letI : Bot (X.obj c) := ⟨J.bottom c⟩
  letI : OrderBot (X.obj c) := ⟨J.bottom_le c⟩
  exact F.sup g

theorem finiteSup_le_iff {c : C} {I : Type u} (F : Finset I) (g : I → X.obj c) (y : X.obj c) :
    J.le (J.finiteSup F g) y ↔ ∀ i ∈ F, J.le (g i) y := by
  letI := J.order c
  letI : Bot (X.obj c) := ⟨J.bottom c⟩
  letI : OrderBot (X.obj c) := ⟨J.bottom_le c⟩
  exact Finset.sup_le_iff

theorem finiteSup_empty {c : C} {I : Type u} (g : I → X.obj c) :
    J.finiteSup ∅ g = J.bottom c := by
  letI := J.order c
  letI : Bot (X.obj c) := ⟨J.bottom c⟩
  letI : OrderBot (X.obj c) := ⟨J.bottom_le c⟩
  exact Finset.sup_empty

theorem finiteSup_insert {c : C} {I : Type u} [DecidableEq I] (i : I) (F : Finset I)
    (g : I → X.obj c) : J.finiteSup (insert i F) g = J.sup (g i) (J.finiteSup F g) := by
  letI := J.order c
  letI : Bot (X.obj c) := ⟨J.bottom c⟩
  letI : OrderBot (X.obj c) := ⟨J.bottom_le c⟩
  exact Finset.sup_insert

theorem map_finiteSup {c d : C} (f : c ⟶ d) {I : Type u} (F : Finset I) (g : I → X.obj c) :
    X.map f (J.finiteSup F g) = J.finiteSup F (fun i => X.map f (g i)) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [J.finiteSup_empty, J.finiteSup_empty, J.map_bottom]
  | @insert i F _ ih => rw [J.finiteSup_insert, J.finiteSup_insert, J.map_sup, ih]

noncomputable def ofAlgebra (A : Algebra C) : Joins A.A where
  order _ := {
    le := AlgebraOrder.Le A
    le_refl := AlgebraOrder.Le.refl A
    le_trans := fun _ _ _ => AlgebraOrder.Le.trans
    le_antisymm := fun _ _ => AlgebraOrder.Le.antisymm
    sup := AlgebraOrder.join A
    le_sup_left := AlgebraOrder.le_join_left A
    le_sup_right := fun x y => by
      rw [AlgebraOrder.join_comm]
      exact AlgebraOrder.le_join_left A y x
    sup_le := fun _ _ _ => AlgebraOrder.join_le }
  bottom := Algebra.bottom A
  bottom_le _ := AlgebraOrder.bottom_le A
  map_bottom := AlgebraOrder.map_bottom A
  map_sup := AlgebraOrder.map_join A

end Joins

/-- These hypotheses compare an independent thin action with the chosen full order. -/
structure CutCompatible (τ : ThinAlgebra C) (J : Joins τ.A) : Prop where
  bottom : ∀ c, J.bottom c = τ.a.app c ⟨Behavior.empty, Behavior.empty_sub⟩
  contract : ∀ {c} (S : Cosieve c) (x : τ.A.obj c), J.le (cut τ S x) x
  join : ∀ {c} (S : Cosieve c) (x y : τ.A.obj c),
    cut τ S (J.sup x y) = J.sup (cut τ S x) (cut τ S y)

theorem cut_adjunction (τ : ThinAlgebra C) (J : Joins τ.A) (compatible : CutCompatible τ J)
    {c : C} (S : Cosieve c) (x y : τ.A.obj c) :
    J.le (cut τ S x) y ↔
      ∀ d (f : c ⟶ d), S.arrows f → J.le (τ.A.map f x) (τ.A.map f y) := by
  constructor
  · intro below d f inside
    have moved := J.map_mono f below
    rwa [cut_value τ S x f inside] at moved
  · intro bound
    have masks : masked τ.A S (J.sup x y) = masked τ.A S y := by
      apply masked_congr
      intro d f inside
      rw [J.map_sup]
      exact (J.sup_eq_right_iff _ _).mpr (bound d f inside)
    have same := congrArg (fun R => τ.a.app c R) masks
    change cut τ S (J.sup x y) = cut τ S y at same
    rw [compatible.join] at same
    exact J.trans ((J.sup_eq_right_iff _ _).mp same) (compatible.contract S y)

theorem thin_le_iff (τ : ThinAlgebra C) (J : Joins τ.A) (compatible : CutCompatible τ J)
    {c : C} (R : ProfilePartialElements.ThinProfile τ.A c) (y : τ.A.obj c) :
    J.le (τ.a.app c R) y ↔ J.ordered.UpperBound R.1 y := by
  constructor
  · intro below d f a member
    have moved := J.map_mono f below
    rwa [thin_restrict_value τ R f member] at moved
  · intro bound
    rw [← cut_support τ R]
    apply (cut_adjunction τ J compatible _ _ _).mpr
    intro d f inside
    obtain ⟨a, member⟩ := inside
    rw [thin_restrict_value τ R f member]
    exact bound d f a member

def Extension.PreservesJoins {τ : ThinAlgebra C} (E : Extension τ) (J : Joins τ.A) : Prop :=
  ∀ c (x y : τ.A.obj c), E.action.app c ((Behavior.pure x).union (Behavior.pure y)) = J.sup x y

theorem Extension.le_iff {τ : ThinAlgebra C} (E : Extension τ) (J : Joins τ.A)
    (preserves : E.PreservesJoins J) {c : C} (x y : τ.A.obj c) :
    AlgebraOrder.Le E.algebra x y ↔ J.le x y := by
  change E.action.app c ((Behavior.pure x).union (Behavior.pure y)) = y ↔ _
  rw [preserves]
  exact J.sup_eq_right_iff x y

theorem Extension.preservesJoins_iff_order {τ : ThinAlgebra C} (E : Extension τ) (J : Joins τ.A) :
    E.PreservesJoins J ↔ ∀ c (x y : τ.A.obj c), AlgebraOrder.Le E.algebra x y ↔ J.le x y := by
  constructor
  · intro preserves c x y
    exact E.le_iff J preserves x y
  · intro orders c x y
    apply J.antisymm
    · apply (orders c _ _).mp
      apply AlgebraOrder.join_le
      · exact (orders c _ _).mpr ((J.order c).le_sup_left x y)
      · exact (orders c _ _).mpr ((J.order c).le_sup_right x y)
    · apply (J.sup_le_iff _ _ _).mpr
      exact ⟨(orders c _ _).mp (AlgebraOrder.le_join_left E.algebra x y),
        (orders c _ _).mp (Eq.mp
          (congrArg (fun z : E.algebra.A.obj c => AlgebraOrder.Le E.algebra y z)
            (AlgebraOrder.join_comm E.algebra y x))
          (AlgebraOrder.le_join_left E.algebra y x))⟩

theorem Extension.action_le_iff {τ : ThinAlgebra C} (E : Extension τ) (J : Joins τ.A)
    (preserves : E.PreservesJoins J) {c : C} (R : Behavior τ.A c) (y : τ.A.obj c) :
    J.le (E.action.app c R) y ↔ J.ordered.UpperBound R y := by
  constructor
  · intro below
    have bound := (AlgebraOrder.action_le_iff E.algebra R y).mp
      ((E.le_iff J preserves _ _).mpr below)
    exact fun d f a member => (E.le_iff J preserves _ _).mp (bound d f a member)
  · intro bound
    apply (E.le_iff J preserves _ _).mp
    apply (AlgebraOrder.action_le_iff E.algebra R y).mpr
    exact fun d f a member => (E.le_iff J preserves _ _).mpr (bound d f a member)

theorem Extension.cut_eq {τ : ThinAlgebra C} (E : Extension τ) {c : C}
    (S : Cosieve c) (x : τ.A.obj c) :
    cut τ S x = MinervaOrder.FutureEvidence.cut E.algebra S x :=
  (E.thin_action c (masked τ.A S x)).symm

private theorem mask_values_union {X : C ⥤ Type u} {c : C}
    (R Q : Behavior X c) (S : Cosieve c) :
    (R.union Q).mask S = (R.mask S).union (Q.mask S) := by
  apply Behavior.ext_mem
  intro d f a
  simp only [Behavior.mem_mask, CurrentGenerated.mem_union_iff]
  tauto

private theorem full_cut_join (A : Algebra C) {c : C} (S : Cosieve c) (x y : A.A.obj c) :
    MinervaOrder.FutureEvidence.cut A S (AlgebraOrder.join A x y) =
      AlgebraOrder.join A (MinervaOrder.FutureEvidence.cut A S x)
        (MinervaOrder.FutureEvidence.cut A S y) := by
  change MinervaOrder.FutureEvidence.cut A S
    (A.a.app c ((Behavior.pure x).union (Behavior.pure y))) = _
  calc
    _ = A.a.app c (((Behavior.pure x).union (Behavior.pure y)).mask S) := Cut.action A S _
    _ = A.a.app c (((Behavior.pure x).mask S).union ((Behavior.pure y).mask S)) :=
      congrArg (fun R => A.a.app c R) (mask_values_union _ _ S)
    _ = _ := AlgebraOrder.action_union A c _ _

theorem Extension.compatible {τ : ThinAlgebra C} (E : Extension τ) (J : Joins τ.A)
    (preserves : E.PreservesJoins J) : CutCompatible τ J where
  bottom c := by
    apply J.antisymm
    · exact J.bottom_le c _
    · rw [← E.thin_action c ⟨Behavior.empty, Behavior.empty_sub⟩]
      exact (E.le_iff J preserves _ _).mp (AlgebraOrder.bottom_le E.algebra _)
  contract S x := by
    rw [E.cut_eq]
    exact (E.le_iff J preserves _ _).mp (Cut.le_self E.algebra S x)
  join {c} S x y := by
    have first := congrArg (cut τ S) (preserves c x y).symm
    have last : AlgebraOrder.join (c := c) E.algebra
        (MinervaOrder.FutureEvidence.cut E.algebra S x)
        (MinervaOrder.FutureEvidence.cut E.algebra S y) = J.sup (cut τ S x) (cut τ S y) := by
      rw [← E.cut_eq, ← E.cut_eq]
      exact preserves c _ _
    exact first.trans ((E.cut_eq (c := c) S _).trans
      ((full_cut_join (c := c) E.algebra S x y).trans last))

theorem Extension.fixed_join_unique {τ : ThinAlgebra C} (E F : Extension τ) (J : Joins τ.A)
    (preservesE : E.PreservesJoins J) (preservesF : F.PreservesJoins J) : E = F := by
  apply Extension.ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro R
  apply J.antisymm
  · apply (E.le_iff J preservesE _ _).mp
    apply AlgebraOrder.action_least E.algebra R
    intro d f a member
    exact (E.le_iff J preservesE _ _).mpr
      ((F.le_iff J preservesF _ _).mp (AlgebraOrder.action_upper_bound F.algebra R f a member))
  · apply (F.le_iff J preservesF _ _).mp
    apply AlgebraOrder.action_least F.algebra R
    intro d f a member
    exact (F.le_iff J preservesF _ _).mpr
      ((E.le_iff J preservesE _ _).mp (AlgebraOrder.action_upper_bound E.algebra R f a member))

abbrev FixedExtension (τ : ThinAlgebra C) (J : Joins τ.A) :=
  { E : Extension τ // E.PreservesJoins J }

instance fixedExtension_subsingleton (τ : ThinAlgebra C) (J : Joins τ.A) :
    Subsingleton (FixedExtension τ J) :=
  ⟨fun E F => Subtype.ext (E.1.fixed_join_unique F.1 J E.2 F.2)⟩

end Minerva.Experiments.FutureEvidence.ProfileExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.ThinAlgebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.ThinAlgebra

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.algebra

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.ofAlgebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.ofAlgebra

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.ext

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.thin_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.thin_action

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.thin_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.thin_pure

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.thin_restrict_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.thin_restrict_value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.thin_reconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.thin_reconstruction

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.masked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.masked

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.cut

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.cut_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.cut_value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.cut_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.cut_support

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.masked_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.masked_congr

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.le

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.sup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.sup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.refl

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.trans

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.antisymm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.antisymm

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.sup_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.sup_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.sup_eq_right_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.sup_eq_right_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.map_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.map_mono

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.ordered

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.finiteSup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.finiteSup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.finiteSup_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.finiteSup_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.finiteSup_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.finiteSup_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.finiteSup_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.finiteSup_insert

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.map_finiteSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.map_finiteSup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.ofAlgebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Joins.ofAlgebra

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.CutCompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.CutCompatible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.cut_adjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.cut_adjunction

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.thin_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.thin_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.PreservesJoins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.PreservesJoins

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.preservesJoins_iff_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.preservesJoins_iff_order

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.action_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.action_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.cut_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.cut_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.compatible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.fixed_join_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.Extension.fixed_join_unique

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.FixedExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.FixedExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtension.fixedExtension_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtension.fixedExtension_subsingleton
