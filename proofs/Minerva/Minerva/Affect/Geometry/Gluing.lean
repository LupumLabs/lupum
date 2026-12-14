import MinervaOrder.FutureEvidenceTope
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! Finite compatible gluing of phase-fixed full algebras. -/

namespace Minerva.Affect.Geometry

open CategoryTheory MinervaOrder.FutureEvidence
open AlgebraOrder

universe u
variable {C : Type u} [Category.{u} C]

/-- Both local values are fixed, and their cuts agree on the overlap. -/
structure Compatible (T U : Tope C) (X : Algebra C) (c : C) where
  left : X.A.obj c
  right : X.A.obj c
  left_fixed : cut X (T.cosieve c) left = left
  right_fixed : cut X (U.cosieve c) right = right
  agree : cut X (U.cosieve c) left = cut X (T.cosieve c) right

namespace Compatible
variable {T U : Tope C} {X : Algebra C}

@[ext] theorem ext {c : C} {p q : Compatible T U X c}
    (left : p.left = q.left) (right : p.right = q.right) : p = q := by
  cases p
  cases q
  congr

variable (T U X)

/-- Disjoint phase-fixed parts are automatically compatible. -/
noncomputable def ofDisjoint (disjoint : T.inter U = Tope.bot C) {c : C}
    (x : (T.determined X).carrier.obj c) (y : (U.determined X).carrier.obj c) :
    Compatible T U X c where
  left := x.1
  right := y.1
  left_fixed := x.2
  right_fixed := y.2
  agree := by
    have empty : (T.cosieve c).inter (U.cosieve c) = Cosieve.bot c :=
      congrArg (fun V : Tope C => V.cosieve c) disjoint
    have swapped : (U.cosieve c).inter (T.cosieve c) = Cosieve.bot c :=
      (Cosieve.ext (fun _ _ => and_comm)).trans empty
    have left : cut X (U.cosieve c) x.1 = Algebra.bottom X c := by
      calc
        _ = cut X (U.cosieve c) (cut X (T.cosieve c) x.1) := by rw [x.2]
        _ = _ := Cut.comp X _ _ _
        _ = Algebra.bottom X c := by rw [swapped, Cut.bot]
    have right : cut X (T.cosieve c) y.1 = Algebra.bottom X c := by
      calc
        _ = cut X (T.cosieve c) (cut X (U.cosieve c) y.1) := by rw [y.2]
        _ = _ := Cut.comp X _ _ _
        _ = Algebra.bottom X c := by rw [empty, Cut.bot]
    exact left.trans right.symm

def diagram : C ⥤ Type u where
  obj := Compatible T U X
  map f := ↾fun p => {
    left := X.A.map f p.left
    right := X.A.map f p.right
    left_fixed := (Cut.map X f _ p.left).symm.trans (congrArg (X.A.map f) p.left_fixed)
    right_fixed := (Cut.map X f _ p.right).symm.trans (congrArg (X.A.map f) p.right_fixed)
    agree := (Cut.map X f _ p.left).symm.trans
      ((congrArg (X.A.map f) p.agree).trans (Cut.map X f _ p.right)) }
  map_id c := by ext p <;> exact X.A.map_id_apply c _
  map_comp f g := by ext p <;> exact X.A.map_comp_apply f g _

def leftNat : diagram T U X ⟶ X.A where
  app _ := ↾Compatible.left
  naturality _ _ _ := rfl

def rightNat : diagram T U X ⟶ X.A where
  app _ := ↾Compatible.right
  naturality _ _ _ := rfl

private theorem overlap : leftNat T U X ≫ U.cutNat X = rightNat T U X ≫ T.cutNat X := by
  ext c p
  exact p.agree

noncomputable def action {c : C} (R : Behavior (diagram T U X) c) : Compatible T U X c where
  left := X.a.app c (R.map (leftNat T U X))
  right := X.a.app c (R.map (rightNat T U X))
  left_fixed := by
    apply Cut.action_fixed
    intro d f x member
    obtain ⟨p, _, rfl⟩ := (Behavior.mem_map _ R f x).mp member
    exact p.left_fixed
  right_fixed := by
    apply Cut.action_fixed
    intro d f x member
    obtain ⟨p, _, rfl⟩ := (Behavior.mem_map _ R f x).mp member
    exact p.right_fixed
  agree := by
    change (U.cutHom X).f.app c (X.a.app c _) = (T.cutHom X).f.app c (X.a.app c _)
    rw [Algebra.hom_action, Algebra.hom_action, Behavior.map_map, Behavior.map_map]
    exact congrArg (fun k => X.a.app c (R.map k)) (overlap T U X)

def ordered : OrderedDiagram C where
  P := diagram T U X
  le p q := Le X p.left q.left ∧ Le X p.right q.right
  refl p := ⟨Le.refl X _, Le.refl X _⟩
  trans h k := ⟨Le.trans h.1 k.1, Le.trans h.2 k.2⟩
  antisymm h k := ext (Le.antisymm h.1 k.1) (Le.antisymm h.2 k.2)
  map_mono := by
    intro c d f p q h
    exact ⟨map_monotone X f h.1, map_monotone X f h.2⟩

noncomputable def suprema : (ordered T U X).StableSuprema where
  sup := action T U X
  upper R d f p member := ⟨
    action_upper_bound X _ f _ ((Behavior.mem_map _ R f _).mpr ⟨p, member, rfl⟩),
    action_upper_bound X _ f _ ((Behavior.mem_map _ R f _).mpr ⟨p, member, rfl⟩)⟩
  least R p bound := by
    constructor
    · apply action_least
      intro d f x member
      obtain ⟨q, hq, rfl⟩ := (Behavior.mem_map _ R f x).mp member
      exact (bound d f q hq).1
    · apply action_least
      intro d f x member
      obtain ⟨q, hq, rfl⟩ := (Behavior.mem_map _ R f x).mp member
      exact (bound d f q hq).2
  stable f R := ext (map_action X f _) (map_action X f _)

noncomputable def algebra : Algebra C := (suprema T U X).algebra

noncomputable def leftHom : algebra T U X ⟶ (T.determined X).algebra :=
  (T.determined X).lift ⟨leftNat T U X, rfl⟩ (fun _ p => p.left_fixed)

noncomputable def rightHom : algebra T U X ⟶ (U.determined X).algebra :=
  (U.determined X).lift ⟨rightNat T U X, rfl⟩ (fun _ p => p.right_fixed)

variable {T U X}

theorem cut_join_left {c : C} (p : Compatible T U X c) :
    cut X (T.cosieve c) (join X p.left p.right) = p.left := by
  change (T.cutHom X).f.app c _ = _
  rw [hom_join]
  change join X (cut X (T.cosieve c) p.left) (cut X (T.cosieve c) p.right) = _
  rw [p.left_fixed, ← p.agree, join_comm]
  exact Cut.le_self X _ _

theorem cut_join_right {c : C} (p : Compatible T U X c) :
    cut X (U.cosieve c) (join X p.left p.right) = p.right := by
  change (U.cutHom X).f.app c _ = _
  rw [hom_join]
  change join X (cut X (U.cosieve c) p.left) (cut X (U.cosieve c) p.right) = _
  rw [p.right_fixed, p.agree]
  exact Cut.le_self X _ _

noncomputable def glue {c : C} (p : Compatible T U X c) :
    ((T.union U).determined X).carrier.obj c :=
  ⟨join X p.left p.right, by
    change cut X ((T.cosieve c).union (U.cosieve c)) _ = _
    rw [Cut.union, p.cut_join_left, p.cut_join_right]⟩

variable (T U X)

noncomputable def restrict {c : C} (z : ((T.union U).determined X).carrier.obj c) :
    Compatible T U X c where
  left := cut X (T.cosieve c) z.1
  right := cut X (U.cosieve c) z.1
  left_fixed := Cut.idem X _ _
  right_fixed := Cut.idem X _ _
  agree := by
    rw [Cut.comp, Cut.comp]
    exact congrArg (fun S => cut X S z.1) (by ext d f; exact and_comm)

theorem restrict_glue {c : C} (p : Compatible T U X c) : restrict T U X p.glue = p :=
  ext p.cut_join_left p.cut_join_right

theorem glue_restrict {c : C} (z : ((T.union U).determined X).carrier.obj c) :
    (restrict T U X z).glue = z := by
  apply Subtype.ext
  exact (Cut.union X (T.cosieve c) (U.cosieve c) z.1).symm.trans z.2

noncomputable def restrictHom : ((T.union U).determined X).algebra ⟶ algebra T U X where
  f := {
    app _ := ↾restrict T U X
    naturality := by
      intro c d f
      apply ConcreteCategory.hom_ext
      intro z
      apply Compatible.ext
      · exact (Cut.map X f (T.cosieve c) z.1).symm
      · exact (Cut.map X f (U.cosieve c) z.1).symm }
  h := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro R
    apply Compatible.ext
    · change X.a.app c ((R.map _).map (leftNat T U X)) =
        (T.cutHom X).f.app c (X.a.app c (R.map ((T.union U).determined X).inclusion))
      rw [Algebra.hom_action, Behavior.map_map, Behavior.map_map]
      rfl
    · change X.a.app c ((R.map _).map (rightNat T U X)) =
        (U.cutHom X).f.app c (X.a.app c (R.map ((T.union U).determined X).inclusion))
      rw [Algebra.hom_action, Behavior.map_map, Behavior.map_map]
      rfl

/-- The inverse preserves the full action because restriction is a full carrier isomorphism. -/
noncomputable def gluingIso : ((T.union U).determined X).algebra ≅ algebra T U X :=
  Monad.Algebra.isoMk
    (NatIso.ofComponents (fun c => (Equiv.toIso {
      toFun := restrict T U X
      invFun := glue
      left_inv := glue_restrict T U X
      right_inv := restrict_glue T U X } :
        ((T.union U).determined X).carrier.obj c ≅ Compatible T U X c))
      (fun f => (restrictHom T U X).f.naturality f))
    (restrictHom T U X).h

/-- A compatible cone of full maps has a unique full map into compatible pairs. -/
noncomputable def lift {Y : Algebra C}
    (l : Y ⟶ (T.determined X).algebra) (r : Y ⟶ (U.determined X).algebra)
    (agree : ∀ c y, cut X (U.cosieve c) (l.f.app c y).1 =
      cut X (T.cosieve c) (r.f.app c y).1) : Y ⟶ algebra T U X where
  f := {
    app c := ↾fun y => ⟨(l.f.app c y).1, (r.f.app c y).1,
      (l.f.app c y).2, (r.f.app c y).2, agree c y⟩
    naturality := by
      intro c d f
      apply ConcreteCategory.hom_ext
      intro y
      apply Compatible.ext
      · exact congrArg Subtype.val (l.f.naturality_apply f y)
      · exact congrArg Subtype.val (r.f.naturality_apply f y) }
  h := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro R
    apply Compatible.ext
    · change X.a.app c ((R.map _).map (leftNat T U X)) =
        (l.f.app c (Y.a.app c R)).1
      rw [Behavior.map_map]
      exact (Algebra.hom_action (l ≫ (T.determined X).incl) c R).symm
    · change X.a.app c ((R.map _).map (rightNat T U X)) =
        (r.f.app c (Y.a.app c R)).1
      rw [Behavior.map_map]
      exact (Algebra.hom_action (r ≫ (U.determined X).incl) c R).symm

theorem lift_left {Y : Algebra C}
    (l : Y ⟶ (T.determined X).algebra) (r : Y ⟶ (U.determined X).algebra) (agree) :
    lift T U X l r agree ≫ leftHom T U X = l := by
  apply Monad.Algebra.Hom.ext
  rfl

theorem lift_right {Y : Algebra C}
    (l : Y ⟶ (T.determined X).algebra) (r : Y ⟶ (U.determined X).algebra) (agree) :
    lift T U X l r agree ≫ rightHom T U X = r := by
  apply Monad.Algebra.Hom.ext
  rfl

theorem hom_ext {Y : Algebra C} {f g : Y ⟶ algebra T U X}
    (left : f ≫ leftHom T U X = g ≫ leftHom T U X)
    (right : f ≫ rightHom T U X = g ≫ rightHom T U X) : f = g := by
  apply Monad.Algebra.Hom.ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro y
  apply Compatible.ext
  · exact congrArg (fun k => (k.f.app c y).1) left
  · exact congrArg (fun k => (k.f.app c y).1) right

private theorem cut_commute {c : C} (x : X.A.obj c) :
    cut X (T.cosieve c) (cut X (U.cosieve c) x) =
      cut X (U.cosieve c) (cut X (T.cosieve c) x) :=
  (congrArg (fun k : X ⟶ X => k.f.app c x) (T.cutHom_comm U X)).symm

noncomputable def overlapLeft : (T.determined X).algebra ⟶ ((T.inter U).determined X).algebra :=
  ((T.inter U).determined X).lift ((T.determined X).incl ≫ U.cutHom X) (by
    intro c x
    apply (T.determined_inter U X c _).mpr
    exact ⟨by change cut X (T.cosieve c) (cut X (U.cosieve c) x.1) = _
              rw [cut_commute, x.2]; rfl, Cut.idem X _ _⟩)

noncomputable def overlapRight : (U.determined X).algebra ⟶ ((T.inter U).determined X).algebra :=
  ((T.inter U).determined X).lift ((U.determined X).incl ≫ T.cutHom X) (by
    intro c x
    apply (T.determined_inter U X c _).mpr
    exact ⟨Cut.idem X _ _, by
      change cut X (U.cosieve c) (cut X (T.cosieve c) x.1) = _
      rw [cut_commute, x.2]
      rfl⟩)

theorem overlap_condition : leftHom T U X ≫ overlapLeft T U X =
    rightHom T U X ≫ overlapRight T U X := by
  apply Monad.Algebra.Hom.ext
  ext c p
  apply Subtype.ext
  exact p.agree

noncomputable def pullbackIsLimit : CategoryTheory.Limits.IsLimit
    (CategoryTheory.Limits.PullbackCone.mk (leftHom T U X) (rightHom T U X)
      (overlap_condition T U X)) :=
  CategoryTheory.Limits.PullbackCone.IsLimit.mk _
    (fun s => lift T U X s.fst s.snd (fun c y =>
      congrArg (fun k => (k.f.app c y).1) s.condition))
    (fun s => lift_left T U X s.fst s.snd _)
    (fun s => lift_right T U X s.fst s.snd _)
    (fun s _ hl hr => hom_ext T U X
      (hl.trans (lift_left T U X s.fst s.snd _).symm)
      (hr.trans (lift_right T U X s.fst s.snd _).symm))

end Compatible

variable (T : Tope C) {X Y : Algebra C}

noncomputable def fixedMap (h : X ⟶ Y) : (T.determined X).algebra ⟶ (T.determined Y).algebra :=
  (T.determined Y).lift ((T.determined X).incl ≫ h) (fun c x =>
    (Cut.hom h (T.cosieve c) x.1).symm.trans (congrArg (h.f.app c) x.2))

namespace Compatible
variable (T U : Tope C) {X Y : Algebra C}

noncomputable def map (h : X ⟶ Y) : algebra T U X ⟶ algebra T U Y :=
  lift T U Y (leftHom T U X ≫ fixedMap T h) (rightHom T U X ≫ fixedMap U h) (by
    intro c p
    exact (Cut.hom h _ p.left).symm.trans
      ((congrArg (h.f.app c) p.agree).trans (Cut.hom h _ p.right)))

theorem restrict_naturality (h : X ⟶ Y) :
    fixedMap (T.union U) h ≫ (gluingIso T U Y).hom =
      (gluingIso T U X).hom ≫ map T U h := by
  apply Monad.Algebra.Hom.ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro z
  apply Compatible.ext
  · exact (Cut.hom h (T.cosieve c) z.1).symm
  · exact (Cut.hom h (U.cosieve c) z.1).symm

theorem glue_naturality (h : X ⟶ Y) :
    map T U h ≫ (gluingIso T U Y).inv =
      (gluingIso T U X).inv ≫ fixedMap (T.union U) h := by
  apply Monad.Algebra.Hom.ext
  ext c p
  apply Subtype.ext
  exact (hom_join h c p.left p.right).symm

end Compatible
end Minerva.Affect.Geometry

/-- info: 'Minerva.Affect.Geometry.Compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible

/-- info: 'Minerva.Affect.Geometry.Compatible.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.ext

/-- info: 'Minerva.Affect.Geometry.Compatible.diagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.diagram

/-- info: 'Minerva.Affect.Geometry.Compatible.leftNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.leftNat

/-- info: 'Minerva.Affect.Geometry.Compatible.rightNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.rightNat

/-- info: 'Minerva.Affect.Geometry.Compatible.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.action

/-- info: 'Minerva.Affect.Geometry.Compatible.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.ordered

/-- info: 'Minerva.Affect.Geometry.Compatible.suprema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.suprema

/-- info: 'Minerva.Affect.Geometry.Compatible.algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.algebra

/-- info: 'Minerva.Affect.Geometry.Compatible.leftHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.leftHom

/-- info: 'Minerva.Affect.Geometry.Compatible.rightHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.rightHom

/-- info: 'Minerva.Affect.Geometry.Compatible.cut_join_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.cut_join_left

/-- info: 'Minerva.Affect.Geometry.Compatible.cut_join_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.cut_join_right

/-- info: 'Minerva.Affect.Geometry.Compatible.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.glue

/-- info: 'Minerva.Affect.Geometry.Compatible.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.restrict

/-- info: 'Minerva.Affect.Geometry.Compatible.restrict_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.restrict_glue

/-- info: 'Minerva.Affect.Geometry.Compatible.glue_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.glue_restrict

/-- info: 'Minerva.Affect.Geometry.Compatible.restrictHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.restrictHom

/-- info: 'Minerva.Affect.Geometry.Compatible.gluingIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.gluingIso

/-- info: 'Minerva.Affect.Geometry.Compatible.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.lift

/-- info: 'Minerva.Affect.Geometry.Compatible.lift_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.lift_left

/-- info: 'Minerva.Affect.Geometry.Compatible.lift_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.lift_right

/-- info: 'Minerva.Affect.Geometry.Compatible.hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.hom_ext

/-- info: 'Minerva.Affect.Geometry.Compatible.overlapLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.overlapLeft

/-- info: 'Minerva.Affect.Geometry.Compatible.overlapRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.overlapRight

/-- info: 'Minerva.Affect.Geometry.Compatible.overlap_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.overlap_condition

/-- info: 'Minerva.Affect.Geometry.Compatible.pullbackIsLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.pullbackIsLimit

/-- info: 'Minerva.Affect.Geometry.fixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.fixedMap

/-- info: 'Minerva.Affect.Geometry.Compatible.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.map

/-- info: 'Minerva.Affect.Geometry.Compatible.restrict_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.restrict_naturality

/-- info: 'Minerva.Affect.Geometry.Compatible.glue_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.glue_naturality

/-- info: 'Minerva.Affect.Geometry.Compatible.ofDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.ofDisjoint
