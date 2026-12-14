import MinervaOrder.FutureEvidenceAggregate

/-! The universal handler of a supplied aggregate reflects the pointwise order. -/

namespace Minerva.Affect

open CategoryTheory MinervaOrder.FutureEvidence MinervaOrder.FunctorToTypesSlice
open AlgebraOrder

universe u
variable {C : Type u} [Category.{u} C]

namespace FullMap

variable {X Y Z : Algebra C}

def Le (f g : X ⟶ Y) : Prop := ∀ c x, AlgebraOrder.Le Y (f.f.app c x) (g.f.app c x)

abbrev order (X Y : Algebra C) : PartialOrder (X ⟶ Y) where
  le := Le
  le_refl _ _ _ := AlgebraOrder.Le.refl _ _
  le_trans _ _ _ h k c x := AlgebraOrder.Le.trans (h c x) (k c x)
  le_antisymm f g h k := by
    apply Monad.Algebra.Hom.ext
    ext c x
    exact AlgebraOrder.Le.antisymm (h c x) (k c x)

private theorem join_le_iff (Y : Algebra C) {c : C} (x y z : Y.A.obj c) :
    AlgebraOrder.Le Y (join Y x y) z ↔ AlgebraOrder.Le Y x z ∧ AlgebraOrder.Le Y y z := by
  constructor
  · intro h
    exact ⟨AlgebraOrder.Le.trans (le_join_left Y x y) h,
      AlgebraOrder.Le.trans (by rw [join_comm]; exact le_join_left Y y x) h⟩
  · exact fun h => join_le h.1 h.2

noncomputable def joinNat {D : C ⥤ Type u} (f g : D ⟶ Y.A) : D ⟶ Y.A where
  app c := ↾fun x => join Y (f.app c x) (g.app c x)
  naturality := by
    intro c d k
    ext x
    exact (congrArg₂ (join Y) (f.naturality_apply k x) (g.naturality_apply k x)).trans
      (map_join Y k _ _).symm

theorem action_joinNat {D : C ⥤ Type u} (f g : D ⟶ Y.A) {c : C} (R : Behavior D c) :
    Y.a.app c (R.map (joinNat f g)) =
      join Y (Y.a.app c (R.map f)) (Y.a.app c (R.map g)) := by
  apply eq_of_le_iff
  intro z
  rw [join_le_iff, action_le_iff, action_le_iff, action_le_iff]
  constructor
  · intro bound
    constructor
    · intro d k x member
      obtain ⟨p, hp, rfl⟩ := (Behavior.mem_map f R k x).mp member
      exact (join_le_iff Y _ _ _).mp
        (bound d k _ ((Behavior.mem_map (joinNat f g) R k _).mpr ⟨p, hp, rfl⟩)) |>.1
    · intro d k x member
      obtain ⟨p, hp, rfl⟩ := (Behavior.mem_map g R k x).mp member
      exact (join_le_iff Y _ _ _).mp
        (bound d k _ ((Behavior.mem_map (joinNat f g) R k _).mpr ⟨p, hp, rfl⟩)) |>.2
  · rintro ⟨left, right⟩ d k x member
    obtain ⟨p, hp, rfl⟩ := (Behavior.mem_map (joinNat f g) R k x).mp member
    exact join_le
      (left d k _ ((Behavior.mem_map f R k _).mpr ⟨p, hp, rfl⟩))
      (right d k _ ((Behavior.mem_map g R k _).mpr ⟨p, hp, rfl⟩))

noncomputable def sup (f g : X ⟶ Y) : X ⟶ Y where
  f := joinNat f.f g.f
  h := by
    ext c R
    change Y.a.app c (R.map (joinNat f.f g.f)) =
      join Y (f.f.app c (X.a.app c R)) (g.f.app c (X.a.app c R))
    rw [Algebra.hom_action, Algebra.hom_action]
    exact action_joinNat _ _ _

theorem sup_eq_right_iff (f g : X ⟶ Y) : sup f g = g ↔ Le f g := by
  constructor
  · intro h c x
    exact congrArg (fun k : X ⟶ Y => k.f.app c x) h
  · intro h
    apply Monad.Algebra.Hom.ext
    ext c x
    exact h c x

theorem comp_sup (f : X ⟶ Y) (g h : Y ⟶ Z) : f ≫ sup g h = sup (f ≫ g) (f ≫ h) := rfl

theorem sup_comp (f g : X ⟶ Y) (h : Y ⟶ Z) : sup f g ≫ h = sup (f ≫ h) (g ≫ h) := by
  apply Monad.Algebra.Hom.ext
  ext c x
  exact hom_join h c _ _

noncomputable def bottom (X Y : Algebra C) : X ⟶ Y where
  f := {
    app c := ↾fun _ => Algebra.bottom Y c
    naturality := by intro c d f; ext x; exact (map_bottom Y f).symm }
  h := by
    ext c R
    change Y.a.app c (R.map _) = Algebra.bottom Y c
    apply AlgebraOrder.Le.antisymm _ (bottom_le Y _)
    apply action_least
    intro d f x member
    obtain ⟨p, _, rfl⟩ := (Behavior.mem_map _ R f x).mp member
    rw [map_bottom]
    exact AlgebraOrder.Le.refl Y _

theorem bottom_le (f : X ⟶ Y) : Le (bottom X Y) f := fun _ _ => AlgebraOrder.bottom_le Y _

end FullMap

namespace OrderedAggregate

variable {A : C ⥤ Type u} {P : Algebra A.Elements} {Q : Algebra C}

def HandlerLe (h k : DependentHandler P Q) : Prop :=
  ∀ c x, AlgebraOrder.Le Q (h.j.app c x) (k.j.app c x)

abbrev handlerOrder (P : Algebra A.Elements) (Q : Algebra C) : PartialOrder (DependentHandler P Q) where
  le := HandlerLe
  le_refl _ _ _ := AlgebraOrder.Le.refl _ _
  le_trans _ _ _ h k c x := AlgebraOrder.Le.trans (h c x) (k c x)
  le_antisymm h k left right := by
    apply DependentHandler.ext
    ext c x
    exact AlgebraOrder.Le.antisymm (left c x) (right c x)

theorem restrict_le_iff (G : Aggregate P) (f g : G.algebra ⟶ Q) :
    HandlerLe (G.unit.comp f) (G.unit.comp g) ↔ FullMap.Le f g := by
  constructor
  · intro h
    apply (FullMap.sup_eq_right_iff f g).mp
    apply G.uniq
    apply DependentHandler.ext
    ext c x
    exact h c x
  · intro h c x
    exact h c (G.unit.j.app c x)

/-- The order structures are local to the equivalence; no carrier instance is installed. -/
noncomputable def homOrderIso (G : Aggregate P) (Q : Algebra C) :
    letI := FullMap.order G.algebra Q
    letI := handlerOrder P Q
    (G.algebra ⟶ Q) ≃o DependentHandler P Q := by
  letI := FullMap.order G.algebra Q
  letI := handlerOrder P Q
  exact { G.homEquiv Q with map_rel_iff' := fun {f g} => restrict_le_iff G f g }

theorem desc_mono (G : Aggregate P) {h k : DependentHandler P Q} (below : HandlerLe h k) :
    FullMap.Le (G.desc h) (G.desc k) := by
  apply (restrict_le_iff G _ _).mp
  simpa only [G.fac] using below

end OrderedAggregate
end Minerva.Affect

/-- info: 'Minerva.Affect.FullMap.Le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.FullMap.Le

/-- info: 'Minerva.Affect.FullMap.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.FullMap.order

/-- info: 'Minerva.Affect.FullMap.joinNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.FullMap.joinNat

/-- info: 'Minerva.Affect.FullMap.action_joinNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.FullMap.action_joinNat

/-- info: 'Minerva.Affect.FullMap.sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.FullMap.sup

/-- info: 'Minerva.Affect.FullMap.sup_eq_right_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.FullMap.sup_eq_right_iff

/-- info: 'Minerva.Affect.FullMap.comp_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.FullMap.comp_sup

/-- info: 'Minerva.Affect.FullMap.sup_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.FullMap.sup_comp

/-- info: 'Minerva.Affect.FullMap.bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.FullMap.bottom

/-- info: 'Minerva.Affect.FullMap.bottom_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.FullMap.bottom_le

/-- info: 'Minerva.Affect.OrderedAggregate.HandlerLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrderedAggregate.HandlerLe

/-- info: 'Minerva.Affect.OrderedAggregate.handlerOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrderedAggregate.handlerOrder

/-- info: 'Minerva.Affect.OrderedAggregate.restrict_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrderedAggregate.restrict_le_iff

/-- info: 'Minerva.Affect.OrderedAggregate.homOrderIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrderedAggregate.homOrderIso

/-- info: 'Minerva.Affect.OrderedAggregate.desc_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrderedAggregate.desc_mono
