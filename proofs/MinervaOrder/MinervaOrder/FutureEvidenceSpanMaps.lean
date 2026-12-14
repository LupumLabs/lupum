import MinervaOrder.FutureEvidenceBranchSpan

/-! Maps of span witnesses preserve endpoints; additional observations require their own equation. -/

namespace MinervaOrder.FutureEvidence.EnumerableSpan

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {A B D E : C ⥤ Type u}

structure Hom (S T : EnumerableSpan A B) where
  map : S.apex ⟶ T.apex
  left : map ≫ T.left = S.left
  right : map ≫ T.right = S.right

namespace Hom

@[ext]
theorem ext {S T : EnumerableSpan A B} {f g : Hom S T} (same : f.map = g.map) : f = g := by
  cases f
  cases g
  cases same
  rfl

def id (S : EnumerableSpan A B) : Hom S S := ⟨𝟙 S.apex, Category.id_comp _, Category.id_comp _⟩

def comp {S T U : EnumerableSpan A B} (f : Hom S T) (g : Hom T U) : Hom S U where
  map := f.map ≫ g.map
  left := by rw [Category.assoc, g.left, f.left]
  right := by rw [Category.assoc, g.right, f.right]

theorem den_le {S T : EnumerableSpan A B} (f : Hom S T) : Program.Le S.den T.den := by
  apply (den_le_iff S T).mpr
  rintro c x y ⟨w, hx, hy⟩
  exact ⟨f.map.app c w,
    (ConcreteCategory.congr_hom (NatTrans.congr_app f.left c) w).trans hx,
    (ConcreteCategory.congr_hom (NatTrans.congr_app f.right c) w).trans hy⟩

end Hom

instance spanCategory : Category.{u} (EnumerableSpan A B) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := by intros; apply Hom.ext; exact Category.id_comp _
  comp_id := by intros; apply Hom.ext; exact Category.comp_id _
  assoc := by intros; apply Hom.ext; exact Category.assoc _ _ _

@[simp]
theorem id_map (S : EnumerableSpan A B) : (𝟙 S : S ⟶ S).map = 𝟙 S.apex := rfl

@[simp]
theorem comp_map {S T U : EnumerableSpan A B} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).map = f.map ≫ g.map := rfl

theorem iso_den {S T : EnumerableSpan A B} (e : S ≅ T) : S.den = T.den :=
  Program.Le.antisymm e.hom.den_le e.inv.den_le

open Classical in
/-- An isomorphism transports the entire search fibre, including internal witnesses. -/
theorem iso_fiber {S T : EnumerableSpan A B} (e : S ≅ T) (c : C) (x : A.obj c) :
    (S.enumeration.fiber c x).image (e.hom.map.app c) = T.enumeration.fiber c x := by
  classical
  ext w
  rw [Finset.mem_image, T.enumeration.mem_fiber]
  constructor
  · rintro ⟨v, member, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom.left c) v).trans
      ((S.enumeration.mem_fiber c x v).mp member)
  · intro member
    refine ⟨e.inv.map.app c w, (S.enumeration.mem_fiber c x _).mpr ?_, ?_⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv.left c) w).trans member
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg Hom.map e.inv_hom_id) c) w

/-- Composition transports both actual witnesses through the same middle endpoint. -/
noncomputable def mapComp {S S' : EnumerableSpan A B} {T T' : EnumerableSpan B D}
    (f : S ⟶ S') (g : T ⟶ T') : S.comp T ⟶ S'.comp T' where
  map :=
    { app := fun c => ↾fun s => ⟨(f.map.app c s.1.1, g.map.app c s.1.2), by
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app f.right c) s.1.1).trans
          (s.2.trans (ConcreteCategory.congr_hom (NatTrans.congr_app g.left c) s.1.2).symm)⟩
      naturality := by
        intro c d h
        apply ConcreteCategory.hom_ext
        intro s
        apply Subtype.ext
        change (f.map.app d (S.apex.map h s.1.1), g.map.app d (T.apex.map h s.1.2)) =
          (S'.apex.map h (f.map.app c s.1.1), T'.apex.map h (g.map.app c s.1.2))
        exact Prod.ext (f.map.naturality_apply h s.1.1) (g.map.naturality_apply h s.1.2) }
  left := by
    ext c s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app f.left c) s.1.1
  right := by
    ext c s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app g.right c) s.1.2

theorem mapComp_id (S : EnumerableSpan A B) (T : EnumerableSpan B D) :
    mapComp (𝟙 S) (𝟙 T) = 𝟙 (S.comp T) := by
  apply Hom.ext
  rfl

theorem mapComp_comp {S S' S'' : EnumerableSpan A B} {T T' T'' : EnumerableSpan B D}
    (f : S ⟶ S') (f' : S' ⟶ S'') (g : T ⟶ T') (g' : T' ⟶ T'') :
    mapComp (f ≫ f') (g ≫ g') = mapComp f g ≫ mapComp f' g' := by
  apply Hom.ext
  rfl

noncomputable def isoComp {S S' : EnumerableSpan A B} {T T' : EnumerableSpan B D}
    (e : S ≅ S') (f : T ≅ T') : S.comp T ≅ S'.comp T' where
  hom := mapComp e.hom f.hom
  inv := mapComp e.inv f.inv
  hom_inv_id := by rw [← mapComp_comp, e.hom_inv_id, f.hom_inv_id, mapComp_id]
  inv_hom_id := by rw [← mapComp_comp, e.inv_hom_id, f.inv_hom_id, mapComp_id]

/-- Reassociation changes brackets without changing any of the three witnesses. -/
noncomputable def associator (S : EnumerableSpan A B) (T : EnumerableSpan B D)
    (U : EnumerableSpan D E) : (S.comp T).comp U ≅ S.comp (T.comp U) where
  hom :=
    { map := { app := fun _ => ↾fun s =>
        ⟨(s.1.1.1.1, ⟨(s.1.1.1.2, s.1.2), s.2⟩), s.1.1.2⟩
               naturality := by intros; rfl }
      left := by rfl
      right := by rfl }
  inv :=
    { map := { app := fun _ => ↾fun s =>
        ⟨(⟨(s.1.1, s.1.2.1.1), s.2⟩, s.1.2.1.2), s.1.2.2⟩
               naturality := by intros; rfl }
      left := by rfl
      right := by rfl }
  hom_inv_id := by apply Hom.ext; rfl
  inv_hom_id := by apply Hom.ext; rfl

theorem associator_naturality {S S' : EnumerableSpan A B} {T T' : EnumerableSpan B D}
    {U U' : EnumerableSpan D E} (f : S ⟶ S') (g : T ⟶ T') (h : U ⟶ U') :
    mapComp (mapComp f g) h ≫ (associator S' T' U').hom =
      (associator S T U).hom ≫ mapComp f (mapComp g h) := by
  apply Hom.ext
  rfl

theorem associator_pentagon {F : C ⥤ Type u} (S : EnumerableSpan A B)
    (T : EnumerableSpan B D) (U : EnumerableSpan D E) (V : EnumerableSpan E F) :
    (associator (S.comp T) U V).hom ≫ (associator S T (U.comp V)).hom =
      mapComp (associator S T U).hom (𝟙 V) ≫
        (associator S (T.comp U) V).hom ≫ mapComp (𝟙 S) (associator T U V).hom := by
  apply Hom.ext
  rfl

noncomputable def leftUnitor (S : EnumerableSpan A B) : (id A).comp S ≅ S where
  hom :=
    { map := { app := fun _ => ↾fun s => s.1.2, naturality := by intros; rfl }
      left := by ext c s; exact s.2.symm
      right := by rfl }
  inv :=
    { map := { app := fun c => ↾fun s => ⟨(S.left.app c s, s), rfl⟩
               naturality := by
                 intro c d h
                 apply ConcreteCategory.hom_ext
                 intro s
                 apply Subtype.ext
                 change (S.left.app d (S.apex.map h s), S.apex.map h s) =
                   (A.map h (S.left.app c s), S.apex.map h s)
                 exact Prod.ext (S.left.naturality_apply h s) rfl }
      left := by rfl
      right := by rfl }
  hom_inv_id := by
    apply Hom.ext
    ext c s
    apply Subtype.ext
    exact Prod.ext s.2.symm rfl
  inv_hom_id := by apply Hom.ext; rfl

noncomputable def rightUnitor (S : EnumerableSpan A B) : S.comp (id B) ≅ S where
  hom :=
    { map := { app := fun _ => ↾fun s => s.1.1, naturality := by intros; rfl }
      left := by rfl
      right := by ext c s; exact s.2 }
  inv :=
    { map := { app := fun c => ↾fun s => ⟨(s, S.right.app c s), rfl⟩
               naturality := by
                 intro c d h
                 apply ConcreteCategory.hom_ext
                 intro s
                 apply Subtype.ext
                 change (S.apex.map h s, S.right.app d (S.apex.map h s)) =
                   (S.apex.map h s, B.map h (S.right.app c s))
                 exact Prod.ext rfl (S.right.naturality_apply h s) }
      left := by rfl
      right := by rfl }
  hom_inv_id := by
    apply Hom.ext
    ext c s
    apply Subtype.ext
    exact Prod.ext rfl s.2
  inv_hom_id := by apply Hom.ext; rfl

theorem associator_triangle (S : EnumerableSpan A B) (T : EnumerableSpan B D) :
    (associator S (id B) T).hom ≫ mapComp (𝟙 S) (leftUnitor T).hom =
      mapComp (rightUnitor S).hom (𝟙 T) := by
  apply Hom.ext
  rfl

end MinervaOrder.FutureEvidence.EnumerableSpan

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Hom

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Hom.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Hom.ext

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Hom.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Hom.id

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Hom.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Hom.comp

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Hom.den_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Hom.den_le

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.spanCategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.spanCategory

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.id_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.id_map

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.comp_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.comp_map

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.iso_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.iso_den

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.iso_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.iso_fiber

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.mapComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.mapComp

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.mapComp_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.mapComp_id

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.mapComp_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.mapComp_comp

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.isoComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.isoComp

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.associator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.associator

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.associator_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.associator_naturality

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.associator_pentagon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.associator_pentagon

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.leftUnitor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.leftUnitor

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.rightUnitor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.rightUnitor

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.associator_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.associator_triangle
