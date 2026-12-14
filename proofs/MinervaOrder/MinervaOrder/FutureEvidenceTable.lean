import MinervaOrder.FutureEvidenceDependentFamily
import MinervaOrder.RestrictedEvidence

namespace MinervaOrder.FutureEvidence

open CategoryTheory RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
  {θ : D ⟶ E} {B : D.Elements ⥤ Type u}

abbrev CurrentArgument (θ : D ⟶ E) (c : E.Elements) :=
  {x : D.obj c.1 // θ.app c.1 x = c.2}

abbrev CurrentTable (θ : D ⟶ E) (B : D.Elements ⥤ Type u) (c : E.Elements) :=
  (x : CurrentArgument θ c) → B.obj ⟨c.1, x.val⟩

def CurrentArgument.arrow {c : E.Elements} (x : CurrentArgument θ c) :
    c ⟶ (CategoryOfElements.map θ).obj ⟨c.1, x.val⟩ :=
  CategoryOfElements.homMk _ _ (𝟙 c.1) (by
    change E.map (𝟙 c.1) c.2 = θ.app c.1 x.val
    rw [E.map_id_apply]
    exact x.property.symm)

def FutureFamily.current {c : E.Elements}
    (f : FutureFamily (CategoryOfElements.map θ) B c) : CurrentTable θ B c :=
  fun x => f.app x.arrow

private noncomputable def predecessor (stable : Cartesian θ) {c : E.Elements}
    {d : D.Elements} (f : c ⟶ (CategoryOfElements.map θ).obj d) : CurrentArgument θ c :=
  ⟨Classical.choose (stable.1 f.val d.2 c.2 f.property),
    (Classical.choose_spec (stable.1 f.val d.2 c.2 f.property)).2⟩

private theorem predecessor_map (stable : Cartesian θ) {c : E.Elements}
    {d : D.Elements} (f : c ⟶ (CategoryOfElements.map θ).obj d) :
    D.map f.val (predecessor stable f).val = d.2 :=
  (Classical.choose_spec (stable.1 f.val d.2 c.2 f.property)).1

private theorem predecessor_unique (stable : Cartesian θ) {c : E.Elements}
    {d : D.Elements} (f : c ⟶ (CategoryOfElements.map θ).obj d)
    (x : CurrentArgument θ c) (hx : D.map f.val x.val = d.2) :
    predecessor stable f = x := by
  apply Subtype.ext
  exact stable.2 f.val ((predecessor_map stable f).trans hx.symm)
    ((predecessor stable f).property.trans x.property.symm)

private noncomputable def extendEntry (stable : Cartesian θ) {c : E.Elements}
    (table : CurrentTable θ B c) {d : D.Elements}
    (f : c ⟶ (CategoryOfElements.map θ).obj d) : B.obj d :=
  B.map (CategoryOfElements.homMk _ _ f.val (predecessor_map stable f))
    (table (predecessor stable f))

private theorem extendEntry_eq (stable : Cartesian θ) {c : E.Elements}
    (table : CurrentTable θ B c) {d : D.Elements}
    (f : c ⟶ (CategoryOfElements.map θ).obj d) (x : CurrentArgument θ c)
    (hx : D.map f.val x.val = d.2) :
    extendEntry stable table f = B.map (CategoryOfElements.homMk _ _ f.val hx) (table x) := by
  have equal := predecessor_unique stable f x hx
  subst x
  rfl

/-- Unique predecessors reconstruct every future component, without finite enumeration. -/
noncomputable def CurrentTable.toFuture (stable : Cartesian θ) {c : E.Elements}
    (table : CurrentTable θ B c) : FutureFamily (CategoryOfElements.map θ) B c where
  app := extendEntry stable table
  naturality := by
    intro d e f g
    let x := predecessor stable f
    have hx := predecessor_map stable f
    have hfg : D.map (f ≫ (CategoryOfElements.map θ).map g).val x.val = e.2 := by
      change D.map (f.val ≫ g.val) x.val = e.2
      rw [D.map_comp_apply, hx]
      exact g.property
    rw [extendEntry_eq stable table f x hx,
      extendEntry_eq stable table (f ≫ (CategoryOfElements.map θ).map g) x hfg,
      ← B.map_comp_apply]
    rfl

theorem CurrentTable.toFuture_current (stable : Cartesian θ) {c : E.Elements}
    (table : CurrentTable θ B c) : (table.toFuture stable).current = table := by
  funext x
  change extendEntry stable table x.arrow = table x
  rw [extendEntry_eq stable table x.arrow x (D.map_id_apply c.1 x.val)]
  exact B.map_id_apply _ _

theorem FutureFamily.current_toFuture (stable : Cartesian θ) {c : E.Elements}
    (f : FutureFamily (CategoryOfElements.map θ) B c) :
    f.current.toFuture stable = f := by
  ext d g
  let x := predecessor stable g
  let source : D.Elements := ⟨c.1, x.val⟩
  let k : source ⟶ d :=
    CategoryOfElements.homMk source d g.val (predecessor_map stable g)
  change B.map k (f.app x.arrow) = f.app g
  rw [f.naturality]
  congr 1
  apply Subtype.ext
  exact Category.id_comp _

noncomputable def currentTableEquiv (stable : Cartesian θ) (B : D.Elements ⥤ Type u)
    (c : E.Elements) : FutureFamily (CategoryOfElements.map θ) B c ≃ CurrentTable θ B c where
  toFun := FutureFamily.current
  invFun := CurrentTable.toFuture stable
  left_inv := FutureFamily.current_toFuture stable
  right_inv := CurrentTable.toFuture_current stable

noncomputable def Algebra.dependentTableEquiv (stable : Cartesian θ)
    (B : D.Elements ⥤ Type u) (c : E.Elements) :
    ((valueDependentProduct θ).obj B).obj c ≃ CurrentTable θ B c :=
  (dependentFamilyEquiv θ B c).trans (currentTableEquiv stable B c)

theorem Algebra.dependentTableEquiv_apply (stable : Cartesian θ)
    (B : D.Elements ⥤ Type u) (c : E.Elements)
    (f : ((valueDependentProduct θ).obj B).obj c) (x : CurrentArgument θ c) :
    dependentTableEquiv stable B c f x =
      (dependentProductEvaluation θ B).app ⟨c.1, x.val⟩
        (((valueDependentProduct θ).obj B).map x.arrow f) :=
  dependentFamilyEquiv_apply θ B c f x.arrow

noncomputable def CurrentTable.transport (stable : Cartesian θ) {c c' : E.Elements}
    (g : c ⟶ c') (table : CurrentTable θ B c) : CurrentTable θ B c' :=
  ((table.toFuture stable).restrict g).current

theorem CurrentTable.transport_entry (stable : Cartesian θ) {c c' : E.Elements}
    (g : c ⟶ c') (table : CurrentTable θ B c)
    (x : CurrentArgument θ c) (y : CurrentArgument θ c')
    (mapped : D.map g.val x.val = y.val) :
    table.transport stable g y =
      B.map (CategoryOfElements.homMk _ _ g.val mapped) (table x) := by
  change extendEntry stable table (g ≫ y.arrow) = _
  have lift : D.map (g ≫ y.arrow).val x.val = y.val := by
    change D.map (g.val ≫ 𝟙 c'.1) x.val = y.val
    rw [Category.comp_id]
    exact mapped
  rw [extendEntry_eq stable table (g ≫ y.arrow) x lift]
  congr 2
  congr 1
  apply Subtype.ext
  exact Category.comp_id _

theorem CurrentTable.toFuture_transport (stable : Cartesian θ) {c c' : E.Elements}
    (g : c ⟶ c') (table : CurrentTable θ B c) :
    (table.transport stable g).toFuture stable = (table.toFuture stable).restrict g :=
  FutureFamily.current_toFuture stable _

theorem CurrentTable.transport_id (stable : Cartesian θ) {c : E.Elements}
    (table : CurrentTable θ B c) : table.transport stable (𝟙 c) = table := by
  have equal : (table.toFuture stable).restrict (𝟙 c) = table.toFuture stable := by
    ext d g
    simp [FutureFamily.restrict]
  exact (congrArg FutureFamily.current equal).trans (table.toFuture_current stable)

theorem CurrentTable.transport_comp (stable : Cartesian θ) {c c' c'' : E.Elements}
    (g : c ⟶ c') (h : c' ⟶ c'') (table : CurrentTable θ B c) :
    table.transport stable (g ≫ h) = (table.transport stable g).transport stable h := by
  unfold transport
  rw [FutureFamily.current_toFuture]
  congr 1
  ext d f
  simp [FutureFamily.restrict, Category.assoc]

noncomputable def currentTableDiagram (stable : Cartesian θ) (B : D.Elements ⥤ Type u) :
    E.Elements ⥤ Type u where
  obj := CurrentTable θ B
  map g := ↾CurrentTable.transport stable g
  map_id _ := by ext table x; exact congrFun (table.transport_id stable) x
  map_comp g h := by ext table x; exact congrFun (table.transport_comp stable g h) x

theorem Algebra.dependentTableEquiv_transport (stable : Cartesian θ)
    (B : D.Elements ⥤ Type u) {c c' : E.Elements} (g : c ⟶ c')
    (f : ((valueDependentProduct θ).obj B).obj c) :
    dependentTableEquiv stable B c' (((valueDependentProduct θ).obj B).map g f) =
      (dependentTableEquiv stable B c f).transport stable g := by
  change (dependentFamilyEquiv θ B c' (((valueDependentProduct θ).obj B).map g f)).current =
    (((dependentFamilyEquiv θ B c f).current.toFuture stable).restrict g).current
  rw [dependentFamilyEquiv_restrict, FutureFamily.current_toFuture]

noncomputable def Algebra.dependentTableIso (stable : Cartesian θ) (B : D.Elements ⥤ Type u) :
    (valueDependentProduct θ).obj B ≅ currentTableDiagram stable B :=
  NatIso.ofComponents (fun c => (dependentTableEquiv stable B c).toIso) (by
    intro c c' g
    ext f
    exact dependentTableEquiv_transport stable B g f)

theorem Algebra.dependentTableEquiv_map (stable : Cartesian θ)
    {B F : D.Elements ⥤ Type u} (β : B ⟶ F) (c : E.Elements)
    (f : ((valueDependentProduct θ).obj B).obj c) (x : CurrentArgument θ c) :
    dependentTableEquiv stable F c (((valueDependentProduct θ).map β).app c f) x =
      β.app ⟨c.1, x.val⟩ (dependentTableEquiv stable B c f x) := by
  change (dependentFamilyEquiv θ F c (((valueDependentProduct θ).map β).app c f)).app x.arrow = _
  rw [dependentFamilyEquiv_map]
  rfl

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.CurrentArgument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentArgument

/-- info: 'MinervaOrder.FutureEvidence.CurrentTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentTable

/-- info: 'MinervaOrder.FutureEvidence.CurrentArgument.arrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentArgument.arrow

/-- info: 'MinervaOrder.FutureEvidence.FutureFamily.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FutureFamily.current

/-- info: 'MinervaOrder.FutureEvidence.CurrentTable.toFuture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentTable.toFuture

/-- info: 'MinervaOrder.FutureEvidence.CurrentTable.toFuture_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentTable.toFuture_current

/-- info: 'MinervaOrder.FutureEvidence.FutureFamily.current_toFuture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FutureFamily.current_toFuture

/-- info: 'MinervaOrder.FutureEvidence.currentTableEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.currentTableEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentTableEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentTableEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentTableEquiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentTableEquiv_apply

/-- info: 'MinervaOrder.FutureEvidence.CurrentTable.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentTable.transport

/-- info: 'MinervaOrder.FutureEvidence.CurrentTable.transport_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentTable.transport_entry

/-- info: 'MinervaOrder.FutureEvidence.CurrentTable.toFuture_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentTable.toFuture_transport

/-- info: 'MinervaOrder.FutureEvidence.CurrentTable.transport_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentTable.transport_id

/-- info: 'MinervaOrder.FutureEvidence.CurrentTable.transport_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentTable.transport_comp

/-- info: 'MinervaOrder.FutureEvidence.currentTableDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.currentTableDiagram

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentTableEquiv_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentTableEquiv_transport

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentTableIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentTableIso

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentTableEquiv_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentTableEquiv_map
