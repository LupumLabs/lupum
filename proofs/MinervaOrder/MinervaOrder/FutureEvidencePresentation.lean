import MinervaOrder.FutureEvidenceDependentFamily

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {K L : Type u} [Category.{u} K] [Category.{u} L]
  {J : K ⥤ L} {c : L} {n m : Nat}

/-- Semantic coverage of every future argument; executable selection is separate. -/
structure Generators (J : K ⥤ L) (c : L) (n : Nat) where
  point : Fin n → StructuredArrow c J
  covers : ∀ d, ∃ i, Nonempty (point i ⟶ d)

abbrev Generators.Cover (G : Generators J c n) (d : StructuredArrow c J) :=
  Σ i, G.point i ⟶ d

abbrev Generators.Table (G : Generators J c n) (B : K ⥤ Type u) :=
  ∀ i, B.obj (G.point i).right

/-- Both arrows end in the same dependent fibre, including its argument alignment. -/
structure Generators.Relation (G : Generators J c n) where
  left : Fin n
  right : Fin n
  endpoint : StructuredArrow c J
  leftMap : G.point left ⟶ endpoint
  rightMap : G.point right ⟶ endpoint

def Generators.Relation.Holds {G : Generators J c n} (r : G.Relation)
    {B : K ⥤ Type u} (table : G.Table B) : Prop :=
  B.map r.leftMap.right (table r.left) = B.map r.rightMap.right (table r.right)

def Generators.Step {G : Generators J c n} (relations : Fin m → G.Relation)
    (d : StructuredArrow c J) (v w : G.Cover d) : Prop :=
  ∃ (r : Fin m) (k : (relations r).endpoint ⟶ d),
    v = ⟨(relations r).left, (relations r).leftMap ≫ k⟩ ∧
    w = ⟨(relations r).right, (relations r).rightMap ≫ k⟩

/-- Finite relation paths connect all covers, not only the queried endpoints. -/
structure Presentation (G : Generators J c n) (m : Nat) where
  relation : Fin m → G.Relation
  connected : ∀ d (v w : G.Cover d), Relation.EqvGen (G.Step relation d) v w

abbrev Presentation.Compatible {G : Generators J c n} (P : Presentation G m)
    (B : K ⥤ Type u) :=
  {table : G.Table B // ∀ r, (P.relation r).Holds table}

def Generators.evaluate (G : Generators J c n) {B : K ⥤ Type u}
    (f : FutureFamily J B c) : G.Table B :=
  fun i => f.app (G.point i).hom

private def entry {G : Generators J c n} {B : K ⥤ Type u}
    (table : G.Table B) {d : StructuredArrow c J} (v : G.Cover d) : B.obj d.right :=
  B.map v.2.right (table v.1)

private theorem entry_comp {G : Generators J c n} {B : K ⥤ Type u}
    (table : G.Table B) {d e : StructuredArrow c J} (v : G.Cover d) (k : d ⟶ e) :
    entry table (⟨v.1, v.2 ≫ k⟩ : G.Cover e) = B.map k.right (entry table v) :=
  B.map_comp_apply v.2.right k.right _

private theorem evaluated_entry {G : Generators J c n} {B : K ⥤ Type u}
    (f : FutureFamily J B c) {d : StructuredArrow c J} (v : G.Cover d) :
    entry (G.evaluate f) v = f.app d.hom := by
  change B.map v.2.right (f.app (G.point v.1).hom) = _
  rw [f.naturality, StructuredArrow.w v.2]

theorem Generators.evaluate_injective (G : Generators J c n) (B : K ⥤ Type u) :
    Function.Injective (G.evaluate (B := B)) := by
  intro f g same
  ext d h
  obtain ⟨i, ⟨k⟩⟩ := G.covers (StructuredArrow.mk h)
  exact (evaluated_entry f ⟨i, k⟩).symm.trans
    ((congrArg (fun table => entry table (⟨i, k⟩ : G.Cover _)) same).trans
      (evaluated_entry g ⟨i, k⟩))

def Presentation.evaluate {G : Generators J c n} (P : Presentation G m)
    {B : K ⥤ Type u} (f : FutureFamily J B c) : P.Compatible B :=
  ⟨G.evaluate f, fun r =>
    (evaluated_entry f ⟨(P.relation r).left, (P.relation r).leftMap⟩).trans
      (evaluated_entry f ⟨(P.relation r).right, (P.relation r).rightMap⟩).symm⟩

private theorem entry_independent {G : Generators J c n} (P : Presentation G m)
    {B : K ⥤ Type u} (table : P.Compatible B) {d : StructuredArrow c J}
    (v w : G.Cover d) : entry table.val v = entry table.val w := by
  induction P.connected d v w with
  | rel v w step =>
    obtain ⟨r, k, rfl, rfl⟩ := step
    rw [entry_comp table.val ⟨(P.relation r).left, (P.relation r).leftMap⟩ k,
      entry_comp table.val ⟨(P.relation r).right, (P.relation r).rightMap⟩ k]
    exact congrArg (B.map k.right) (table.property r)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private noncomputable def select (G : Generators J c n) (d : StructuredArrow c J) :
    G.Cover d :=
  ⟨(G.covers d).choose, Classical.choice (G.covers d).choose_spec⟩

/-- Choice defines the semantic family; this is not an executable selector. -/
noncomputable def Presentation.extend {G : Generators J c n} (P : Presentation G m)
    {B : K ⥤ Type u} (table : P.Compatible B) : FutureFamily J B c where
  app f := entry table.val (select G (StructuredArrow.mk f))
  naturality := by
    intro d e f g
    let v := select G (StructuredArrow.mk f)
    let k : StructuredArrow.mk f ⟶ StructuredArrow.mk (f ≫ J.map g) :=
      StructuredArrow.homMk g (by simp)
    exact (entry_comp table.val v k).symm.trans
      (entry_independent P table ⟨v.1, v.2 ≫ k⟩ _)

theorem Presentation.extend_entry {G : Generators J c n} (P : Presentation G m)
    {B : K ⥤ Type u} (table : P.Compatible B) (d : StructuredArrow c J)
    (v : G.Cover d) :
    (P.extend table).app d.hom = B.map v.2.right (table.val v.1) := by
  exact entry_independent P table (select G (StructuredArrow.mk d.hom)) v

theorem Presentation.evaluate_extend {G : Generators J c n} (P : Presentation G m)
    {B : K ⥤ Type u} (table : P.Compatible B) : P.evaluate (P.extend table) = table := by
  apply Subtype.ext
  funext i
  change (P.extend table).app (G.point i).hom = table.val i
  rw [P.extend_entry table (G.point i) ⟨i, 𝟙 _⟩]
  exact B.map_id_apply _ _

theorem Presentation.extend_evaluate {G : Generators J c n} (P : Presentation G m)
    {B : K ⥤ Type u} (f : FutureFamily J B c) : P.extend (P.evaluate f) = f := by
  apply G.evaluate_injective B
  exact congrArg Subtype.val (P.evaluate_extend (P.evaluate f))

noncomputable def Presentation.equiv {G : Generators J c n} (P : Presentation G m)
    (B : K ⥤ Type u) : FutureFamily J B c ≃ P.Compatible B where
  toFun := P.evaluate
  invFun := P.extend
  left_inv := P.extend_evaluate
  right_inv := P.evaluate_extend

def Presentation.map {G : Generators J c n} (P : Presentation G m)
    {B D : K ⥤ Type u} (β : B ⟶ D) (table : P.Compatible B) : P.Compatible D :=
  ⟨fun i => β.app _ (table.val i), by
    intro r
    change D.map (P.relation r).leftMap.right (β.app _ (table.val _)) =
      D.map (P.relation r).rightMap.right (β.app _ (table.val _))
    rw [← β.naturality_apply, ← β.naturality_apply, table.property r]⟩

theorem Presentation.extend_map {G : Generators J c n} (P : Presentation G m)
    {B D : K ⥤ Type u} (β : B ⟶ D) (table : P.Compatible B) :
    P.extend (P.map β table) = (P.extend table).map β := by
  apply G.evaluate_injective D
  funext i
  have left := congrArg (fun t => t.val i) (P.evaluate_extend (P.map β table))
  have right := congrArg (fun t => β.app _ (t.val i)) (P.evaluate_extend table)
  exact left.trans right.symm

/-- Changing a presentation preserves denotation, not record identity or cost. -/
noncomputable def Presentation.change {n' m' : Nat}
    {G : Generators J c n} {H : Generators J c n'}
    (P : Presentation G m) (Q : Presentation H m') (B : K ⥤ Type u) :
    P.Compatible B ≃ Q.Compatible B :=
  (P.equiv B).symm.trans (Q.equiv B)

theorem Presentation.extend_change {n' m' : Nat}
    {G : Generators J c n} {H : Generators J c n'}
    (P : Presentation G m) (Q : Presentation H m') {B : K ⥤ Type u}
    (table : P.Compatible B) : Q.extend (P.change Q B table) = P.extend table :=
  Q.extend_evaluate _

theorem Presentation.change_self {G : Generators J c n} (P : Presentation G m)
    {B : K ⥤ Type u} (table : P.Compatible B) : P.change P B table = table :=
  P.evaluate_extend table

theorem Presentation.change_comp {n' m' n'' m'' : Nat}
    {G : Generators J c n} {H : Generators J c n'} {I : Generators J c n''}
    (P : Presentation G m) (Q : Presentation H m') (R : Presentation I m'')
    {B : K ⥤ Type u} (table : P.Compatible B) :
    Q.change R B (P.change Q B table) = P.change R B table := by
  change R.evaluate (Q.extend (Q.evaluate (P.extend table))) = _
  rw [Q.extend_evaluate]
  rfl

/-- A target presentation is required; coverage is not inferred for an arbitrary base. -/
noncomputable def Presentation.restrict {c' : L} {n' m' : Nat}
    {G : Generators J c n} {H : Generators J c' n'}
    (P : Presentation G m) (Q : Presentation H m') (r : c ⟶ c')
    {B : K ⥤ Type u} (table : P.Compatible B) : Q.Compatible B :=
  Q.evaluate ((P.extend table).restrict r)

theorem Presentation.extend_restrict {c' : L} {n' m' : Nat}
    {G : Generators J c n} {H : Generators J c' n'}
    (P : Presentation G m) (Q : Presentation H m') (r : c ⟶ c')
    {B : K ⥤ Type u} (table : P.Compatible B) :
    Q.extend (P.restrict Q r table) = (P.extend table).restrict r :=
  Q.extend_evaluate _

theorem Presentation.restrict_id {G : Generators J c n} (P : Presentation G m)
    {B : K ⥤ Type u} (table : P.Compatible B) : P.restrict P (𝟙 c) table = table := by
  have same : (P.extend table).restrict (𝟙 c) = P.extend table := by
    ext d f
    simp [FutureFamily.restrict]
  change P.evaluate ((P.extend table).restrict (𝟙 c)) = table
  rw [same, P.evaluate_extend]

theorem Presentation.restrict_comp {c' c'' : L} {n' m' n'' m'' : Nat}
    {G : Generators J c n} {H : Generators J c' n'} {I : Generators J c'' n''}
    (P : Presentation G m) (Q : Presentation H m') (R : Presentation I m'')
    (r : c ⟶ c') (s : c' ⟶ c'') {B : K ⥤ Type u} (table : P.Compatible B) :
    Q.restrict R s (P.restrict Q r table) = P.restrict R (r ≫ s) table := by
  change R.evaluate ((Q.extend (P.restrict Q r table)).restrict s) = _
  rw [P.extend_restrict]
  congr 1
  ext d f
  simp [FutureFamily.restrict, Category.assoc]

noncomputable def Algebra.dependentPresentationEquiv
    {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
    (θ : D ⟶ E) (B : D.Elements ⥤ Type u) (c : E.Elements)
    {G : Generators (CategoryOfElements.map θ) c n} (P : Presentation G m) :
    ((valueDependentProduct θ).obj B).obj c ≃ P.Compatible B :=
  (dependentFamilyEquiv θ B c).trans (P.equiv B)

theorem Algebra.dependentPresentationEquiv_apply
    {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
    (θ : D ⟶ E) (B : D.Elements ⥤ Type u) (c : E.Elements)
    {G : Generators (CategoryOfElements.map θ) c n} (P : Presentation G m)
    (f : ((valueDependentProduct θ).obj B).obj c) (i : Fin n) :
    (dependentPresentationEquiv θ B c P f).val i =
      (dependentProductEvaluation θ B).app (G.point i).right
        (((valueDependentProduct θ).obj B).map (G.point i).hom f) :=
  dependentFamilyEquiv_apply θ B c f _

theorem Algebra.dependentPresentationEquiv_restrict
    {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
    (θ : D ⟶ E) (B : D.Elements ⥤ Type u) {c c' : E.Elements} {n' m' : Nat}
    {G : Generators (CategoryOfElements.map θ) c n}
    {H : Generators (CategoryOfElements.map θ) c' n'}
    (P : Presentation G m) (Q : Presentation H m') (r : c ⟶ c')
    (f : ((valueDependentProduct θ).obj B).obj c) :
    dependentPresentationEquiv θ B c' Q (((valueDependentProduct θ).obj B).map r f) =
      P.restrict Q r (dependentPresentationEquiv θ B c P f) := by
  change Q.evaluate (dependentFamilyEquiv θ B c' _) =
    Q.evaluate ((P.extend (P.evaluate (dependentFamilyEquiv θ B c f))).restrict r)
  rw [P.extend_evaluate, dependentFamilyEquiv_restrict]

theorem Algebra.dependentPresentationEquiv_map
    {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
    (θ : D ⟶ E) {B F : D.Elements ⥤ Type u} (β : B ⟶ F) (c : E.Elements)
    {G : Generators (CategoryOfElements.map θ) c n} (P : Presentation G m)
    (f : ((valueDependentProduct θ).obj B).obj c) :
    dependentPresentationEquiv θ F c P (((valueDependentProduct θ).map β).app c f) =
      P.map β (dependentPresentationEquiv θ B c P f) := by
  change P.evaluate (dependentFamilyEquiv θ F c _) =
    P.map β (P.evaluate (dependentFamilyEquiv θ B c f))
  rw [dependentFamilyEquiv_map]
  rfl

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Generators

/-- info: 'MinervaOrder.FutureEvidence.Generators.Cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Generators.Cover

/-- info: 'MinervaOrder.FutureEvidence.Generators.Table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Generators.Table

/-- info: 'MinervaOrder.FutureEvidence.Generators.Relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Generators.Relation

/-- info: 'MinervaOrder.FutureEvidence.Generators.Relation.Holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Generators.Relation.Holds

/-- info: 'MinervaOrder.FutureEvidence.Generators.Step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Generators.Step

/-- info: 'MinervaOrder.FutureEvidence.Presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation

/-- info: 'MinervaOrder.FutureEvidence.Presentation.Compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.Compatible

/-- info: 'MinervaOrder.FutureEvidence.Generators.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Generators.evaluate

/-- info: 'MinervaOrder.FutureEvidence.Generators.evaluate_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Generators.evaluate_injective

/-- info: 'MinervaOrder.FutureEvidence.Presentation.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.evaluate

/-- info: 'MinervaOrder.FutureEvidence.Presentation.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.extend

/-- info: 'MinervaOrder.FutureEvidence.Presentation.extend_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.extend_entry

/-- info: 'MinervaOrder.FutureEvidence.Presentation.evaluate_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.evaluate_extend

/-- info: 'MinervaOrder.FutureEvidence.Presentation.extend_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.extend_evaluate

/-- info: 'MinervaOrder.FutureEvidence.Presentation.equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.equiv

/-- info: 'MinervaOrder.FutureEvidence.Presentation.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.map

/-- info: 'MinervaOrder.FutureEvidence.Presentation.extend_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.extend_map

/-- info: 'MinervaOrder.FutureEvidence.Presentation.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.change

/-- info: 'MinervaOrder.FutureEvidence.Presentation.extend_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.extend_change

/-- info: 'MinervaOrder.FutureEvidence.Presentation.change_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.change_self

/-- info: 'MinervaOrder.FutureEvidence.Presentation.change_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.change_comp

/-- info: 'MinervaOrder.FutureEvidence.Presentation.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.restrict

/-- info: 'MinervaOrder.FutureEvidence.Presentation.extend_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.extend_restrict

/-- info: 'MinervaOrder.FutureEvidence.Presentation.restrict_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.restrict_id

/-- info: 'MinervaOrder.FutureEvidence.Presentation.restrict_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.restrict_comp

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentPresentationEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentPresentationEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentPresentationEquiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentPresentationEquiv_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentPresentationEquiv_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentPresentationEquiv_restrict

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentPresentationEquiv_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentPresentationEquiv_map
