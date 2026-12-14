import MinervaOrder.FutureEvidenceAlgebraicSection
import MinervaOrder.FutureEvidenceKleisliCoherence
import MinervaOrder.FutureEvidenceMembershipTransport

/-!
# Dependent receipt tables on exact Kleisli images

A table is a section over the supported receipts in a complete future behavior.
Each row is indexed by a future arrow. The local display can be a telescope on
receipt keys, so the type of an entry can depend on the receipt and its earlier
fields.

An ordinary Kleisli kernel acts by the existing free-algebra extension. Its
support has one slot per image receipt. A section on the cover by source and
receipt witnesses descends precisely when its entries agree on each fibre of
the cover. The witnesses present the support, while the resulting table has
only the entries of the image.

The input displays and Kleisli kernels carry their natural world maps. The
observation motive uses the generated positive transport and the existing free
profile algebra. Applying these laws to source substitution requires an
interpretation into this signed structure and a comparison preserving its
unit, restrictions and positive transports. Native execution also requires
admissible primitive transitions, authenticated issuance and a resource
comparison at the actual continuation cut.
-/

namespace Minerva.Experiments.FutureEvidence.ReceiptTablePullback

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A B D : C ⥤ Type u}

/-- View the rows of a native behavior as a lax computation over its future arrows. -/
def rows {c : C} (R : Behavior A c) : Computation (Under.forget c ⋙ A) where
  app i := R.app i.hom
  transport := by
    intro i j k a member
    change A.map k.right a ∈ R.app j.hom
    rw [← Under.w k]
    exact R.transport i.hom k.right member

/-- The local index remembers the receipt in its own world. -/
def receiptIndex {c : C} (R : Behavior A c) : (rows R).support.Elements ⥤ A.Elements :=
  elementsLift (Under.forget c) (rows R).supportInclusion

abbrev Table (H : A.Elements ⥤ Type u) {c : C} (R : Behavior A c) :=
  Section (receiptIndex R ⋙ H)

variable {H : A.Elements ⥤ Type u}

def Table.read {c d : C} {R : Behavior A c} (table : Table H R)
    (f : c ⟶ d) (a : A.obj d) (member : a ∈ R.app f) : H.obj ⟨d, a⟩ :=
  table.app ⟨Under.mk f, ⟨a, member⟩⟩ PUnit.unit

theorem Table.ext {c : C} {R : Behavior A c} {table other : Table H R}
    (same : ∀ d (f : c ⟶ d) (a : A.obj d) (member : a ∈ R.app f),
      table.read f a member = other.read f a member) : table = other := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro token
  cases token
  exact same x.1.right x.1.hom x.2.val x.2.property

theorem Table.read_congr {c d : C} {R : Behavior A c} (table : Table H R)
    {f k : c ⟶ d} (same : f = k) {a : A.obj d}
    {member : a ∈ R.app f} {member' : a ∈ R.app k} :
    table.read f a member = table.read k a member' := by
  subst k
  rfl

private def receiptArrow {d e : C} (k : d ⟶ e) (a : A.obj d) :
    A.elementsMk d a ⟶ A.elementsMk e (A.map k a) :=
  CategoryOfElements.homMk _ _ k rfl

theorem Table.read_natural {c d e : C} {R : Behavior A c} (table : Table H R)
    (f : c ⟶ d) (k : d ⟶ e) (a : A.obj d) (member : a ∈ R.app f) :
    table.read (f ≫ k) (A.map k a) (R.transport f k member) =
      H.map (receiptArrow k a) (table.read f a member) := by
  let x : (rows R).support.Elements := ⟨Under.mk f, ⟨a, member⟩⟩
  let y : (rows R).support.Elements :=
    ⟨Under.mk (f ≫ k), ⟨_, R.transport f k member⟩⟩
  exact table.naturality_apply (CategoryOfElements.homMk x y (Under.homMk k rfl) rfl) PUnit.unit

private def includeReceipts {c : C} {R S : Behavior A c} (included : S.Included R) :
    (rows S).support ⟶ (rows R).support where
  app i := ↾fun a => ⟨a.val, included i.right i.hom a.property⟩
  naturality _ _ _ := rfl

private theorem member_world {c d : C} {R : Behavior A c} {S : Behavior A d}
    {f : c ⟶ d} (same : R.restrict f = S) {e : C} {k : d ⟶ e} {a : A.obj e}
    (member : a ∈ S.app k) : a ∈ R.app (f ≫ k) := by
  subst S
  exact member

private def worldReceipts {c d : C} {R : Behavior A c} {S : Behavior A d}
    (f : c ⟶ d) (same : R.restrict f = S) :
    (rows S).support ⟶ Under.map f ⋙ (rows R).support where
  app _ := ↾fun a => ⟨a.val, member_world same a.property⟩
  naturality _ _ _ := rfl

/-- Forget entries outside an included behavior. -/
def Table.restrict {c : C} {R S : Behavior A c} (included : S.Included R)
    (table : Table H R) : Table H S :=
  table.precompose (CategoryOfElements.map (includeReceipts (A := A) (R := R) (S := S) included))

/-- Precompose future arrows with the root change. -/
def Table.world {c d : C} {R : Behavior A c} {S : Behavior A d}
    (f : c ⟶ d) (same : R.restrict f = S) (table : Table H R) : Table H S :=
  table.precompose (elementsLift (Under.map f) (worldReceipts f same))

theorem Table.read_restrict {c d : C} {R S : Behavior A c} (included : S.Included R)
    (table : Table H R) (f : c ⟶ d) (a : A.obj d) (member : a ∈ S.app f) :
    (table.restrict included).read f a member = table.read f a (included d f member) := rfl

theorem Table.read_world {c d e : C} {R : Behavior A c} {S : Behavior A d}
    (f : c ⟶ d) (same : R.restrict f = S) (table : Table H R)
    (k : d ⟶ e) (a : A.obj e) (member : a ∈ S.app k) :
    (table.world f same).read k a member = table.read (f ≫ k) a (member_world same member) := rfl

/-- The world display of coherent receipt tables. -/
def context (H : A.Elements ⥤ Type u) : (FutureEvidence.diagram A).Elements ⥤ Type u where
  obj x := Table H x.2
  map f := ↾fun table => table.world f.val f.property
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro table
    apply Table.ext
    intro d f a member
    exact table.read_congr (Category.id_comp f)
  map_comp f k := by
    apply ConcreteCategory.hom_ext
    intro table
    apply Table.ext
    intro d j a member
    exact table.read_congr (Category.assoc f.val k.val j)

/-- Receipt tables restrict contravariantly along complete behavior inclusions. -/
def negative (H : A.Elements ⥤ Type u) : NegativeTail (context H) where
  restriction := {
    app p := ↾fun table => table.restrict p.2.included
    naturality _ _ _ := rfl }
  identity _ _ _ := rfl
  composition _ _ _ := rfl

theorem negative_natural (H : A.Elements ⥤ Type u)
    {x y : (Refinement.diagram A).Elements} (f : x ⟶ y)
    (table : (reindex (upperProjection A) (context H)).obj x) :
    (negative H).restriction.app y ((reindex (upperProjection A) (context H)).map f table) =
      (reindex (lowerProjection A) (context H)).map f ((negative H).restriction.app x table) :=
  (negative H).restriction.naturality_apply f table

section Descent

variable {I : Type u} [Category.{u} I] {X Y : I ⥤ Type u}
  (p : X ⟶ Y) (K : Y.Elements ⥤ Type u)

/-- A coherent witness assignment gives the same dependent entry at equal image indices. -/
def FibreConsistent (s : Section (CategoryOfElements.map p ⋙ K)) : Prop :=
  ∀ (i : I) (x y : X.obj i) (same : p.app i x = p.app i y),
    cast (congrArg (fun a => K.obj ⟨i, a⟩) same) (s.app ⟨i, x⟩ PUnit.unit) =
      s.app ⟨i, y⟩ PUnit.unit

private noncomputable def descendEntry (onto : ∀ i, Function.Surjective (p.app i))
    (s : Section (CategoryOfElements.map p ⋙ K)) (y : Y.Elements) : K.obj y :=
  cast (congrArg (fun a => K.obj ⟨y.1, a⟩) (Classical.choose_spec (onto y.1 y.2)))
    (s.app ⟨y.1, Classical.choose (onto y.1 y.2)⟩ PUnit.unit)

private theorem descendEntry_beta (onto : ∀ i, Function.Surjective (p.app i))
    {s : Section (CategoryOfElements.map p ⋙ K)} (agrees : FibreConsistent p K s)
    (i : I) (x : X.obj i) :
    descendEntry p K onto s ⟨i, p.app i x⟩ = s.app ⟨i, x⟩ PUnit.unit :=
  agrees i _ x (Classical.choose_spec (onto i (p.app i x)))

private theorem descendEntry_natural (onto : ∀ i, Function.Surjective (p.app i))
    {s : Section (CategoryOfElements.map p ⋙ K)} (agrees : FibreConsistent p K s)
    {i j : I} (k : i ⟶ j) (x : X.obj i) (z : Y.obj j)
    (hk : Y.map k (p.app i x) = z) :
    descendEntry p K onto s ⟨j, z⟩ =
      K.map (CategoryOfElements.homMk (Y.elementsMk i (p.app i x)) (Y.elementsMk j z) k hk)
        (descendEntry p K onto s ⟨i, p.app i x⟩) := by
  let mapped := X.map k x
  have same : p.app j mapped = z := (p.naturality_apply k x).trans hk
  cases same
  let lift : X.elementsMk i x ⟶ X.elementsMk j mapped :=
    CategoryOfElements.homMk _ _ k rfl
  change descendEntry p K onto s ⟨j, p.app j mapped⟩ =
    K.map ((CategoryOfElements.map p).map lift) (descendEntry p K onto s ⟨i, p.app i x⟩)
  rw [descendEntry_beta p K onto agrees, descendEntry_beta p K onto agrees]
  exact s.naturality_apply lift PUnit.unit

private noncomputable def descend (onto : ∀ i, Function.Surjective (p.app i))
    (s : {s : Section (CategoryOfElements.map p ⋙ K) // FibreConsistent p K s}) :
    Section K where
  app y := ↾fun _ => descendEntry p K onto s.val y
  naturality source target f := by
    apply ConcreteCategory.hom_ext
    intro token
    cases token
    obtain ⟨i, y⟩ := source
    obtain ⟨j, z⟩ := target
    obtain ⟨x, rfl⟩ := onto i y
    exact descendEntry_natural p K onto s.property f.val x z f.property

private theorem precompose_consistent (s : Section K) :
    FibreConsistent p K (s.precompose (CategoryOfElements.map p)) := by
  intro i x y same
  have entry_congr (a b : Y.obj i) (eq : a = b) :
      cast (congrArg (fun z => K.obj ⟨i, z⟩) eq) (s.app ⟨i, a⟩ PUnit.unit) =
        s.app ⟨i, b⟩ PUnit.unit := by
    subst b
    rfl
  exact entry_congr _ _ same

private noncomputable def sectionDescent (onto : ∀ i, Function.Surjective (p.app i)) :
    Section K ≃ {s : Section (CategoryOfElements.map p ⋙ K) // FibreConsistent p K s} where
  toFun s := ⟨s.precompose (CategoryOfElements.map p), precompose_consistent p K s⟩
  invFun := descend p K onto
  left_inv s := by
    apply NatTrans.ext
    funext y
    apply ConcreteCategory.hom_ext
    intro token
    cases token
    obtain ⟨i, y⟩ := y
    obtain ⟨x, rfl⟩ := onto i y
    exact descendEntry_beta p K onto (precompose_consistent p K s) i x
  right_inv s := by
    apply Subtype.ext
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro token
    cases token
    exact descendEntry_beta p K onto s.property x.1 x.2

end Descent

variable (g : A ⟶ FutureEvidence.diagram B)

noncomputable abbrev image {c : C} (R : Behavior A c) : Behavior B c :=
  (Safety.kleisli g).app c R

/-- Each source occurrence is paired with a current receipt of its kernel. -/
def witnesses {c : C} (R : Behavior A c) : Under c ⥤ Type u :=
  totalFunctor (receiptIndex R ⋙ CategoryOfElements.map g ⋙ Membership.family B)

theorem mem_image_iff {c d : C} (R : Behavior A c) (f : c ⟶ d) (b : B.obj d) :
    b ∈ (image g R).app f ↔ ∃ a ∈ R.app f, b ∈ (g.app d a).app (𝟙 d) := by
  classical
  rw [Safety.kleisli_component, Finset.mem_biUnion]

/-- Forget the source occurrence, retaining the exact image receipt. -/
noncomputable def cover {c : C} (R : Behavior A c) :
    witnesses g R ⟶ (rows (image g R)).support where
  app i := ↾fun w =>
    ⟨w.2.val, (mem_image_iff g R i.hom w.2.val).mpr ⟨w.1.val, w.1.property, w.2.property⟩⟩
  naturality _ _ _ := rfl

theorem cover_surjective {c : C} (R : Behavior A c) (i : Under c) :
    Function.Surjective ((cover g R).app i) := by
  intro b
  obtain ⟨a, ha, hb⟩ := (mem_image_iff g R i.hom b.val).mp b.property
  exact ⟨⟨⟨a, ha⟩, ⟨b.val, hb⟩⟩, rfl⟩

variable (J : B.Elements ⥤ Type u)

abbrev WitnessTable {c : C} (R : Behavior A c) :=
  Section (CategoryOfElements.map (cover g R) ⋙ receiptIndex (image g R) ⋙ J)

abbrev ConsistentTable {c : C} (R : Behavior A c) :=
  {s : WitnessTable g J R // FibreConsistent (cover g R) (receiptIndex (image g R) ⋙ J) s}

/-- Exactly the coherent witness assignments satisfying the image-kernel equation descend. -/
noncomputable def exactImageEquiv {c : C} (R : Behavior A c) :
    Table J (image g R) ≃ ConsistentTable g J R :=
  sectionDescent (cover g R) (receiptIndex (image g R) ⋙ J) (cover_surjective g R)

theorem exactImageEquiv_apply {c : C} (R : Behavior A c) (table : Table J (image g R))
    (i : Under c) (w : (witnesses g R).obj i) :
    (exactImageEquiv g J R table).val.app ⟨i, w⟩ PUnit.unit =
      table.app ⟨i, (cover g R).app i w⟩ PUnit.unit := rfl

theorem exactImageEquiv_symm_apply {c : C} (R : Behavior A c) (table : ConsistentTable g J R)
    (i : Under c) (w : (witnesses g R).obj i) :
    ((exactImageEquiv g J R).symm table).app ⟨i, (cover g R).app i w⟩ PUnit.unit =
      table.val.app ⟨i, w⟩ PUnit.unit :=
  descendEntry_beta _ _ (cover_surjective g R) table.property i w

private def includeWitnesses {c : C} {R S : Behavior A c} (included : S.Included R) :
    witnesses g S ⟶ witnesses g R where
  app i := ↾fun w => ⟨(includeReceipts (R := R) (S := S) included).app i w.1, w.2⟩
  naturality _ _ _ := rfl

private def worldWitnesses {c d : C} {R : Behavior A c} {S : Behavior A d}
    (f : c ⟶ d) (same : R.restrict f = S) :
    witnesses g S ⟶ Under.map f ⋙ witnesses g R where
  app i := ↾fun w => ⟨(worldReceipts f same).app i w.1, w.2⟩
  naturality _ _ _ := rfl

noncomputable def ConsistentTable.restrict {c : C} {R S : Behavior A c} (included : S.Included R)
    (table : ConsistentTable g J R) : ConsistentTable g J S where
  val := table.val.precompose (CategoryOfElements.map (includeWitnesses g included))
  property := by
    intro i x y same
    have receipt : x.2.val = y.2.val :=
      congrArg (fun b : (rows (image g S)).support.obj i => b.val) same
    exact table.property i ((includeWitnesses g included).app i x)
      ((includeWitnesses g included).app i y) (Subtype.ext receipt)

noncomputable def ConsistentTable.world {c d : C} {R : Behavior A c} {S : Behavior A d}
    (f : c ⟶ d) (same : R.restrict f = S) (table : ConsistentTable g J R) :
    ConsistentTable g J S where
  val := table.val.precompose (elementsLift (Under.map f) (worldWitnesses g f same))
  property := by
    intro i x y eq
    have receipt : x.2.val = y.2.val :=
      congrArg (fun b : (rows (image g S)).support.obj i => b.val) eq
    exact table.property ((Under.map f).obj i) ((worldWitnesses g f same).app i x)
      ((worldWitnesses g f same).app i y) (Subtype.ext receipt)

theorem image_world {c d : C} {R : Behavior A c} {S : Behavior A d}
    (f : c ⟶ d) (same : R.restrict f = S) :
    (image g R).restrict f = image g S := by
  have natural := (Safety.kleisli g).naturality_apply f R
  change image g (R.restrict f) = (image g R).restrict f at natural
  exact natural.symm.trans (congrArg (image g) same)

theorem exactImageEquiv_restrict {c : C} {R S : Behavior A c} (included : S.Included R)
    (table : Table J (image g R)) :
    exactImageEquiv g J S (table.restrict (KleisliRefinement.included g included)) =
      (exactImageEquiv g J R table).restrict g J included :=
  Subtype.ext rfl

theorem exactImageEquiv_world {c d : C} {R : Behavior A c} {S : Behavior A d}
    (f : c ⟶ d) (same : R.restrict f = S) (table : Table J (image g R)) :
    exactImageEquiv g J S (table.world f (image_world g f same)) =
      (exactImageEquiv g J R table).world g J f same :=
  Subtype.ext rfl

/-- This is the native negative pullback along the actual Kleisli image. -/
noncomputable def pulledNegative :
    NegativeTail (reindex (Safety.kleisli g) (context J)) :=
  KleisliRefinement.negativeTail g (negative J)

/-- The comparison with the identity pullback preserves negative restrictions. -/
noncomputable def pullIdentity (H : A.Elements ⥤ Type u) :
    NegativeMap (pulledNegative (unit A) H) (negative H) :=
  KleisliRefinement.negativeIdentity (negative H)

/-- The comparison from the composite pullback to the two successive pullbacks is signed. -/
noncomputable def pullComposition (h : B ⟶ FutureEvidence.diagram D) (L : D.Elements ⥤ Type u) :
    NegativeMap (pulledNegative (KleisliRefinement.composeKernel g h) L)
      (KleisliRefinement.negativeTail g (pulledNegative h L)) :=
  KleisliRefinement.negativeComposition g h (negative L)

private theorem read_reindexCast {θ ρ : FutureEvidence.diagram A ⟶ FutureEvidence.diagram B}
    (same : θ = ρ) {c d : C} (R : Behavior A c) (table : Table J (θ.app c R))
    (f : c ⟶ d) (b : B.obj d) (mem : b ∈ (θ.app c R).app f)
    (mem' : b ∈ (ρ.app c R).app f) :
    Table.read ((eqToHom (congrArg (fun k => reindex k (context J)) same)).app ⟨c, R⟩ table)
        f b mem' =
      table.read f b mem := by
  subst ρ
  rfl

theorem pullIdentity_read (H : A.Elements ⥤ Type u) {c d : C} (R : Behavior A c)
    (table : Table H (image (unit A) R)) (f : c ⟶ d) (a : A.obj d)
    (mem : a ∈ (image (unit A) R).app f) (mem' : a ∈ R.app f) :
    Table.read ((pullIdentity H).map.app ⟨c, R⟩ table) f a mem' =
      table.read f a mem :=
  read_reindexCast H (KleisliRefinement.kleisli_unit A) R table f a mem mem'

theorem pullComposition_read (h : B ⟶ FutureEvidence.diagram D) (L : D.Elements ⥤ Type u)
    {c d : C} (R : Behavior A c) (table : Table L (image (KleisliRefinement.composeKernel g h) R))
    (f : c ⟶ d) (a : D.obj d) (mem : a ∈ (image (KleisliRefinement.composeKernel g h) R).app f)
    (mem' : a ∈ (image h (image g R)).app f) :
    Table.read ((pullComposition g h L).map.app ⟨c, R⟩ table) f a mem' =
      table.read f a mem :=
  read_reindexCast L (KleisliRefinement.kleisli_composition g h) R table f a mem mem'

section Observations

variable (H : A.Elements ⥤ Type u)

private abbrev current := MembershipTransport.generators (context H)

private def currentEntry (x : (totalFunctor (context H)).Elements) (a : (current H).obj x) :
    H.obj ⟨x.1, a.val⟩ :=
  x.2.2.read (𝟙 x.1) a.val a.property

private theorem currentEntry_cast {c : C} {x y : (totalFunctor (context H)).obj c}
    (same : x = y) (a : (current H).obj ⟨c, x⟩) (b : (current H).obj ⟨c, y⟩)
    (receipt : a.val = b.val) :
    currentEntry H ⟨c, x⟩ a ≍ currentEntry H ⟨c, y⟩ b := by
  subst y
  have eq : a = b := Subtype.ext receipt
  subst b
  rfl

private theorem currentEntry_natural {x y : (totalFunctor (context H)).Elements} (f : x ⟶ y)
    (a : (current H).obj x) :
    H.map (receiptArrow f.val a.val) (currentEntry H x a) =
      currentEntry H y ((current H).map f a) := by
  let next := (totalFunctor (context H)).map f.val x.2
  let retained : (current H).obj ⟨y.1, next⟩ :=
    ⟨A.map f.val a.val, by
      change A.map f.val a.val ∈ (x.2.1.restrict f.val).app (𝟙 y.1)
      simpa only [Behavior.restrict, Category.id_comp, Category.comp_id] using
        x.2.1.transport (𝟙 x.1) f.val a.property⟩
  have moved : currentEntry H ⟨y.1, next⟩ retained =
      H.map (receiptArrow f.val a.val) (currentEntry H x a) :=
    (x.2.2.read_congr ((Category.comp_id f.val).trans (Category.id_comp f.val).symm)).trans
      (x.2.2.read_natural (𝟙 x.1) f.val a.val a.property)
  exact eq_of_heq ((heq_of_eq moved.symm).trans
    (currentEntry_cast H f.property retained ((current H).map f a) rfl))

private def localIndex : (current H).Elements ⥤ (totalFunctor H).Elements where
  obj x := ⟨x.1.1, ⟨x.2.val, currentEntry H x.1 x.2⟩⟩
  map {x y} f := CategoryOfElements.homMk _ _ f.val.val (by
    let atTarget (a : (current H).obj y.1) : (totalFunctor H).obj y.1.1 :=
      ⟨a.val, currentEntry H y.1 a⟩
    have step :
        (totalFunctor H).map f.val.val ⟨x.2.val, currentEntry H x.1 x.2⟩ =
          atTarget ((current H).map f.val x.2) :=
      Sigma.ext rfl (heq_of_eq (currentEntry_natural H f.val x.2))
    exact step.trans (congrArg atTarget f.property))
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

variable (V : (totalFunctor H).Elements ⥤ Type u)

/-- An observation is tagged by an actual current receipt and can depend on its table entry. -/
def observation : (totalFunctor (context H)).Elements ⥤ Type u :=
  totalFunctor (localIndex H ⋙ V)

/-- Enlarging the profile keeps the receipt tag and its dependent payload. -/
def observationTransport : PositiveValueTransport (negative H) (observation H V) where
  app x := ↾fun z => ⟨(MembershipTransport.inclusion (context H) (negative H)).app x z.1, z.2⟩
  naturality _ _ _ := rfl

private theorem observation_cast {X : C ⥤ Type u}
    {l r : X ⟶ totalFunctor (context H)} (same : l = r) (x : X.Elements)
    (z : (reindex l (observation H V)).obj x) :
    let moved := (eqToHom (congrArg (fun k => reindex k (observation H V)) same)).app x z
    moved.1.val = z.1.val ∧ moved.2 ≍ z.2 := by
  subst r
  exact ⟨rfl, HEq.rfl⟩

/-- The generated positive family over the receipt-table tail. -/
def observationFamily : PositiveValueFamily (negative H) (observation H V) where
  transport := observationTransport H V
  identity := (PositiveValueTransport.identity_apply_iff _).mpr (fun _ _ => HEq.rfl)
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x z
    have casted := observation_cast H V (chainTail_lower (context H) (negative H)) x z
    exact Sigma.ext (Subtype.ext casted.1.symm) casted.2.symm

/-- Singleton restriction classifies algebraic sections of the free observation motive. -/
noncomputable def observationSections :
    {s : Section (FutureEvidence.diagram (observation H V)) //
      AlgebraicSection.Algebraic (observationFamily H V).free s} ≃
        DependentExtension.Body (monad.free.obj (observation H V)) :=
  AlgebraicSection.restrictEquiv (observationFamily H V).free

end Observations

section Extension

open DependentExtension

variable (V : (totalFunctor J).Elements ⥤ Type u)

attribute [local irreducible] Safety.kleisli KleisliRefinement.composeKernel
  context observation observationFamily

/-- The pulled pure body extends back to the pulled receipt-observation section. -/
theorem observation_extension_pull (b : Body (monad.free.obj (observation J V))) :
    extend (KleisliRefinement.positiveFamily g (observationFamily J V).free)
        (NestedExtension.body g (extend (observationFamily J V).free b)) =
      NestedExtension.pulledSection g (extend (observationFamily J V).free b) :=
  NestedExtension.composition g (observationFamily J V).free b

set_option maxHeartbeats 1000000 in
/-- The unit kernel pulls the generated receipt-observation extension back to itself. -/
theorem observation_extension_identity (b : Body (monad.free.obj (observation J V))) :
    let P := monad.free.obj (observation J V)
    let F : PositiveFamily (negative J) P := (observationFamily J V).free
    let s := extend F b
    extend (KleisliRefinement.positiveFamily (unit B) F) (NestedExtension.body (unit B) s) ≫
        ((KleisliRefinement.motiveIdentity (context J)).hom.app P).f =
      s.precompose (CategoryOfElements.map
        (totalNatTrans (KleisliRefinement.tailIdentity (context J)).hom)) := by
  have law := KleisliRefinement.extend_identity (observationFamily J V).free
    (extend (observationFamily J V).free b)
  rw [unit_law] at law
  exact law

set_option maxHeartbeats 1000000 in
/-- The composite receipt-observation extension agrees with both successive pullbacks. -/
theorem observation_extension_composition (h : B ⟶ FutureEvidence.diagram D)
    (L : D.Elements ⥤ Type u) (W : (totalFunctor L).Elements ⥤ Type u)
    (b : Body (monad.free.obj (observation L W))) :
    let P := monad.free.obj (observation L W)
    let F : PositiveFamily (negative L) P := (observationFamily L W).free
    let combined := KleisliRefinement.composeKernel g h
    let section₀ := extend F b
    let section₁ := extend (KleisliRefinement.positiveFamily h F) (NestedExtension.body h section₀)
    extend (KleisliRefinement.positiveFamily combined F) (NestedExtension.body combined section₀) ≫
        ((KleisliRefinement.motiveComposition g h (context L)).hom.app P).f =
      (extend (KleisliRefinement.positiveFamily g (KleisliRefinement.positiveFamily h F))
        (NestedExtension.body g section₁)).precompose
          (CategoryOfElements.map
            (totalNatTrans (KleisliRefinement.tailComposition g h (context L)).hom)) :=
  KleisliRefinement.extend_composition g h (observationFamily L W).free b

end Extension

namespace Controls

private abbrev World := Discrete PUnit
private abbrev point : World := ⟨PUnit.unit⟩
private abbrev source : World ⥤ Type := (Functor.const World).obj Bool
private abbrev target : World ⥤ Type := (Functor.const World).obj PUnit
private abbrev bits : target.Elements ⥤ Type := (Functor.const target.Elements).obj Bool

private def full : Behavior source point where
  app _ := (Finset.univ : Finset Bool)
  transport := by
    intro d e f h b member
    exact (Finset.mem_univ _ : _ ∈ (Finset.univ : Finset Bool))

private def collapse : source ⟶ FutureEvidence.diagram target where
  app _ := ↾fun _ => Behavior.pure PUnit.unit
  naturality _ _ _ := rfl

private def witnessAt (i : Under point) (u : Bool) : (witnesses collapse full).obj i :=
  ⟨⟨u, Finset.mem_univ u⟩, ⟨PUnit.unit, Finset.mem_singleton_self _⟩⟩

private noncomputable def offDiagonal : WitnessTable collapse bits full where
  app x := ↾fun _ => x.2.1.val
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro _
    exact (congrArg (fun w : (witnesses collapse full).obj y.1 => w.1.val) f.property).symm

/-- Two source occurrences of the same receipt cannot have different bit entries. -/
theorem offDiagonal_rejected :
    ¬ FibreConsistent (cover collapse full) (receiptIndex (image collapse full) ⋙ bits)
      offDiagonal := by
  intro consistent
  let i := Under.mk (𝟙 point)
  have same : (cover collapse full).app i (witnessAt i false) =
      (cover collapse full).app i (witnessAt i true) := Subtype.ext rfl
  have clash := consistent i (witnessAt i false) (witnessAt i true) same
  change cast (congrArg (fun _ => Bool) same) false = true at clash
  rw [show congrArg (fun _ => Bool) same = rfl from Subsingleton.elim _ _] at clash
  exact Bool.noConfusion clash

theorem offDiagonal_has_no_table :
    ¬ ∃ table : Table bits (image collapse full),
      (exactImageEquiv collapse bits full table).val = offDiagonal := by
  rintro ⟨table, same⟩
  exact offDiagonal_rejected (same ▸ (exactImageEquiv collapse bits full table).property)

private theorem image_has_receipt (f : point ⟶ point) :
    PUnit.unit ∈ (image collapse full).app f :=
  (mem_image_iff collapse full f _).mpr ⟨false, Finset.mem_univ false, Finset.mem_singleton_self _⟩

/-- The two-source image has exactly the two constant-bit tables. -/
noncomputable def collapseTables : Table bits (image collapse full) ≃ Bool where
  toFun table := table.read (𝟙 point) PUnit.unit (image_has_receipt (𝟙 point))
  invFun bit := { app _ := ↾fun _ => bit, naturality _ _ _ := rfl }
  left_inv table := by
    apply Table.ext
    intro d f a member
    have root : d = point := Subsingleton.elim _ _
    subst d
    cases a
    exact table.read_congr (Subsingleton.elim (𝟙 point) f)
  right_inv _ := rfl

/-- Dropping fibre consistency gives the four independently editable witness assignments. -/
noncomputable def rawAssignments : WitnessTable collapse bits full ≃ (Bool → Bool) where
  toFun s u := s.app ⟨Under.mk (𝟙 point), witnessAt _ u⟩ PUnit.unit
  invFun bits := {
    app x := ↾fun _ => bits x.2.1.val
    naturality x y f := by
      apply ConcreteCategory.hom_ext
      intro _
      exact (congrArg (fun w : (witnesses collapse full).obj y.1 => bits w.1.val)
        f.property).symm }
  left_inv s := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro token
    cases token
    obtain ⟨i, w⟩ := x
    obtain ⟨d, f, rfl⟩ := Under.mk_surjective i
    have root : d = point := Subsingleton.elim _ _
    subst d
    have path : f = 𝟙 point := Subsingleton.elim _ _
    subst f
    obtain ⟨⟨b, hb⟩, ⟨receipt, member⟩⟩ := w
    cases receipt
    rfl
  right_inv _ := rfl

private structure Issued where
  key : Bool
  scalar : Nat
  deriving DecidableEq

private def issued (key : Bool) : Issued := ⟨key, 7⟩
private abbrev receipts : World ⥤ Type := (Functor.const World).obj Issued

private def branch : target ⟶ FutureEvidence.diagram receipts where
  app _ := ↾fun _ => {
    app _ := ({issued false, issued true} : Finset Issued)
    transport := by
      intro d e f h a member
      exact member }
  naturality _ _ _ := rfl

private abbrev FieldAt (receipt : Issued) :=
  Σ mode : Bool, Fin (if mode then receipt.scalar + 1 else 1)

private def receiptKey : receipts.Elements ⥤ Discrete Issued where
  obj x := ⟨x.2⟩
  map f := Discrete.eqToHom f.property
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def fields : receipts.Elements ⥤ Type :=
  receiptKey ⋙ Discrete.functor FieldAt

private def fieldSection : Section (Discrete.functor FieldAt) :=
  Discrete.natTrans (fun r => ↾fun _ => ⟨r.as.key, ⟨0, by split <;> omega⟩⟩)

private def keyedTable (R : Behavior receipts point) : Table fields R :=
  fieldSection.precompose (receiptIndex R ⋙ receiptKey)

private theorem branch_member (key : Bool) :
    issued key ∈ (branch.app point PUnit.unit).app (𝟙 point) := by
  change issued key ∈ ({issued false, issued true} : Finset Issued)
  cases key <;> simp

private theorem iterated_member (key : Bool) :
    issued key ∈ (image branch (image collapse full)).app (𝟙 point) :=
  (mem_image_iff branch (image collapse full) (𝟙 point) (issued key)).mpr
    ⟨PUnit.unit, image_has_receipt (𝟙 point), branch_member key⟩

private theorem composed_member (key : Bool) :
    issued key ∈ (image (KleisliRefinement.composeKernel collapse branch) full).app (𝟙 point) := by
  have same : image (KleisliRefinement.composeKernel collapse branch) full =
      image branch (image collapse full) :=
    congrArg (fun k => k.app point full) (KleisliRefinement.kleisli_composition collapse branch)
  rw [same]
  exact iterated_member key

/-- Both typed keys survive a collapse followed by a branch, with their different modes. -/
theorem equal_scalar_keys_remain_separate :
    let table := keyedTable (image (KleisliRefinement.composeKernel collapse branch) full)
    let compared := (pullComposition collapse branch fields).map.app ⟨point, full⟩ table
    (issued false).scalar = (issued true).scalar ∧ issued false ≠ issued true ∧
      (Table.read compared (𝟙 point) (issued false) (iterated_member false)).1 = false ∧
      (Table.read compared (𝟙 point) (issued true) (iterated_member true)).1 = true := by
  refine ⟨rfl, fun same => Bool.noConfusion (congrArg Issued.key same), ?_, ?_⟩
  · rw [pullComposition_read collapse branch fields full _ _ _ (composed_member false)]
    rfl
  · rw [pullComposition_read collapse branch fields full _ _ _ (composed_member true)]
    rfl

private noncomputable abbrev collapsedBranch := KleisliRefinement.composeKernel collapse branch

private def dependentField (receipt : Issued) : FieldAt receipt :=
  match receipt.key with
  | false => ⟨false, 0⟩
  | true => ⟨true, ⟨receipt.scalar, Nat.lt_succ_self _⟩⟩

private noncomputable def dependentWitnessFields :
    ConsistentTable collapsedBranch fields full where
  val := {
    app x := ↾fun _ => dependentField x.2.2.val
    naturality x y f := by
      have carried : x.2.2.val = y.2.2.val :=
        congrArg (fun w : (witnesses collapsedBranch full).obj y.1 => w.2.val) f.property
      let assignment : Section (Discrete.functor FieldAt) :=
        Discrete.natTrans (fun r => ↾fun _ => dependentField r.as)
      exact assignment.naturality (Discrete.eqToHom carried) }
  property := by
    intro i x y same
    have cast_field {a b : Issued} (e : a = b) :
        cast (congrArg FieldAt e) (dependentField a) = dependentField b := by
      subst b
      rfl
    exact cast_field
      (congrArg (fun a : (rows (image collapsedBranch full)).support.obj i => a.val) same)

private noncomputable def keyedWitness (occurrence key : Bool) :
    (witnesses collapsedBranch full).obj (Under.mk (𝟙 point)) :=
  ⟨⟨occurrence, Finset.mem_univ occurrence⟩, ⟨issued key, by
    change issued key ∈ (image branch (Behavior.pure (B := target) PUnit.unit)).app (𝟙 point)
    exact (mem_image_iff branch _ (𝟙 point) (issued key)).mpr
      ⟨PUnit.unit, Finset.mem_singleton_self _, branch_member key⟩⟩⟩

/-- Two distinct witnesses of a receipt descend to the same complete dependent entry. -/
theorem dependent_witnesses_descend (key : Bool) :
    let i := Under.mk (𝟙 point)
    let left := keyedWitness false key
    let right := keyedWitness true key
    let table := (exactImageEquiv collapsedBranch fields full).symm dependentWitnessFields
    let value := table.read (𝟙 point) (issued key) (composed_member key)
    left ≠ right ∧
      (cover collapsedBranch full).app i left = (cover collapsedBranch full).app i right ∧
      value = (if key then ⟨true, (7 : Fin 8)⟩ else ⟨false, (0 : Fin 1)⟩) ∧
      value = dependentWitnessFields.val.app ⟨i, left⟩ PUnit.unit ∧
      value = dependentWitnessFields.val.app ⟨i, right⟩ PUnit.unit := by
  let i := Under.mk (𝟙 point)
  have leftReading :=
    exactImageEquiv_symm_apply collapsedBranch fields full dependentWitnessFields i (keyedWitness false key)
  have rightReading :=
    exactImageEquiv_symm_apply collapsedBranch fields full dependentWitnessFields i (keyedWitness true key)
  refine ⟨fun same => Bool.noConfusion (congrArg (fun w => w.1.val) same),
    Subtype.ext rfl, ?_, leftReading, rightReading⟩
  exact leftReading.trans (by cases key <;> rfl)

private abbrev TwoWorlds := Fin 2
private abbrev early : TwoWorlds := 0
private abbrev late : TwoWorlds := 1
private def step : early ⟶ late := homOfLE (by decide)
private abbrev lateSource : TwoWorlds ⥤ Type := (Functor.const TwoWorlds).obj Bool
private abbrev lateTarget : TwoWorlds ⥤ Type := (Functor.const TwoWorlds).obj PUnit
private abbrev lateBits : lateTarget.Elements ⥤ Type := (Functor.const lateTarget.Elements).obj Bool

private def delayed : Behavior lateSource early where
  app {d} _ := if d = late then (Finset.univ : Finset Bool) else ∅
  transport := by
    intro d e f h a member
    change a ∈ (if d = late then (Finset.univ : Finset Bool) else ∅) at member
    split at member
    · rename_i reached
      subst d
      have atLate : e = late := le_antisymm (Fin.le_last e) (leOfHom h)
      change a ∈ (if e = late then (Finset.univ : Finset Bool) else ∅)
      rw [atLate, if_pos rfl]
      exact member
    · exact (Finset.notMem_empty a member).elim

private def delayedCollapse : lateSource ⟶ FutureEvidence.diagram lateTarget where
  app _ := ↾fun _ => Behavior.pure PUnit.unit
  naturality _ _ _ := rfl

private theorem delayed_mem : PUnit.unit ∈ (image delayedCollapse delayed).app step :=
  (mem_image_iff delayedCollapse delayed step _).mpr
    ⟨false, by change false ∈ (if late = late then (Finset.univ : Finset Bool) else ∅); simp,
      Finset.mem_singleton_self _⟩

/-- Later-only image entries are already available in a table rooted at the earlier world. -/
theorem delayed_image_read (bit : Bool) :
    (image delayedCollapse delayed).app (𝟙 early) = ∅ ∧
      ∃ table : Table lateBits (image delayedCollapse delayed),
        table.read step PUnit.unit delayed_mem = bit ∧
          (table.world step (image_world delayedCollapse step rfl)).read (𝟙 late) PUnit.unit
            (by change PUnit.unit ∈ (image delayedCollapse delayed).app (step ≫ 𝟙 late)
                rw [Category.comp_id]
                exact delayed_mem) = bit := by
  constructor
  · classical
    rw [Safety.kleisli_component]
    have empty : delayed.app (𝟙 early) = ∅ := by
      change (if early = late then (Finset.univ : Finset Bool) else ∅) = ∅
      rw [if_neg (by decide)]
    rw [empty, Finset.biUnion_empty]
  · exact ⟨{ app _ := ↾fun _ => bit, naturality _ _ _ := rfl }, rfl, rfl⟩

end Controls

end Minerva.Experiments.FutureEvidence.ReceiptTablePullback

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.rows

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.receiptIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.receiptIndex

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.read

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.ext

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.read_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.read_congr

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.read_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.read_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.world

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.read_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.read_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.read_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Table.read_world

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.context

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.negative

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.negative_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.negative_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.FibreConsistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.FibreConsistent

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.image

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.witnesses

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.mem_image_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.mem_image_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.cover

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.cover_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.cover_surjective

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.WitnessTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.WitnessTable

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.ConsistentTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.ConsistentTable

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.exactImageEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.exactImageEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.exactImageEquiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.exactImageEquiv_apply

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.exactImageEquiv_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.exactImageEquiv_symm_apply

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.ConsistentTable.restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.ConsistentTable.restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.ConsistentTable.world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.ConsistentTable.world

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.image_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.image_world

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.exactImageEquiv_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.exactImageEquiv_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.exactImageEquiv_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.exactImageEquiv_world

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.pulledNegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.pulledNegative

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.pullIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.pullIdentity

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.pullComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.pullComposition

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.pullIdentity_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.pullIdentity_read

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.pullComposition_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.pullComposition_read

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observation

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observationTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observationTransport

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observationFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observationFamily

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observationSections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observationSections

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observation_extension_pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observation_extension_pull

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observation_extension_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observation_extension_identity

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observation_extension_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.observation_extension_composition

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.offDiagonal_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.offDiagonal_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.offDiagonal_has_no_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.offDiagonal_has_no_table

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.collapseTables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.collapseTables

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.rawAssignments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.rawAssignments

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.equal_scalar_keys_remain_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.equal_scalar_keys_remain_separate

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.dependent_witnesses_descend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.dependent_witnesses_descend

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.delayed_image_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptTablePullback.Controls.delayed_image_read
