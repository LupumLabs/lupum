import MinervaOrder.FutureEvidenceMembershipTransport
import MinervaOrder.FutureEvidenceDependentMembership
import MinervaOrder.FutureEvidencePositiveFree
import MinervaOrder.FutureEvidenceAlgebraicSection

/-!
# Pure supported-witness assignments

An assignment gives each future witness a natural number and keeps that number
along every future arrow. Assignments are a negative tail: restriction to an
included behavior keeps the assigned numbers of the retained witnesses. A record
over that tail pairs a current witness with a tuple of its assigned length. The
records give a free motive, and the dependent extension at that motive is
algebraic.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-- A number at every future witness, unchanged along future arrows. -/
structure Assignment {c : C} (R : Behavior A c) where
  app : ∀ {d : C} (f : c ⟶ d) (a : A.obj d), a ∈ R.app f → ℕ
  coherent : ∀ {d e : C} (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d) (m : a ∈ R.app f),
    app (f ≫ g) (A.map g a) (R.transport f g m) = app f a m

end MinervaOrder.FutureEvidence

namespace MinervaOrder.FutureEvidence.Assignment

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

@[ext]
theorem ext {c : C} {R : Behavior A c} {θ ψ : Assignment R}
    (h : ∀ d (f : c ⟶ d) (a : A.obj d) (m : a ∈ R.app f), θ.app f a m = ψ.app f a m) :
    θ = ψ := by
  cases θ
  cases ψ
  congr
  funext d f a m
  exact h d f a m

/-- Membership proofs are irrelevant, so equal arrows read the same number. -/
theorem app_congr {c d : C} {R : Behavior A c} (θ : Assignment R)
    {f g : c ⟶ d} (same : f = g) {a : A.obj d} {m : a ∈ R.app f} {n : a ∈ R.app g} :
    θ.app f a m = θ.app g a n := by
  subst same
  rfl

private theorem mem_of_restrict {c d : C} {R : Behavior A c} {S : Behavior A d} {h : c ⟶ d}
    (same : R.restrict h = S) {e : C} (f : d ⟶ e) (a : A.obj e) (m : a ∈ S.app f) :
    a ∈ R.app (h ≫ f) := by
  subst same
  exact m

/-- World transport: read the composed future arrow. -/
def world {c d : C} {R : Behavior A c} {S : Behavior A d} (h : c ⟶ d)
    (same : R.restrict h = S) (θ : Assignment R) : Assignment S where
  app f a m := θ.app (h ≫ f) a (mem_of_restrict same f a m)
  coherent f g a _ :=
    (θ.app_congr (Category.assoc h f g).symm).trans (θ.coherent (h ≫ f) g a _)

/-- Restriction to an included behavior keeps the number of each retained witness. -/
def restrict {c : C} {R S : Behavior A c} (incl : S.Included R) (θ : Assignment R) :
    Assignment S where
  app f a m := θ.app f a (incl _ f m)
  coherent f g a m := θ.coherent f g a (incl _ f m)

/-- The display of assignments over the future-behavior diagram. -/
def assign (A : C ⥤ Type u) : (FutureEvidence.diagram A).Elements ⥤ Type u where
  obj x := Assignment x.2
  map {_ _} f := ↾fun θ => world f.val f.property θ
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro θ
    apply ext
    intro d f _ _
    exact θ.app_congr (Category.id_comp f)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro θ
    apply ext
    intro d k _ _
    exact θ.app_congr (Category.assoc f.val g.val k)

theorem assign_map {x y : (FutureEvidence.diagram A).Elements} (f : x ⟶ y)
    (θ : (assign A).obj x) : (assign A).map f θ = world f.val f.property θ := rfl

/-- The negative tail of assignments; its restriction is inclusion restriction. -/
def assignTail (A : C ⥤ Type u) : NegativeTail (assign A) where
  restriction :=
    { app p := ↾fun θ => restrict p.2.included θ
      naturality _ _ _ := rfl }
  identity _ _ _ := rfl
  composition _ _ _ := rfl

theorem assignTail_app (c : C) (p : Refinement A c) (θ : (assign A).obj ⟨c, p.upper⟩) :
    (assignTail A).restriction.app ⟨c, p⟩ θ = restrict p.included θ := rfl

theorem assignTail_naturality {p q : (Refinement.diagram A).Elements} (f : p ⟶ q)
    (θ : (reindex (upperProjection A) (assign A)).obj p) :
    (assignTail A).restriction.app q ((reindex (upperProjection A) (assign A)).map f θ) =
      (reindex (lowerProjection A) (assign A)).map f
        ((assignTail A).restriction.app p θ) :=
  (assignTail A).restriction.naturality_apply f θ

/-- Current witnesses of a behavior. -/
abbrev support (A : C ⥤ Type u) : (FutureEvidence.diagram A).Elements ⥤ Type u :=
  Membership.family A

/-- An inclusion of behaviors includes their current witnesses. -/
def inc {c : C} {R S : Behavior A c} (incl : S.Included R) (w : (support A).obj ⟨c, S⟩) :
    (support A).obj ⟨c, R⟩ :=
  ⟨w.val, incl c (𝟙 c) w.property⟩

/-- The number an assignment gives a current witness. -/
def lookup {c : C} {R : Behavior A c} (θ : Assignment R) (w : (support A).obj ⟨c, R⟩) : ℕ :=
  θ.app (𝟙 c) w.val w.property

theorem lookup_restrict {c : C} {R S : Behavior A c} (incl : S.Included R)
    (θ : Assignment R) (w : (support A).obj ⟨c, S⟩) :
    lookup (restrict incl θ) w = lookup θ (inc incl w) := rfl

theorem lookup_map {x y : (FutureEvidence.diagram A).Elements} (h : x ⟶ y)
    (θ : (assign A).obj x) (w : (support A).obj x) :
    lookup ((assign A).map h θ) ((support A).map h w) = lookup θ w :=
  (θ.app_congr ((Category.comp_id h.val).trans (Category.id_comp h.val).symm)).trans
    (θ.coherent (𝟙 x.1) h.val w.val w.property)

private theorem lookup_transport {c : C} {z z' : (totalFunctor (assign A)).obj c}
    (same : z = z') (w : (support A).obj ⟨c, z.1⟩) (w' : (support A).obj ⟨c, z'.1⟩)
    (payload : w.val = w'.val) : lookup z.2 w = lookup z'.2 w' := by
  subst same
  exact congrArg (lookup z.2) (Subtype.ext payload)

theorem lookup_natural {x y : (totalFunctor (assign A)).Elements} (h : x ⟶ y)
    (w : (MembershipTransport.generators (assign A)).obj x) :
    lookup y.2.2 ((MembershipTransport.generators (assign A)).map h w) = lookup x.2.2 w := by
  have step := lookup_map
    (CategoryOfElements.homMk (⟨x.1, x.2.1⟩ : (FutureEvidence.diagram A).Elements)
      (⟨y.1, x.2.1.restrict h.val⟩ : (FutureEvidence.diagram A).Elements) h.val rfl) x.2.2 w
  exact (lookup_transport h.property.symm _ _ rfl).trans step

private theorem record_ext (V : C ⥤ Type u) {x : (totalFunctor (assign A)).Elements}
    (r s : Σ w : (MembershipTransport.generators (assign A)).obj x,
      Fin (lookup x.2.2 w) → V.obj x.1)
    (payload : r.1.val = s.1.val)
    (value : ∀ (i : Fin (lookup x.2.2 r.1)) (j : Fin (lookup x.2.2 s.1)),
      (i : ℕ) = (j : ℕ) → r.2 i = s.2 j) : r = s := by
  obtain ⟨⟨a, ha⟩, v⟩ := r
  obtain ⟨⟨b, hb⟩, t⟩ := s
  dsimp only at payload
  subst payload
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  exact value i i rfl

/-- A record pairs a current witness with a tuple of its assigned length. -/
def record (V : C ⥤ Type u) : (totalFunctor (assign A)).Elements ⥤ Type u where
  obj x := Σ w : (MembershipTransport.generators (assign A)).obj x,
    Fin (lookup x.2.2 w) → V.obj x.1
  map {_ _} h := ↾fun r =>
    ⟨(MembershipTransport.generators (assign A)).map h r.1,
      fun i => V.map h.val (r.2 (Fin.cast (lookup_natural h r.1) i))⟩
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro r
    refine record_ext V _ _ ?_ ?_
    · exact A.map_id_apply x.1 r.1.val
    · intro i j same
      exact (congrArg (fun n => V.map (𝟙 x.1) (r.2 n)) (Fin.ext same)).trans
        (V.map_id_apply x.1 (r.2 j))
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro r
    refine record_ext V _ _ ?_ ?_
    · exact A.map_comp_apply h.val k.val r.1.val
    · intro i j same
      exact (congrArg (fun n => V.map (h.val ≫ k.val) (r.2 n)) (Fin.ext same)).trans
        (V.map_comp_apply h.val k.val _)

/-- Transport along an inclusion keeps the tuple and includes the witness. -/
def transport (V : C ⥤ Type u) : PositiveValueTransport (assignTail A) (record V) where
  app p := ↾fun r =>
    ⟨(MembershipTransport.inclusion (assign A) (assignTail A)).app p r.1, r.2⟩
  naturality _ _ _ := rfl

private theorem cast_payload (V : C ⥤ Type u) {X : C ⥤ Type u}
    {f g : X ⟶ totalFunctor (assign A)} (same : f = g) (x : X.Elements)
    (r : (reindex f (record V)).obj x) :
    ((eqToHom (congrArg (fun k => reindex k (record V)) same)).app x r).1.val = r.1.val := by
  subst g
  rfl

private theorem cast_value (V : C ⥤ Type u) {X : C ⥤ Type u}
    {f g : X ⟶ totalFunctor (assign A)} (same : f = g) (x : X.Elements)
    (r : (reindex f (record V)).obj x) :
    ((eqToHom (congrArg (fun k => reindex k (record V)) same)).app x r).2 ≍ r.2 := by
  subst g
  rfl

private theorem result_ext (V : C ⥤ Type u) {x : (totalFunctor (assign A)).Elements}
    {r s : Σ w : (MembershipTransport.generators (assign A)).obj x,
      Fin (lookup x.2.2 w) → V.obj x.1}
    (payload : r.1.val = s.1.val) (value : r.2 ≍ s.2) : r = s := by
  obtain ⟨⟨a, ha⟩, v⟩ := r
  obtain ⟨⟨b, hb⟩, t⟩ := s
  dsimp only at payload value
  subst payload
  cases value
  rfl

/-- Records are a positive value family over the assignment tail. -/
def recordFamily (V : C ⥤ Type u) : PositiveValueFamily (assignTail A) (record V) where
  transport := transport V
  identity := (PositiveValueTransport.identity_apply_iff _).mpr (fun _ _ => HEq.rfl)
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x r
    apply result_ext V
    · exact (cast_payload V (chainTail_lower (assign A) (assignTail A)) x r).symm
    · exact (cast_value V (chainTail_lower (assign A) (assignTail A)) x r).symm

/-- The free motive on records. -/
noncomputable def motive (V : C ⥤ Type u) :
    PositiveFamily (assignTail A) (monad.free.obj (record V)) :=
  (recordFamily V).free

theorem motive_pure (V : C ⥤ Type u) (p : (tailContext (assign A)).Elements)
    (r : (record V).obj
      ((CategoryOfElements.map (smallerTail (assign A) (assignTail A))).obj p)) :
    (motive V).transport.f.app p (Behavior.pure r) =
      Behavior.pure (B := record V) ((transport V).app p r) :=
  PositiveValueTransport.free_pure (transport V) p r

/-- The signed dependent extension of a body at the record motive. -/
noncomputable def extend (V : C ⥤ Type u)
    (b : DependentExtension.Body (monad.free.obj (record (A := A) V))) :
    Section (monad.free.obj (record (A := A) V)).A :=
  DependentExtension.extend (motive V) b

theorem extend_unit (V : C ⥤ Type u)
    (b : DependentExtension.Body (monad.free.obj (record (A := A) V))) :
    (extend V b).precompose
        (CategoryOfElements.map (DependentExtension.unitLift (assign A))) = b :=
  DependentExtension.unit_law (motive V) b

/-- Evidence of the extension is the chosen body values of the current witnesses. -/
theorem mem_evidence_iff (V : C ⥤ Type u)
    (b : DependentExtension.Body (monad.free.obj (record (A := A) V)))
    (x : (totalFunctor (assign A)).Elements) (R : Behavior (record V) x) :
    R ∈ (DependentExtension.evidence (motive V) b).app x ↔
      ∃ a : (MembershipTransport.generators (assign A)).obj x,
        (DependentExtension.chosenMap (motive V) b).app x a = R :=
  DependentExtension.mem_evidence_iff (motive V) b x R

theorem extend_algebraic (V : C ⥤ Type u)
    (b : DependentExtension.Body (monad.free.obj (record (A := A) V))) :
    AlgebraicSection.Algebraic (motive (A := A) V) (extend V b) :=
  AlgebraicSection.extend_algebraic (motive V) b

/-- Give every position of every witness the same entry. -/
def fill (V : C ⥤ Type u) (g : Section V) :
    MembershipTransport.generators (assign A) ⟶ record V where
  app x := ↾fun w => ⟨w, fun _ => g.app x.1 PUnit.unit⟩
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro w
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext _
    exact g.naturality_apply f.val PUnit.unit

/-- Filling is a map of positive value families. -/
def admitted (V : C ⥤ Type u) (g : Section V) :
    PositiveValueMap (MembershipTransport.valueFamily (assign A) (assignTail A))
      (recordFamily V) where
  map := fill V g
  preserves := by ext x w; rfl

/-- The singleton body that returns the filled record of its own argument. -/
noncomputable def fillBody (V : C ⥤ Type u) (g : Section V) :
    DependentExtension.Body (monad.free.obj (record (A := A) V)) :=
  DependentExtension.mapBody (monad.free.map (fill V g))
    (DependentExtension.membershipBody (assign A))

theorem fill_chosen (V : C ⥤ Type u) (g : Section V) (x : (totalFunctor (assign A)).Elements)
    (a : (MembershipTransport.generators (assign A)).obj x) :
    (DependentExtension.chosenMap (motive V) (fillBody V g)).app x a =
      Behavior.pure (B := record V) ((fill V g).app x a) := by
  have law := congrArg (fun k => k.app x a)
    (DependentExtension.chosenMap_map (admitted V g).free
      (DependentExtension.membershipBody (assign A)))
  have base := congrArg (fun k => k.app x a)
    (DependentExtension.membership_chosenMap (assign A) (assignTail A))
  have moved := congrArg (fun k => k.app x a) (unit_natural (fill V g))
  exact (law.symm.trans
    (congrArg (fun v => (monad.free.map (fill V g)).f.app x v) base)).trans moved.symm

/-- Evidence of the filled extension is the pure filled records of the current witnesses. -/
theorem mem_fill_evidence_iff (V : C ⥤ Type u) (g : Section V)
    (x : (totalFunctor (assign A)).Elements) (R : Behavior (record V) x) :
    R ∈ (DependentExtension.evidence (motive V) (fillBody V g)).app x ↔
      ∃ a : (MembershipTransport.generators (assign A)).obj x,
        Behavior.pure (B := record V) ((fill V g).app x a) = R := by
  rw [mem_evidence_iff]
  exact exists_congr fun a => iff_of_eq (congrArg (fun v => v = R) (fill_chosen V g x a))

/-- Every future endpoint contains exactly the filled records of its supported witnesses. -/
theorem mem_fill_extend_iff (V : C ⥤ Type u) (g : Section V)
    {x y : (totalFunctor (assign A)).Elements} (f : x ⟶ y) (r : (record V).obj y) :
    r ∈ ((extend V (fillBody V g)).app x PUnit.unit).app f ↔
      ∃ w : (MembershipTransport.generators (assign A)).obj y, (fill V g).app y w = r := by
  classical
  change r ∈ ((DependentExtension.evidence (motive V) (fillBody V g)).app y).biUnion
    (fun R => R.app (𝟙 y)) ↔ _
  constructor
  · intro member
    obtain ⟨R, evidence, member⟩ := Finset.mem_biUnion.mp member
    obtain ⟨w, rfl⟩ := (mem_fill_evidence_iff V g y R).mp evidence
    change r ∈ ({(record V).map (𝟙 y) ((fill V g).app y w)} : Finset _) at member
    rw [(record V).map_id_apply] at member
    exact ⟨w, (Finset.mem_singleton.mp member).symm⟩
  · rintro ⟨w, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨_, (mem_fill_evidence_iff V g y _).mpr ⟨w, rfl⟩, ?_⟩
    change (fill V g).app y w ∈ ({(record V).map (𝟙 y) ((fill V g).app y w)} : Finset _)
    rw [(record V).map_id_apply]
    exact Finset.mem_singleton_self _

open scoped Classical in
theorem fill_extend_future (V : C ⥤ Type u) (g : Section V)
    {x y : (totalFunctor (assign A)).Elements} (f : x ⟶ y) :
    ((extend V (fillBody V g)).app x PUnit.unit).app f =
      (y.2.1.app (𝟙 y.1)).attach.image ((fill V g).app y) := by
  ext r
  rw [mem_fill_extend_iff]
  constructor
  · rintro ⟨w, same⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_attach _ _, same⟩
  · intro member
    obtain ⟨w, _, same⟩ := Finset.mem_image.mp member
    exact ⟨w, same⟩

/-! ## A two-world instance -/

namespace TwoWorlds

/-- One Boolean witness type at each of the two worlds. -/
abbrev entries : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj Bool

/-- Both Boolean witnesses. -/
def carrier : Finset Bool := {false, true}

theorem mem_carrier (a : Bool) : a ∈ carrier := by cases a <;> decide

/-- Both witnesses at every endpoint. -/
def both : Behavior entries 0 where
  app _ := carrier
  transport := by
    intro d e f g b member
    exact member

/-- One position for the first witness, two for the second. -/
def size (a : Bool) : ℕ := if a then 2 else 1

def lengths : Assignment both where
  app _ a _ := size a
  coherent _ _ _ _ := rfl

/-- The context at world zero carrying both witnesses and their lengths. -/
def point : (totalFunctor (assign entries)).Elements := ⟨0, ⟨both, lengths⟩⟩

/-- Each Boolean is a current witness at world zero. -/
def witness (a : Bool) : (MembershipTransport.generators (assign entries)).obj point :=
  ⟨a, mem_carrier a⟩

theorem lookup_false : lookup lengths (witness false) = 1 := rfl

theorem lookup_true : lookup lengths (witness true) = 2 := rfl

/-- The constant entry. -/
def entry : Section entries where
  app _ := ↾fun _ => (true : Bool)
  naturality _ _ _ := rfl

/-- The filled record of each witness. -/
def filled (a : Bool) : (record entries).obj point :=
  (fill entries entry).app point (witness a)

theorem filled_ne : filled false ≠ filled true := fun same =>
  Bool.false_ne_true (congrArg (fun r => r.1.val) same)

theorem mem_filled (a : Bool) :
    Behavior.pure (B := record entries) (filled a) ∈
      (DependentExtension.evidence (motive entries) (fillBody entries entry)).app point :=
  (mem_fill_evidence_iff entries entry point _).mpr ⟨witness a, rfl⟩

theorem pure_filled_ne :
    Behavior.pure (B := record entries) (filled false) ≠
      Behavior.pure (B := record entries) (filled true) := by
  intro same
  apply filled_ne
  have current := congrArg
    (fun R : Behavior (record entries) point => R.app (𝟙 point)) same
  have step := Finset.singleton_inj.mp current
  exact ((record entries).map_id_apply point (filled false)).symm.trans
    (step.trans ((record entries).map_id_apply point (filled true)))

/-- Two witnesses of different assigned length give two records in the evidence. -/
theorem two_records :
    Behavior.pure (B := record entries) (filled false) ≠
        Behavior.pure (B := record entries) (filled true) ∧
      Behavior.pure (B := record entries) (filled false) ∈
        (DependentExtension.evidence (motive entries) (fillBody entries entry)).app point ∧
      Behavior.pure (B := record entries) (filled true) ∈
        (DependentExtension.evidence (motive entries) (fillBody entries entry)).app point :=
  ⟨pure_filled_ne, mem_filled false, mem_filled true⟩

end TwoWorlds

end MinervaOrder.FutureEvidence.Assignment

/-- info: 'MinervaOrder.FutureEvidence.Assignment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment

/-- info: 'MinervaOrder.FutureEvidence.Assignment.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.ext

/-- info: 'MinervaOrder.FutureEvidence.Assignment.app_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.app_congr

/-- info: 'MinervaOrder.FutureEvidence.Assignment.world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.world

/-- info: 'MinervaOrder.FutureEvidence.Assignment.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.restrict

/-- info: 'MinervaOrder.FutureEvidence.Assignment.assign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.assign

/-- info: 'MinervaOrder.FutureEvidence.Assignment.assign_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.assign_map

/-- info: 'MinervaOrder.FutureEvidence.Assignment.assignTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.assignTail

/-- info: 'MinervaOrder.FutureEvidence.Assignment.assignTail_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.assignTail_app

/-- info: 'MinervaOrder.FutureEvidence.Assignment.assignTail_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.assignTail_naturality

/-- info: 'MinervaOrder.FutureEvidence.Assignment.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.support

/-- info: 'MinervaOrder.FutureEvidence.Assignment.inc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.inc

/-- info: 'MinervaOrder.FutureEvidence.Assignment.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.lookup

/-- info: 'MinervaOrder.FutureEvidence.Assignment.lookup_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.lookup_restrict

/-- info: 'MinervaOrder.FutureEvidence.Assignment.lookup_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.lookup_map

/-- info: 'MinervaOrder.FutureEvidence.Assignment.lookup_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.lookup_natural

/-- info: 'MinervaOrder.FutureEvidence.Assignment.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.record

/-- info: 'MinervaOrder.FutureEvidence.Assignment.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.transport

/-- info: 'MinervaOrder.FutureEvidence.Assignment.recordFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.recordFamily

/-- info: 'MinervaOrder.FutureEvidence.Assignment.motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.motive

/-- info: 'MinervaOrder.FutureEvidence.Assignment.motive_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.motive_pure

/-- info: 'MinervaOrder.FutureEvidence.Assignment.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.extend

/-- info: 'MinervaOrder.FutureEvidence.Assignment.extend_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.extend_unit

/-- info: 'MinervaOrder.FutureEvidence.Assignment.mem_evidence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.mem_evidence_iff

/-- info: 'MinervaOrder.FutureEvidence.Assignment.extend_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.extend_algebraic

/-- info: 'MinervaOrder.FutureEvidence.Assignment.fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.fill

/-- info: 'MinervaOrder.FutureEvidence.Assignment.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.admitted

/-- info: 'MinervaOrder.FutureEvidence.Assignment.fillBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.fillBody

/-- info: 'MinervaOrder.FutureEvidence.Assignment.fill_chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.fill_chosen

/-- info: 'MinervaOrder.FutureEvidence.Assignment.mem_fill_evidence_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.mem_fill_evidence_iff

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.entries

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.carrier' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.carrier

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.mem_carrier' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.mem_carrier

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.both

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.size' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.size

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.lengths

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.point

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.witness

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.lookup_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.lookup_false

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.lookup_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.lookup_true

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.entry

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.filled

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.filled_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.filled_ne

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.mem_filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.mem_filled

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.pure_filled_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.pure_filled_ne

/-- info: 'MinervaOrder.FutureEvidence.Assignment.TwoWorlds.two_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.TwoWorlds.two_records

/-- info: 'MinervaOrder.FutureEvidence.Assignment.mem_fill_extend_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.mem_fill_extend_iff

/-- info: 'MinervaOrder.FutureEvidence.Assignment.fill_extend_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.fill_extend_future
