import Minerva.Affect.Geometry.Contextual
import Minerva.Affect.Geometry.Gluing
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
Finite endpoint/axis substitutions act on cube coordinates carried by a value
context. Coordinates stay fixed under world transport. The source correspondence
lives in `Minerva.Verification.Cube`, keeping extraction outside pure geometry.
-/

namespace Minerva.Affect.Geometry.Cube

open CategoryTheory MinervaOrder.FutureEvidence
open Contextual

abbrev Vertex (n : ℕ) := Fin n → Bool

inductive Coordinate (n : ℕ) where
  | endpoint (value : Bool)
  | axis (index : Fin n)
  deriving DecidableEq

abbrev Map (n m : ℕ) := Fin m → Coordinate n

def Coordinate.eval {n : ℕ} : Coordinate n → Vertex n → Bool
  | .endpoint b, _ => b
  | .axis i, x => x i

def Map.eval {n m : ℕ} (σ : Map n m) (x : Vertex n) : Vertex m :=
  fun i => (σ i).eval x

def Coordinate.substitute {n m : ℕ} (σ : Map n m) : Coordinate m → Coordinate n
  | .endpoint b => .endpoint b
  | .axis i => σ i

def Map.id (n : ℕ) : Map n n := Coordinate.axis

def Map.comp {n m k : ℕ} (σ : Map n m) (τ : Map m k) : Map n k :=
  fun i => (τ i).substitute σ

theorem Coordinate.eval_substitute {n m : ℕ} (σ : Map n m) (q : Coordinate m)
    (x : Vertex n) : (q.substitute σ).eval x = q.eval (σ.eval x) := by
  cases q <;> rfl

theorem Map.eval_id {n : ℕ} (x : Vertex n) : (Map.id n).eval x = x := rfl

theorem Map.eval_comp {n m k : ℕ} (σ : Map n m) (τ : Map m k) (x : Vertex n) :
    (σ.comp τ).eval x = τ.eval (σ.eval x) :=
  funext fun i => Coordinate.eval_substitute σ (τ i) x

theorem Map.id_comp {n m : ℕ} (σ : Map n m) : (Map.id n).comp σ = σ := by
  funext i
  change (σ i).substitute (Map.id n) = σ i
  cases σ i <;> rfl

theorem Map.comp_id {n m : ℕ} (σ : Map n m) : σ.comp (Map.id m) = σ := rfl

theorem Map.comp_assoc {n m k l : ℕ} (σ : Map n m) (τ : Map m k) (υ : Map k l) :
    (σ.comp τ).comp υ = σ.comp (τ.comp υ) := by
  funext i
  change (υ i).substitute (σ.comp τ) = ((υ i).substitute τ).substitute σ
  cases υ i <;> rfl

theorem Map.eval_monotone {n m : ℕ} (σ : Map n m) : Monotone σ.eval := by
  intro x y below i
  change (σ i).eval x ≤ (σ i).eval y
  cases σ i with
  | endpoint b => exact le_refl b
  | axis j => exact below j

def Coordinate.shapeEquiv (n : ℕ) : Coordinate n ≃ Bool ⊕ Fin n where
  toFun
    | .endpoint b => .inl b
    | .axis i => .inr i
  invFun
    | .inl b => .endpoint b
    | .inr i => .axis i
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- The finite representation used by the admitted production-carrier adapter. -/
def Map.shapeEquiv (n m : ℕ) : Map n m ≃ (Fin m → Bool ⊕ Fin n) :=
  Equiv.piCongrRight fun _ => Coordinate.shapeEquiv n

theorem Map.zero_target_unique {n : ℕ} (σ τ : Map n 0) : σ = τ :=
  funext fun i => Fin.elim0 i

theorem Coordinate.zero_source (q : Coordinate 0) : ∃ b, q = .endpoint b := by
  cases q with
  | endpoint b => exact ⟨b, rfl⟩
  | axis i => exact Fin.elim0 i

def Map.fst (n m : ℕ) : Map (n + m) n := fun i => .axis (Fin.castAdd m i)
def Map.snd (n m : ℕ) : Map (n + m) m := fun i => .axis (Fin.natAdd n i)
def Map.pair {n m k : ℕ} (σ : Map n m) (τ : Map n k) : Map n (m + k) :=
  Fin.addCases σ τ

theorem Map.pair_fst {n m k : ℕ} (σ : Map n m) (τ : Map n k) :
    (σ.pair τ).comp (Map.fst m k) = σ := by
  funext i
  simp [Map.comp, Map.fst, Map.pair, Coordinate.substitute]

theorem Map.pair_snd {n m k : ℕ} (σ : Map n m) (τ : Map n k) :
    (σ.pair τ).comp (Map.snd m k) = τ := by
  funext i
  simp [Map.comp, Map.snd, Map.pair, Coordinate.substitute]

theorem Map.pair_eta {n m k : ℕ} (σ : Map n (m + k)) :
    (σ.comp (Map.fst m k)).pair (σ.comp (Map.snd m k)) = σ := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Map.comp, Map.fst, Map.pair, Coordinate.substitute]
  · simp [Map.comp, Map.snd, Map.pair, Coordinate.substitute]

universe u
variable {C : Type u} [Category.{u} C]

/-- Cube coordinates are values retained alongside the original context. -/
def Context (Γ : C ⥤ Type u) (n : ℕ) : C ⥤ Type u where
  obj c := Γ.obj c × Vertex n
  map f := ↾fun x => (Γ.map f x.1, x.2)
  map_id c := by ext x <;> simp
  map_comp f g := by ext x <;> simp

def projection (Γ : C ⥤ Type u) (n : ℕ) : Context Γ n ⟶ Γ where
  app _ := ↾Prod.fst
  naturality _ _ _ := rfl

def substitution (Γ : C ⥤ Type u) {n m : ℕ} (σ : Map n m) :
    Context Γ n ⟶ Context Γ m where
  app _ := ↾fun x => (x.1, σ.eval x.2)
  naturality _ _ _ := rfl

theorem substitution_projection (Γ : C ⥤ Type u) {n m : ℕ} (σ : Map n m) :
    substitution Γ σ ≫ projection Γ m = projection Γ n := rfl

def overMap (Γ : C ⥤ Type u) {n m : ℕ} (σ : Map n m) :
    Over.mk (projection Γ n) ⟶ Over.mk (projection Γ m) :=
  Over.homMk (substitution Γ σ) (substitution_projection Γ σ)

theorem substitution_id (Γ : C ⥤ Type u) (n : ℕ) :
    substitution Γ (Map.id n) = 𝟙 (Context Γ n) := rfl

theorem substitution_comp (Γ : C ⥤ Type u) {n m k : ℕ} (σ : Map n m) (τ : Map m k) :
    substitution Γ (σ.comp τ) = substitution Γ σ ≫ substitution Γ τ := by
  ext c x
  exact congrArg (fun y => (x.1, y)) (Map.eval_comp σ τ x.2)

def coordinatePhase (Γ : C ⥤ Type u) {n : ℕ} (q : Coordinate n) (b : Bool) :
    Phase (Context Γ n) :=
  ofSubfunctor {
    obj _ := {x | q.eval x.2 = b}
    map _ _ member := member }

def face (Γ : C ⥤ Type u) {n : ℕ} (i : Fin n) (b : Bool) : Phase (Context Γ n) :=
  coordinatePhase Γ (.axis i) b

theorem coordinatePhase_substitution (Γ : C ⥤ Type u) {n m : ℕ}
    (σ : Map n m) (q : Coordinate m) (b : Bool) :
    reindex (substitution Γ σ) (coordinatePhase Γ q b) =
      coordinatePhase Γ (q.substitute σ) b := by
  apply Tope.ext
  intro c
  change q.eval (σ.eval c.2.2) = b ↔ (q.substitute σ).eval c.2.2 = b
  rw [Coordinate.eval_substitute]

theorem endpoint_phase (Γ : C ⥤ Type u) {n : ℕ} (a b : Bool) :
    coordinatePhase Γ (Coordinate.endpoint (n := n) a) b =
      if a = b then Tope.top (Context Γ n).Elements else Tope.bot (Context Γ n).Elements := by
  apply Tope.ext
  intro c
  split_ifs with same
  · exact ⟨fun _ => trivial, fun _ => same⟩
  · exact ⟨fun equal => same equal, False.elim⟩

theorem face_substitution (Γ : C ⥤ Type u) {n m : ℕ}
    (σ : Map n m) (i : Fin m) (b : Bool) :
    reindex (substitution Γ σ) (face Γ i b) = coordinatePhase Γ (σ i) b :=
  coordinatePhase_substitution Γ σ (.axis i) b

theorem face_cover (Γ : C ⥤ Type u) {n : ℕ} (i : Fin n) :
    (face Γ i false).union (face Γ i true) = Tope.top (Context Γ n).Elements := by
  apply Tope.ext
  intro c
  change (c.2.2 i = false ∨ c.2.2 i = true) ↔ True
  cases c.2.2 i <;> simp

theorem face_disjoint (Γ : C ⥤ Type u) {n : ℕ} (i : Fin n) :
    (face Γ i false).inter (face Γ i true) = Tope.bot (Context Γ n).Elements := by
  apply Tope.ext
  intro c
  change (c.2.2 i = false ∧ c.2.2 i = true) ↔ False
  cases c.2.2 i <;> simp

theorem exists_face (Γ : C ⥤ Type u) {n : ℕ} (i : Fin n) (b : Bool) :
    existsAlong (projection Γ n) (face Γ i b) = Tope.top Γ.Elements := by
  apply Tope.ext
  rintro ⟨c, a⟩
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨(a, fun _ => b), rfl, rfl⟩

theorem forall_face (Γ : C ⥤ Type u) {n : ℕ} (i : Fin n) (b : Bool) :
    forallAlong (projection Γ n) (face Γ i b) = Tope.bot Γ.Elements := by
  apply Tope.ext
  rintro ⟨c, a⟩
  constructor
  · intro all
    have impossible := all c (𝟙 c) (a, fun _ => !b) (Γ.map_id_apply c a).symm
    change (!b) = b at impossible
    cases b <;> cases impossible
  · exact False.elim

/-- The opposite value faces jointly determine every computation. -/
theorem face_cuts_join (Γ : C ⥤ Type u) {n : ℕ} (i : Fin n)
    (X : Algebra (Context Γ n).Elements) (c : (Context Γ n).Elements) (x : X.A.obj c) :
    AlgebraOrder.join X (((face Γ i false).cutHom X).f.app c x)
      (((face Γ i true).cutHom X).f.app c x) = x := by
  change AlgebraOrder.join X (cut X ((face Γ i false).cosieve c) x)
    (cut X ((face Γ i true).cosieve c) x) = x
  rw [← Cut.union]
  have cover := congrArg (fun P : Tope (Context Γ n).Elements => P.cosieve c) (face_cover Γ i)
  change ((face Γ i false).cosieve c).union ((face Γ i true).cosieve c) = Cosieve.top c at cover
  rw [cover, Cut.top]

/-- Opposite coordinate faces glue as full algebras, including the inverse action law. -/
noncomputable def faceGluingIso (Γ : C ⥤ Type u) {n : ℕ} (i : Fin n)
    (X : Algebra (Context Γ n).Elements) :
    X ≅ Compatible.algebra (face Γ i false) (face Γ i true) X := by
  let T := (face Γ i false).union (face Γ i true)
  have fixed (c : (Context Γ n).Elements) (x : X.A.obj c) : (T.determined X).mem c x := by
    change cut X (T.cosieve c) x = x
    have cover : T = Tope.top (Context Γ n).Elements := face_cover Γ i
    rw [cover]
    exact Cut.top X x
  let e : (T.determined X).carrier ≅ X.A := NatIso.ofComponents
    (fun c => Equiv.toIso {
      toFun := Subtype.val
      invFun := fun x => ⟨x, fixed c x⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun _ => rfl })
    (fun f => ((T.determined X).incl).f.naturality f)
  exact (Monad.Algebra.isoMk e (T.determined X).incl.h).symm ≪≫
    Compatible.gluingIso (face Γ i false) (face Γ i true) X

theorem faceGluingIso_hom_cuts (Γ : C ⥤ Type u) {n : ℕ} (i : Fin n)
    (X : Algebra (Context Γ n).Elements) (c : (Context Γ n).Elements) (x : X.A.obj c) :
    ((faceGluingIso Γ i X).hom.f.app c x).left = ((face Γ i false).cutHom X).f.app c x ∧
      ((faceGluingIso Γ i X).hom.f.app c x).right = ((face Γ i true).cutHom X).f.app c x :=
  ⟨rfl, rfl⟩

theorem faceGluingIso_inv_join (Γ : C ⥤ Type u) {n : ℕ} (i : Fin n)
    (X : Algebra (Context Γ n).Elements) (c : (Context Γ n).Elements)
    (p : Compatible (face Γ i false) (face Γ i true) X c) :
    (faceGluingIso Γ i X).inv.f.app c p = AlgebraOrder.join X p.left p.right := rfl

theorem substitution_cut (Γ : C ⥤ Type u) {n m : ℕ} (σ : Map n m)
    (P : Phase (Context Γ m)) (X : Algebra (Context Γ m).Elements)
    (c : (Context Γ n).Elements)
    (x : X.A.obj ((CategoryOfElements.map (substitution Γ σ)).obj c)) :
    ((reindex (substitution Γ σ) P).cutHom ((Algebra.reindex (substitution Γ σ)).obj X)).f.app c x =
      (P.cutHom X).f.app ((CategoryOfElements.map (substitution Γ σ)).obj c) x :=
  reindex_cut _ _ _ _ _

end Minerva.Affect.Geometry.Cube

/-- info: 'Minerva.Affect.Geometry.Cube.Vertex' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Vertex

/-- info: 'Minerva.Affect.Geometry.Cube.Coordinate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Coordinate

/-- info: 'Minerva.Affect.Geometry.Cube.Map' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map

/-- info: 'Minerva.Affect.Geometry.Cube.Coordinate.eval' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Coordinate.eval

/-- info: 'Minerva.Affect.Geometry.Cube.Map.eval' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.eval

/-- info: 'Minerva.Affect.Geometry.Cube.Coordinate.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Coordinate.substitute

/-- info: 'Minerva.Affect.Geometry.Cube.Map.id' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.id

/-- info: 'Minerva.Affect.Geometry.Cube.Map.comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.comp

/-- info: 'Minerva.Affect.Geometry.Cube.Coordinate.eval_substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Coordinate.eval_substitute

/-- info: 'Minerva.Affect.Geometry.Cube.Map.eval_id' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.eval_id

/-- info: 'Minerva.Affect.Geometry.Cube.Map.eval_comp' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.eval_comp

/-- info: 'Minerva.Affect.Geometry.Cube.Map.id_comp' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.id_comp

/-- info: 'Minerva.Affect.Geometry.Cube.Map.comp_id' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.comp_id

/-- info: 'Minerva.Affect.Geometry.Cube.Map.comp_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.comp_assoc

/-- info: 'Minerva.Affect.Geometry.Cube.Map.eval_monotone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.eval_monotone

/-- info: 'Minerva.Affect.Geometry.Cube.Coordinate.shapeEquiv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Coordinate.shapeEquiv

/-- info: 'Minerva.Affect.Geometry.Cube.Map.zero_target_unique' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.zero_target_unique

/-- info: 'Minerva.Affect.Geometry.Cube.Coordinate.zero_source' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Coordinate.zero_source

/-- info: 'Minerva.Affect.Geometry.Cube.Map.fst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.fst

/-- info: 'Minerva.Affect.Geometry.Cube.Map.snd' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.snd

/-- info: 'Minerva.Affect.Geometry.Cube.Map.pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.pair

/-- info: 'Minerva.Affect.Geometry.Cube.Map.pair_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.pair_fst

/-- info: 'Minerva.Affect.Geometry.Cube.Map.pair_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.pair_snd

/-- info: 'Minerva.Affect.Geometry.Cube.Map.pair_eta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.pair_eta

/-- info: 'Minerva.Affect.Geometry.Cube.Context' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Context

/-- info: 'Minerva.Affect.Geometry.Cube.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.projection

/-- info: 'Minerva.Affect.Geometry.Cube.substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.substitution

/-- info: 'Minerva.Affect.Geometry.Cube.substitution_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.substitution_projection

/-- info: 'Minerva.Affect.Geometry.Cube.overMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.overMap

/-- info: 'Minerva.Affect.Geometry.Cube.substitution_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.substitution_id

/-- info: 'Minerva.Affect.Geometry.Cube.substitution_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.substitution_comp

/-- info: 'Minerva.Affect.Geometry.Cube.coordinatePhase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.coordinatePhase

/-- info: 'Minerva.Affect.Geometry.Cube.face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.face

/-- info: 'Minerva.Affect.Geometry.Cube.coordinatePhase_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.coordinatePhase_substitution

/-- info: 'Minerva.Affect.Geometry.Cube.endpoint_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.endpoint_phase

/-- info: 'Minerva.Affect.Geometry.Cube.face_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.face_substitution

/-- info: 'Minerva.Affect.Geometry.Cube.face_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.face_cover

/-- info: 'Minerva.Affect.Geometry.Cube.face_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.face_disjoint

/-- info: 'Minerva.Affect.Geometry.Cube.face_cuts_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.face_cuts_join

/-- info: 'Minerva.Affect.Geometry.Cube.faceGluingIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.faceGluingIso

/-- info: 'Minerva.Affect.Geometry.Cube.faceGluingIso_hom_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.faceGluingIso_hom_cuts

/-- info: 'Minerva.Affect.Geometry.Cube.faceGluingIso_inv_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.faceGluingIso_inv_join

/-- info: 'Minerva.Affect.Geometry.Cube.substitution_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.substitution_cut

/-- info: 'Minerva.Affect.Geometry.Cube.Map.shapeEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Map.shapeEquiv

/-- info: 'Minerva.Affect.Geometry.Cube.exists_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.exists_face

/-- info: 'Minerva.Affect.Geometry.Cube.forall_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.forall_face
