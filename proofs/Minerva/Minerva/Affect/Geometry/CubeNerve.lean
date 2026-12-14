import Minerva.Affect.Geometry.Cube
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
Monotone chains carry commuting cube and simplex actions. Coordinate faces
recover lower-dimensional chains. This semantic interface does not assert
extraction correspondence for Rust CubeSimplex or a geometric realization.
-/

namespace Minerva.Affect.Geometry.Cube

/-- A nerve simplex includes repeated vertices, which encode degeneracy. -/
abbrev Simplex (n k : ℕ) := Fin (k + 1) →o Vertex n

namespace Simplex

def reindex {n k l : ℕ} (s : Simplex n k) (α : Fin (l + 1) →o Fin (k + 1)) :
    Simplex n l := s.comp α

def map {n m k : ℕ} (s : Simplex n k) (σ : Map n m) : Simplex m k :=
  (⟨σ.eval, σ.eval_monotone⟩ : Vertex n →o Vertex m).comp s

theorem map_reindex {n m k l : ℕ} (s : Simplex n k) (σ : Map n m)
    (α : Fin (l + 1) →o Fin (k + 1)) :
    (s.reindex α).map σ = (s.map σ).reindex α := rfl

theorem map_id {n k : ℕ} (s : Simplex n k) : s.map (Map.id n) = s := by
  ext i j
  rfl

theorem map_comp {n m p k : ℕ} (s : Simplex n k) (σ : Map n m) (τ : Map m p) :
    (s.map σ).map τ = s.map (σ.comp τ) := by
  ext i j
  exact congrFun (Map.eval_comp σ τ (s i)).symm j

theorem reindex_id {n k : ℕ} (s : Simplex n k) : s.reindex (OrderHom.id) = s := rfl

theorem reindex_comp {n k l p : ℕ} (s : Simplex n k)
    (α : Fin (l + 1) →o Fin (k + 1)) (β : Fin (p + 1) →o Fin (l + 1)) :
    (s.reindex α).reindex β = s.reindex (α.comp β) := rfl

def face {n k : ℕ} (s : Simplex n (k + 1)) (i : Fin (k + 2)) : Simplex n k :=
  s.reindex (Fin.succAboveOrderEmb i).toOrderHom

theorem map_face {n m k : ℕ} (s : Simplex n (k + 1)) (σ : Map n m)
    (i : Fin (k + 2)) : (s.face i).map σ = (s.map σ).face i := rfl

/-- Factorization includes both faces and degeneracies. -/
def Factors {n k l : ℕ} (s : Simplex n k) (t : Simplex n l) : Prop :=
  ∃ α : Fin (k + 1) →o Fin (l + 1), s = t.reindex α

theorem factors_iff_vertices {n k l : ℕ} (s : Simplex n k) (t : Simplex n l)
    (strict : StrictMono t) : s.Factors t ↔ ∀ i, ∃ j, t j = s i := by
  constructor
  · rintro ⟨α, rfl⟩ i
    exact ⟨α i, rfl⟩
  · intro vertices
    choose index agrees using vertices
    have ordered : Monotone index := by
      intro i j below
      apply strict.le_iff_le.mp
      rw [agrees i, agrees j]
      exact s.monotone below
    exact ⟨⟨index, ordered⟩, OrderHom.ext _ _ (funext (fun i => (agrees i).symm))⟩

theorem factor_unique {n k l : ℕ} (t : Simplex n l) (strict : StrictMono t)
    (α β : Fin (k + 1) →o Fin (l + 1)) (same : t.reindex α = t.reindex β) : α = β := by
  apply OrderHom.ext _ _
  funext i
  exact strict.injective (congrArg (fun s : Simplex n k => s i) same)

theorem factors_map {n m k l : ℕ} (s : Simplex n k) (t : Simplex n l)
    (σ : Map n m) (factor : s.Factors t) : (s.map σ).Factors (t.map σ) := by
  obtain ⟨α, rfl⟩ := factor
  exact ⟨α, map_reindex t σ α⟩

theorem factors_reindex {n k l p : ℕ} (s : Simplex n k) (t : Simplex n l)
    (α : Fin (p + 1) →o Fin (k + 1)) (factor : s.Factors t) : (s.reindex α).Factors t := by
  obtain ⟨β, rfl⟩ := factor
  exact ⟨β.comp α, rfl⟩

theorem face_strictMono {n k : ℕ} (s : Simplex n (k + 1)) (strict : StrictMono s)
    (i : Fin (k + 2)) : StrictMono (s.face i) :=
  strict.comp (Fin.succAboveOrderEmb i).strictMono

end Simplex


namespace Simplex

def insertFace {n : ℕ} (axis : Fin (n + 1)) (bit : Bool) : Map n (n + 1) :=
  Fin.insertNth axis (.endpoint bit) Coordinate.axis

def deleteAxis {n : ℕ} (axis : Fin (n + 1)) : Map (n + 1) n :=
  fun i => .axis (axis.succAbove i)

theorem insertFace_axis {n : ℕ} (axis : Fin (n + 1)) (bit : Bool) (v : Vertex n) :
    (insertFace axis bit).eval v axis = bit := by
  simp [insertFace, Map.eval, Coordinate.eval]

theorem insertFace_deleteAxis {n : ℕ} (axis : Fin (n + 1)) (bit : Bool) :
    (insertFace axis bit).comp (deleteAxis axis) = Map.id n := by
  funext i
  simp [Map.comp, insertFace, deleteAxis, Coordinate.substitute, Map.id]

theorem deleteAxis_insertFace {n k : ℕ} (axis : Fin (n + 1)) (bit : Bool)
    (s : Simplex (n + 1) k) (onFace : ∀ i, s i axis = bit) :
    (s.map (deleteAxis axis)).map (insertFace axis bit) = s := by
  ext i j
  refine Fin.succAboveCases axis ?_ (fun a => ?_) j
  · simpa [map, insertFace, Map.eval, Coordinate.eval] using (onFace i).symm
  · simp [map, insertFace, deleteAxis, Map.eval, Coordinate.eval]

/-- Coordinate faces inherit precisely the lower-dimensional chain interface. -/
def faceEquiv {n k : ℕ} (axis : Fin (n + 1)) (bit : Bool) :
    Simplex n k ≃ {s : Simplex (n + 1) k // ∀ i, s i axis = bit} where
  toFun s := ⟨s.map (insertFace axis bit), fun i => insertFace_axis axis bit (s i)⟩
  invFun s := s.val.map (deleteAxis axis)
  left_inv s := by
    change (s.map (insertFace axis bit)).map (deleteAxis axis) = s
    rw [map_comp, insertFace_deleteAxis, map_id]
  right_inv s := Subtype.ext (deleteAxis_insertFace axis bit s.val s.property)

theorem faceEquiv_reindex {n k l : ℕ} (axis : Fin (n + 1)) (bit : Bool)
    (s : Simplex n k) (α : Fin (l + 1) →o Fin (k + 1)) :
    ((faceEquiv axis bit) (s.reindex α)).val =
      (((faceEquiv axis bit) s).val).reindex α := rfl

/-- A substitution preserving a coordinate face induces its lower-dimensional action. -/
theorem faceEquiv_map {n m k : ℕ} (s : Simplex n k)
    (sourceAxis : Fin (n + 1)) (sourceBit : Bool)
    (targetAxis : Fin (m + 1)) (targetBit : Bool) (σ : Map (n + 1) (m + 1))
    (preserves : ((insertFace sourceAxis sourceBit).comp σ) targetAxis = .endpoint targetBit) :
    (((faceEquiv sourceAxis sourceBit) s).val).map σ =
      ((faceEquiv targetAxis targetBit)
        (s.map (((insertFace sourceAxis sourceBit).comp σ).comp (deleteAxis targetAxis)))).val := by
  let t := (s.map (insertFace sourceAxis sourceBit)).map σ
  have onFace (i : Fin (k + 1)) : t i targetAxis = targetBit := by
    change (σ targetAxis).eval ((insertFace sourceAxis sourceBit).eval (s i)) = targetBit
    rw [← Coordinate.eval_substitute]
    change (((insertFace sourceAxis sourceBit).comp σ) targetAxis).eval (s i) = targetBit
    rw [preserves]
    rfl
  change (s.map (insertFace sourceAxis sourceBit)).map σ =
    (s.map (((insertFace sourceAxis sourceBit).comp σ).comp (deleteAxis targetAxis))).map
      (insertFace targetAxis targetBit)
  simpa only [t, map_comp] using
    (deleteAxis_insertFace targetAxis targetBit t onFace).symm

end Simplex

end Minerva.Affect.Geometry.Cube

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.reindex

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.map

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.map_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.map_reindex

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.map_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.map_id

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.map_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.map_comp

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.reindex_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.reindex_id

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.reindex_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.reindex_comp

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.face' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.face

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.map_face' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.map_face

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.Factors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.Factors

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.factors_iff_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.factors_iff_vertices

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.factor_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.factor_unique

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.factors_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.factors_map

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.factors_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.factors_reindex

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.face_strictMono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.face_strictMono

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.insertFace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.insertFace

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.deleteAxis' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.deleteAxis

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.insertFace_axis' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.insertFace_axis

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.insertFace_deleteAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.insertFace_deleteAxis

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.deleteAxis_insertFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.deleteAxis_insertFace

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.faceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.faceEquiv

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.faceEquiv_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.faceEquiv_reindex

/-- info: 'Minerva.Affect.Geometry.Cube.Simplex.faceEquiv_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.Simplex.faceEquiv_map
