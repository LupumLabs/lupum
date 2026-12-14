import Minerva.Affect.Geometry.Cube
import Minerva.Affect.Geometry.BoundaryErasure
import Mathlib.Tactic.FinCases

/-!
The five-face Boolean boundary used by Affectus has matching edge images but
no joint labeling. This is a semantic counterexample, not an extraction of
the Rust regression or a claim about all algebras of the profile monad.
-/

namespace Minerva.Affect.Geometry.Cube.OpenBox

open FiniteBoundary

abbrev Square := Vertex 2 → Bool
abbrev Labeling := Vertex 3 → Bool

/-- Bottom, x = 0, y = 1, x = 1, y = 0; the missing face is z = 1. -/
def inclusion : Fin 5 → Map 2 3 :=
  ![![.axis 0, .axis 1, .endpoint false],
    ![.endpoint false, .axis 0, .axis 1],
    ![.axis 0, .endpoint true, .axis 1],
    ![.endpoint true, .axis 0, .axis 1],
    ![.axis 0, .endpoint false, .axis 1]]

def restrict (f : Fin 5) (u : Labeling) : Square := u ∘ (inclusion f).eval

theorem inclusion_eval (f : Fin 5) (v : Vertex 2) :
    (inclusion f).eval v =
      ![![v 0, v 1, false], ![false, v 0, v 1], ![v 0, true, v 1],
        ![true, v 0, v 1], ![v 0, false, v 1]] f := by
  fin_cases f <;> funext i <;> fin_cases i <;> rfl

def allowed (f : Fin 5) : Finset Square := Finset.univ.filter fun s =>
  if f = 0 then True else
  if f = 4 then s ![false, true] ≠ s ![true, true]
  else s ![false, true] = s ![true, true]

theorem bottom_unrestricted : allowed 0 = Finset.univ := by simp [allowed]

def edge (axis : Fin 2) (side : Bool) : Map 1 2 :=
  if axis = 0 then ![.endpoint side, .axis 0] else ![.axis 0, .endpoint side]

/-- Each entry names two incident faces and their local edge inclusions. -/
def shared : Fin 8 → (Fin 5 × Fin 2 × Bool) × (Fin 5 × Fin 2 × Bool) :=
  ![((0, 0, false), (1, 1, false)),
    ((0, 1, true),  (2, 1, false)),
    ((0, 0, true),  (3, 1, false)),
    ((0, 1, false), (4, 1, false)),
    ((1, 0, true),  (2, 0, false)),
    ((2, 0, true),  (3, 0, true)),
    ((3, 0, false), (4, 0, true)),
    ((4, 0, false), (1, 0, false))]

theorem shared_edge_commutes (i : Fin 8) :
    (edge (shared i).1.2.1 (shared i).1.2.2).comp (inclusion (shared i).1.1) =
      (edge (shared i).2.2.1 (shared i).2.2.2).comp (inclusion (shared i).2.1) := by
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

def normal : Fin 5 → Fin 3 := ![2, 0, 1, 0, 1]

def side : Fin 5 → Bool := ![false, false, true, true, false]

theorem inclusion_normal (f : Fin 5) (v : Vertex 2) :
    (inclusion f).eval v (normal f) = side f := by fin_cases f <;> rfl

theorem shared_injective : Function.Injective shared := by
  unfold Function.Injective
  decide

theorem shared_embeddings_injective : Function.Injective (fun i : Fin 8 =>
    (edge (shared i).1.2.1 (shared i).1.2.2).comp (inclusion (shared i).1.1)) := by
  unfold Function.Injective
  decide

theorem opposite_disjoint (f g : Fin 5) (distinct : f ≠ g) (same : normal f = normal g)
    (u v : Vertex 2) : (inclusion f).eval u ≠ (inclusion g).eval v := by
  have different : side f ≠ side g := by revert f g; decide
  intro equal
  apply different
  calc
    side f = (inclusion f).eval u (normal f) := (inclusion_normal f u).symm
    _ = (inclusion g).eval v (normal g) := by rw [equal, same]
    _ = side g := inclusion_normal g v

/-- All pairs with different normal axes occur in the incidence table. -/
theorem shared_complete (f g : Fin 5)
    (different : normal f ≠ normal g) :
    ∃ i, ((shared i).1.1 = f ∧ (shared i).2.1 = g) ∨
      ((shared i).1.1 = g ∧ (shared i).2.1 = f) := by
  revert f g
  decide

theorem edge_eval (axis : Fin 2) (side : Bool) (v : Vertex 1) :
    (edge axis side).eval v = if axis = 0 then ![side, v 0] else ![v 0, side] := by
  fin_cases axis <;> funext i <;> fin_cases i <;> rfl

/-- Extend an observed edge, choosing the other top endpoint to meet the face relation. -/
def extendEdge (f : Fin 5) (axis : Fin 2) (side : Bool) (t : Vertex 1 → Bool) : Square :=
  fun v => if axis = 0 then
    if v 0 = side then t ![v 1]
    else if v 1 then if f = 4 then !(t ![true]) else t ![true] else false
  else if v 1 = side then t ![v 0]
  else if f = 4 then v 0 else false

theorem extendEdge_allowed (f : Fin 5) (axis : Fin 2) (side : Bool) (t : Vertex 1 → Bool)
    (h : f = 0 ∨ axis = 0 ∨ side = false) : extendEdge f axis side t ∈ allowed f := by
  fin_cases f <;> fin_cases axis <;> cases side <;>
    simp_all [allowed, extendEdge]

theorem extendEdge_restrict (f : Fin 5) (axis : Fin 2) (side : Bool) (t : Vertex 1 → Bool) :
    extendEdge f axis side t ∘ (edge axis side).eval = t := by
  funext v
  have hv : ![v 0] = v := by funext i; fin_cases i; rfl
  change extendEdge f axis side t ((edge axis side).eval v) = t v
  rw [edge_eval]
  fin_cases axis <;> cases side <;> simp [extendEdge, hv]

theorem edge_image_univ (f : Fin 5) (axis : Fin 2) (side : Bool)
    (h : f = 0 ∨ axis = 0 ∨ side = false) :
    (allowed f).image (fun s => s ∘ (edge axis side).eval) = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro t
  exact Finset.mem_image.mpr
    ⟨extendEdge f axis side t, extendEdge_allowed f axis side t h,
      extendEdge_restrict f axis side t⟩

theorem matching_edges (i : Fin 8) :
    (allowed (shared i).1.1).image
        (fun s => s ∘ (edge (shared i).1.2.1 (shared i).1.2.2).eval) =
      (allowed (shared i).2.1).image
        (fun s => s ∘ (edge (shared i).2.2.1 (shared i).2.2.2).eval) := by
  rw [edge_image_univ, edge_image_univ]
  all_goals fin_cases i <;> decide

/-- Matching persists under every further coordinate restriction, including vertices. -/
theorem matching_subedges {n : ℕ} (i : Fin 8) (σ : Map n 1) :
    (allowed (shared i).1.1).image
        (fun s => s ∘ (σ.comp (edge (shared i).1.2.1 (shared i).1.2.2)).eval) =
      (allowed (shared i).2.1).image
        (fun s => s ∘ (σ.comp (edge (shared i).2.2.1 (shared i).2.2.2)).eval) := by
  have h := congrArg (fun X : Finset (Vertex 1 → Bool) =>
    X.image (fun t => t ∘ σ.eval)) (matching_edges i)
  simpa only [Finset.image_image, Function.comp_def, Map.eval_comp] using h

/-- Matching edge marginals carry no global realization witness. -/
def Matching (faces : Fin 5 → Finset Square) : Prop := ∀ i : Fin 8,
  (faces (shared i).1.1).image
      (fun s => s ∘ (edge (shared i).1.2.1 (shared i).1.2.2).eval) =
    (faces (shared i).2.1).image
      (fun s => s ∘ (edge (shared i).2.2.1 (shared i).2.2.2).eval)

theorem matching : Matching allowed := matching_edges

theorem fills_matching {faces : Fin 5 → Finset Square} {X : Finset Labeling}
    (h : Fills restrict faces X) : Matching faces := by
  intro i
  rw [← h _, ← h _, Finset.image_image, Finset.image_image]
  congr 1
  funext u v
  change u ((inclusion (shared i).1.1).eval
      ((edge (shared i).1.2.1 (shared i).1.2.2).eval v)) =
    u ((inclusion (shared i).2.1).eval
      ((edge (shared i).2.2.1 (shared i).2.2.2).eval v))
  rw [← Map.eval_comp, ← Map.eval_comp, shared_edge_commutes]

theorem covers_vertices (v : Vertex 3) : ∃ f w, (inclusion f).eval w = v := by
  by_cases h : v 0 = false
  · refine ⟨1, ![v 1, v 2], ?_⟩
    rw [inclusion_eval]
    funext i
    fin_cases i
    · exact h.symm
    · rfl
    · rfl
  · have ht : v 0 = true := Bool.eq_true_of_not_eq_false h
    refine ⟨3, ![v 1, v 2], ?_⟩
    rw [inclusion_eval]
    funext i
    fin_cases i
    · exact ht.symm
    · rfl
    · rfl

theorem no_joint_labeling (u : Labeling) : ¬ ∀ f, restrict f u ∈ allowed f := by
  intro h
  have hx0 := h 1
  have hy1 := h 2
  have hx1 := h 3
  have hy0 := h 4
  simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hy1 hx1 hy0
  simp [restrict, inclusion_eval] at hx0 hy1 hx1 hy0
  exact hy0 (hx0.trans (hy1.trans hx1.symm))

theorem joint_empty : joint restrict allowed = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact no_joint_labeling u ((mem_joint _ _ _).mp hu)

theorem no_filler : ¬ ∃ X, Fills restrict allowed X := by
  intro h
  have bottom := ((exists_filler_iff restrict allowed).mp h) 0
  rw [joint_empty, Finset.image_empty, bottom_unrestricted] at bottom
  have : (fun _ : Vertex 2 => false) ∈ (∅ : Finset Square) := by
    rw [bottom]
    exact Finset.mem_univ _
  exact Finset.notMem_empty _ this

theorem restrict_surjective (f : Fin 5) : Function.Surjective (restrict f) := by
  intro s
  refine ⟨fun v => s (![![v 0, v 1], ![v 1, v 2], ![v 0, v 2],
    ![v 1, v 2], ![v 0, v 2]] f), ?_⟩
  funext v
  simp only [restrict, Function.comp_apply, inclusion_eval]
  congr 1
  fin_cases f <;> funext j <;> fin_cases j <;> rfl

theorem allowed_nonempty (f : Fin 5) : (allowed f).Nonempty :=
  ⟨extendEdge f 0 false (fun _ => false),
    extendEdge_allowed f 0 false (fun _ => false) (Or.inr (Or.inl rfl))⟩

theorem erased_allowed (f : Fin 5) : (allowed f).image (fun _ => ()) = {()} := by
  ext u
  constructor
  · intro _
    exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
  · intro _
    obtain ⟨s, hs⟩ := allowed_nonempty f
    exact Finset.mem_image.mpr ⟨s, hs, Subsingleton.elim _ _⟩

/-- All observation squares lift although erasure hides the incompatible side constraints. -/
theorem erasure_lifting : ObservationLifting restrict (fun _ (_ : Unit) => ())
    (fun _ => ()) (fun _ _ => ()) where
  commutes _ _ := rfl
  lifts f s _ _ := by
    obtain ⟨u, hu⟩ := restrict_surjective f s
    exact ⟨u, Subsingleton.elim _ _, hu⟩

theorem erasure_surjective : Function.Surjective (fun (_ : Labeling) => ()) :=
  fun _ => ⟨fun _ => false, Subsingleton.elim _ _⟩

theorem erased_fills : Fills (fun (_ : Fin 5) (_ : Unit) => ())
    (fun f => (allowed f).image (fun _ => ())) {()} := by
  intro f
  change Finset.image (fun (_ : Unit) => ()) {()} = (allowed f).image (fun _ => ())
  rw [erased_allowed]
  rfl

/-- The missing hypothesis is saturation, even with surjectivity and local lifting. -/
theorem not_saturated : ¬ Saturated (fun (_ : Fin 5) (_ : Square) => ()) allowed := by
  intro saturated
  exact no_filler ⟨liftWitnesses (fun (_ : Labeling) => ()) {()},
    erased_fills.lift erasure_lifting saturated⟩

end Minerva.Affect.Geometry.Cube.OpenBox

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.Square' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.Square

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.Labeling' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.Labeling

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.inclusion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.inclusion

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.restrict' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.restrict

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.inclusion_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.inclusion_eval

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.allowed

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.bottom_unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.bottom_unrestricted

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.edge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.edge

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.shared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.shared

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.shared_edge_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.shared_edge_commutes

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.normal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.normal

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.side' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.side

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.inclusion_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.inclusion_normal

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.shared_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.shared_injective

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.opposite_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.opposite_disjoint

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.shared_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.shared_complete

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.edge_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.edge_eval

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.extendEdge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.extendEdge

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.extendEdge_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.extendEdge_allowed

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.extendEdge_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.extendEdge_restrict

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.edge_image_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.edge_image_univ

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.matching_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.matching_edges

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.matching_subedges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.matching_subedges

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.Matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.Matching

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.matching

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.fills_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.fills_matching

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.covers_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.covers_vertices

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.no_joint_labeling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.no_joint_labeling

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.joint_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.joint_empty

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.no_filler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.no_filler

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.shared_embeddings_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.shared_embeddings_injective

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.restrict_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.restrict_surjective

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.allowed_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.allowed_nonempty

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.erased_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.erased_allowed

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.erasure_lifting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.erasure_lifting

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.erasure_surjective' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.erasure_surjective

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.erased_fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.erased_fills

/-- info: 'Minerva.Affect.Geometry.Cube.OpenBox.not_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.OpenBox.not_saturated
