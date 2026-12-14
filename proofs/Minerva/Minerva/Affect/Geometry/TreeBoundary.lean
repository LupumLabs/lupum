import Minerva.Affect.Geometry.FiniteBoundary
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
Tree relations extend every local row to a joint witness. An assembler must
separately establish global validity and commute with the boundary observations.
-/

namespace Minerva.Affect.Geometry

universe u v

variable {I : Type u} {W : I → Type v} {G : SimpleGraph I}

/-- Both directions cover every local row; cyclic compatibility is not assumed. -/
structure TreeRelations (G : SimpleGraph I) (W : I → Type v) where
  relates : ∀ i j, W i → W j → Prop
  symm : ∀ {i j}, G.Adj i j → ∀ {x y}, relates i j x y → relates j i y x
  total : ∀ {i j}, G.Adj i j → ∀ x : W i, ∃ y : W j, relates i j x y

namespace TreeRelations

variable (R : TreeRelations G W)

abbrev Joint := {w : ∀ i, W i // ∀ i j, G.Adj i j → R.relates i j (w i) (w j)}

private noncomputable def step {i j : I} (h : G.Adj i j) (x : W i) : W j :=
  Classical.choose (R.total h x)

private theorem step_relates {i j : I} (h : G.Adj i j) (x : W i) :
    R.relates i j x (R.step h x) := Classical.choose_spec (R.total h x)

private noncomputable def along (R : TreeRelations G W) {i j : I}
    (p : G.Walk i j) : W i → W j :=
  match p with
  | .nil => id
  | .cons h tail => along R tail ∘ R.step h

private theorem along_concat {i j k : I} (p : G.Walk i j) (h : G.Adj j k) (x : W i) :
    R.along (p.concat h) x = R.step h (R.along p x) := by
  induction p with
  | nil => rfl
  | cons edge p ih => exact ih h (R.step edge x)

/-- Root paths select a simultaneous extension; no natural selection across worlds is claimed. -/
theorem evaluation_surjective (tree : G.IsTree) (root : I) :
    Function.Surjective (fun w : R.Joint => w.val root) := by
  classical
  intro x
  let path (i : I) := (tree.existsUnique_path root i).choose
  have isPath (i : I) : (path i).IsPath := (tree.existsUnique_path root i).choose_spec.1
  have at_root : path root = .nil :=
    ((tree.existsUnique_path root root).choose_spec.2 .nil (by simp)).symm
  let w (i : I) := R.along (path i) x
  have compatible : ∀ i j, G.Adj i j → R.relates i j (w i) (w j) := by
    intro i j edge
    by_cases member : i ∈ (path j).support
    · have eq := tree.isAcyclic.path_concat (isPath i) (isPath j) edge member
      change R.relates i j (R.along (path i) x) (R.along (path j) x)
      rw [eq, R.along_concat]
      exact R.step_relates edge _
    · have member' := tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (isPath i) (isPath j) edge member
      have eq := tree.isAcyclic.path_concat (isPath j) (isPath i) edge.symm member'
      change R.relates i j (R.along (path i) x) (R.along (path j) x)
      rw [eq, R.along_concat]
      exact R.symm edge.symm (R.step_relates edge.symm _)
  refine ⟨⟨w, compatible⟩, ?_⟩
  change R.along (path root) x = x
  rw [at_root]
  rfl

/-- Finite local rows give finite exact images once a valid assembler is supplied. -/
noncomputable def filling [Fintype I] [∀ i, Fintype (W i)]
    {U : Type*} {V : I → Type*} [DecidableEq U] [∀ i, DecidableEq (V i)]
    (tree : G.IsTree) (observe : ∀ i, W i → V i)
    (restrict : ∀ i, U → V i) (assemble : R.Joint → U)
    (commutes : ∀ i w, restrict i (assemble w) = observe i (w.val i)) :
    FiniteBoundary.Filling restrict (fun i => Finset.univ.image (observe i)) := by
  classical
  exact ⟨Finset.univ.image assemble, fun i => by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, ⟨w, rfl⟩, rfl⟩
      exact ⟨w.val i, (commutes i w).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨w, hw⟩ := R.evaluation_surjective tree i x
      exact ⟨assemble w, ⟨w, rfl⟩, (commutes i w).trans (congrArg (observe i) hw)⟩⟩

/-- The full relation may be as large as the product of all local row counts. -/
theorem filling_card_le [Fintype I] [∀ i, Fintype (W i)]
    {U : Type*} {V : I → Type*} [DecidableEq U] [∀ i, DecidableEq (V i)]
    (tree : G.IsTree) (observe : ∀ i, W i → V i)
    (restrict : ∀ i, U → V i) (assemble : R.Joint → U)
    (commutes : ∀ i w, restrict i (assemble w) = observe i (w.val i)) :
    (R.filling tree observe restrict assemble commutes).witnesses.card ≤
      ∏ i, Fintype.card (W i) := by
  classical
  calc
    _ ≤ Fintype.card R.Joint := Finset.card_image_le.trans_eq (Finset.card_univ)
    _ ≤ Fintype.card (∀ i, W i) := Fintype.card_subtype_le _
    _ = _ := Fintype.card_pi

/-- Extra global invariants must hold for every assembled tuple. -/
theorem filling_valid [Fintype I] [∀ i, Fintype (W i)]
    {U : Type*} {V : I → Type*} [DecidableEq U] [∀ i, DecidableEq (V i)]
    (tree : G.IsTree) (observe : ∀ i, W i → V i)
    (restrict : ∀ i, U → V i) (assemble : R.Joint → U)
    (commutes : ∀ i w, restrict i (assemble w) = observe i (w.val i))
    (Valid : U → Prop) (valid : ∀ w, Valid (assemble w)) :
    ∀ u ∈ (R.filling tree observe restrict assemble commutes).witnesses, Valid u := by
  classical
  intro u member
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp member
  exact valid w

end TreeRelations

end Minerva.Affect.Geometry

/-- info: 'Minerva.Affect.Geometry.TreeRelations' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeRelations

/-- info: 'Minerva.Affect.Geometry.TreeRelations.Joint' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeRelations.Joint

/-- info: 'Minerva.Affect.Geometry.TreeRelations.evaluation_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeRelations.evaluation_surjective

/-- info: 'Minerva.Affect.Geometry.TreeRelations.filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeRelations.filling

/-- info: 'Minerva.Affect.Geometry.TreeRelations.filling_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeRelations.filling_card_le

/-- info: 'Minerva.Affect.Geometry.TreeRelations.filling_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.TreeRelations.filling_valid
