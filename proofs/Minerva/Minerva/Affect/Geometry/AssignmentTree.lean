import Minerva.Affect.Geometry.TreeBoundary
import Minerva.Affect.Geometry.BoundaryReconstruction

/-! Running intersection supplies an actual assembler for local variable assignments. -/

namespace Minerva.Affect.Geometry

universe u v w

variable {I : Type u} {X : Type v} {A : X → Type w} {G : SimpleGraph I}

/-- Every variable occurs, and the bags containing it stay connected. -/
structure AssignmentCover (G : SimpleGraph I) (A : X → Type w) where
  bag : I → Set X
  covers : ∀ x, ∃ i, x ∈ bag i
  running : ∀ x, (G.induce {i | x ∈ bag i}).Preconnected

namespace AssignmentCover

variable (B : AssignmentCover G A)

def Row (i : I) := (x : B.bag i) → A x.val

def restrict (i : I) (a : ∀ x, A x) : B.Row i := fun x => a x.val

/-- Separator agreement retains the full row at either end of the edge. -/
def Agrees {i j : I} (a : B.Row i) (b : B.Row j) : Prop :=
  ∀ x (hi : x ∈ B.bag i) (hj : x ∈ B.bag j), a ⟨x, hi⟩ = b ⟨x, hj⟩

variable (rows : ∀ i, Finset (B.Row i))

def overlapLeft (i j : I) (a : B.Row i) : (x : ↥(B.bag i ∩ B.bag j)) → A x.val :=
  fun x => a ⟨x.val, x.property.1⟩

def overlapRight (i j : I) (b : B.Row j) : (x : ↥(B.bag i ∩ B.bag j)) → A x.val :=
  fun x => b ⟨x.val, x.property.2⟩

/-- Adjacent bags prescribe exactly the same separator assignments. -/
def Matching : Prop := ∀ i j, G.Adj i j →
  Set.range (fun a : rows i => B.overlapLeft i j a.val) =
    Set.range (fun b : rows j => B.overlapRight i j b.val)

theorem Matching.extend (matching : B.Matching rows) {i j : I} (edge : G.Adj i j)
    (a : B.Row i) (member : a ∈ rows i) : ∃ b ∈ rows j, B.Agrees a b := by
  have present : B.overlapLeft i j a ∈
      Set.range (fun a : rows i => B.overlapLeft i j a.val) := ⟨⟨a, member⟩, rfl⟩
  rw [matching i j edge] at present
  obtain ⟨b, same⟩ := present
  refine ⟨b.val, b.property, fun x hi hj => ?_⟩
  exact (congrFun same ⟨x, hi, hj⟩).symm

def relations
    (extend : ∀ {i j}, G.Adj i j → ∀ a ∈ rows i, ∃ b ∈ rows j, B.Agrees a b) :
    TreeRelations G (fun i => ↥(rows i)) where
  relates _ _ a b := B.Agrees a.val b.val
  symm := by
    intro i j _ a b same x hi hj
    exact (same x hj hi).symm
  total edge a := by
    obtain ⟨b, hb, same⟩ := extend edge a.val a.property
    exact ⟨⟨b, hb⟩, same⟩

variable {rows}
variable {extend : ∀ {i j}, G.Adj i j → ∀ a ∈ rows i, ∃ b ∈ rows j, B.Agrees a b}

theorem joint_agrees (s : (B.relations rows extend).Joint) {i j : I}
    (x : X) (hi : x ∈ B.bag i) (hj : x ∈ B.bag j) :
    (s.val i).val ⟨x, hi⟩ = (s.val j).val ⟨x, hj⟩ := by
  obtain ⟨p⟩ := B.running x ⟨i, hi⟩ ⟨j, hj⟩
  have along {v z : {i | x ∈ B.bag i}} (p : (G.induce {i | x ∈ B.bag i}).Walk v z) :
      (s.val v.val).val ⟨x, v.property⟩ = (s.val z.val).val ⟨x, z.property⟩ := by
    induction p with
    | nil => rfl
    | @cons v z t edge tail ih =>
      exact (s.property v.val z.val edge x v.property z.property).trans ih
  exact along p

/-- The chosen bag is immaterial by running intersection and separator agreement. -/
noncomputable def assemble (s : (B.relations rows extend).Joint) : ∀ x, A x :=
  fun x => (s.val (B.covers x).choose).val ⟨x, (B.covers x).choose_spec⟩

theorem restrict_assemble (s : (B.relations rows extend).Joint) (i : I) :
    B.restrict i (B.assemble s) = (s.val i).val := by
  funext x
  exact B.joint_agrees s x.val (B.covers x.val).choose_spec x.property

/-- Global validity is exactly the conjunction of the supplied bag constraints. -/
theorem assemble_valid (s : (B.relations rows extend).Joint) (i : I) :
    B.restrict i (B.assemble s) ∈ rows i := by
  rw [B.restrict_assemble]
  exact (s.val i).property

variable [Fintype I] [DecidableEq (∀ x, A x)] [∀ i, DecidableEq (B.Row i)]

noncomputable def filling (tree : G.IsTree)
    (extend : ∀ {i j}, G.Adj i j → ∀ a ∈ rows i, ∃ b ∈ rows j, B.Agrees a b) :
    FiniteBoundary.Filling B.restrict rows := by
  classical
  let F := (B.relations rows extend).filling tree (fun _ r => r.val) B.restrict
    B.assemble (fun i s => B.restrict_assemble s i)
  refine ⟨F.witnesses, fun i => (F.exact_images i).trans ?_⟩
  ext row
  simp

/-- The constructor retains every valid assignment, not just enough rows to cover each bag. -/
theorem mem_filling_iff (tree : G.IsTree)
    (extend : ∀ {i j}, G.Adj i j → ∀ a ∈ rows i, ∃ b ∈ rows j, B.Agrees a b)
    (a : ∀ x, A x) :
    a ∈ (B.filling tree extend).witnesses ↔ ∀ i, B.restrict i a ∈ rows i := by
  classical
  change a ∈ Finset.univ.image (B.assemble (extend := extend)) ↔ _
  constructor
  · intro member
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp member
    exact B.assemble_valid s
  · intro valid
    let s : (B.relations rows extend).Joint :=
      ⟨fun i => ⟨B.restrict i a, valid i⟩, fun _ _ _ _ _ _ => rfl⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩

theorem filling_lossless (tree : G.IsTree)
    (extend : ∀ {i j}, G.Adj i j → ∀ a ∈ rows i, ∃ b ∈ rows j, B.Agrees a b) :
    FiniteBoundary.Lossless B.restrict (B.filling tree extend).witnesses := by
  intro a compatible
  apply (B.mem_filling_iff tree extend a).mpr
  intro i
  simpa only [(B.filling tree extend).exact_images i] using compatible i

noncomputable def fillingOfMatching (tree : G.IsTree) (matching : B.Matching rows) :
    FiniteBoundary.Filling B.restrict rows :=
  B.filling tree (fun edge a member => Matching.extend B rows matching edge a member)

end AssignmentCover

end Minerva.Affect.Geometry

/-- info: 'Minerva.Affect.Geometry.AssignmentCover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.Row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.Row

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.restrict

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.Agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.Agrees

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.overlapLeft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.overlapLeft

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.overlapRight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.overlapRight

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.Matching' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.Matching

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.Matching.extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.Matching.extend

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.relations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.relations

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.joint_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.joint_agrees

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.assemble

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.restrict_assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.restrict_assemble

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.assemble_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.assemble_valid

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.filling

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.mem_filling_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.mem_filling_iff

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.filling_lossless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.filling_lossless

/-- info: 'Minerva.Affect.Geometry.AssignmentCover.fillingOfMatching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.AssignmentCover.fillingOfMatching
