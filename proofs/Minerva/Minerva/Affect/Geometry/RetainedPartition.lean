import Minerva.Affect.Geometry.PersistentObservation

/-!
Finite retained tags induce Boolean masks through the canonical invariant
readout interface. Full evidence is recovered from the tag-fixed parts by
selecting the actual tag. Faithfulness of all syntactic masks additionally
requires every tag to be realized with a nonbottom value.
-/

namespace Minerva.Affect.Geometry.RetainedPartition

open CategoryTheory MinervaOrder.FutureEvidence
open Contextual

universe u
variable {C : Type u} [Category.{u} C] {Γ Δ : C ⥤ Type u} {n : ℕ}

abbrev Readout (Γ : C ⥤ Type u) (n : ℕ) :=
  Γ ⟶ (Functor.const C).obj (ULift.{u} (Fin n))

def ofEvaluation (evaluate : ∀ c, Γ.obj c → Fin n)
    (stable : ∀ {c d} (f : c ⟶ d) x, evaluate d (Γ.map f x) = evaluate c x) :
    Readout Γ n where
  app c := ↾fun x => ⟨evaluate c x⟩
  naturality c d f := by
    ext x
    change ULift.up (evaluate d (Γ.map f x)) = ULift.up (evaluate c x)
    rw [stable f x]

def tag (o : Readout Γ n) (c : Γ.Elements) : Fin n := (o.app c.1 c.2).down

theorem tag_map (o : Readout Γ n) {c d : Γ.Elements} (f : c ⟶ d) :
    tag o d = tag o c := by
  have same := congrArg ULift.down (o.naturality_apply f.val c.2)
  change (o.app d.1 (Γ.map f.val c.2)).down = (o.app c.1 c.2).down at same
  rw [f.property] at same
  exact same

/-- A finite mask is an admitted Boolean observation, with the same exact invariant. -/
def mask (o : Readout Γ n) (keep : Fin n → Bool) : PersistentObservation.Observation Γ :=
  PersistentObservation.ofEvaluation (fun c x => keep ((o.app c x).down)) (by
    intro c d f x
    exact congrArg (fun label => keep label.down) (o.naturality_apply f x))

def phase (o : Readout Γ n) (keep : Fin n → Bool) : Phase Γ :=
  PersistentObservation.phase (mask o keep) true

def cell (o : Readout Γ n) (label : Fin n) : Phase Γ :=
  phase o (fun k => decide (k = label))

theorem mask_value (o : Readout Γ n) (keep : Fin n → Bool) (c : Γ.Elements) :
    PersistentObservation.value (mask o keep) c = keep (tag o c) := rfl

theorem cell_holds (o : Readout Γ n) (label : Fin n) (c : Γ.Elements) :
    (cell o label).holds c ↔ tag o c = label := by
  change decide (tag o c = label) = true ↔ _
  exact decide_eq_true_iff

theorem cell_cover (o : Readout Γ n) (c : Γ.Elements) :
    ∃ label : Fin n, (cell o label).holds c :=
  ⟨tag o c, (cell_holds o (tag o c) c).mpr rfl⟩

theorem cell_disjoint (o : Readout Γ n) {a b : Fin n} (distinct : a ≠ b) :
    (cell o a).inter (cell o b) = Tope.bot Γ.Elements := by
  apply Tope.ext
  intro c
  change ((cell o a).holds c ∧ (cell o b).holds c) ↔ False
  rw [cell_holds, cell_holds]
  exact ⟨fun h => distinct (h.1.symm.trans h.2), False.elim⟩

/-- Grouped masks reuse the existing complementary full-algebra gluing equivalence. -/
noncomputable def groupedEquiv (o : Readout Γ n) (keep : Fin n → Bool)
    (X : Algebra Γ.Elements) (c : Γ.Elements) : X.A.obj c ≃
      (((PersistentObservation.phase (mask o keep) false).determined X).carrier.obj c ×
        ((phase o keep).determined X).carrier.obj c) :=
  PersistentObservation.partitionEquiv (mask o keep) X c

def substitute (σ : Δ ⟶ Γ) (o : Readout Γ n) : Readout Δ n := σ ≫ o

theorem mask_substitute (σ : Δ ⟶ Γ) (o : Readout Γ n) (keep : Fin n → Bool) :
    mask (substitute σ o) keep = PersistentObservation.substitute σ (mask o keep) := rfl

theorem cell_substitute (σ : Δ ⟶ Γ) (o : Readout Γ n) (label : Fin n) :
    cell (substitute σ o) label = reindex σ (cell o label) :=
  PersistentObservation.phase_substitute σ (mask o (fun k => decide (k = label))) true

theorem mask_cut (o : Readout Γ n) (keep : Fin n → Bool)
    (X : Algebra Γ.Elements) (c : Γ.Elements) (x : X.A.obj c) :
    ((phase o keep).cutHom X).f.app c x =
      if keep (tag o c) = true then x else Algebra.bottom X c :=
  PersistentObservation.cut_eq (mask o keep) true X c x

theorem cell_cut (o : Readout Γ n) (label : Fin n)
    (X : Algebra Γ.Elements) (c : Γ.Elements) (x : X.A.obj c) :
    ((cell o label).cutHom X).f.app c x =
      if tag o c = label then x else Algebra.bottom X c := by
  change ((phase o (fun k => decide (k = label))).cutHom X).f.app c x = _
  rw [mask_cut]
  simp only [decide_eq_true_eq]

/-- Every inactive fixed part is bottom; no chosen join structure is needed. -/
theorem inactive_bottom (o : Readout Γ n) (X : Algebra Γ.Elements) {c : Γ.Elements}
    {label : Fin n} (inactive : tag o c ≠ label)
    (x : ((cell o label).determined X).carrier.obj c) :
    x.1 = Algebra.bottom X c := by
  have fixed := x.2
  change ((cell o label).cutHom X).f.app c x.1 = x.1 at fixed
  rw [cell_cut, if_neg inactive] at fixed
  exact fixed.symm

/-- The dependent family retains complete evidence; reconstruction selects its actual tag. -/
noncomputable def partitionEquiv (o : Readout Γ n) (X : Algebra Γ.Elements)
    (c : Γ.Elements) : X.A.obj c ≃ (∀ label : Fin n,
      ((cell o label).determined X).carrier.obj c) where
  toFun x label := ⟨_, Cut.idem X _ x⟩
  invFun parts := (parts (tag o c)).1
  left_inv x := by
    change ((cell o (tag o c)).cutHom X).f.app c x = x
    rw [cell_cut, if_pos rfl]
  right_inv parts := by
    funext label
    apply Subtype.ext
    change ((cell o label).cutHom X).f.app c (parts (tag o c)).1 = (parts label).1
    rw [cell_cut]
    by_cases same : tag o c = label
    · rw [if_pos same, same]
    · rw [if_neg same]
      exact (inactive_bottom o X same (parts label)).symm

/-- Equal masks on the realized image have equal operators on every algebra. -/
theorem mask_same_on_image (o : Readout Γ n) (left right : Fin n → Bool)
    (same : ∀ c, left (tag o c) = right (tag o c)) (X : Algebra Γ.Elements) :
    (phase o left).cutHom X = (phase o right).cutHom X := by
  apply Monad.Algebra.Hom.ext
  ext c x
  change ((phase o left).cutHom X).f.app c x = ((phase o right).cutHom X).f.app c x
  rw [mask_cut, mask_cut, same c]

/-- Every syntactic tag needs an actual nonbottom realization to distinguish masks. -/
theorem mask_operator_injective (o : Readout Γ n) (X : Algebra Γ.Elements)
    (realized : ∀ label : Fin n, ∃ c : Γ.Elements, ∃ x : X.A.obj c,
      tag o c = label ∧ x ≠ Algebra.bottom X c) :
    Function.Injective (fun keep : Fin n → Bool => (phase o keep).cutHom X) := by
  intro left right equal
  funext label
  obtain ⟨c, x, atLabel, nonbottom⟩ := realized label
  have same := congrArg (fun h : X ⟶ X => h.f.app c x) equal
  rw [mask_cut, mask_cut, atLabel] at same
  cases hl : left label <;> cases hr : right label <;> simp_all

/-- Mask operators are faithful exactly when every label has a nonbottom realization. -/
theorem mask_operator_injective_iff (o : Readout Γ n) (X : Algebra Γ.Elements) :
    Function.Injective (fun keep : Fin n → Bool => (phase o keep).cutHom X) ↔
      ∀ label : Fin n, ∃ c : Γ.Elements, ∃ x : X.A.obj c,
        tag o c = label ∧ x ≠ Algebra.bottom X c := by
  classical
  constructor
  · intro injective label
    by_contra absent
    have collapsed (c : Γ.Elements) (same : tag o c = label) (x : X.A.obj c) :
        x = Algebra.bottom X c := by
      by_contra nonbottom
      exact absent ⟨c, x, same, nonbottom⟩
    have equal : (phase o (fun _ => false)).cutHom X =
        (phase o (fun k => decide (k = label))).cutHom X := by
      apply Monad.Algebra.Hom.ext
      ext c x
      change ((phase o (fun _ => false)).cutHom X).f.app c x =
        ((phase o (fun k => decide (k = label))).cutHom X).f.app c x
      rw [mask_cut, mask_cut]
      simp only [Bool.false_eq_true, if_false, decide_eq_true_eq]
      by_cases same : tag o c = label
      · rw [if_pos same, collapsed c same x]
      · rw [if_neg same]
    have impossible := congrFun (injective equal) label
    simp at impossible
  · exact mask_operator_injective o X

end Minerva.Affect.Geometry.RetainedPartition

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Readout

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.ofEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.ofEvaluation

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.tag

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.tag_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.tag_map

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.mask

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.phase

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.cell

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.mask_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.mask_value

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.cell_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.cell_holds

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.cell_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.cell_cover

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.cell_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.cell_disjoint

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.groupedEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.groupedEquiv

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.substitute

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.mask_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.mask_substitute

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.cell_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.cell_substitute

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.mask_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.mask_cut

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.cell_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.cell_cut

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.inactive_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.inactive_bottom

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.partitionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.partitionEquiv

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.mask_same_on_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.mask_same_on_image

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.mask_operator_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.mask_operator_injective

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.mask_operator_injective_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.mask_operator_injective_iff
