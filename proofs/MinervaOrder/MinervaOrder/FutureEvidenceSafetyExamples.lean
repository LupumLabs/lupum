import MinervaOrder.FutureEvidenceTransportObstruction
import MinervaOrder.FutureEvidenceSeeds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-!
# The finite diagram has exact pullbacks on every native input

The identity predicate intentionally also admits the support {0, 1}. Both
predicates have the same required pullbacks. The control with a fresh delay
separates an inhabited current predicate from the full safety condition.
-/

namespace MinervaOrder.FutureEvidence.Safety.Examples

open CategoryTheory

def original (s : Finset (Fin 3)) : Prop :=
  s = {0} ∨ s = {1} ∨ s = {0, 1, 2}

def left : Bool → Finset (Fin 3) := fun i => if i then {1} else {0, 2}
def right : Bool → Finset (Fin 3) := fun i => if i then {0} else {1, 2}
def collapse : Bool → Finset Unit := fun i => if i then {()} else ∅

def first (a : Fin 3) : Bool := a == 1
def second (a : Fin 3) : Bool := a != 0

def identityPredicate (s : Finset (Fin 3)) : Prop :=
  s.Nonempty ∧ s.image first = s.image second

def singletonPredicate (s : Finset Unit) : Prop := s = {()}

theorem original_left (s : Finset Bool) : original (s.biUnion left) ↔ true ∈ s := by
  revert s
  unfold original
  decide

theorem original_right (s : Finset Bool) : original (s.biUnion right) ↔ true ∈ s := by
  revert s
  unfold original
  decide

theorem identity_supports (s : Finset (Fin 3)) :
    identityPredicate s ↔ s = {0} ∨ s = {1} ∨ s = {0, 1} ∨ s = {0, 1, 2} := by
  revert s
  unfold identityPredicate
  decide

theorem identity_left (s : Finset Bool) : identityPredicate (s.biUnion left) ↔ true ∈ s := by
  revert s
  unfold identityPredicate
  decide

theorem identity_right (s : Finset Bool) : identityPredicate (s.biUnion right) ↔ true ∈ s := by
  revert s
  unfold identityPredicate
  decide

theorem calibration (s : Finset Bool) : s.biUnion collapse = {()} ↔ true ∈ s := by
  revert s
  decide

variable {C : Type} [Category.{0} C]

/-- Ordinary equality of the two thunk pairs is the complete safety predicate. -/
theorem native_identity_iff {c : C} (R : Behavior (constant (Fin 3)) c) :
    (R.map (constantMap first), R.map (constantMap (fun _ => ()))) =
      (R.map (constantMap second), Behavior.pure ()) ↔
        Holds (fun _ => identityPredicate) R := by
  classical
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨same, present⟩ d f
    have mapped := congrArg (fun T : Behavior (constant Bool) c => T.app f) same
    have units := congrArg (fun T : Behavior (constant Unit) c => T.app f) present
    rw [constantMap_component, constantMap_component] at mapped
    rw [constantMap_component] at units
    change (R.app f).image (fun _ => ()) = {()} at units
    have member : () ∈ (R.app f).image (fun _ => ()) := by rw [units]; simp
    obtain ⟨a, ha, _⟩ := Finset.mem_image.mp member
    exact ⟨⟨a, ha⟩, mapped⟩
  · intro safe
    constructor
    · apply Behavior.ext
      intro d f
      rw [constantMap_component, constantMap_component]
      exact (safe d f).2
    · apply Behavior.ext
      intro d f
      rw [constantMap_component]
      change (R.app f).image (fun _ => ()) = {()}
      ext x
      cases x
      constructor
      · intro _
        exact Finset.mem_singleton_self _
      · intro _
        obtain ⟨a, ha⟩ := (safe d f).1
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩

theorem native_calibration_iff {c : C} (R : Behavior (constant Unit) c) :
    R = Behavior.pure () ↔ Holds (A := constant Unit) (fun _ s => s = ({()} : Finset Unit)) R := by
  constructor
  · rintro rfl d f
    rfl
  · intro safe
    exact Behavior.ext (fun d f => safe d f)

theorem native_original_left :
    CategoryOfElements.map (kleisli (finiteBranch (C := C) left)) ⋙ family (fun _ => original) =
      family (A := constant (C := C) Bool) (fun _ s => true ∈ s) := by
  rw [finite_family_pullback]
  apply family_congr
  intro c s
  exact original_left s

theorem native_original_right :
    CategoryOfElements.map (kleisli (finiteBranch (C := C) right)) ⋙ family (fun _ => original) =
      family (A := constant (C := C) Bool) (fun _ s => true ∈ s) := by
  rw [finite_family_pullback]
  apply family_congr
  intro c s
  exact original_right s

theorem native_identity_left :
    CategoryOfElements.map (kleisli (finiteBranch (C := C) left)) ⋙
        family (fun _ => identityPredicate) =
      family (A := constant (C := C) Bool) (fun _ s => true ∈ s) := by
  rw [finite_family_pullback]
  apply family_congr
  intro c s
  exact identity_left s

theorem native_identity_right :
    CategoryOfElements.map (kleisli (finiteBranch (C := C) right)) ⋙
        family (fun _ => identityPredicate) =
      family (A := constant (C := C) Bool) (fun _ s => true ∈ s) := by
  rw [finite_family_pullback]
  apply family_congr
  intro c s
  exact identity_right s

theorem native_calibration :
    CategoryOfElements.map (kleisli (finiteBranch (C := C) collapse)) ⋙
        family (A := constant (C := C) Unit) (fun _ => singletonPredicate) =
      family (A := constant (C := C) Bool) (fun _ s => true ∈ s) := by
  rw [finite_family_pullback]
  apply family_congr
  intro c s
  exact calibration s

theorem identity_middle_empty (c : C)
    (E : Behavior (family (fun _ => identityPredicate))
      ((diagram (constant (Fin 3))).elementsMk c (immediate {0, 2} c))) :
    E = Behavior.empty :=
  free_immediate_empty identityPredicate {0, 2} c (by unfold identityPredicate; decide) E

noncomputable def delayed : Behavior (constant (C := Finset Nat) Bool) ∅ :=
  (Behavior.pure false).union
    (Seeds.Seed.trajectory ⟨{0}, Finset.empty_subset _, true⟩)

theorem delayed_current : delayed.app (𝟙 _) = {false} := by
  simp [delayed, Behavior.union, Behavior.pure, Seeds.Seed.trajectory, constant]

theorem delayed_later : delayed.app (homOfLE (Finset.empty_subset ({0} : Finset Nat))) =
    ({false, true} : Finset Bool) := by
  simp [delayed, Behavior.union, Behavior.pure, Seeds.Seed.trajectory, Seeds.move, constant]
  ext b
  simp only [Finset.mem_insert, Finset.mem_singleton]

theorem current_predicate_not_safety :
    delayed.app (𝟙 _) = {false} ∧
      ¬Holds (A := constant (C := Finset Nat) Bool) (fun _ s => s = {false}) delayed := by
  refine ⟨delayed_current, ?_⟩
  intro safe
  have later := safe {0} (homOfLE (Finset.empty_subset _))
  rw [delayed_later] at later
  have member : true ∈ ({false, true} : Finset Bool) := by decide
  rw [later] at member
  exact (by decide : true ∉ ({false} : Finset Bool)) member

end MinervaOrder.FutureEvidence.Safety.Examples

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.original' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.original

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.left

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.right

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.collapse

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.first

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.second' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.second

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.identityPredicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.identityPredicate

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.singletonPredicate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.singletonPredicate

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.original_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.original_left

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.original_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.original_right

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.identity_supports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.identity_supports

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.identity_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.identity_left

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.identity_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.identity_right

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.calibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.calibration

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.native_identity_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.native_identity_iff

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.native_calibration_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.native_calibration_iff

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.native_original_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.native_original_left

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.native_original_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.native_original_right

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.native_identity_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.native_identity_left

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.native_identity_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.native_identity_right

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.native_calibration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.native_calibration

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.identity_middle_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.identity_middle_empty

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.delayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.delayed

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.delayed_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.delayed_current

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.delayed_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.delayed_later

/-- info: 'MinervaOrder.FutureEvidence.Safety.Examples.current_predicate_not_safety' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Examples.current_predicate_not_safety
