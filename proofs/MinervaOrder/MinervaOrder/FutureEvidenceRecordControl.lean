import MinervaOrder.FutureEvidenceAssignmentSelectionFamily

/-!
# Record-supported control and result lengths

The readout describes a successful record's actual endpoint or a stopped record.
Both control fields are uniquely zero on stops; the full record remains available.
-/

namespace MinervaOrder.FutureEvidence.RecordControl

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

abbrev Readout (A : C ⥤ Type u) := A ⟶ (Functor.const C).obj (ULift.{u} (Option Nat))

variable (view : Readout A)

theorem view_map {c d : C} (h : c ⟶ d) (a : A.obj c) :
    (view.app d (A.map h a)).down = (view.app c a).down :=
  congrArg ULift.down (view.naturality_apply h a)

def capacity {c : C} (R : Behavior A c) : Assignment R where
  app {_} _ a _ := if (view.app _ a).down.isSome then 1 else 0
  coherent _ g a _ := by dsimp only; rw [view_map]

abbrev Control {c : C} (R : Behavior A c) :=
  Σ gate : Selection (capacity view R), Selection gate.values

theorem control_ext {c : C} {R : Behavior A c} {s t : Control view R}
    (gate : s.1.values = t.1.values) (choice : s.2.values = t.2.values) : s = t := by
  rcases s with ⟨s, cs⟩
  rcases t with ⟨t, ct⟩
  dsimp only at gate choice
  have same : s = t := Selection.ext gate
  subst t
  exact Sigma.ext rfl (heq_of_eq (Selection.ext choice))

def context : (FutureEvidence.diagram A).Elements ⥤ Type u where
  obj x := Control view x.2
  map {_ _} h := ↾fun s => ⟨s.1.world h.val h.property, s.2.world h.val h.property⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro s
    apply control_ext
    · apply Assignment.ext
      intro d f a member
      exact s.1.values.app_congr (Category.id_comp f)
    · apply Assignment.ext
      intro d f a member
      exact s.2.values.app_congr (Category.id_comp f)
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro s
    apply control_ext
    · apply Assignment.ext
      intro d f a member
      exact s.1.values.app_congr (Category.assoc h.val k.val f)
    · apply Assignment.ext
      intro d f a member
      exact s.2.values.app_congr (Category.assoc h.val k.val f)

def tail : NegativeTail (context view) where
  restriction := {
    app p := ↾fun s => ⟨s.1.restrict p.2.included, s.2.restrict p.2.included⟩
    naturality _ _ _ := rfl }
  identity _ _ _ := rfl
  composition _ _ _ := rfl

def lengths {c : C} {R : Behavior A c} (s : Control view R) : Assignment R where
  app {_} f a member := (view.app _ a).down.getD 0 + s.2.values.app f a member
  coherent f g a member := by
    dsimp only
    rw [view_map, s.2.values.coherent f g a member]

def lengthMap : NegativeMap (tail view) (assignTail A) where
  map := { app _ := ↾lengths view, naturality _ _ _ := rfl }
  preserves := rfl

theorem lookup_length {c : C} {R : Behavior A c} (s : Control view R)
    (w : (support A).obj ⟨c, R⟩) :
    lookup (lengths view s) w = (view.app c w.val).down.getD 0 + (s.2.read w).val := rfl

theorem success_length {c : C} {R : Behavior A c} (s : Control view R)
    (w : (support A).obj ⟨c, R⟩) (n : Nat) (success : (view.app c w.val).down = some n) :
    lookup (lengths view s) w = n + (s.2.read w).val := by
  rw [lookup_length, success]
  rfl

theorem gate_le_one {c : C} {R : Behavior A c} (s : Control view R)
    (w : (support A).obj ⟨c, R⟩) : lookup s.1.values w ≤ 1 := by
  refine (s.1.bounded (𝟙 c) w.val w.property).trans ?_
  change (if (view.app c w.val).down.isSome then 1 else 0) ≤ 1
  split <;> decide

def gateRead {c : C} {R : Behavior A c} (s : Control view R)
    (w : (support A).obj ⟨c, R⟩) : Fin 2 :=
  ⟨lookup s.1.values w, Nat.lt_succ_of_le (gate_le_one view s w)⟩

theorem stop_gate {c : C} {R : Behavior A c} (s : Control view R)
    (w : (support A).obj ⟨c, R⟩) (stop : (view.app c w.val).down = none) :
    lookup s.1.values w = 0 := by
  apply Nat.eq_zero_of_le_zero
  have bound := s.1.bounded (𝟙 c) w.val w.property
  change lookup s.1.values w ≤ (if (view.app c w.val).down.isSome then 1 else 0) at bound
  simpa [stop] using bound

theorem stop_choice {c : C} {R : Behavior A c} (s : Control view R)
    (w : (support A).obj ⟨c, R⟩) (stop : (view.app c w.val).down = none) :
    lookup s.2.values w = 0 := by
  have bound : lookup s.2.values w ≤ lookup s.1.values w :=
    s.2.bounded (𝟙 c) w.val w.property
  rw [stop_gate view s w stop] at bound
  exact Nat.eq_zero_of_le_zero bound

theorem stop_length {c : C} {R : Behavior A c} (s : Control view R)
    (w : (support A).obj ⟨c, R⟩) (stop : (view.app c w.val).down = none) :
    lookup (lengths view s) w = 0 := by
  change (view.app c w.val).down.getD 0 + lookup s.2.values w = 0
  rw [stop, stop_choice view s w stop]
  rfl

theorem length_restrict (c : C) (p : Refinement A c) (s : Control view p.upper)
    (w : (support A).obj ⟨c, p.lower⟩) :
    lookup (lengths view ((tail view).restriction.app ⟨c, p⟩ s)) w =
      lookup (lengths view s) (inc p.included w) := rfl

end MinervaOrder.FutureEvidence.RecordControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Readout

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.view_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.view_map

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.capacity

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Control

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.control_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.control_ext

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.context

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.tail

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.lengths

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.lengthMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.lengthMap

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.lookup_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.lookup_length

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.success_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.success_length

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.gate_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.gate_le_one

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.gateRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.gateRead

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.stop_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.stop_gate

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.stop_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.stop_choice

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.stop_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.stop_length

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.length_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.length_restrict
