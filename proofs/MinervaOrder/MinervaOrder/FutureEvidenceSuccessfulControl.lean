import MinervaOrder.FutureEvidenceRecordControl

/-! Success-only controls and their canonical zero extension to stopped records. -/

namespace MinervaOrder.FutureEvidence.RecordControl

open CategoryTheory Assignment

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} (view : Readout A)

private theorem success_map {c d : C} (g : c ⟶ d) (a : A.obj c)
    (success : (view.app c a).down ≠ none) : (view.app d (A.map g a)).down ≠ none := by
  rwa [view_map]

structure SuccessfulControl {c : C} (R : Behavior A c) where
  gate : ∀ {d : C} (f : c ⟶ d) (a : A.obj d) (_ : a ∈ R.app f),
    (view.app d a).down ≠ none → Fin 2
  choice : ∀ {d : C} (f : c ⟶ d) (a : A.obj d) (member : a ∈ R.app f)
    (success : (view.app d a).down ≠ none), Fin ((gate f a member success).val + 1)
  gate_coherent : ∀ {d e : C} (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d)
    (member : a ∈ R.app f) (success : (view.app d a).down ≠ none),
    gate (f ≫ g) (A.map g a) (R.transport f g member) (success_map view g a success) =
      gate f a member success
  choice_coherent : ∀ {d e : C} (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d)
    (member : a ∈ R.app f) (success : (view.app d a).down ≠ none),
    Fin.cast (congrArg (fun i : Fin 2 => i.val + 1) (gate_coherent f g a member success))
      (choice (f ≫ g) (A.map g a) (R.transport f g member) (success_map view g a success)) =
      choice f a member success

namespace SuccessfulControl

theorem ext {c : C} {R : Behavior A c} {s t : SuccessfulControl view R}
    (gate : @s.gate = @t.gate)
    (choice : ∀ {d : C} (f : c ⟶ d) (a : A.obj d) (member : a ∈ R.app f)
      (success : (view.app d a).down ≠ none),
      (s.choice f a member success).val = (t.choice f a member success).val) : s = t := by
  cases s with
  | mk gs cs gcs ccs =>
    cases t with
    | mk gt ct gct cct =>
      dsimp only at gate choice
      subst gt
      have same : @cs = @ct := by
        funext d f a member success
        exact Fin.ext (choice f a member success)
      subst ct
      rfl

def restrict {c : C} {R : Behavior A c} (s : Control view R) : SuccessfulControl view R where
  gate f a member _ := ⟨s.1.values.app f a member, Nat.lt_succ_of_le (by
    refine (s.1.bounded f a member).trans ?_
    change (if (view.app _ a).down.isSome then 1 else 0) ≤ 1
    split <;> decide)⟩
  choice f a member _ := s.2.app f a member
  gate_coherent f g a member _ := Fin.ext (s.1.values.coherent f g a member)
  choice_coherent f g a member _ := Fin.ext (s.2.values.coherent f g a member)

private def extendAssignment {c : C} {R : Behavior A c}
    (values : ∀ {d : C} (f : c ⟶ d) (a : A.obj d) (_ : a ∈ R.app f),
      (view.app d a).down ≠ none → Nat)
    (coherent : ∀ {d e : C} (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d)
      (member : a ∈ R.app f) (success : (view.app d a).down ≠ none),
      values (f ≫ g) (A.map g a) (R.transport f g member) (success_map view g a success) =
        values f a member success) : Assignment R where
  app f a member := if success : (view.app _ a).down ≠ none then values f a member success else 0
  coherent {d} {e} f g a member := by
    dsimp only
    by_cases success : (view.app d a).down ≠ none
    · rw [dif_pos success, dif_pos (success_map view g a success)]
      exact coherent f g a member success
    · have stopped : ¬ (view.app _ (A.map g a)).down ≠ none := by rwa [view_map]
      rw [dif_neg success, dif_neg stopped]

private def gateAssignment {c : C} {R : Behavior A c} (s : SuccessfulControl view R) :
    Assignment R :=
  extendAssignment view (fun f a member success => (s.gate f a member success).val)
    (fun f g a member success => congrArg Fin.val (s.gate_coherent f g a member success))

private def choiceAssignment {c : C} {R : Behavior A c} (s : SuccessfulControl view R) :
    Assignment R :=
  extendAssignment view (fun f a member success => (s.choice f a member success).val)
    (fun f g a member success => congrArg Fin.val (s.choice_coherent f g a member success))

def extend {c : C} {R : Behavior A c} (s : SuccessfulControl view R) : Control view R :=
  ⟨{ values := gateAssignment view s
     bounded f a member := by
       change (if success : (view.app _ a).down ≠ none then (s.gate f a member success).val else 0) ≤ _
       split
       · rename_i success
         have cap : (capacity view R).app f a member = 1 := by
           change (if (view.app _ a).down.isSome then 1 else 0) = 1
           cases h : (view.app _ a).down with
           | none => exact False.elim (success h)
           | some n => rfl
         rw [cap]
         exact Nat.le_of_lt_succ (s.gate f a member success).isLt
       · exact Nat.zero_le _ },
   { values := choiceAssignment view s
     bounded f a member := by
       change (if success : (view.app _ a).down ≠ none then (s.choice f a member success).val else 0) ≤
         (if success : (view.app _ a).down ≠ none then (s.gate f a member success).val else 0)
       split
       · rename_i success
         exact Nat.le_of_lt_succ (s.choice f a member success).isLt
       · exact Nat.le_refl 0 }⟩

theorem restrict_extend {c : C} {R : Behavior A c} (s : SuccessfulControl view R) :
    restrict view (extend view s) = s := by
  apply ext view
  · funext d f a member success
    apply Fin.ext
    change (if h : (view.app d a).down ≠ none then (s.gate f a member h).val else 0) = _
    rw [dif_pos success]
  · intro d f a member success
    change (if h : (view.app d a).down ≠ none then (s.choice f a member h).val else 0) = _
    rw [dif_pos success]

theorem extend_restrict {c : C} {R : Behavior A c} (s : Control view R) :
    extend view (restrict view s) = s := by
  apply control_ext view
  · apply Assignment.ext
    intro d f a member
    change (if _ : (view.app d a).down ≠ none then s.1.values.app f a member else 0) = _
    split
    · rfl
    · rename_i stopped
      have none := not_not.mp stopped
      have bound := s.1.bounded f a member
      change s.1.values.app f a member ≤ (if (view.app d a).down.isSome then 1 else 0) at bound
      rw [none] at bound
      exact (Nat.eq_zero_of_le_zero bound).symm
  · apply Assignment.ext
    intro d f a member
    change (if _ : (view.app d a).down ≠ none then s.2.values.app f a member else 0) = _
    split
    · rfl
    · rename_i stopped
      have none := not_not.mp stopped
      have bound := (s.2.bounded f a member).trans (s.1.bounded f a member)
      change s.2.values.app f a member ≤ (if (view.app d a).down.isSome then 1 else 0) at bound
      rw [none] at bound
      exact (Nat.eq_zero_of_le_zero bound).symm

def equiv {c : C} (R : Behavior A c) : Control view R ≃ SuccessfulControl view R where
  toFun := restrict view
  invFun := extend view
  left_inv := extend_restrict view
  right_inv := restrict_extend view

end SuccessfulControl
end MinervaOrder.FutureEvidence.RecordControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.ext

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.restrict

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.extend

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.restrict_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.restrict_extend

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.extend_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.extend_restrict

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.SuccessfulControl.equiv
