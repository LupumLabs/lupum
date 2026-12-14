import Minerva.Integration.PetriBoundaryLayout

/-! Dense coordinates may reorder the boundary and both private regions. -/

namespace Minerva.Integration.PetriBoundary.LayoutExamples

open MinervaOrder.PetriNet Minerva.Petri

def shuffled : Unit ⊕ (Unit ⊕ Unit) ≃ Fin 3 where
  toFun := Sum.elim (fun _ => 2) (Sum.elim (fun _ => 0) (fun _ => 1))
  invFun p := if p = 0 then .inr (.inl ()) else if p = 1 then .inr (.inr ()) else .inl ()
  left_inv := by intro p; rcases p with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> rfl
  right_inv := by intro p; fin_cases p <;> rfl

def component : Net (Unit ⊕ Unit) Unit where
  pre p _ := Sum.elim (fun _ => 1) (fun _ => 2) p
  post p _ := Sum.elim (fun _ => 5) (fun _ => 6) p
  initial _ := 0

def context : Net (Unit ⊕ Unit) Unit where
  pre p _ := Sum.elim (fun _ => 3) (fun _ => 4) p
  post p _ := Sum.elim (fun _ => 7) (fun _ => 8) p
  initial _ := 0

def marking (p : Fin 3) : ℕ := 10 * (p.val + 1)

theorem shuffled_places :
    leftPlace shuffled (.inl ()) = 2 ∧ rightPlace shuffled (.inl ()) = 2 ∧
    leftPlace shuffled (.inr ()) = 0 ∧ rightPlace shuffled (.inr ()) = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem shared_rows_add_initial_is_stored_once :
    (assembled shuffled marking component context).pre 2 () = 4 ∧
    (assembled shuffled marking component context).post 2 () = 12 ∧
    (assembled shuffled marking component context).initial 2 = 30 := by
  have rows := assembled_rows shuffled marking component context (.inl ()) ()
  exact ⟨rows.1, rows.2, rfl⟩

theorem private_rows_stay_separate :
    (assembled shuffled marking component context).pre 0 () = 2 ∧
    (assembled shuffled marking component context).post 0 () = 6 ∧
    (assembled shuffled marking component context).pre 1 () = 4 ∧
    (assembled shuffled marking component context).post 1 () = 8 := by
  have left := assembled_rows shuffled marking component context (.inr (.inl ())) ()
  have right := assembled_rows shuffled marking component context (.inr (.inr ())) ()
  exact ⟨left.1, left.2, right.1, right.2⟩

end Minerva.Integration.PetriBoundary.LayoutExamples

/-- info: 'Minerva.Integration.PetriBoundary.LayoutExamples.shuffled_places' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.LayoutExamples.shuffled_places

/-- info: 'Minerva.Integration.PetriBoundary.LayoutExamples.shared_rows_add_initial_is_stored_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.LayoutExamples.shared_rows_add_initial_is_stored_once

/-- info: 'Minerva.Integration.PetriBoundary.LayoutExamples.private_rows_stay_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.LayoutExamples.private_rows_stay_separate
