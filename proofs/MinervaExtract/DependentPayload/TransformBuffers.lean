import DependentPayload.TransformModel

namespace DependentPayload.Transform

def overwrite {A : Type} (buffer : List A) (start : ℕ) (values : List A) : List A :=
  buffer.take start ++ values ++ buffer.drop (start + values.length)

theorem overwrite_nil {A : Type} (buffer : List A) (start : ℕ) :
    overwrite buffer start [] = buffer := by simp [overwrite]

theorem overwrite_cons {A : Type} (buffer : List A) (start : ℕ) (value : A) (rest : List A)
    (inside : start < buffer.length) :
    overwrite (buffer.set start value) (start + 1) rest = overwrite buffer start (value :: rest) := by
  unfold overwrite
  rw [List.take_succ_eq_append_getElem (by simpa using inside),
    List.take_set_of_le (Nat.le_refl _), List.getElem_set_self,
    List.drop_set_of_lt (by omega)]
  simp [List.append_assoc, Nat.add_comm, Nat.add_left_comm]

theorem overwrite_length {A : Type} (buffer : List A) (start : ℕ) (values : List A)
    (space : start + values.length ≤ buffer.length) :
    (overwrite buffer start values).length = buffer.length := by
  simp only [overwrite, List.length_append, List.length_take, List.length_drop]
  omega

theorem overwrite_append {A : Type} (buffer : List A) (start : ℕ) (left right : List A)
    (space : start + left.length ≤ buffer.length) :
    overwrite (overwrite buffer start left) (start + left.length) right =
      overwrite buffer start (left ++ right) := by
  induction left generalizing buffer start with
  | nil => simp [overwrite_nil]
  | cons value rest ih =>
    have inside : start < buffer.length := by simp only [List.length_cons] at space; omega
    rw [← overwrite_cons buffer start value rest inside]
    rw [show start + (value :: rest).length = start + 1 + rest.length by simp; omega]
    rw [ih (buffer.set start value) (start + 1) (by simp; simp only [List.length_cons] at space; omega)]
    exact overwrite_cons buffer start value (rest ++ right) inside

theorem overwrite_prefix {A : Type} (buffer : List A) (start : ℕ) (values : List A)
    (space : start + values.length ≤ buffer.length) :
    (overwrite buffer start values).take (start + values.length) = buffer.take start ++ values := by
  have prefixLength : (buffer.take start ++ values).length = start + values.length := by
    simp only [List.length_append, List.length_take]
    omega
  change ((buffer.take start ++ values) ++ _).take _ = _
  rw [← prefixLength, List.take_left]

theorem overwrite_suffix {A : Type} (buffer : List A) (start : ℕ) (values : List A)
    (space : start + values.length ≤ buffer.length) :
    (overwrite buffer start values).drop (start + values.length) =
      buffer.drop (start + values.length) := by
  have prefixLength : (buffer.take start ++ values).length = start + values.length := by
    simp only [List.length_append, List.length_take]
    omega
  change ((buffer.take start ++ values) ++ _).drop _ = _
  rw [← prefixLength, List.drop_left]

def copyResult (source : List Aeneas.Std.Usize) (s : State) : State :=
  { s with
    atoms := overwrite s.atoms s.usedAtoms source
    usedAtoms := s.usedAtoms + source.length
    remaining := s.remaining - source.length }

theorem copy_success {source : List Aeneas.Std.Usize} {s t : State}
    (bounded : s.usedAtoms ≤ s.atoms.length) (returned : copyModel source s = (.Ok (), t)) :
    s.usedAtoms + source.length ≤ s.atoms.length ∧ source.length ≤ s.remaining ∧
      t = copyResult source s := by
  induction source generalizing s t with
  | nil =>
    cases Prod.mk.inj returned |>.2
    exact ⟨by simpa using bounded, by simp, by simp [copyResult, overwrite_nil]⟩
  | cons atom rest ih =>
    by_cases hz : s.remaining = 0
    · simp [copyModel, chargeModel, hz, next] at returned
    · by_cases space : s.usedAtoms < s.atoms.length
      · simp only [copyModel, chargeModel, hz, ite_false, next, space, ite_true] at returned
        obtain ⟨hs, hw, rfl⟩ := ih (by simp; omega) returned
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_set, List.length_cons] at hs ⊢
          omega
        · simp only [List.length_cons]
          dsimp at hw
          omega
        · simp only [copyResult, List.length_cons]
          rw [overwrite_cons s.atoms s.usedAtoms atom rest space]
          simp [Nat.add_assoc, Nat.add_comm, Nat.sub_sub]
      · simp [copyModel, chargeModel, hz, next, space] at returned

theorem copy_complete (source : List Aeneas.Std.Usize) (s : State)
    (space : s.usedAtoms + source.length ≤ s.atoms.length) (work : source.length ≤ s.remaining) :
    copyModel source s = (.Ok (), copyResult source s) := by
  induction source generalizing s with
  | nil => simp [copyModel, copyResult, overwrite_nil]
  | cons atom rest ih =>
    have hz : s.remaining ≠ 0 := by simp only [List.length_cons] at work; omega
    have inside : s.usedAtoms < s.atoms.length := by simp only [List.length_cons] at space; omega
    simp only [copyModel, chargeModel, hz, ite_false, next, inside, ite_true]
    rw [ih _ (by simp; simp only [List.length_cons] at space; omega)
      (by simp only [List.length_cons] at work; dsimp; omega)]
    simp only [copyResult, List.length_cons]
    rw [overwrite_cons s.atoms s.usedAtoms atom rest inside]
    simp [Nat.add_assoc, Nat.add_comm, Nat.sub_sub]

end DependentPayload.Transform

/-- info: 'DependentPayload.Transform.overwrite_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.overwrite_nil

/-- info: 'DependentPayload.Transform.overwrite_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.overwrite_cons

/-- info: 'DependentPayload.Transform.overwrite_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.overwrite_length

/-- info: 'DependentPayload.Transform.overwrite_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.overwrite_append

/-- info: 'DependentPayload.Transform.overwrite_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.overwrite_prefix

/-- info: 'DependentPayload.Transform.overwrite_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.overwrite_suffix

/-- info: 'DependentPayload.Transform.copy_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.copy_success

/-- info: 'DependentPayload.Transform.copy_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.copy_complete
