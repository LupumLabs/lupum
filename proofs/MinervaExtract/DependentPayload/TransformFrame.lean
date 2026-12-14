import DependentPayload.TransformOutput

namespace DependentPayload.Transform

open Aeneas Aeneas.Std Result dependent_payload

/-- Written counts delimit the only buffer prefixes a call may overwrite. -/
structure Frame (s t : State) : Prop where
  endsLength : t.ends.length = s.ends.length
  atomsLength : t.atoms.length = s.atoms.length
  bitsLength : t.bits.length = s.bits.length
  bounded : Bounded t
  clauses : s.clauses ≤ t.clauses
  atoms : s.usedAtoms ≤ t.usedAtoms
  bits : s.usedBits ≤ t.usedBits
  work : t.remaining ≤ s.remaining
  endsFrame : t.ends.drop t.clauses = s.ends.drop t.clauses
  atomsFrame : t.atoms.drop t.usedAtoms = s.atoms.drop t.usedAtoms
  bitsFrame : t.bits.drop t.usedBits = s.bits.drop t.usedBits

theorem Frame.refl {s : State} (bounded : Bounded s) : Frame s s :=
  ⟨rfl, rfl, rfl, bounded, by omega, by omega, by omega, by omega, rfl, rfl, rfl⟩

private theorem drop_later {A : Type} {left right : List A} {start stop : ℕ}
    (same : left.drop start = right.drop start) (order : start ≤ stop) :
    left.drop stop = right.drop stop := by
  have h := congrArg (List.drop (stop - start)) same
  simpa only [List.drop_drop, Nat.add_sub_of_le order] using h

theorem Frame.trans {s t u : State} (first : Frame s t) (second : Frame t u) : Frame s u := by
  exact ⟨second.endsLength.trans first.endsLength, second.atomsLength.trans first.atomsLength,
    second.bitsLength.trans first.bitsLength, second.bounded,
    first.clauses.trans second.clauses, first.atoms.trans second.atoms, first.bits.trans second.bits,
    second.work.trans first.work,
    second.endsFrame.trans (drop_later first.endsFrame second.clauses),
    second.atomsFrame.trans (drop_later first.atomsFrame second.atoms),
    second.bitsFrame.trans (drop_later first.bitsFrame second.bits)⟩

theorem Frame.spend (cost : ℕ) {s : State} (bounded : Bounded s) : Frame s (spend cost s) := by
  exact ⟨rfl, rfl, rfl, ⟨bounded.clauses, bounded.atoms, bounded.bits⟩,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.sub_le _ _, rfl, rfl, rfl⟩

theorem next_frame {s : State} {out : Outcome} {k : State → Outcome}
    (first : Frame s out.2) (second : Frame out.2 (k out.2).2) : Frame s (next out k).2 := by
  rcases out with ⟨r, t⟩
  cases r with
  | Err error => exact first
  | Ok value => exact first.trans second

theorem charge_frame (s : State) (bounded : Bounded s) : Frame s (chargeModel s).2 := by
  by_cases hz : s.remaining = 0
  · simpa only [chargeModel, hz, ite_true] using Frame.refl bounded
  · simpa only [chargeModel, hz, ite_false, spend] using Frame.spend 1 bounded

theorem atom_frame (atom : Std.Usize) (s : State) (bounded : Bounded s)
    (inside : s.usedAtoms < s.atoms.length) :
    Frame s { s with atoms := s.atoms.set s.usedAtoms atom, usedAtoms := s.usedAtoms + 1 } := by
  refine ⟨rfl, List.length_set, rfl, ?_, by simp, by simp, by simp, by simp, rfl, ?_, rfl⟩
  · exact ⟨bounded.clauses, by simp only [List.length_set]; omega, bounded.bits⟩
  · exact List.drop_set_of_lt (show s.usedAtoms < s.usedAtoms + 1 by omega)

theorem bit_frame (bit : Bool) (s : State) (bounded : Bounded s)
    (inside : s.usedBits < s.bits.length) :
    Frame s { s with bits := s.bits.set s.usedBits bit, usedBits := s.usedBits + 1 } := by
  refine ⟨rfl, rfl, List.length_set, ?_, by simp, by simp, by simp, by simp, rfl, rfl, ?_⟩
  · exact ⟨bounded.clauses, bounded.atoms, by simp only [List.length_set]; omega⟩
  · exact List.drop_set_of_lt (show s.usedBits < s.usedBits + 1 by omega)

theorem end_frame (s : State) (bounded : Bounded s) (inside : s.clauses < s.ends.length) :
    Frame s { s with ends := s.ends.set s.clauses s.usedAtoms, clauses := s.clauses + 1 } := by
  refine ⟨List.length_set, rfl, rfl, ?_, by simp, by simp, by simp, by simp, ?_, rfl, rfl⟩
  · exact ⟨by simp only [List.length_set]; omega, bounded.atoms, bounded.bits⟩
  · exact List.drop_set_of_lt (show s.clauses < s.clauses + 1 by omega)

theorem copy_frame (source : List Std.Usize) (s : State) (bounded : Bounded s) :
    Frame s (copyModel source s).2 := by
  induction source generalizing s with
  | nil => exact Frame.refl bounded
  | cons atom rest ih =>
    by_cases hz : s.remaining = 0
    · simpa only [copyModel, chargeModel, hz, ite_true, next] using Frame.refl bounded
    · simp only [copyModel, chargeModel, hz, ite_false, next]
      have first := Frame.spend 1 bounded
      split
      next inside =>
        have write := atom_frame atom (spend 1 s) first.bounded inside
        exact first.trans (write.trans (ih _ write.bounded))
      next outside => exact first

theorem copy_static (source : List Std.Usize) (s : State) :
    (copyModel source s).2.ends = s.ends ∧ (copyModel source s).2.clauses = s.clauses := by
  induction source generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons atom rest ih =>
    by_cases hz : s.remaining = 0
    · simp [copyModel, chargeModel, hz, next]
    · simp only [copyModel, chargeModel, hz, ite_false, next]
      split
      next inside => exact ih _
      next outside => exact ⟨rfl, rfl⟩

private theorem next_ok (s : State) (k : State → Outcome) : next (.Ok (), s) k = k s := rfl

theorem emit_frame (left right : List Std.Usize) (s : State) (bounded : Bounded s) :
    Frame s (emitModel left right s).2 := by
  by_cases hz : s.remaining = 0
  · simpa only [emitModel, chargeModel, hz, ite_true, next] using Frame.refl bounded
  · simp only [emitModel, chargeModel, hz, ite_false, next_ok]
    have first := Frame.spend 1 bounded
    split
    next inside =>
      apply first.trans
      have copiedLeft := copy_frame left (spend 1 s) first.bounded
      apply next_frame copiedLeft
      have copiedRight := copy_frame right _ copiedLeft.bounded
      apply next_frame copiedRight
      apply end_frame _ copiedRight.bounded
      rw [(copy_static right _).1, (copy_static right _).2,
        (copy_static left _).1, (copy_static left _).2]
      exact inside
    next outside => exact first

theorem lower_frame (clauses : List Clause) (s : State) (bounded : Bounded s) :
    Frame s (lowerModel clauses s).2 := by
  induction clauses generalizing s with
  | nil => exact Frame.refl bounded
  | cons clause rest ih =>
    have first := emit_frame clause.atoms.val [] s bounded
    exact next_frame first (ih _ first.bounded)

theorem rowLoop_frame (left : List Std.Usize) (right : List Clause) (s : State) (bounded : Bounded s) :
    Frame s (rowLoopModel left right s).2 := by
  induction right generalizing s with
  | nil => exact Frame.refl bounded
  | cons clause rest ih =>
    have first := emit_frame left clause.atoms.val s bounded
    exact next_frame first (ih _ first.bounded)

theorem row_frame (left : List Std.Usize) (right : List Clause) (s : State) (bounded : Bounded s) :
    Frame s (rowModel left right s).2 :=
  next_frame (charge_frame s bounded) (rowLoop_frame left right _ (charge_frame s bounded).bounded)

theorem product_frame (left right : List Clause) (s : State) (bounded : Bounded s) :
    Frame s (productModel right left s).2 := by
  induction left generalizing s with
  | nil => exact Frame.refl bounded
  | cons clause rest ih =>
    have first := row_frame clause.atoms.val right s bounded
    exact next_frame first (ih _ first.bounded)

theorem flip_frame (source : List Bool) (s : State) (bounded : Bounded s) :
    Frame s (flipModel source s).2 := by
  induction source generalizing s with
  | nil => exact Frame.refl bounded
  | cons bit rest ih =>
    by_cases hz : s.remaining = 0
    · simpa only [flipModel, chargeModel, hz, ite_true, next] using Frame.refl bounded
    · simp only [flipModel, chargeModel, hz, ite_false, next]
      have first := Frame.spend 1 bounded
      split
      next inside =>
        have write := bit_frame (!bit) (spend 1 s) first.bounded inside
        exact first.trans (write.trans (ih _ write.bounded))
      next outside => exact first

theorem fill_frame (source : Record) (s : State) (bounded : Bounded s) :
    Frame s (fillModel source s).2 := by
  have first := charge_frame s bounded
  apply next_frame first
  have lower := lower_frame source.index.lower.clauses.val _ first.bounded
  apply next_frame lower
  have product := product_frame source.index.extension.clauses.val source.payload.input.clauses.val _ lower.bounded
  apply next_frame product
  have flip := flip_frame source.payload.bits.val _ product.bounded
  exact next_frame flip (charge_frame _ flip.bounded)

theorem returned_frame {source : Record} {ends atoms : Slice Std.Usize} {bits : Slice Bool}
    {remaining : Std.Usize} {out : RawOutput}
    (returned : transform.transform source ends atoms bits remaining = ok out) :
    Frame (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining) (observe out).2 := by
  rw [(returned_model returned).1]
  exact fill_frame source _ (initial_bounded _ _ _ _)

end DependentPayload.Transform

/-- info: 'DependentPayload.Transform.Frame.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Frame.refl

/-- info: 'DependentPayload.Transform.Frame.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Frame.trans

/-- info: 'DependentPayload.Transform.Frame.spend' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Transform.Frame.spend

/-- info: 'DependentPayload.Transform.next_frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.next_frame

/-- info: 'DependentPayload.Transform.charge_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.charge_frame

/-- info: 'DependentPayload.Transform.atom_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.atom_frame

/-- info: 'DependentPayload.Transform.bit_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.bit_frame

/-- info: 'DependentPayload.Transform.end_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.end_frame

/-- info: 'DependentPayload.Transform.copy_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.copy_frame

/-- info: 'DependentPayload.Transform.copy_static' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.copy_static

/-- info: 'DependentPayload.Transform.emit_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.emit_frame

/-- info: 'DependentPayload.Transform.lower_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.lower_frame

/-- info: 'DependentPayload.Transform.rowLoop_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.rowLoop_frame

/-- info: 'DependentPayload.Transform.row_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.row_frame

/-- info: 'DependentPayload.Transform.product_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.product_frame

/-- info: 'DependentPayload.Transform.flip_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.flip_frame

/-- info: 'DependentPayload.Transform.fill_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.fill_frame

/-- info: 'DependentPayload.Transform.returned_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returned_frame
