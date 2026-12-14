import NameWorld.Refinement

/-!
One finite permutation moves both table coordinates and every guard name.
Invalid indices stay invalid, retaining their diagnostic identities. This is
a transport of generated values, not an extracted Rust renaming operation.
-/

namespace NameWorld.Reindexing

open Aeneas Aeneas.Std Result name_world MinervaOrder.NameConstraints

variable (source : Rows) (valid : Validated source)
variable (names : Equiv.Perm (Fin source.val.length))

def rows : Rows :=
  ⟨List.ofFn fun i : Fin source.val.length =>
    (⟨List.ofFn fun j : Fin source.val.length =>
      source.val[(names.symm i).val].val[(names.symm j).val]'(by
        rw [valid.shape (names.symm i)]; exact (names.symm j).isLt),
      by simpa using Slice.length_ineq source⟩ : alloc.vec.Vec name_world.Relation),
    by simpa using Slice.length_ineq source⟩

@[simp] theorem length_rows : (rows source valid names).val.length = source.val.length := by
  simp [rows]

theorem shape : Shape (rows source valid names) := by
  intro i
  simp [rows]

def targetName (i : Fin source.val.length) : Fin (rows source valid names).val.length :=
  ⟨(names i).val, by simp⟩

theorem targetName_surjective : Function.Surjective (targetName source valid names) := by
  intro i
  refine ⟨names.symm ⟨i.val, by simpa using i.isLt⟩, ?_⟩
  apply Fin.ext
  simp [targetName]

theorem cell_target (a b : Fin source.val.length) :
    cell (rows source valid names) (shape source valid names)
      (targetName source valid names a) (targetName source valid names b) =
      cell source valid.shape a b := by
  simp [cell, rows, targetName]

theorem validated : Validated (rows source valid names) := by
  refine ⟨shape source valid names, ?_⟩
  intro i
  obtain ⟨a, rfl⟩ := targetName_surjective source valid names i
  refine ⟨?_, ?_⟩
  · rw [cell_target]
    exact (valid.coherent a).1
  · intro j
    obtain ⟨b, rfl⟩ := targetName_surjective source valid names j
    refine ⟨?_, ?_⟩
    · simp only [cell_target]
      exact ((valid.coherent a).2 b).1
    · intro equal k
      obtain ⟨c, rfl⟩ := targetName_surjective source valid names k
      simp only [cell_target] at equal ⊢
      exact ((valid.coherent a).2 b).2 equal c

def index (i : Std.Usize) : Std.Usize :=
  if h : i.val < source.val.length then
    Std.Usize.ofNatCore (names ⟨i.val, h⟩).val (by
      have := (names ⟨i.val, h⟩).isLt
      have := Slice.length_ineq source
      scalar_tac)
  else i

@[simp] theorem index_valid (i : Std.Usize) (h : i.val < source.val.length) :
    (index source names i).val = (names ⟨i.val, h⟩).val := by
  simp [index, h]

@[simp] theorem index_invalid (i : Std.Usize) (h : ¬i.val < source.val.length) :
    index source names i = i := by simp [index, h]

theorem index_bound (i : Std.Usize) :
    (index source names i).val < source.val.length ↔ i.val < source.val.length := by
  by_cases h : i.val < source.val.length
  · simp [h, (names ⟨i.val, h⟩).isLt]
  · simp [h]

theorem index_inverse (i : Std.Usize) :
    index source names.symm (index source names i) = i := by
  by_cases h : i.val < source.val.length
  · apply UScalar.eq_of_val_eq
    simp [index, h, (names ⟨i.val, h⟩).isLt]
  · simp [h]

theorem index_comp (next : Equiv.Perm (Fin source.val.length)) (i : Std.Usize) :
    index source next (index source names i) = index source (names.trans next) i := by
  by_cases h : i.val < source.val.length
  · apply UScalar.eq_of_val_eq
    simp [index, h, (names ⟨i.val, h⟩).isLt]
  · simp [h]

def atom : name_world.Atom → name_world.Atom
  | .Equal a b => .Equal (index source names a) (index source names b)
  | .Distinct a b => .Distinct (index source names a) (index source names b)

def clause (c : name_world.Clause) : name_world.Clause :=
  ⟨⟨c.atoms.val.map (atom source names), by simpa using c.atoms.property⟩⟩

def guard (g : Slice name_world.Clause) : Slice name_world.Clause :=
  ⟨g.val.map (clause source names), by simpa using g.property⟩

theorem atom_inverse (a : name_world.Atom) :
    atom source names.symm (atom source names a) = a := by
  cases a <;> simp [atom, index_inverse]

theorem atom_comp (next : Equiv.Perm (Fin source.val.length)) (a : name_world.Atom) :
    atom source next (atom source names a) = atom source (names.trans next) a := by
  cases a <;> simp [atom, index_comp]

theorem guard_inverse (g : Slice name_world.Clause) :
    guard source names.symm (guard source names g) = g := by
  apply Subtype.ext
  simp only [guard, List.map_map]
  conv_rhs => rw [← List.map_id g.val]
  apply List.map_congr_left
  intro c _
  cases c with
  | mk atoms =>
      dsimp only [Function.comp_def, clause, id_eq]
      congr 1
      apply Subtype.ext
      simp [List.map_map, Function.comp_def, atom_inverse]

theorem guard_comp (next : Equiv.Perm (Fin source.val.length)) (g : Slice name_world.Clause) :
    guard source next (guard source names g) = guard source (names.trans next) g := by
  apply Subtype.ext
  simp only [guard, List.map_map]
  apply List.map_congr_left
  intro c _
  cases c with
  | mk atoms =>
      dsimp only [Function.comp_def, clause]
      congr 1
      apply Subtype.ext
      simp [List.map_map, Function.comp_def, atom_comp]

theorem atom_value (a : name_world.Atom) :
    atomValue (rows source valid names) (validated source valid names) (atom source names a) =
      atomValue source valid a := by
  cases a with
  | Equal left right | Distinct left right =>
    by_cases hl : left.val < source.val.length <;>
      by_cases hr : right.val < source.val.length <;>
      simp [atomValue, decoded, atom, index, hl, hr, Table.atom, table, cell, rows, Except.map]

theorem clause_model (raw : List name_world.Atom) (remaining : ℕ) (enabled : Bool) :
    clauseModel (atomValue (rows source valid names) (validated source valid names))
      (raw.map (atom source names)) remaining enabled =
      clauseModel (atomValue source valid) raw remaining enabled := by
  induction raw generalizing remaining enabled with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, clauseModel, atom_value]
    split
    · rfl
    · split
      · rfl
      · exact ih _ _

theorem guard_model (raw : List name_world.Clause) (remaining : ℕ) (enabled : Bool) :
    guardModel (atomValue (rows source valid names) (validated source valid names))
      (raw.map (clause source names)) remaining enabled =
      guardModel (atomValue source valid) raw remaining enabled := by
  induction raw generalizing remaining enabled with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, guardModel, clause, clause_model]
    split
    · rfl
    · split
      · rfl
      · exact ih _ _

/-- Coherent renaming preserves every result, including malformed-name and work refusals. -/
theorem evaluate (clauses : Slice name_world.Clause) (budget : Std.Usize) :
    World.evaluate ⟨rows source valid names⟩ (guard source names clauses) budget =
      World.evaluate ⟨source⟩ clauses budget := by
  obtain ⟨before, hb, hp⟩ := NameWorld.evaluate source valid clauses budget
  obtain ⟨after, ha, hq⟩ := NameWorld.evaluate (rows source valid names)
    (validated source valid names) (guard source names clauses) budget
  simp only [guard, guard_model] at hq
  have erased : erase id after = erase id before := hq.trans hp.symm
  have same : after = before := by
    cases after <;> cases before <;> simp only [erase, id_eq] at erased <;> cases erased <;> rfl
  rw [ha, hb, same]

theorem construct (budget : Std.Usize) (bounded : source.val.length ≤ budget.val) :
    World.new (rows source valid names) budget = ok (.Ok ⟨rows source valid names⟩) :=
  construct_complete _ budget (by simpa using bounded) (validated source valid names)

theorem accepted_transport {source : Rows} {nameBudget : Std.Usize} {world : name_world.World}
    (accepted : World.new source nameBudget = ok (.Ok world))
    (names : Equiv.Perm (Fin source.val.length)) :
    ∃ target, World.new (rows source (construct_sound source nameBudget world accepted).2.2 names)
        nameBudget = ok (.Ok target) ∧
      ∀ clauses budget, World.evaluate target (guard source names clauses) budget =
        World.evaluate world clauses budget := by
  have checked := construct_sound source nameBudget world accepted
  refine ⟨⟨rows source checked.2.2 names⟩, construct source checked.2.2 names _ checked.2.1, ?_⟩
  intro clauses budget
  rw [evaluate]
  rcases world with ⟨worldRows⟩
  cases checked.1
  rfl

end NameWorld.Reindexing

/-- info: 'NameWorld.Reindexing.length_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.length_rows

/-- info: 'NameWorld.Reindexing.shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.shape

/-- info: 'NameWorld.Reindexing.targetName_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.targetName_surjective

/-- info: 'NameWorld.Reindexing.cell_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.cell_target

/-- info: 'NameWorld.Reindexing.validated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.validated

/-- info: 'NameWorld.Reindexing.index_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.index_valid

/-- info: 'NameWorld.Reindexing.index_invalid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.index_invalid

/-- info: 'NameWorld.Reindexing.index_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.index_bound

/-- info: 'NameWorld.Reindexing.index_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.index_inverse

/-- info: 'NameWorld.Reindexing.index_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.index_comp

/-- info: 'NameWorld.Reindexing.atom_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.atom_inverse

/-- info: 'NameWorld.Reindexing.atom_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.atom_comp

/-- info: 'NameWorld.Reindexing.guard_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.guard_inverse

/-- info: 'NameWorld.Reindexing.guard_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.guard_comp

/-- info: 'NameWorld.Reindexing.atom_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.atom_value

/-- info: 'NameWorld.Reindexing.clause_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.clause_model

/-- info: 'NameWorld.Reindexing.guard_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.guard_model

/-- info: 'NameWorld.Reindexing.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.evaluate

/-- info: 'NameWorld.Reindexing.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.construct

/-- info: 'NameWorld.Reindexing.accepted_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.accepted_transport
