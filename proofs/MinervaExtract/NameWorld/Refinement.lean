import NameWorld.Evaluation

/-! Exact positive forcing and work refusal for the generated evaluator. -/

namespace NameWorld

open Aeneas Aeneas.Std Result
open name_world
open MinervaOrder.NameConstraints

def RepresentsClause (n : ℕ) (raw : List name_world.Atom) (c : MinervaOrder.NameConstraints.Clause (Fin n)) : Prop :=
  List.Forall₂ (fun a b => decoded n a = .ok b) raw c

def Represents (n : ℕ) (raw : List name_world.Clause) (g : Guard (Fin n)) : Prop :=
  List.Forall₂ (fun a b => RepresentsClause n a.atoms.val b) raw g

theorem clause_model (rows : Rows) (valid : Validated rows)
    {raw : List name_world.Atom} {c : MinervaOrder.NameConstraints.Clause (Fin rows.val.length)}
    (named : RepresentsClause rows.val.length raw c) (remaining : ℕ) (enabled : Bool) :
    clauseModel (atomValue rows valid) raw remaining enabled =
      if c.length ≤ remaining then
        .ok (enabled && (table rows valid).clause c, remaining - c.length)
      else .error .WorkBudget := by
  induction named generalizing remaining enabled with
  | nil => simp [clauseModel, Table.clause]
  | @cons a b raw c hab _ ih =>
    have ha : atomValue rows valid a = .ok ((table rows valid).atom b) := by
      simp [atomValue, hab, Except.map]
    by_cases hz : remaining = 0
    · subst remaining
      simp [clauseModel]
    · have hlen : c.length + 1 ≤ remaining ↔ c.length ≤ remaining - 1 := by omega
      have hsub : remaining - 1 - c.length = remaining - (c.length + 1) := by omega
      simp only [clauseModel, hz, ite_false, ha, ih, List.length_cons, hlen]
      split <;> simp [Table.clause, Bool.and_assoc, hsub]

theorem guard_model (rows : Rows) (valid : Validated rows)
    {raw : List name_world.Clause} {g : Guard (Fin rows.val.length)}
    (named : Represents rows.val.length raw g) (remaining : ℕ) (enabled : Bool) :
    guardModel (atomValue rows valid) raw remaining enabled =
      if Table.work g ≤ remaining then .ok (enabled || (table rows valid).guard g)
      else .error .WorkBudget := by
  induction named generalizing remaining enabled with
  | nil => simp [guardModel, Table.work, Table.guard]
  | @cons a b raw g hab _ ih =>
    have hw : Table.work (b :: g) = b.length + 1 + Table.work g := by
      simp [Table.work]
    by_cases hz : remaining = 0
    · subst remaining
      simp [guardModel, hw]
    · simp only [guardModel, hz, ite_false, clause_model rows valid hab, hw]
      by_cases hc : b.length ≤ remaining - 1
      · simp only [hc, ite_true, Bool.true_and, ih]
        have hlen : b.length + 1 + Table.work g ≤ remaining ↔
            Table.work g ≤ remaining - 1 - b.length := by omega
        simp only [hlen]
        split <;> simp [Table.guard, Bool.or_assoc]
      · have hlen : ¬b.length + 1 + Table.work g ≤ remaining := by omega
        simp [hc, hlen]

/-- The budget is the exact number of clauses and atoms, independent of truth values. -/
theorem evaluate_exact (rows : Rows) (valid : Validated rows)
    (clauses : Slice name_world.Clause) (g : Guard (Fin rows.val.length))
    (named : Represents rows.val.length clauses.val g) (budget : Std.Usize) :
    World.evaluate ⟨rows⟩ clauses budget = ok
      (if Table.work g ≤ budget.val then .Ok ((table rows valid).guard g) else .Err .WorkBudget) := by
  obtain ⟨r, hr, hp⟩ := evaluate rows valid clauses budget
  rw [guard_model rows valid named] at hp
  by_cases hb : Table.work g ≤ budget.val
  · simp only [hb, ite_true, Bool.false_or] at hp ⊢
    cases r with
    | Err e => cases hp
    | Ok b =>
      have he : b = (table rows valid).guard g := Except.ok.inj hp
      subst b
      exact hr
  · simp only [hb, ite_false] at hp ⊢
    cases r with
    | Ok b => cases hp
    | Err e =>
      have he : e = .WorkBudget := Except.error.inj hp
      subst e
      exact hr

theorem evaluate_forces (rows : Rows) (valid : Validated rows)
    (clauses : Slice name_world.Clause) (g : Guard (Fin rows.val.length))
    (named : Represents rows.val.length clauses.val g) (budget : Std.Usize)
    (bounded : Table.work g ≤ budget.val) :
    World.evaluate ⟨rows⟩ clauses budget = ok (.Ok true) ↔ Guard.Forces (table rows valid).world g := by
  rw [evaluate_exact rows valid clauses g named budget, if_pos bounded]
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Table.guard_iff]

theorem evaluate_refuses_work (rows : Rows) (valid : Validated rows)
    (clauses : Slice name_world.Clause) (g : Guard (Fin rows.val.length))
    (named : Represents rows.val.length clauses.val g) (budget : Std.Usize)
    (exceeded : budget.val < Table.work g) :
    World.evaluate ⟨rows⟩ clauses budget = ok (.Err .WorkBudget) := by
  rw [evaluate_exact rows valid clauses g named budget, if_neg (by omega)]

/-- The constructor's accepted table supplies the evaluator's semantic world. -/
theorem constructed_forces (rows : Rows) (nameBudget : Std.Usize) (world : name_world.World)
    (accepted : World.new rows nameBudget = ok (.Ok world))
    (clauses : Slice name_world.Clause) (g : Guard (Fin rows.val.length))
    (named : Represents rows.val.length clauses.val g) (budget : Std.Usize)
    (bounded : Table.work g ≤ budget.val) :
    World.evaluate world clauses budget = ok (.Ok true) ↔
      Guard.Forces (table rows (construct_sound rows nameBudget world accepted).2.2).world g := by
  have hs := construct_sound rows nameBudget world accepted
  rcases world with ⟨worldRows⟩
  cases hs.1
  exact evaluate_forces _ hs.2.2 clauses g named budget bounded

end NameWorld

/-- info: 'NameWorld.clause_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.clause_model

/-- info: 'NameWorld.guard_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.guard_model

/-- info: 'NameWorld.evaluate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.evaluate_exact

/-- info: 'NameWorld.evaluate_forces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.evaluate_forces

/-- info: 'NameWorld.evaluate_refuses_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.evaluate_refuses_work

/-- info: 'NameWorld.constructed_forces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.constructed_forces
