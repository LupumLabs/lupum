import Intuit.Cnf.Soundness

/-! Encoded tables have nonempty bounded clauses and checked variable indices. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std intuit MinervaOrder.Intuitionistic.Finite

def literalIndex : CNF.Literal ℕ → ℕ
  | .pos index | .neg index => index

theorem gate_width (atoms position : ℕ) (node : formula.Node) :
    ∀ clause ∈ gate atoms position node, 0 < clause.length ∧ clause.length ≤ 3 := by
  cases node <;> simp [gate]

theorem gates_width (atoms : ℕ) (nodes : Slice formula.Node) (count : ℕ) :
    ∀ clause ∈ gates atoms nodes count, 0 < clause.length ∧ clause.length ≤ 3 := by
  intro clause member
  obtain ⟨i, _, inside⟩ := List.mem_flatMap.mp member
  exact gate_width atoms i (nodes.val.getD i .Bottom) clause inside

theorem asserted_width (F : formula.Formula) :
    ∀ clause ∈ asserted F, 0 < clause.length ∧ clause.length ≤ 3 := by
  intro clause member
  rcases List.mem_append.mp member with earlier | root
  · exact gates_width F.atoms.val F.nodes F.nodes.val.length clause earlier
  · simp only [List.mem_singleton] at root
    subst clause
    change (0 : ℕ) < 1 ∧ 1 ≤ 3
    decide

theorem positions_positive (start : ℕ) (clauses : Clauses)
    (nonempty : ∀ clause ∈ clauses, 0 < clause.length) :
    ∀ stop ∈ positions start clauses, start < stop := by
  induction clauses generalizing start with
  | nil => simp [positions]
  | cons clause rest ih =>
    have head := nonempty clause (by simp)
    have tail := ih (start + clause.length) (fun c hc => nonempty c (by simp [hc]))
    intro stop member
    rcases List.mem_cons.mp member with rfl | member
    · omega
    · have := tail stop member
      omega

theorem positions_ordered (start : ℕ) (clauses : Clauses)
    (nonempty : ∀ clause ∈ clauses, 0 < clause.length) :
    (positions start clauses).Pairwise (· < ·) := by
  induction clauses generalizing start with
  | nil => simp [positions]
  | cons clause rest ih =>
    have tail : ∀ c ∈ rest, 0 < c.length := fun c hc => nonempty c (by simp [hc])
    exact List.pairwise_cons.mpr ⟨positions_positive (start + clause.length) rest tail, ih _ tail⟩

theorem numbered_bounded {atoms count : ℕ} (source : CNF.Clauses (Program.Variable (Fin atoms) count)) :
    ∀ literal ∈ (CNF.rename number source).flatten, literalIndex literal < atoms + count := by
  intro literal member
  obtain ⟨clause, clauseMember, literalMember⟩ := List.mem_flatten.mp member
  obtain ⟨originalClause, _, rfl⟩ := List.mem_map.mp clauseMember
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp literalMember
  cases original with
  | pos x | neg x =>
    cases x with
    | inl atom => change atom.val < atoms + count; have := atom.isLt; omega
    | inr output => change atoms + output.val < atoms + count; have := output.isLt; omega

theorem Encoded.shape {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {table : cnf.Cnf} {limits : error.Limits}
    (encoded : Encoded F ends literals table afterEnds afterLiterals) (ready : Ready F ends literals limits)
    (valid : Formula.Valid F.atoms.val F.nodes) (nonempty : 0 < F.nodes.val.length) :
    (∀ stop ∈ table.ends.val.map (fun cell => cell.val), 0 < stop) ∧
      (table.ends.val.map (fun cell => cell.val)).Pairwise (· < ·) ∧
      (∃ earlier, table.ends.val.map (fun cell => cell.val) = earlier ++ [table.literals.val.length]) ∧
      (∀ literal ∈ table.literals.val, literalIndex (decode literal) < table.«variables».val) ∧
      ∀ clause ∈ Cnf.clauses table, 0 < clause.length ∧ clause.length ≤ 3 := by
  have tables := encoded.tables ready
  have widths := asserted_width F
  have literalLength : table.literals.val.length = (asserted F).flatten.length := by
    have := congrArg List.length tables.2
    simpa only [List.length_map] using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [tables.1]
    exact positions_positive 0 (asserted F) (fun c hc => (widths c hc).1)
  · rw [tables.1]
    exact positions_ordered 0 (asserted F) (fun c hc => (widths c hc).1)
  · rw [tables.1, literalLength]
    refine ⟨positions 0 (gates F.atoms.val F.nodes F.nodes.val.length), ?_⟩
    simp [asserted, positions_append, positions]
  · intro literal member
    have found : decode literal ∈ (asserted F).flatten := by
      rw [←tables.2]
      exact List.mem_map.mpr ⟨literal, member, rfl⟩
    rw [←numbered_asserted F valid nonempty] at found
    rw [encoded.«variables»]
    exact numbered_bounded _ _ found
  · rw [encoded.clauses ready]
    exact widths

end Intuit.Cnf

/-- info: 'Intuit.Cnf.gate_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.gate_width

/-- info: 'Intuit.Cnf.gates_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.gates_width

/-- info: 'Intuit.Cnf.asserted_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.asserted_width

/-- info: 'Intuit.Cnf.positions_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.positions_positive

/-- info: 'Intuit.Cnf.positions_ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.positions_ordered

/-- info: 'Intuit.Cnf.numbered_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.numbered_bounded

/-- info: 'Intuit.Cnf.Encoded.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Encoded.shape
