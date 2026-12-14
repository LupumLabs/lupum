import Intuit.Cnf.Buffer
import MinervaOrder.IntuitionisticCNF

/-! Flat tables represent clauses through exclusive ends and signed indices. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

abbrev Clauses := CNF.Clauses ℕ

def decode : cnf.Literal → CNF.Literal ℕ
  | .Positive index => .pos index.val
  | .Negative index => .neg index.val

def clauseValues : cnf.Clause → List cnf.Literal
  | .Unit a => [a]
  | .Binary a b => [a, b]
  | .Ternary a b c => [a, b, c]

def positions (start : ℕ) : Clauses → List ℕ
  | [] => []
  | clause :: rest => (start + clause.length) :: positions (start + clause.length) rest

theorem positions_length (start : ℕ) (clauses : Clauses) :
    (positions start clauses).length = clauses.length := by
  induction clauses generalizing start with
  | nil => rfl
  | cons clause rest ih => simp only [positions, List.length_cons, ih]

theorem positions_append (start : ℕ) (left right : Clauses) :
    positions start (left ++ right) = positions start left ++ positions (start + left.flatten.length) right := by
  induction left generalizing start with
  | nil => simp [positions]
  | cons clause rest ih =>
    simp only [List.cons_append, positions, ih, List.flatten_cons, List.length_append]
    simp only [Nat.add_assoc]

structure Emitted (cursor : cnf.Cursor) (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (clauses : Clauses) (next : cnf.Cursor) (afterEnds : Slice Std.Usize)
    (afterLiterals : Slice cnf.Literal) : Prop where
  clause : next.clause.val = cursor.clause.val + clauses.length
  literal : next.literal.val = cursor.literal.val + clauses.flatten.length
  contents : ∃ endCells literalCells,
    endCells.map (fun cell : Std.Usize => cell.val) = positions cursor.literal.val clauses ∧
    literalCells.map decode = clauses.flatten ∧
    afterEnds = patch ends cursor.clause.val endCells ∧
    afterLiterals = patch literals cursor.literal.val literalCells

theorem Emitted.lengths {cursor next : cnf.Cursor} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {clauses : Clauses}
    (written : Emitted cursor ends literals clauses next afterEnds afterLiterals) :
    afterEnds.val.length = ends.val.length ∧ afterLiterals.val.length = literals.val.length := by
  obtain ⟨_, _, _, _, rfl, rfl⟩ := written.contents
  exact ⟨patch_length .., patch_length ..⟩

theorem emitted_empty (cursor : cnf.Cursor) (ends : Slice Std.Usize) (literals : Slice cnf.Literal) :
    Emitted cursor ends literals [] cursor ends literals := by
  exact ⟨by simp, by simp, [], [], rfl, rfl, rfl, rfl⟩

theorem Emitted.append {cursor middle next : cnf.Cursor}
    {ends middleEnds afterEnds : Slice Std.Usize}
    {literals middleLiterals afterLiterals : Slice cnf.Literal} {left right : Clauses}
    (first : Emitted cursor ends literals left middle middleEnds middleLiterals)
    (second : Emitted middle middleEnds middleLiterals right next afterEnds afterLiterals) :
    Emitted cursor ends literals (left ++ right) next afterEnds afterLiterals := by
  obtain ⟨e1, l1, ends1, literals1, storedEnds1, storedLiterals1⟩ := first.contents
  obtain ⟨e2, l2, ends2, literals2, storedEnds2, storedLiterals2⟩ := second.contents
  have endLength : e1.length = left.length := by
    have := congrArg List.length ends1
    simpa only [List.length_map, positions_length] using this
  have literalLength : l1.length = left.flatten.length := by
    have := congrArg List.length literals1
    simpa only [List.length_map] using this
  refine ⟨?_, ?_, e1 ++ e2, l1 ++ l2, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, second.clause, first.clause]; omega
  · simp only [List.flatten_append, List.length_append, second.literal, first.literal]; omega
  · simp only [List.map_append, ends1, ends2, positions_append, first.literal]
  · simp only [List.map_append, literals1, literals2, List.flatten_append]
  · rw [patch_append, endLength, ←first.clause, ←storedEnds1, ←storedEnds2]
  · rw [patch_append, literalLength, ←first.literal, ←storedLiterals1, ←storedLiterals2]

theorem Emitted.prefixes {cursor next : cnf.Cursor} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {clauses : Clauses}
    (written : Emitted cursor ends literals clauses next afterEnds afterLiterals)
    (clauseStart : cursor.clause.val = 0) (literalStart : cursor.literal.val = 0)
    (endCapacity : clauses.length ≤ ends.val.length)
    (literalCapacity : clauses.flatten.length ≤ literals.val.length) :
    (afterEnds.val.take clauses.length).map (fun cell => cell.val) = positions 0 clauses ∧
      (afterLiterals.val.take clauses.flatten.length).map decode = clauses.flatten := by
  obtain ⟨e, l, endsValues, literalValues, storedEnds, storedLiterals⟩ := written.contents
  have endLength : e.length = clauses.length := by
    have := congrArg List.length endsValues
    simpa only [List.length_map, positions_length] using this
  have literalLength : l.length = clauses.flatten.length := by
    have := congrArg List.length literalValues
    simpa only [List.length_map] using this
  rw [clauseStart] at storedEnds
  rw [literalStart] at endsValues storedLiterals
  constructor
  · rw [storedEnds, ←endLength, patch_prefix ends e (by omega)]
    exact endsValues
  · rw [storedLiterals, ←literalLength, patch_prefix literals l (by omega)]
    exact literalValues

theorem Emitted.tails {cursor next : cnf.Cursor} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {clauses : Clauses}
    (written : Emitted cursor ends literals clauses next afterEnds afterLiterals)
    (clauseStart : cursor.clause.val = 0) (literalStart : cursor.literal.val = 0)
    (endCapacity : clauses.length ≤ ends.val.length)
    (literalCapacity : clauses.flatten.length ≤ literals.val.length) :
    (∀ i, clauses.length ≤ i → afterEnds.val.getD i 0#usize = ends.val.getD i 0#usize) ∧
      ∀ i, clauses.flatten.length ≤ i → afterLiterals.val.getD i (.Positive 0#usize) =
        literals.val.getD i (.Positive 0#usize) := by
  obtain ⟨e, l, endsValues, literalValues, storedEnds, storedLiterals⟩ := written.contents
  have endLength : e.length = clauses.length := by
    have := congrArg List.length endsValues
    simpa only [List.length_map, positions_length] using this
  have literalLength : l.length = clauses.flatten.length := by
    have := congrArg List.length literalValues
    simpa only [List.length_map] using this
  constructor
  · intro i hi
    rw [storedEnds, clauseStart, patch_getD ends 0#usize 0 e (by omega)]
    simp only [Nat.zero_add, endLength]
    rw [if_neg (by omega)]
  · intro i hi
    rw [storedLiterals, literalStart, patch_getD literals (.Positive 0#usize) 0 l (by omega)]
    simp only [Nat.zero_add, literalLength]
    rw [if_neg (by omega)]

end Intuit.Cnf

/-- info: 'Intuit.Cnf.positions_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Cnf.positions_length

/-- info: 'Intuit.Cnf.positions_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Cnf.positions_append

/-- info: 'Intuit.Cnf.Emitted.lengths' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Cnf.Emitted.lengths

/-- info: 'Intuit.Cnf.emitted_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Cnf.emitted_empty

/-- info: 'Intuit.Cnf.Emitted.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Emitted.append

/-- info: 'Intuit.Cnf.Emitted.prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Emitted.prefixes

/-- info: 'Intuit.Cnf.Emitted.tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Emitted.tails
