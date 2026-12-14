import Minerva.Process.Lexical.Basic

/-! Small semantic witnesses for the named component expression boundary. -/

namespace Minerva.Process.Lexical.Examples

private def scopes : Forest 3 where
  parent scope := if scope.val = 0 then none else some 0
  decreases := by
    intro scope ancestor edge
    split at edge
    · contradiction
    · cases Option.some.inj edge
      simp only [Fin.val_zero]
      omega

private def names (scope : Fin 3) : List String :=
  if scope.val = 0 then ["permit", "root"]
  else if scope.val = 1 then ["permit"] else ["sibling"]

private def sorts (scope : Fin 3) (_ : ℕ) : ℕ :=
  if scope.val = 1 then 2 else 1

theorem nearest_and_ancestor :
    resolve scopes (fun s => lookup (names s) "permit") 1 = some (1, 0) ∧
    resolve scopes (fun s => lookup (names s) "root") 1 = some (0, 1) := by
  simp [resolve, scopes, names, lookup, List.findIdx?_cons]

theorem sibling_is_private :
    resolve scopes (fun s => lookup (names s) "sibling") 1 = none ∧
    resolve scopes (fun s => lookup (names s) "sibling") 2 = some (2, 0) := by
  simp [resolve, scopes, names, lookup, List.findIdx?_cons]

/-- The root has the requested sort, but the nearer declaration shadows it. -/
theorem wrong_sort_does_not_fall_through :
    checkSort sorts 1 (resolve scopes (fun s => lookup (names s) "permit") 1) = none ∧
    checkSort sorts 1 (resolve scopes (fun s => lookup (names s) "permit") 0) =
      some (0, 0) := by
  simp [resolve, scopes, names, lookup, List.findIdx?_cons, checkSort, sorts]

/-- Collapsing distinct names can change the returned coordinate. -/
theorem noninjective_renaming_changes_resolution :
    resolve scopes (fun s => lookup (names s) "root") 1 = some (0, 1) ∧
    resolve scopes (fun s => lookup ((names s).map (fun _ => "x")) "x") 1 =
      some (1, 0) := by
  simp [resolve, scopes, names, lookup, List.findIdx?_cons]

/-- Collisions outside the admitted vocabulary do not require global injectivity. -/
theorem finite_encoding_suffices :
    (¬Function.Injective (fun n : ℕ => n % 2)) ∧
    lookup ([0, 1].map (fun n : ℕ => n % 2)) 1 = lookup [0, 1] 1 := by
  constructor
  · intro injective
    have impossible := injective (show 0 % 2 = 2 % 2 by decide)
    omega
  · apply lookup_encode
    intro entry member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide

/-- Injectivity on declarations alone does not protect an unknown query. -/
theorem unknown_query_collision :
    lookup [0, 1] 2 = none ∧
    lookup ([0, 1].map (fun n : ℕ => n % 2)) (2 % 2) = some 0 := by
  decide

/-- A shared spelling/symbol does not identify declarations in different scopes. -/
theorem symbols_are_not_resource_coordinates :
    resolve scopes (fun s => lookup ((names s).map (fun n => if n = "permit" then 0 else 1)) 0) 0 =
      some (0, 0) ∧
    resolve scopes (fun s => lookup ((names s).map (fun n => if n = "permit" then 0 else 1)) 0) 1 =
      some (1, 0) := by
  simp [resolve, scopes, names, lookup, List.findIdx?_cons]

end Minerva.Process.Lexical.Examples

/-- info: 'Minerva.Process.Lexical.Examples.nearest_and_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.Examples.nearest_and_ancestor

/-- info: 'Minerva.Process.Lexical.Examples.sibling_is_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.Examples.sibling_is_private

/-- info: 'Minerva.Process.Lexical.Examples.wrong_sort_does_not_fall_through' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.Examples.wrong_sort_does_not_fall_through

/-- info: 'Minerva.Process.Lexical.Examples.noninjective_renaming_changes_resolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.Examples.noninjective_renaming_changes_resolution

/-- info: 'Minerva.Process.Lexical.Examples.finite_encoding_suffices' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.Examples.finite_encoding_suffices
/-- info: 'Minerva.Process.Lexical.Examples.unknown_query_collision' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.Examples.unknown_query_collision
/-- info: 'Minerva.Process.Lexical.Examples.symbols_are_not_resource_coordinates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.Examples.symbols_are_not_resource_coordinates
