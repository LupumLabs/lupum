import Minerva.Verification.LexicalCapture

/-! Shadowing and remapped capture reads on canonical generated views. -/

namespace Minerva.Verification.LexicalCapture.Examples

open Aeneas Aeneas.Std Result vav_core Minerva.Process
open Vav.Telescope Vav.TelescopeSubstitution

private def source : telescope.Context :=
  ⟨⟨[.Boolean, .Boolean], by simp; scalar_tac⟩⟩

private def target : telescope.Context :=
  ⟨⟨[.Boolean], by simp; scalar_tac⟩⟩

private def capture (selected : Fin 2) : telescope.substitution.View :=
  ⟨target, ⟨[.Parameter (Usize.ofNatCore selected.val (by scalar_tac))], by simp; scalar_tac⟩,
    ⟨[.Boolean false, .Boolean true], by simp; scalar_tac⟩⟩

private theorem capture_valid (selected : Fin 2) : Vav.TelescopeView.Valid (capture selected) := by
  refine ⟨source, ?_, ?_, ?_, ?_⟩
  · intro index inside
    have choices : index.val = 0 ∨ index.val = 1 := by simp [source] at inside; omega
    rcases choices with same | same <;> simp [FieldValid, source, same]
  · intro index inside
    have zero : index.val = 0 := by simp [capture, target] at inside; omega
    simp [FieldValid, capture, target, zero]
  · refine ⟨rfl, ?_⟩
    intro index inside
    have zero : index.val = 0 := by simp [capture, target] at inside; omega
    have choices : selected.val = 0 ∨ selected.val = 1 := by omega
    rcases choices with same | same <;>
      simp [Model.FieldFits, Model.infer, Model.expected, Model.fieldType, source, capture, target,
        zero, same]
  · refine ⟨rfl, ?_⟩
    intro index inside
    have choices : index.val = 0 ∨ index.val = 1 := by simp [source] at inside; omega
    rcases choices with same | same <;> simp [ValueValid, source, capture, same]

private def named (label : String) (selected : Fin 2) : NamedView String :=
  ⟨capture selected, capture_valid selected, [label], rfl⟩

private def forest : Lexical.Forest 3 where
  parent scope := if scope.val = 0 then none else some 0
  decreases := by
    intro scope ancestor edge
    split at edge
    · contradiction
    · cases Option.some.inj edge
      simp only [Fin.val_zero]
      omega

private def scopes (scope : Fin 3) : NamedView String :=
  if scope.val = 0 then named "permit" 0
  else if scope.val = 1 then named "permit" 1 else named "other" 1

private theorem capture_read (selected : Fin 2) :
    telescope.substitution.View.get (capture selected) 0#usize =
      ok ([telescope.Value.Boolean false, .Boolean true][selected.val]?) := by
  have choices : selected.val = 0 ∨ selected.val = 1 := by omega
  rcases choices with same | same <;>
    simp only [same, List.getElem?_cons_zero, List.getElem?_cons_succ] <;>
    apply Vav.TelescopeView.get_inside _ _ (by simp [capture]) <;>
    simp [capture, Model.evaluate, same]

private theorem values_at_zero (selected : Fin 2) :
    (Vav.TelescopeView.values (capture selected) (capture_valid selected)).val[0]? =
      [telescope.Value.Boolean false, .Boolean true][selected.val]? := by
  have exactRead := Vav.TelescopeView.get_spec (capture selected) (capture_valid selected) 0#usize
  rw [capture_read] at exactRead
  exact (Result.ok.inj exactRead).symm

theorem nearest_shadow_retains_value :
    readName forest scopes "permit" 1 = ok (some (.Boolean true)) ∧
    readName forest scopes "permit" 0 = ok (some (.Boolean false)) := by
  simp [readName_exact, Lexical.resolve, Lexical.lookup, List.findIdx?_cons, forest, scopes,
    named, values_at_zero]

theorem parent_fallback_and_sibling_privacy :
    readName forest scopes "permit" 2 = ok (some (.Boolean false)) ∧
    readName forest scopes "other" 1 = ok none := by
  simp [readName_exact, Lexical.resolve, Lexical.lookup, List.findIdx?_cons, forest, scopes,
    named, values_at_zero]

theorem target_slot_is_not_source_slot :
    (resolve forest scopes "permit" 1).map coordinate = some (1, 0) ∧
    readName forest scopes "permit" 1 = ok (some (.Boolean true)) ∧
    (capture 1).input.val[0]? = some (.Boolean false) := by
  refine ⟨?_, nearest_shadow_retains_value.1, rfl⟩
  simp [resolve_exact, Lexical.resolve, Lexical.lookup, List.findIdx?_cons, forest, scopes, named]

theorem injective_rename_retains_value :
    readName forest (fun scope => (scopes scope).rename (fun label => (label, true)))
      ("permit", true) 1 = ok (some (.Boolean true)) := by
  rw [readName_rename forest scopes _ (by intro left right same; exact congrArg Prod.fst same)]
  exact nearest_shadow_retains_value.1

theorem unknown_name_is_missing :
    readName forest scopes "unknown" 1 = ok none := by
  simp [readName_exact, Lexical.resolve, Lexical.lookup, List.findIdx?_cons, forest, scopes, named]

end Minerva.Verification.LexicalCapture.Examples

/-- info: 'Minerva.Verification.LexicalCapture.Examples.nearest_shadow_retains_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.Examples.nearest_shadow_retains_value
/-- info: 'Minerva.Verification.LexicalCapture.Examples.parent_fallback_and_sibling_privacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.Examples.parent_fallback_and_sibling_privacy
/-- info: 'Minerva.Verification.LexicalCapture.Examples.target_slot_is_not_source_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.Examples.target_slot_is_not_source_slot
/-- info: 'Minerva.Verification.LexicalCapture.Examples.injective_rename_retains_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.Examples.injective_rename_retains_value
/-- info: 'Minerva.Verification.LexicalCapture.Examples.unknown_name_is_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.Examples.unknown_name_is_missing
