import Minerva.Integration.OpenLanguageSpine

set_option autoImplicit false

/-! The separator. H has `p --x--> p`, `p --x--> q`, `p --y--> p`, and
`q --x--> q`; C has one state with `x` and `y` loops. Both admit every word, so their
open languages agree, but the spoiler wins: after `x` to `q`, C offers `y` and `q` has
none. Apartness therefore never states non-exactness. -/

namespace Minerva.Integration.OpenLanguageSpineExamples

open MinervaOrder.Spine Minerva.Transition.OpenLanguage

/-- Two letters. -/
inductive Letter
  | x
  | y

/-- H of the separator, with `false` for `p` and `true` for `q`. -/
def separatorH : System Bool Letter Unit where
  lts := ⟨fun p l q => (p = false ∧ l = some .x) ∨ (p = false ∧ l = some .y ∧ q = false) ∨
    (p = true ∧ l = some .x ∧ q = true)⟩
  input _ := True
  mark _ := none

/-- C of the separator: one state with an `x` loop and a `y` loop. -/
def separatorC : System Unit Letter Unit where
  lts := ⟨fun _ l _ => l = some .x ∨ l = some .y⟩
  input _ := True
  mark _ := none

theorem separatorH_reach (w : List Letter) : separatorH.Reach false w false := by
  induction w using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton w a ih =>
    cases a with
    | x => exact .letter ih (Or.inl ⟨rfl, rfl⟩)
    | y => exact .letter ih (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem separatorC_reach (w : List Letter) : separatorC.Reach () w () := by
  induction w using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton w a ih =>
    cases a with
    | x => exact .letter ih (Or.inl rfl)
    | y => exact .letter ih (Or.inr rfl)

/-- Both sides of the separator admit every word. -/
theorem separator_open : OpenLanguagesEqual separatorH false separatorC () := fun w =>
  ⟨fun _ => ⟨(), separatorC_reach w⟩, fun _ => ⟨false, separatorH_reach w⟩⟩

/-- The spoiler wins from the starts: no bisimulation relates them. -/
theorem separator_apart : Apart separatorH.lts separatorC.lts false () := by
  refine Apart.left (a := some .x) (p' := true) (Or.inl ⟨rfl, rfl⟩) fun _ _ => ?_
  refine Apart.right (a := some .y) (q' := ()) (Or.inr rfl) fun p' hp' => ?_
  simp [separatorH] at hp'

end Minerva.Integration.OpenLanguageSpineExamples

/-- info: 'Minerva.Integration.OpenLanguageSpineExamples.Letter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpineExamples.Letter

/-- info: 'Minerva.Integration.OpenLanguageSpineExamples.separatorH' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpineExamples.separatorH

/-- info: 'Minerva.Integration.OpenLanguageSpineExamples.separatorC' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpineExamples.separatorC

/-- info: 'Minerva.Integration.OpenLanguageSpineExamples.separatorH_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpineExamples.separatorH_reach

/-- info: 'Minerva.Integration.OpenLanguageSpineExamples.separatorC_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpineExamples.separatorC_reach

/-- info: 'Minerva.Integration.OpenLanguageSpineExamples.separator_open' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpineExamples.separator_open

/-- info: 'Minerva.Integration.OpenLanguageSpineExamples.separator_apart' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpineExamples.separator_apart
