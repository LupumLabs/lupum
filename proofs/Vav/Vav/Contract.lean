import Vav.Proofs
import Vav.Checker.Indexed

namespace Vav

open Aeneas Aeneas.Std Result vav_core
open Checker

theorem checked_lowering (expression : core.Expression) (scope : Fin 9)
    (term : core.Term) (arity : Usize) (bytes : Slice U8)
    (inScope : sourceScoped scope.val expression)
    (lowered : core.lower expression = ok term)
    (accepted : check.validate term
      (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes = ok (.Ok ())) :
    targetScoped scope.val term ∧ targetNodes term ≤ 3 * sourceNodes expression ∧
      (∀ inputs, targetMeaning term inputs = sourceMeaning expression inputs) ∧
      Slice.len bytes ≤ 262144#usize ∧ arity.val = scope.val ∧
      ∃ parsed, TermSpells bytes.val 0 term parsed ∧
        MaximalRun IsWhitespace bytes.val parsed bytes.length := by
  obtain ⟨actual, returned, scopePreserved, size, meaning⟩ := lower_admitted expression scope inScope
  rw [lowered] at returned
  cases returned
  obtain ⟨bounded, sameArity, spelling⟩ := (validate_term_iff term _ arity bytes).mp accepted
  exact ⟨scopePreserved, size, meaning, bounded,
    by simp only [sameArity, Usize.ofNatCore_val_eq], spelling⟩

/-- A computational indexed subject tied to the actual extracted calls and input bytes. -/
structure CheckedLowering (expression : core.Expression) (scope : Fin 9)
    (term : core.Term) (arity : Usize) (bytes : Slice U8) where
  source_scoped : sourceScoped scope.val expression
  lowered : core.lower expression = ok term
  accepted : check.validate term
    (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes = ok (.Ok ())
  indexed : Indexed.Term arity.val
  encodes : Indexed.Encodes term indexed
  byte_bound : Slice.len bytes ≤ 262144#usize
  arity_eq : arity.val = scope.val
  node_bound : Indexed.nodes indexed ≤ 3 * sourceNodes expression
  meaning : ∀ numbered inputs, Indexed.InputsAgree numbered inputs →
    Indexed.eval indexed inputs = sourceMeaning expression numbered
  spelling : ∃ parsed, IndexedSpells bytes.val 0 indexed parsed ∧
    MaximalRun IsWhitespace bytes.val parsed bytes.length

namespace CheckedLowering

universe u

/-- Scope determines the data field; no existential witness is selected. -/
def ofResults (expression : core.Expression) (scope : Fin 9)
    (term : core.Term) (arity : Usize) (bytes : Slice U8)
    (inScope : sourceScoped scope.val expression)
    (lowered : core.lower expression = ok term)
    (accepted : check.validate term
      (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes = ok (.Ok ())) :
    CheckedLowering expression scope term arity bytes := by
  have facts :=
    checked_lowering expression scope term arity bytes inScope lowered accepted
  have outputScope : targetScoped arity.val term := by
    obtain ⟨scopePreserved, _, _, _, sameArity, _⟩ := facts
    rw [sameArity]
    exact scopePreserved
  let encoding := Indexed.ofScoped_encodes term outputScope
  refine {
    source_scoped := inScope
    lowered := lowered
    accepted := accepted
    indexed := Indexed.ofScoped term outputScope
    encodes := encoding
    byte_bound := facts.2.2.2.1
    arity_eq := facts.2.2.2.2.1
    node_bound := ?_
    meaning := ?_
    spelling := ?_
  }
  · rw [encoding.nodes_eq]
    exact facts.2.1
  · intro numbered inputs agree
    exact (Indexed.meaning_corresponds encoding agree).symm.trans (facts.2.2.1 numbered)
  · obtain ⟨parsed, spelling, suffix⟩ := facts.2.2.2.2.2
    exact ⟨parsed, (encoded_spelling encoding bytes.val 0 parsed).mp spelling, suffix⟩

variable {expression : core.Expression} {scope : Fin 9} {term : core.Term}
  {arity : Usize} {bytes : Slice U8}

theorem indexed_unique (first second : CheckedLowering expression scope term arity bytes) :
    first.indexed = second.indexed := first.encodes.unique second.encodes

/-- The supplied family may retain data and observe the exact indexed syntax. -/
def transport (first second : CheckedLowering expression scope term arity bytes)
    (Family : Indexed.Term arity.val → Sort u) (witness : Family first.indexed) :
    Family second.indexed :=
  cast (congrArg Family (first.indexed_unique second)) witness

theorem transport_self (checked : CheckedLowering expression scope term arity bytes)
    (Family : Indexed.Term arity.val → Sort u) (witness : Family checked.indexed) :
    checked.transport checked Family witness = witness := by
  simp [transport]

theorem transport_roundtrip
    (first second : CheckedLowering expression scope term arity bytes)
    (Family : Indexed.Term arity.val → Sort u) (witness : Family first.indexed) :
    second.transport first Family (first.transport second Family witness) = witness := by
  simp [transport]

theorem transport_compose
    (first second third : CheckedLowering expression scope term arity bytes)
    (Family : Indexed.Term arity.val → Sort u) (witness : Family first.indexed) :
    second.transport third Family (first.transport second Family witness) =
      first.transport third Family witness := by
  simp [transport]

end CheckedLowering

theorem checked_indexed_lowering (expression : core.Expression) (scope : Fin 9)
    (term : core.Term) (arity : Usize) (bytes : Slice U8)
    (inScope : sourceScoped scope.val expression)
    (lowered : core.lower expression = ok term)
    (accepted : check.validate term
      (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes = ok (.Ok ())) :
    Slice.len bytes ≤ 262144#usize ∧ arity.val = scope.val ∧
      ∃ indexed : Indexed.Term arity.val,
        Indexed.Encodes term indexed ∧ Indexed.nodes indexed ≤ 3 * sourceNodes expression ∧
        (∀ numbered inputs, Indexed.InputsAgree numbered inputs →
          Indexed.eval indexed inputs = sourceMeaning expression numbered) ∧
        ∃ parsed, IndexedSpells bytes.val 0 indexed parsed ∧
          MaximalRun IsWhitespace bytes.val parsed bytes.length := by
  let checked := CheckedLowering.ofResults expression scope term arity bytes inScope lowered accepted
  exact ⟨checked.byte_bound, checked.arity_eq, checked.indexed, checked.encodes,
    checked.node_bound, checked.meaning, checked.spelling⟩

end Vav

/-- info: 'Vav.checked_lowering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.checked_lowering

/-- info: 'Vav.checked_indexed_lowering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.checked_indexed_lowering

/-- info: 'Vav.CheckedLowering.ofResults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.ofResults

/-- info: 'Vav.CheckedLowering.indexed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.indexed_unique

/-- info: 'Vav.CheckedLowering.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.transport

/-- info: 'Vav.CheckedLowering.transport_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.transport_self

/-- info: 'Vav.CheckedLowering.transport_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.transport_roundtrip

/-- info: 'Vav.CheckedLowering.transport_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.transport_compose
