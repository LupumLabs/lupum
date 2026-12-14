import ScopedProbe.Replacement

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe Minerva.Issy

theorem instantiate_empty (body argument : scoped.Term) (empty : body.scope.val = []) :
    issy_scoped_probe.instantiate body argument = ok (.Err .ExpectedBinder) := by
  simp [issy_scoped_probe.instantiate, scoped.Term.instantiate, core.slice.Slice.is_empty,
    Slice.length, alloc.vec.Vec.deref, empty]

theorem instantiate_nonempty_exact (body argument : scoped.Term) (domain : formula.Formula)
    (tail : List formula.Formula) (context : body.scope.val = domain :: tail)
    (bounded : argument.scope.val.length ≤ 32) :
    ∃ copied : alloc.vec.Vec formula.Formula, copied.val = argument.scope.val ∧
      issy_scoped_probe.instantiate body argument =
        (if tail = argument.scope.val then
          if domain = argument.tree.conclusion then (do
            let outcome ← body.tree.replace 0#usize argument.tree
            match outcome with
            | .Ok tree => ok (.Ok ⟨copied, tree⟩)
            | .Err error => ok (.Err error))
          else ok (.Err .TypeMismatch)
        else ok (.Err .ScopeMismatch) : Result (core.result.Result scoped.Term scoped.Error)) := by
  obtain ⟨head, indexed, headValue⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_usize_spec body.scope 0#usize (by simp [context]))
  have headEqual : head = domain := by simpa [context] using headValue
  subst head
  obtain ⟨rest, sliced, restValue, restLength⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_RangeFrom_spec body.scope ⟨1#usize⟩ (by
      change 1 ≤ body.scope.val.length
      simp [context]))
  have restEqual : rest.val = tail := by simpa [context] using restValue
  obtain ⟨copied, copyRun, copiedValue⟩ := copy_scope_exact (alloc.vec.Vec.deref argument.scope) bounded
  have argumentEta : scoped.Tree.mk argument.tree.node argument.tree.conclusion
      argument.tree.nodes argument.tree.depth = argument.tree := by cases argument.tree; rfl
  have scopes : scoped.same_scope rest (alloc.vec.Vec.deref argument.scope) =
      ok (decide (tail = argument.scope.val)) := by
    rw [same_scope_exact]
    simp only [restEqual, alloc.vec.Vec.deref]
  have nonempty : (alloc.vec.Vec.deref body.scope).val ≠ [] := by
    simp [alloc.vec.Vec.deref, context]
  have selected : alloc.vec.Vec.index_usize body.scope 0#usize = ok domain := by
    simpa only [headEqual] using indexed
  refine ⟨copied, copiedValue, ?_⟩
  by_cases same : tail = argument.scope.val
  · by_cases typed : domain = argument.tree.conclusion
    · cases returned : body.tree.replace 0#usize argument.tree with
      | fail error => simp [issy_scoped_probe.instantiate, scoped.Term.instantiate,
          nonempty, sliced, scopes, same, selected, core.cmp.PartialEq.ne.trait_default,
          core.cmp.PartialEq.ne.default, formula.Formula.Insts.CoreCmpPartialEqFormula.eq,
          same_tree_exact, typed, argumentEta, returned]
      | div => simp [issy_scoped_probe.instantiate, scoped.Term.instantiate,
          nonempty, sliced, scopes, same, selected, core.cmp.PartialEq.ne.trait_default,
          core.cmp.PartialEq.ne.default, formula.Formula.Insts.CoreCmpPartialEqFormula.eq,
          same_tree_exact, typed, argumentEta, returned]
      | ok outcome => cases outcome <;>
          simp [issy_scoped_probe.instantiate, scoped.Term.instantiate,
            nonempty, sliced, scopes, same, selected, core.cmp.PartialEq.ne.trait_default,
            core.cmp.PartialEq.ne.default, formula.Formula.Insts.CoreCmpPartialEqFormula.eq,
            same_tree_exact, typed, argumentEta, returned, copyRun] <;> rfl
    · simp [issy_scoped_probe.instantiate, scoped.Term.instantiate,
        nonempty, sliced, scopes, same, selected, core.cmp.PartialEq.ne.trait_default,
        core.cmp.PartialEq.ne.default, formula.Formula.Insts.CoreCmpPartialEqFormula.eq,
        same_tree_exact, typed]
  · simp [issy_scoped_probe.instantiate, scoped.Term.instantiate,
      nonempty, sliced, scopes, same]

theorem instantiate_rep {Γ : List (Minerva.Issy.Formula String)} {p q}
    (body argument : scoped.Term) (bodyProof : Derivation (p :: Γ) q) (argumentProof : Derivation Γ p)
    (bodyRep : ScopedRep body bodyProof) (argumentRep : ScopedRep argument argumentProof) :
    ∃ outcome, issy_scoped_probe.instantiate body argument = ok outcome ∧
      match outcome with
      | .Ok output => ScopedRep output (bodyProof.instantiate argumentProof) ∧
          replacementError bodyProof (instantiation argumentProof) = none
      | .Err error => replacementError bodyProof (instantiation argumentProof) = some error := by
  have context := bodyRep.scope
  cases raw : body.scope.val with
  | nil => simp [raw] at context
  | cons domain tail =>
    rw [raw] at context
    obtain ⟨domainMeaning, tailContext⟩ := List.cons.inj context
    have domainValid := bodyRep.formulas domain (by simp [raw])
    have sameScope : tail = argument.scope.val :=
      scope_injective (fun proposition member => bodyRep.formulas proposition (by simp [raw, member]))
        argumentRep.formulas (tailContext.trans argumentRep.scope.symm)
    have sameType : domain = argument.tree.conclusion :=
      ResourceValid.decode_injective domainValid argumentRep.tree.conclusion_valid
        (domainMeaning.trans argumentRep.tree.conclusion_meaning.symm)
    obtain ⟨copied, copiedValue, run⟩ := instantiate_nonempty_exact body argument domain tail raw argumentRep.bounded
    have contextBound : Γ.length ≤ 32 := by
      rw [← argumentRep.scope, List.length_map]
      exact argumentRep.bounded
    obtain ⟨outcome, returned, contract⟩ := replace_rep bodyRep.tree argumentRep.tree
      (instantiation argumentProof) (fun slot => slot) 0#usize (instantiation_positions argumentProof)
      (by intro r slot; simp)
      (by have := bodyRep.tree.bounds; scalar_tac)
      (by have := bodyRep.tree.bounds; have := argumentRep.tree.bounds; scalar_tac)
    rw [run, if_pos sameScope, if_pos sameType, returned]
    cases outcome with
    | Err error => exact ⟨.Err error, rfl, contract⟩
    | Ok tree =>
      refine ⟨.Ok ⟨copied, tree⟩, rfl, ?_, contract.2⟩
      exact {
        scope := by simpa only [copiedValue] using argumentRep.scope
        formulas := by simpa only [copiedValue] using argumentRep.formulas
        bounded := by simpa only [copiedValue] using argumentRep.bounded
        tree := by
          have same : bodyProof.replace (instantiation argumentProof) = bodyProof.instantiate argumentProof := by
            unfold Derivation.instantiate
            congr 1
            funext r slot
            cases slot <;> rfl
          rw [← same]
          exact contract.1
      }

theorem instantiate_refused_iff {Γ : List (Minerva.Issy.Formula String)} {p q}
    (body argument : scoped.Term) (bodyProof : Derivation (p :: Γ) q) (argumentProof : Derivation Γ p)
    (bodyRep : ScopedRep body bodyProof) (argumentRep : ScopedRep argument argumentProof) (error : scoped.Error) :
    issy_scoped_probe.instantiate body argument = ok (.Err error) ↔
      replacementError bodyProof (instantiation argumentProof) = some error := by
  obtain ⟨outcome, run, contract⟩ := instantiate_rep body argument bodyProof argumentProof bodyRep argumentRep
  rw [run]
  cases outcome with
  | Ok output => simp [contract.2]
  | Err actual => simp [contract]

theorem instantiate_accepts_iff {Γ : List (Minerva.Issy.Formula String)} {p q}
    (body argument : scoped.Term) (bodyProof : Derivation (p :: Γ) q) (argumentProof : Derivation Γ p)
    (bodyRep : ScopedRep body bodyProof) (argumentRep : ScopedRep argument argumentProof) :
    (∃ output, issy_scoped_probe.instantiate body argument = ok (.Ok output)) ↔
      replacementError bodyProof (instantiation argumentProof) = none := by
  obtain ⟨outcome, run, contract⟩ := instantiate_rep body argument bodyProof argumentProof bodyRep argumentRep
  rw [run]
  cases outcome with
  | Ok output => simp [contract.2]
  | Err actual => simp [contract]

theorem instantiate_resource_refusal {Γ : List (Minerva.Issy.Formula String)} {p q}
    (body argument : scoped.Term) (bodyProof : Derivation (p :: Γ) q) (argumentProof : Derivation Γ p)
    (bodyRep : ScopedRep body bodyProof) (argumentRep : ScopedRep argument argumentProof) (error : scoped.Error)
    (refused : issy_scoped_probe.instantiate body argument = ok (.Err error)) :
    error = .Nodes ∨ error = .Depth :=
  replacementError_resource bodyProof (instantiation argumentProof) error
    ((instantiate_refused_iff body argument bodyProof argumentProof bodyRep argumentRep error).mp refused)

theorem instantiate_retains_witness {Γ : List (Minerva.Issy.Formula String)} {p q}
    (body argument output : scoped.Term) (bodyProof : Derivation (p :: Γ) q) (argumentProof : Derivation Γ p)
    (bodyRep : ScopedRep body bodyProof) (argumentRep : ScopedRep argument argumentProof)
    (accepted : issy_scoped_probe.instantiate body argument = ok (.Ok output))
    (atoms : String → Type u) (environment : Environment atoms Γ) :
    ScopedRep output (bodyProof.instantiate argumentProof) ∧
      (bodyProof.instantiate argumentProof).interpret atoms environment =
        bodyProof.interpret atoms (environment.extend (argumentProof.interpret atoms environment)) := by
  obtain ⟨outcome, run, contract⟩ := instantiate_rep body argument bodyProof argumentProof bodyRep argumentRep
  rw [accepted] at run
  cases run
  exact ⟨contract.1, bodyProof.interpret_instantiate atoms argumentProof environment⟩

end ScopedProbe

/-- info: 'ScopedProbe.instantiate_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.instantiate_empty

/-- info: 'ScopedProbe.instantiate_nonempty_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.instantiate_nonempty_exact

/-- info: 'ScopedProbe.instantiate_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.instantiate_rep

/-- info: 'ScopedProbe.instantiate_refused_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.instantiate_refused_iff

/-- info: 'ScopedProbe.instantiate_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.instantiate_accepts_iff

/-- info: 'ScopedProbe.instantiate_resource_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.instantiate_resource_refusal

/-- info: 'ScopedProbe.instantiate_retains_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.instantiate_retains_witness
