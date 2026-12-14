import Minerva.Verification.Belle.Atomic

/-! The recursive source compiler establishes the emitted root, without a contact premise. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result
open belle_named_formula
open MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

theorem lower_returned [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.formula.Formula) (names : Slice Str)
    (target : Minerva.Issy.Formula (Fin names.val.length)) (work : Nat)
    (before after : Slice intuit.formula.Node) (initial final : belle.interpretation.Compiler)
    (root : Usize) (role : belle.interpretation.Role)
    (unique : names.val.Nodup) (admitted : Admitted source)
    (resolved : Resolved primitives.deref names (decoded source) target work)
    (previous : PrefixValid names.val.length before initial.written.val)
    (capacity : initial.written.val + source.nodes.val ≤ before.val.length)
    (returned : belle.formula.Formula.lower source names before initial role = ok (.Ok root, after, final)) :
    Lowered names.val.length before after initial final root source.nodes.val work target := by
  match source with
  | .mk (.Atom text) nodes depth =>
    rw [decoded_atom] at resolved
    cases resolved with
    | atom _ position fidelity =>
      exact atom_lower_returned text nodes depth names position before after initial final root role
        unique admitted fidelity previous capacity returned
  | .mk (.Implication premise consequent) nodes depth =>
    obtain ⟨premiseAdmitted, consequentAdmitted, count⟩ := admitted_implication premise consequent nodes depth admitted
    rw [decoded_implication] at resolved
    cases resolved with
    | @implication _ _ left right leftWork rightWork leftResolved rightResolved =>
      rw [belle.formula.Formula.lower] at returned
      obtain ⟨⟨status, started⟩, spentRun, rest⟩ := bind_success _ _ _ returned
      cases status with
      | Err error => exact False.elim (error_bind_no_success _ _ _ _ rest)
      | Ok token =>
        cases token
        have spent := compiler_spend_returned initial started spentRun
        simp only [belle.formula.Formula.node] at rest
        obtain ⟨⟨leftResult, leftStorage, leftCompiler⟩, leftRun, leftRest⟩ := bind_success _ _ _ rest
        cases leftResult with
        | Err error => cases leftRest
        | Ok leftRoot =>
          have leftPrevious : PrefixValid names.val.length before started.written.val := by
            simpa only [spent.1] using previous
          have leftCapacity : started.written.val + premise.nodes.val ≤ before.val.length := by
            simp only [belle.formula.Formula.nodes] at capacity
            rw [spent.1]
            omega
          have loweredLeft := lower_returned premise names left leftWork before leftStorage started leftCompiler
            leftRoot role unique premiseAdmitted leftResolved leftPrevious leftCapacity leftRun
          obtain ⟨⟨rightResult, rightStorage, rightCompiler⟩, rightRun, rightRest⟩ := bind_success _ _ _ leftRest
          cases rightResult with
          | Err error => cases rightRest
          | Ok rightRoot =>
            have rightCapacity : leftCompiler.written.val + consequent.nodes.val ≤ leftStorage.val.length := by
              simp only [belle.formula.Formula.nodes] at capacity
              rw [loweredLeft.outside.1, loweredLeft.written, spent.1]
              omega
            have loweredRight := lower_returned consequent names right rightWork leftStorage rightStorage
              leftCompiler rightCompiler rightRoot role unique consequentAdmitted rightResolved
              loweredLeft.valid rightCapacity rightRun
            have prefixOrder : leftCompiler.written.val ≤ rightCompiler.written.val := by
              rw [loweredRight.written]
              omega
            have leftBound : leftRoot.val < rightCompiler.written.val :=
              lt_of_lt_of_le loweredLeft.rootBound prefixOrder
            have legal : Intuit.Formula.NodeValid names.val.length rightCompiler.written.val
                (.Imp leftRoot rightRoot) := ⟨leftBound, loweredRight.rootBound⟩
            have emitCapacity : rightCompiler.written.val < rightStorage.val.length := by
              simp only [belle.formula.Formula.nodes] at capacity
              rw [loweredRight.outside.1, loweredLeft.outside.1, loweredRight.written,
                loweredLeft.written, spent.1]
              omega
            obtain ⟨⟨emittedRoot, emittedCompiler, emittedStorage⟩, emitRun, finalReturn⟩ :=
              bind_success _ _ _ rightRest
            have equal := Result.ok.inj finalReturn
            have rootEq := core.result.Result.Ok.inj (Prod.mk.inj equal).1
            have storageEq := (Prod.mk.inj ((Prod.mk.inj equal).2)).1
            have compilerEq := (Prod.mk.inj ((Prod.mk.inj equal).2)).2
            subst emittedRoot emittedStorage emittedCompiler
            have emitted := compiler_emit_returned rightCompiler final rightStorage after root
              (.Imp leftRoot rightRoot) loweredRight.valid legal emitCapacity emitRun
            have priorRight := prefix_valid_mono loweredRight.valid prefixOrder
            have oldLeft := meaning_outside loweredLeft.valid priorRight loweredRight.outside
              ⟨leftRoot.val, loweredLeft.rootBound⟩
            have currentLeft := meaning_prefix priorRight loweredRight.valid prefixOrder
              ⟨leftRoot.val, loweredLeft.rootBound⟩
            have leftMeaning : meaning loweredRight.valid ⟨leftRoot.val, leftBound⟩ =
                Minerva.Integration.IssyIntuit.embed left :=
              currentLeft.trans (oldLeft.symm.trans loweredLeft.semantic)
            have operands : (Intuit.Formula.instruction (.Imp leftRoot rightRoot) legal).formula
                (meaning loweredRight.valid) = Minerva.Integration.IssyIntuit.embed (.imp left right) := by
              simp only [Intuit.Formula.instruction, Instruction.formula,
                Minerva.Integration.IssyIntuit.embed, leftMeaning, loweredRight.semantic]
            have combined := outside_trans loweredLeft.outside loweredRight.outside
              ⟨by rw [loweredLeft.written]; omega, prefixOrder⟩
            have complete := outside_trans combined emitted.outside
              ⟨by rw [loweredRight.written, loweredLeft.written]; omega,
                by rw [emitted.written]; omega⟩
            refine ⟨?_, ?_, emitted.rootBound, emitted.valid, ?_, emitted.semantic.trans operands, ?_, ?_⟩
            · simp only [belle.formula.Formula.nodes]
              rw [emitted.written, loweredRight.written, loweredLeft.written, spent.1]
              omega
            · rw [emitted.rootEqual, emitted.written]
            · simpa only [spent.1] using complete
            · rw [emitted.budget]
              have := loweredLeft.charged
              have := loweredRight.charged
              omega
            · have leftAfterRight := postorder_outside loweredLeft.layout loweredRight.outside
              have leftAfterEmit := postorder_preserved leftAfterRight (by
                intro index bound
                exact emitted.outside.2 index (Or.inl (lt_of_lt_of_le bound prefixOrder)))
              have rightAfterEmit := postorder_outside loweredRight.layout emitted.outside
              have layout := Postorder.implication leftAfterEmit rightAfterEmit leftRoot rightRoot
                loweredLeft.lastRoot loweredRight.lastRoot emitted.stored
              simpa only [spent.1, emitted.written] using layout
termination_by sizeOf source

theorem lower_preserves_prior
    {atoms : Nat} {before after : Slice intuit.formula.Node}
    {initial final : belle.interpretation.Compiler} {root : Usize} {nodeCount work : Nat}
    {target : Minerva.Issy.Formula (Fin atoms)}
    (previous : PrefixValid atoms before initial.written.val)
    (lowered : Lowered atoms before after initial final root nodeCount work target)
    (index : Fin initial.written.val) :
    meaning lowered.valid ⟨index.val, by have := index.isLt; rw [lowered.written]; omega⟩ =
      meaning previous index := by
  have order : initial.written.val ≤ final.written.val := by rw [lowered.written]; omega
  have prior := prefix_valid_mono lowered.valid order
  exact (meaning_prefix prior lowered.valid order index).trans
    (meaning_outside previous prior lowered.outside index).symm

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.lower_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.lower_returned
/-- info: 'Minerva.Verification.Belle.NamedFormula.lower_preserves_prior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.lower_preserves_prior
