import Minerva.Verification.Belle.TheoremInterpretation
import Issy.Preservation

/-! Conditional open-theorem forcing through consistent atom substitution. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result
open belle_named_formula

universe u

/-- Implicational syntax always supplies an atom, including for a resolved conclusion. -/
def firstAtom {Atom : Type} : Minerva.Issy.Formula Atom → Atom
  | .atom atom => atom
  | .imp premise _ => firstAtom premise

/-- The fallback only completes the map outside occurring source atoms. Distinct
source strings may map to the same vocabulary entry. -/
noncomputable def resolutionMap (deref : String → Result Str) (names : Slice Str)
    (fallback : Fin names.val.length) (text : String) : Fin names.val.length := by
  classical
  exact if present : ∃ position : Fin names.val.length, deref text = ok names.val[position.val]
    then Classical.choose present
    else fallback

theorem resolution_map_matches (deref : String → Result Str) (names : Slice Str)
    (fallback : Fin names.val.length) (unique : names.val.Nodup)
    (text : String) (position : Fin names.val.length)
    (fidelity : deref text = ok names.val[position.val]) :
    resolutionMap deref names fallback text = position := by
  classical
  have present : ∃ candidate : Fin names.val.length, deref text = ok names.val[candidate.val] :=
    ⟨position, fidelity⟩
  rw [resolutionMap, dif_pos present]
  exact vocabulary_position_unique names unique _ position
    (Result.ok.inj ((Classical.choose_spec present).symm.trans fidelity))

theorem resolved_substitution {deref : String → Result Str} {names : Slice Str}
    {source : Minerva.Issy.Formula String}
    {target : Minerva.Issy.Formula (Fin names.val.length)} {work : Nat}
    (fallback : Fin names.val.length) (unique : names.val.Nodup)
    (resolved : Resolved deref names source target work) :
    source.substitute (fun text => .atom (resolutionMap deref names fallback text)) = target := by
  induction resolved with
  | atom text position fidelity =>
      simp only [Minerva.Issy.Formula.substitute,
        resolution_map_matches deref names fallback unique text position fidelity]
  | implication _ _ left right => simp only [Minerva.Issy.Formula.substitute, left, right]

theorem resolved_formulas_substitution {deref : String → Result Str} {names : Slice Str}
    {sources : List belle.formula.Formula}
    {targets : List (Minerva.Issy.Formula (Fin names.val.length))}
    (fallback : Fin names.val.length) (unique : names.val.Nodup)
    (inputs : ResolvedFormulas deref names sources targets) :
    (sources.map decoded).map
      (Minerva.Issy.Formula.substitute (fun text => .atom (resolutionMap deref names fallback text))) = targets := by
  induction inputs with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨admitted, work, resolved⟩ := entry
      simp only [List.map_cons, resolved_substitution fallback unique resolved, ih]

/-- Canonical derivability is transported for the actual ordered source sequent.
No injectivity of the source-name substitution is required. -/
theorem canonical_resolved_derivable [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.kernel.Theorem) (names : Slice Str)
    (targets : List (Minerva.Issy.Formula (Fin names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin names.val.length)) (work : Nat)
    (canonical : Issy.SequentValid (_root_.Belle.NamedFormula.Source.toCanonicalTheorem source))
    (unique : names.val.Nodup)
    (inputs : ResolvedFormulas primitives.deref names source.hypotheses.val targets)
    (resolved : Resolved primitives.deref names (decoded source.conclusion) conclusion work) :
    Nonempty (Minerva.Issy.Derivation targets conclusion) := by
  let fallback := firstAtom conclusion
  let substitution := fun text => Minerva.Issy.Formula.atom (resolutionMap primitives.deref names fallback text)
  have hypothesesEqual := resolved_formulas_substitution fallback unique inputs
  have conclusionEqual := resolved_substitution fallback unique resolved
  obtain ⟨derivation⟩ := canonical.derivable
  have transported := derivation.substitute substitution
  simp only [_root_.Belle.NamedFormula.Source.toCanonicalTheorem, List.map_map, Function.comp_def, decoded]
    at transported hypothesesEqual conclusionEqual
  rw [hypothesesEqual, conclusionEqual] at transported
  exact ⟨transported⟩

theorem canonical_resolved_forcing [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.kernel.Theorem) (names : Slice Str)
    (targets : List (Minerva.Issy.Formula (Fin names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin names.val.length)) (work : Nat)
    (canonical : Issy.SequentValid (_root_.Belle.NamedFormula.Source.toCanonicalTheorem source))
    (unique : names.val.Nodup)
    (inputs : ResolvedFormulas primitives.deref names source.hypotheses.val targets)
    (resolved : Resolved primitives.deref names (decoded source.conclusion) conclusion work)
    {W : Type u} [Preorder W]
    (model : MinervaOrder.Intuitionistic.Model W (Fin names.val.length)) (world : W)
    (assumptions : ∀ target ∈ targets, model.Forces world (Minerva.Integration.IssyIntuit.embed target)) :
    model.Forces world (Minerva.Integration.IssyIntuit.embed conclusion) := by
  obtain ⟨derivation⟩ := canonical_resolved_derivable source names targets conclusion work canonical unique inputs resolved
  exact Minerva.Integration.IssyIntuit.sound derivation model world assumptions

theorem program_roots_forcing {atoms : Nat} (nodes : Slice intuit.formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes)
    (targets : List (Minerva.Issy.Formula (Fin atoms))) (roots : List Usize)
    (meanings : ProgramRoots nodes valid targets roots)
    {W : Type u} [Preorder W] (model : MinervaOrder.Intuitionistic.Model W (Fin atoms)) (world : W)
    (assumptions : ∀ root ∈ roots, ∀ bound : root.val < nodes.val.length,
      model.Forces world ((Intuit.Formula.program nodes valid nodes.val.length le_rfl).formulas ⟨root.val, bound⟩)) :
    ∀ target ∈ targets, model.Forces world (Minerva.Integration.IssyIntuit.embed target) := by
  induction meanings with
  | nil => simp
  | @cons target root targets roots semantic rest ih =>
      intro formula member
      rcases List.mem_cons.mp member with rfl | member
      · obtain ⟨bound, equal⟩ := semantic
        rw [← equal]
        exact assumptions root List.mem_cons_self bound
      · exact ih (fun root member bound => assumptions root (List.mem_cons_of_mem _ member) bound) formula member

/-- The final program's actual hypothesis roots discharge the indexed context. -/
theorem interpreted_theorem_forcing [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.kernel.Theorem) (vocabulary : belle.interpretation.Vocabulary)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (targets : List (Minerva.Issy.Formula (Fin vocabulary.names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin vocabulary.names.val.length)) (work : Nat)
    (owner : belle.interpretation.Interpretation)
    (verified : TheoremInterpretation source vocabulary before after limits targets conclusion owner)
    (canonical : Issy.SequentValid (_root_.Belle.NamedFormula.Source.toCanonicalTheorem source))
    (unique : vocabulary.names.val.Nodup)
    (inputs : ResolvedFormulas primitives.deref vocabulary.names source.hypotheses.val targets)
    (resolved : Resolved primitives.deref vocabulary.names (decoded source.conclusion) conclusion work)
    {W : Type u} [Preorder W]
    (model : MinervaOrder.Intuitionistic.Model W (Fin vocabulary.names.val.length)) (world : W)
    (assumptions : ∀ root ∈ owner.roots.val, ∀ bound : root.val < owner.formula.nodes.val.length,
      model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
        le_rfl).formulas ⟨root.val, bound⟩)) :
    model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
      le_rfl).formulas ⟨owner.formula.nodes.val.length - 1, by have := verified.nonempty; omega⟩) := by
  rw [verified.rootMeaning]
  exact canonical_resolved_forcing source vocabulary.names targets conclusion work canonical unique inputs resolved
    model world (program_roots_forcing owner.formula.nodes verified.valid targets owner.roots.val
      verified.hypothesisMeanings model world assumptions)

/-- Successful lowering needs canonical derivability before it implies forcing;
an arbitrary transported Theorem record cannot supply this premise. -/
theorem interpret_theorem_forcing [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.kernel.Theorem) (vocabulary : belle.interpretation.Vocabulary)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (targets : List (Minerva.Issy.Formula (Fin vocabulary.names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin vocabulary.names.val.length)) (work : Nat)
    (owner : belle.interpretation.Interpretation)
    (canonical : Issy.SequentValid (_root_.Belle.NamedFormula.Source.toCanonicalTheorem source))
    (unique : vocabulary.names.val.Nodup)
    (inputs : ResolvedFormulas primitives.deref vocabulary.names source.hypotheses.val targets)
    (resolved : Resolved primitives.deref vocabulary.names (decoded source.conclusion) conclusion work)
    (returned : belle.interpretation.Subject.interpret (.Theorem source) vocabulary before limits =
      ok (.Ok owner, after)) {W : Type u} [Preorder W] :
    ∃ verified : TheoremInterpretation source vocabulary before after limits targets conclusion owner,
      ∀ (model : MinervaOrder.Intuitionistic.Model W (Fin vocabulary.names.val.length)) (world : W),
        (∀ root ∈ owner.roots.val, ∀ bound : root.val < owner.formula.nodes.val.length,
          model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
            le_rfl).formulas ⟨root.val, bound⟩)) →
        model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
          le_rfl).formulas ⟨owner.formula.nodes.val.length - 1, by have := verified.nonempty; omega⟩) := by
  have admitted : Admitted source.conclusion := canonical.conclusion
  let verified := interpret_theorem_returned source vocabulary before after limits targets conclusion work owner
    unique inputs admitted resolved returned
  exact ⟨verified, fun model world assumptions => interpreted_theorem_forcing source vocabulary before after limits
    targets conclusion work owner verified canonical unique inputs resolved model world assumptions⟩

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.resolution_map_matches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.resolution_map_matches
/-- info: 'Minerva.Verification.Belle.NamedFormula.resolved_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.resolved_substitution
/-- info: 'Minerva.Verification.Belle.NamedFormula.resolved_formulas_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.resolved_formulas_substitution
/-- info: 'Minerva.Verification.Belle.NamedFormula.canonical_resolved_derivable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.canonical_resolved_derivable
/-- info: 'Minerva.Verification.Belle.NamedFormula.canonical_resolved_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.canonical_resolved_forcing
/-- info: 'Minerva.Verification.Belle.NamedFormula.program_roots_forcing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.program_roots_forcing
/-- info: 'Minerva.Verification.Belle.NamedFormula.interpreted_theorem_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.interpreted_theorem_forcing
/-- info: 'Minerva.Verification.Belle.NamedFormula.interpret_theorem_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.interpret_theorem_forcing
