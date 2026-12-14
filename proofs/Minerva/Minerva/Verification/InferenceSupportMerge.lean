import Minerva.Verification.Belle.KernelHistory
import Minerva.Verification.DotFunCausalMerge

/-! Reuse of an identity-bound checked inference at one actual merge result. -/

namespace Minerva.Verification.InferenceSupportMerge

open Aeneas Aeneas.Std Result
open minerva belle_named_formula
open DotFunCausalMerge
open metis.dot_fun.store.ExcludedTraitImpl_0 (causal_merge causal_merge_from)
open Minerva.Verification.Belle.NamedFormula

universe u

local instance : LinearOrder Dot := dotOrder

/-- Each selected historical dot still carries its bound payload. Only the
named dot discharges this identity requirement. -/
def Retains {V : Type} (store : Store V) (support : List (Dot × V)) : Prop :=
  ∀ entry ∈ support, DotFunCausalMergeEntries.read entry.1 store.entries.entries = some entry.2

/-- The model forces every live formula in this store under the fixed decoding. -/
def ForcesLive {V Atom : Type} {W : Type u} [Preorder W]
    (store : Store V) (decode : V → Minerva.Issy.Formula Atom)
    (model : MinervaOrder.Intuitionistic.Model W Atom) (world : W) : Prop :=
  ∀ dot value, DotFunCausalMergeEntries.read dot store.entries.entries = some value →
    model.Forces world (Minerva.Integration.IssyIntuit.embed (decode value))

/-- A bound left support survives exactly when the right side still has each
dot or its context does not cover that dot. This observes the actual payload
returned by both production merge bodies. -/
theorem merge_retains_iff {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (left right : Store V) (leftContext rightContext : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (support : List (Dot × V)) (held : Retains left support) :
    ∃ output : Store V,
      causal_merge_from clone left leftContext right rightContext = ok output ∧
      causal_merge clone left leftContext right rightContext = ok output ∧
      Canonical output ∧
      (Retains output support ↔ ∀ entry ∈ support, keep right rightContext entry.1 = true) := by
  obtain ⟨output, merged, pure, canonical, payload⟩ :=
    merge_payload_spec clone normal left right leftContext rightContext leftCanonical rightCanonical
  refine ⟨output, merged, pure, canonical, ?_⟩
  constructor
  · intro retained entry member
    have observed := payload entry.1
    rw [held entry member, retained entry member] at observed
    cases decision : keep right rightContext entry.1 with
    | false => simp [decision] at observed
    | true => rfl
  · intro survives entry member
    simpa [held entry member, survives entry member] using payload entry.1

private theorem roots_force {atoms : Nat} (nodes : Slice intuit.formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes)
    {targets : List (Minerva.Issy.Formula (Fin atoms))} {roots : List Usize}
    (meanings : ProgramRoots nodes valid targets roots)
    {W : Type u} [Preorder W] (model : MinervaOrder.Intuitionistic.Model W (Fin atoms)) (world : W)
    (assumptions : ∀ target ∈ targets, model.Forces world (Minerva.Integration.IssyIntuit.embed target)) :
    ∀ root ∈ roots, ∀ bound : root.val < nodes.val.length,
      model.Forces world ((Intuit.Formula.program nodes valid nodes.val.length le_rfl).formulas ⟨root.val, bound⟩) := by
  induction meanings with
  | nil => simp
  | @cons target root targets roots meaning rest ih =>
      intro query member bound
      rcases List.mem_cons.mp member with rfl | member
      · obtain ⟨_, equal⟩ := meaning
        rw [equal]
        exact assumptions target List.mem_cons_self
      · exact ih (fun target member => assumptions target (List.mem_cons_of_mem _ member)) query member bound

/-- The actual Belle history and lowering fix the source sequent and the emitted
conclusion. Exact retention carries that sequent to the merged view, where
forcing the live input suffices to force the emitted conclusion. -/
theorem merge_preserves_checked_inference [primitives : _root_.Belle.NamedFormula.Primitives]
    {V : Type} (clone : core.clone.Clone V) (normal : ∀ value, clone.clone value = ok value)
    (left right : Store V) (leftContext rightContext : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (support : List (Dot × V)) (held : Retains left support)
    (source : belle.kernel.Theorem) (vocabulary : belle.interpretation.Vocabulary)
    (decode : V → Minerva.Issy.Formula (Fin vocabulary.names.val.length))
    (conclusion : Minerva.Issy.Formula (Fin vocabulary.names.val.length))
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (owner : belle.interpretation.Interpretation) (work : Nat)
    (history : KernelHistory source) (unique : vocabulary.names.val.Nodup)
    (hypotheses : ResolvedFormulas primitives.deref vocabulary.names source.hypotheses.val
      (support.map fun entry => decode entry.2))
    (claim : Resolved primitives.deref vocabulary.names (decoded source.conclusion) conclusion work)
    (interpreted : belle.interpretation.Subject.interpret (.Theorem source) vocabulary before limits =
      ok (.Ok owner, after)) {W : Type u} [Preorder W] :
    ∃ output : Store V,
      causal_merge_from clone left leftContext right rightContext = ok output ∧
      causal_merge clone left leftContext right rightContext = ok output ∧
      Canonical output ∧
      (Retains output support ↔ ∀ entry ∈ support, keep right rightContext entry.1 = true) ∧
      ∃ verified : TheoremInterpretation source vocabulary before after limits
          (support.map fun entry => decode entry.2) conclusion owner,
        ∀ (model : MinervaOrder.Intuitionistic.Model W (Fin vocabulary.names.val.length)) (world : W),
          Retains output support → ForcesLive output decode model world →
          model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
            le_rfl).formulas ⟨owner.formula.nodes.val.length - 1, by have := verified.nonempty; omega⟩) := by
  obtain ⟨output, merged, pure, canonical, retains⟩ :=
    merge_retains_iff clone normal left right leftContext rightContext leftCanonical rightCanonical support held
  obtain ⟨verified, sound⟩ := interpret_kernel_history_forcing source vocabulary before after limits
    _ conclusion work owner history unique hypotheses claim interpreted (W := W)
  refine ⟨output, merged, pure, canonical, retains, verified, ?_⟩
  intro model world retained live
  apply sound model world
  apply roots_force _ verified.valid verified.hypothesisMeanings model world
  intro target member
  obtain ⟨entry, contained, rfl⟩ := List.mem_map.mp member
  exact live entry.1 entry.2 (retained entry contained)

end Minerva.Verification.InferenceSupportMerge

/-- info: 'Minerva.Verification.InferenceSupportMerge.merge_retains_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMerge.merge_retains_iff

/-- info: 'Minerva.Verification.InferenceSupportMerge.merge_preserves_checked_inference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMerge.merge_preserves_checked_inference
