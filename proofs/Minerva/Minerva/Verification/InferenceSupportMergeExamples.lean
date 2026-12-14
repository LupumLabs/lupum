import Minerva.Verification.Belle.KernelExamples
import Minerva.Verification.DotFunCausalMergeExamples
import Minerva.Verification.InferenceSupportMerge

/-! A checked implication chain survives a merge that both adds and removes input. -/

namespace Minerva.Verification.InferenceSupportMergeExamples

open Aeneas Aeneas.Std Result
open minerva belle_named_formula
open DotFunCausalMerge InferenceSupportMerge
open DotFunCausalMergeEntries (Ordered mem_read read_mem)
open DotFunCausalMergeExamples (one two remote combined)
open metis.dot_fun.store.ExcludedTraitImpl_0
open Minerva.Verification.Belle.NamedFormula
open Minerva.Verification.Belle.NamedFormula.KernelExamples

local instance : LinearOrder Dot := dotOrder
local instance : _root_.Belle.NamedFormula.Primitives := chainPrimitives
local notation "readEntry" => DotFunCausalMergeEntries.read

private def added : Dot := ⟨3#u32, ⟨1#u64, by decide⟩⟩

private def incoming : Store Std.U8 := { entries := { entries := [(one, 7#u8), (added, 19#u8)] } }

private def expected : Store Std.U8 :=
  { entries := { entries := [(one, 7#u8), (remote, 13#u8), (added, 19#u8)] } }

private def leftContext : metis.dot_set.DotSet :=
  { stations := { entries := [(1#u32, ⟨2#u64, ⟨[]⟩⟩), (2#u32, ⟨1#u64, ⟨[]⟩⟩)] } }

private def rightContext : metis.dot_set.DotSet :=
  { stations := { entries := [(1#u32, ⟨2#u64, ⟨[]⟩⟩), (3#u32, ⟨1#u64, ⟨[]⟩⟩)] } }

private def support : List (Dot × Std.U8) := [(one, 7#u8), (remote, 13#u8)]

private def decode (value : Std.U8) : Minerva.Issy.Formula (Fin 3) :=
  if value = 7#u8 then .imp (.atom 1) (.atom 2)
  else if value = 13#u8 then .imp (.atom 0) (.atom 1)
  else if value = 11#u8 then .atom 0
  else .atom 1

private def model : MinervaOrder.Intuitionistic.Model Bool (Fin 3) :=
  ⟨fun atom => if atom = 0 then LowerSet.Iic (OrderDual.toDual true) else ⊤⟩

private theorem left_canonical : Canonical combined := by
  norm_num [Canonical, Ordered, combined, dotOrder, key, one, two, remote, dot_lt_iff]

private theorem right_canonical : Canonical incoming := by
  norm_num [Canonical, Ordered, incoming, dotOrder, key, one, added, dot_lt_iff]

private theorem held : Retains combined support := by
  intro entry member
  apply mem_read left_canonical
  simp only [support, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp [combined]

private theorem survives : ∀ entry ∈ support, keep incoming rightContext entry.1 = true := by
  intro entry member
  simp only [support, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

private theorem actual_merge :
    causal_merge core.clone.CloneU8 combined leftContext incoming rightContext = ok expected := by
  rw [pure_retain_then_incoming core.clone.CloneU8 clone_u8_normal _ _ _ _ left_canonical]
  have retainedRows : (combined.entries.entries.filter fun row => keep incoming rightContext row.1) =
      [(one, 7#u8), (remote, 13#u8)] := rfl
  rw [retainedRows]
  simp only [incoming, pure_loop1_step _ clone_u8_normal, pure_loop1_done]
  rfl

private theorem chain_inputs : ResolvedFormulas _root_.Belle.NamedFormula.Primitives.deref
    vocabulary.names chain.hypotheses.val (support.map fun entry => decode entry.2) := by
  have admitted := chain_history.valid.context.formulas
  change ResolvedFormulas _ vocabulary.names [qToR, pToQ] targets
  refine .cons ⟨admitted _ (by simp [_root_.Belle.NamedFormula.Source.toCanonicalTheorem, chain]), 8, ?_⟩
    (.cons ⟨admitted _ (by simp [_root_.Belle.NamedFormula.Source.toCanonicalTheorem, chain]), 6, ?_⟩ .nil)
  · simp only [vocabulary, qToR, q, r, decoded_implication, decoded_atom]
    exact .implication (Resolved.atom (names := names) "Q" (1 : Fin 3) rfl)
      (Resolved.atom (names := names) "R" (2 : Fin 3) rfl)
  · simp only [vocabulary, pToQ, p, q, decoded_implication, decoded_atom]
    exact .implication (Resolved.atom (names := names) "P" (0 : Fin 3) rfl)
      (Resolved.atom (names := names) "Q" (1 : Fin 3) rfl)

private theorem chain_claim : Resolved _root_.Belle.NamedFormula.Primitives.deref vocabulary.names
    (decoded chain.conclusion) conclusion 7 := by
  simp only [vocabulary, chain, pToR, p, r, decoded_implication, decoded_atom]
  exact .implication (Resolved.atom (names := names) "P" (0 : Fin 3) rfl)
    (Resolved.atom (names := names) "R" (2 : Fin 3) rfl)

private theorem live_expected : ForcesLive expected decode model false := by
  intro dot value found
  have member := read_mem found
  simp only [expected, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · intro world _ _
    change OrderDual.toDual world ∈ (⊤ : LowerSet (OrderDual Bool))
    exact Set.mem_univ _
  · intro world _ _
    change OrderDual.toDual world ∈ (⊤ : LowerSet (OrderDual Bool))
    exact Set.mem_univ _
  · change OrderDual.toDual false ∈ (⊤ : LowerSet (OrderDual Bool))
    exact Set.mem_univ _

private theorem live_before_fails : ¬ ForcesLive combined decode model false := by
  intro live
  have premise := live two 11#u8 (by rfl)
  change true ≤ false at premise
  exact (by decide : ¬ true ≤ false) premise

/-- The actual merge retains the support of `[Q → R, P → Q] ⊢ P → R`, drops
a third binding (`P`), and adds a new `Q`. The two-world model forces the new
live input at the root. At the next world `P` is forced and the emitted
implication derives `R`. -/
theorem checked_chain_survives :
    causal_merge_from core.clone.CloneU8 combined leftContext incoming rightContext = ok expected ∧
    readEntry two expected.entries.entries = none ∧ readEntry added expected.entries.entries = some 19#u8 ∧
    Retains expected support ∧ ¬ ForcesLive combined decode model false ∧
    ForcesLive expected decode model false ∧
    ∃ verified : TheoremInterpretation chain vocabulary storage after limits
        (support.map fun entry => decode entry.2) conclusion owner,
      model.Forces false ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
        le_rfl).formulas ⟨owner.formula.nodes.val.length - 1, by have := verified.nonempty; omega⟩) ∧
      model.Forces true (.atom 0) ∧ model.Forces true (.atom 2) := by
  obtain ⟨output, merged, pure, _, retains, verified, sound⟩ := merge_preserves_checked_inference
    core.clone.CloneU8 clone_u8_normal combined incoming leftContext rightContext left_canonical right_canonical
    support held chain vocabulary decode conclusion storage after limits owner 7 chain_history (by decide)
    chain_inputs chain_claim chain_interpret_actual (W := Bool)
  have same := Result.ok.inj (pure.symm.trans actual_merge)
  subst output
  have retained := retains.mpr survives
  have forced := sound model false retained live_expected
  have implication := forced
  rw [verified.rootMeaning] at implication
  have antecedent : model.Forces true (.atom 0) := by
    change true ≤ true
    exact le_rfl
  exact ⟨merged, rfl, rfl, retained, live_before_fails, live_expected, verified, forced, antecedent,
    implication true (by decide) antecedent⟩

end Minerva.Verification.InferenceSupportMergeExamples

/-- info: 'Minerva.Verification.InferenceSupportMergeExamples.checked_chain_survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMergeExamples.checked_chain_survives
