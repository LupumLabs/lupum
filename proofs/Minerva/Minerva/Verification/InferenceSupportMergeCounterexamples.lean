import Minerva.Verification.InferenceSupportMerge
import Minerva.Verification.Belle.KernelExamples

/-! Closed controls over normalized DotFun snapshots and a successful Belle
history. The concurrent executions share a base. They differ only in the
formula inscribed by a fresh write. -/

namespace Minerva.Verification.InferenceSupportMergeCounterexamples

open Aeneas Aeneas.Std Result
open minerva
open DotFunCausalMerge
open DotFunCausalMergeEntries (Ordered mem_read read_mem)
open InferenceSupportMerge (Retains ForcesLive)
open Minerva.Integration.IssyIntuit (embed)
open MinervaOrder.Intuitionistic (Model)
open Minerva.Verification.Belle.NamedFormula
  (Admitted KernelHistory decoded decoded_atom decoded_implication)
open Minerva.Verification.Belle.NamedFormula.KernelExamples
  (p q r pToQ provedQ chain_rule_returns)

noncomputable section

local instance : LinearOrder Dot := dotOrder

def ruleDot : Dot := ⟨1#u32, ⟨1#u64, by decide⟩⟩
def originalDot : Dot := ⟨1#u32, ⟨2#u64, by decide⟩⟩
def freshDot : Dot := ⟨2#u32, ⟨1#u64, by decide⟩⟩

private theorem rule_before_original : ruleDot < originalDot := by decide
private theorem original_before_fresh : originalDot < freshDot := by decide
private theorem rule_before_fresh : ruleDot < freshDot :=
  lt_trans rule_before_original original_before_fresh

def rulePayload : Std.U8 := 1#u8
def premisePayload : Std.U8 := 2#u8
def unrelatedPayload : Std.U8 := 3#u8

/-- The three fixture tags decode to the exact Belle formulas used in the
production kernel examples. The fallback completes the fixture decoder. -/
def payloadFormula (tag : Std.U8) : belle_named_formula.belle.formula.Formula :=
  if tag = rulePayload then pToQ else if tag = premisePayload then p else r

def decodePayload (tag : Std.U8) : Minerva.Issy.Formula String :=
  decoded (payloadFormula tag)

private theorem decoded_rule : decodePayload rulePayload = .imp (.atom "P") (.atom "Q") := by
  have formula : payloadFormula rulePayload = pToQ := rfl
  simp only [decodePayload, formula, pToQ, p, q, decoded_implication, decoded_atom]

private theorem decoded_premise : decodePayload premisePayload = .atom "P" := by
  have formula : payloadFormula premisePayload = p := rfl
  simp only [decodePayload, formula, p, decoded_atom]

private theorem decoded_unrelated : decodePayload unrelatedPayload = .atom "R" := by
  have formula : payloadFormula unrelatedPayload = r := rfl
  simp only [decodePayload, formula, r, decoded_atom]

private theorem decoded_goal : decoded provedQ.conclusion = .atom "Q" := by
  simp only [provedQ, q, decoded_atom]

def historicalSupport : List (Dot × Std.U8) :=
  [(ruleDot, rulePayload), (originalDot, premisePayload)]

def addBranch (added : Std.U8) : Store Std.U8 :=
  { entries := { entries := historicalSupport ++ [(freshDot, added)] } }

def revokeBranch : Store Std.U8 :=
  { entries := { entries := [(ruleDot, rulePayload)] } }

def merged (added : Std.U8) : Store Std.U8 :=
  { entries := { entries := [(ruleDot, rulePayload), (freshDot, added)] } }

def baseContext : metis.dot_set.DotSet :=
  { stations := { entries := [(1#u32, { floor := 2#u64, above := { entries := [] } })] } }

def addContext : metis.dot_set.DotSet :=
  { stations := { entries := baseContext.stations.entries ++
    [(2#u32, { floor := 1#u64, above := { entries := [] } })] } }

private theorem add_canonical (added : Std.U8) : Canonical (addBranch added) := by
  simp [Canonical, Ordered, addBranch, historicalSupport,
    rule_before_original, rule_before_fresh, original_before_fresh]

private theorem revoke_canonical : Canonical revokeBranch := by
  simp [Canonical, Ordered, revokeBranch]

private theorem merged_canonical (added : Std.U8) : Canonical (merged added) := by
  simp [Canonical, Ordered, merged, rule_before_fresh]

private theorem base_sees_original : contextRead baseContext originalDot = true := rfl

/-- The revoke branch still observes the original dot. Only the add branch
has observed the fresh dot. -/
theorem observed_revoke_leaves_fresh_dot_uncovered :
    contextRead baseContext originalDot = true ∧
    contextRead baseContext freshDot = false ∧
    contextRead addContext freshDot = true :=
  ⟨base_sees_original, rfl, rfl⟩

private theorem both_return (left right output : Store Std.U8)
    (leftContext rightContext : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (returned : metis.dot_fun.store.ExcludedTraitImpl_0.causal_merge
      core.clone.CloneU8 left leftContext right rightContext = ok output) :
    merge_contact.dot_fun_inplace left leftContext right rightContext = ok output ∧
    merge_contact.dot_fun_pure left leftContext right rightContext = ok output :=
  ⟨(u8_roots_eq left right leftContext rightContext leftCanonical rightCanonical).trans returned, returned⟩

/-- Both production-extracted roots remove the observed original premise and
keep the rule and concurrent write. The payload of the fresh write is free. -/
theorem concurrent_add_and_revoke (added : Std.U8) :
    merge_contact.dot_fun_inplace (addBranch added) addContext revokeBranch baseContext =
      ok (merged added) ∧
    merge_contact.dot_fun_pure (addBranch added) addContext revokeBranch baseContext =
      ok (merged added) := by
  apply both_return _ _ _ _ _ (add_canonical added) revoke_canonical
  have notSeen : contextRead baseContext freshDot = false := rfl
  rw [pure_retain_then_incoming core.clone.CloneU8 clone_u8_normal _ _ _ _ (add_canonical added)]
  simp [addBranch, historicalSupport, revokeBranch, merged, keep, DotFunCausalMergeEntries.read,
    base_sees_original, notSeen, not_lt_of_gt rule_before_original, not_lt_of_gt rule_before_fresh,
    ne_of_gt rule_before_original, ne_of_gt rule_before_fresh,
    pure_loop1_step _ clone_u8_normal, pure_loop1_done]

theorem historical_support_is_exact :
    historicalSupport.map (payloadFormula ∘ Prod.snd) = provedQ.hypotheses.val := rfl

private theorem q_history : KernelHistory provedQ := by
  have pAdmitted : Admitted p := by
    simp only [Admitted, p, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
    exact .atom "P"
  have ruleAdmitted : Admitted pToQ := by
    simp only [Admitted, pToQ, p, q, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
    exact .implication (.atom "P") (.atom "Q") (by decide) (by decide) (by decide) (by decide)
  exact .eliminate (.assume ruleAdmitted chain_rule_returns.2.1)
    (.assume pAdmitted chain_rule_returns.2.2.1) chain_rule_returns.2.2.2.1

private theorem add_retains (added : Std.U8) : Retains (addBranch added) historicalSupport := by
  rintro ⟨dot, value⟩ member
  exact mem_read (add_canonical added) (List.mem_append.mpr (.inl member))

private theorem revoke_loses_support (added : Std.U8) :
    ¬ Retains (merged added) historicalSupport := by
  intro held
  have found := held (originalDot, premisePayload) (by simp [historicalSupport])
  simp [merged, DotFunCausalMergeEntries.read, not_lt_of_gt rule_before_original, ne_of_gt rule_before_original,
    original_before_fresh] at found

def EntailsConclusion (store : Store Std.U8) : Prop :=
  ∀ {W : Type} [Preorder W] (model : Model W String) (world : W),
    ForcesLive store decodePayload model world → model.Forces world (embed (decoded provedQ.conclusion))

private theorem reasserted_forces : EntailsConclusion (merged premisePayload) := by
  intro W _ model world live
  obtain ⟨derived⟩ := q_history.valid.derivable
  apply Minerva.Integration.IssyIntuit.sound derived model world
  change ∀ formula ∈ [decoded pToQ, decoded p], model.Forces world (embed formula)
  intro formula member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact live ruleDot rulePayload (mem_read (merged_canonical _) List.mem_cons_self)
  · exact live freshDot premisePayload (mem_read (merged_canonical _) (by simp [merged]))

private theorem reasserted_has_model :
    ∃ model : Model Unit String, ForcesLive (merged premisePayload) decodePayload model () := by
  let model : Model Unit String := ⟨fun _ => ⊤⟩
  refine ⟨model, ?_⟩
  suffices ∀ formula : Minerva.Issy.Formula String, model.Forces () (embed formula) from
    fun _ tag _ => this (decodePayload tag)
  intro formula
  induction formula with
  | atom atomText => simp [model, embed, Model.Forces]
  | imp _ _ _ consequent =>
    simp only [embed, Model.Forces]
    intro future _ _
    cases future
    exact consequent

/-- A fresh assertion of P recovers semantic forcing of Q, with the original
P binding still absent from the actual merged store. -/
theorem concurrent_reassertion_forces_without_retention :
    merge_contact.dot_fun_inplace (addBranch premisePayload) addContext revokeBranch baseContext =
      ok (merged premisePayload) ∧
    Retains (addBranch premisePayload) historicalSupport ∧
    ¬ Retains (merged premisePayload) historicalSupport ∧
    EntailsConclusion (merged premisePayload) ∧
    ∃ model : Model Unit String, ForcesLive (merged premisePayload) decodePayload model () :=
  ⟨(concurrent_add_and_revoke _).1, add_retains _, revoke_loses_support _, reasserted_forces,
    reasserted_has_model⟩

private def onlyAtom (trueAtom : String) : Model Unit String where
  valuation atom := if atom = trueAtom then ⊤ else ⊥

private theorem onlyR_forces_rule : (onlyAtom "R").Forces () (embed (decodePayload rulePayload)) := by
  simp [decoded_rule, embed, Model.Forces, onlyAtom]

private theorem onlyR_forces_live :
    ForcesLive (merged unrelatedPayload) decodePayload (onlyAtom "R") () := by
  intro dot tag found
  have member : tag ∈ (merged unrelatedPayload).entries.entries.map Prod.snd :=
    List.mem_map.mpr ⟨(dot, tag), read_mem found, rfl⟩
  simp only [merged, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact onlyR_forces_rule
  · simp [decoded_unrelated, embed, Model.Forces, onlyAtom]

private theorem onlyAtom_refutes_conclusion {trueAtom : String} (different : "Q" ≠ trueAtom) :
    ¬ (onlyAtom trueAtom).Forces () (embed (decoded provedQ.conclusion)) := by
  simp [decoded_goal, embed, Model.Forces, onlyAtom, different]

private theorem unrelated_does_not_force : ¬ EntailsConclusion (merged unrelatedPayload) :=
  fun entails => onlyAtom_refutes_conclusion (by decide) (entails (onlyAtom "R") () onlyR_forces_live)

/-- P → Q and the concurrent R both hold in a one-world countermodel with Q
false. The exact historical theorem ([P → Q, P] ⊢ Q) remains kernel-valid. -/
theorem unrelated_add_breaks_live_forcing :
    merge_contact.dot_fun_inplace (addBranch unrelatedPayload) addContext revokeBranch baseContext =
      ok (merged unrelatedPayload) ∧
    Issy.SequentValid (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedQ) ∧
    Retains (addBranch unrelatedPayload) historicalSupport ∧
    ¬ Retains (merged unrelatedPayload) historicalSupport ∧
    ∃ model : Model Unit String, ForcesLive (merged unrelatedPayload) decodePayload model () ∧
      ¬ model.Forces () (embed (decoded provedQ.conclusion)) :=
  ⟨(concurrent_add_and_revoke _).1, q_history.valid, add_retains _, revoke_loses_support _,
    onlyAtom "R", onlyR_forces_live, onlyAtom_refutes_conclusion (by decide)⟩

/-- Both executions provide identical input contexts and ordered output keys.
No test of those observations alone decides whether the live view entails Q. -/
theorem contexts_and_keys_cannot_decide_forcing :
    ¬ ∃ check : metis.dot_set.DotSet → metis.dot_set.DotSet → List Dot → Bool,
      ∀ added ∈ [premisePayload, unrelatedPayload], ∀ output,
        merge_contact.dot_fun_inplace (addBranch added) addContext revokeBranch baseContext = ok output →
        (check addContext baseContext (output.entries.entries.map Prod.fst) = true ↔
          EntailsConclusion output) := by
  rintro ⟨check, correct⟩
  have accepts := (correct premisePayload (by simp) _ (concurrent_add_and_revoke _).1).2 reasserted_forces
  exact unrelated_does_not_force
    ((correct unrelatedPayload (by simp) _ (concurrent_add_and_revoke _).1).1 accepts)

def singletonFresh (tag : Std.U8) : Store Std.U8 :=
  { entries := { entries := [(freshDot, tag)] } }

private theorem singleton_canonical (tag : Std.U8) : Canonical (singletonFresh tag) := by
  simp [Canonical, Ordered, singletonFresh]

private theorem shared_dot_returns_left (left right : Std.U8) :
    merge_contact.dot_fun_inplace (singletonFresh left) addContext (singletonFresh right) addContext =
      ok (singletonFresh left) := by
  apply (both_return _ _ _ _ _ (singleton_canonical left) (singleton_canonical right) ?_).1
  rw [pure_retain_then_incoming core.clone.CloneU8 clone_u8_normal _ _ _ _ (singleton_canonical left)]
  simp [singletonFresh, keep, DotFunCausalMergeEntries.read,
    pure_loop1_step _ clone_u8_normal, pure_loop1_done]

/-- Both maps are canonical. They disagree on the immutable payload of one
dot, violating the common-write premise of an honest replica history. -/
theorem conflicting_bindings_reverse_exact_retention :
    merge_contact.dot_fun_inplace (singletonFresh premisePayload) addContext
      (singletonFresh unrelatedPayload) addContext = ok (singletonFresh premisePayload) ∧
    merge_contact.dot_fun_inplace (singletonFresh unrelatedPayload) addContext
      (singletonFresh premisePayload) addContext = ok (singletonFresh unrelatedPayload) ∧
    Retains (singletonFresh premisePayload) [(freshDot, premisePayload)] ∧
    ¬ Retains (singletonFresh unrelatedPayload) [(freshDot, premisePayload)] := by
  refine ⟨shared_dot_returns_left _ _, shared_dot_returns_left _ _, ?_, ?_⟩
  · rintro ⟨dot, tag⟩ member
    exact mem_read (singleton_canonical _) member
  · intro held
    have different : some unrelatedPayload ≠ some premisePayload := by decide
    apply different
    exact (mem_read (singleton_canonical unrelatedPayload) List.mem_cons_self).symm.trans
      (held (freshDot, premisePayload) List.mem_cons_self)

def revokeAllBranch : Store Std.U8 :=
  { entries := { entries := [] } }

private theorem revoke_all_returns (added : Std.U8) :
    merge_contact.dot_fun_inplace (addBranch added) addContext revokeAllBranch baseContext =
      ok (singletonFresh added) := by
  have emptyCanonical : Canonical revokeAllBranch := by simp [Canonical, Ordered, revokeAllBranch]
  have seesRule : contextRead baseContext ruleDot = true := rfl
  have missesFresh : contextRead baseContext freshDot = false := rfl
  apply (both_return _ _ _ _ _ (add_canonical added) emptyCanonical ?_).1
  rw [pure_retain_then_incoming core.clone.CloneU8 clone_u8_normal _ _ _ _ (add_canonical added)]
  simp [addBranch, historicalSupport, revokeAllBranch, singletonFresh, keep, DotFunCausalMergeEntries.read,
    seesRule, base_sees_original, missesFresh, pure_loop1_done]

private theorem singleton_forces (tag : Std.U8) (model : Model Unit String) :
    ForcesLive (singletonFresh tag) decodePayload model () ↔
      model.Forces () (embed (decodePayload tag)) := by
  refine ⟨fun live => live freshDot tag (mem_read (singleton_canonical tag) List.mem_cons_self), ?_⟩
  intro forces dot value found
  have same : (dot, value) = (freshDot, tag) := List.mem_singleton.mp (read_mem found)
  have tagEq : value = tag := congrArg Prod.snd same
  rw [tagEq]
  exact forces

def CountermodelFor (store : Store Std.U8) (model : Model Unit String) : Prop :=
  ForcesLive store decodePayload model () ∧ ¬ model.Forces () (embed (decoded provedQ.conclusion))

/-- When both original bindings are revoked, each fresh alternative can hold
with Q false. A valuation making Q false cannot satisfy both alternatives. -/
theorem alternatives_have_no_common_countermodel :
    merge_contact.dot_fun_inplace (addBranch premisePayload) addContext revokeAllBranch baseContext =
      ok (singletonFresh premisePayload) ∧
    merge_contact.dot_fun_inplace (addBranch rulePayload) addContext revokeAllBranch baseContext =
      ok (singletonFresh rulePayload) ∧
    (∃ model, CountermodelFor (singletonFresh premisePayload) model) ∧
    (∃ model, CountermodelFor (singletonFresh rulePayload) model) ∧
    ¬ ∃ model, CountermodelFor (singletonFresh premisePayload) model ∧
      CountermodelFor (singletonFresh rulePayload) model := by
  refine ⟨revoke_all_returns _, revoke_all_returns _, ?_, ?_, ?_⟩
  · refine ⟨onlyAtom "P", (singleton_forces _ _).2 ?_, onlyAtom_refutes_conclusion (by decide)⟩
    simp [decoded_premise, embed, Model.Forces, onlyAtom]
  · exact ⟨onlyAtom "R", (singleton_forces _ _).2 onlyR_forces_rule, onlyAtom_refutes_conclusion (by decide)⟩
  · rintro ⟨model, ⟨premiseLive, conclusionFalse⟩, ⟨ruleLive, _⟩⟩
    have premise := (singleton_forces _ _).1 premiseLive
    have rule := (singleton_forces _ _).1 ruleLive
    simp only [decoded_premise, embed] at premise
    simp only [decoded_rule, embed] at rule
    apply conclusionFalse
    simpa only [decoded_goal, embed] using model.modus_ponens rule premise

end

end Minerva.Verification.InferenceSupportMergeCounterexamples

/-- info: 'Minerva.Verification.InferenceSupportMergeCounterexamples.observed_revoke_leaves_fresh_dot_uncovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMergeCounterexamples.observed_revoke_leaves_fresh_dot_uncovered

/-- info: 'Minerva.Verification.InferenceSupportMergeCounterexamples.concurrent_add_and_revoke' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMergeCounterexamples.concurrent_add_and_revoke

/-- info: 'Minerva.Verification.InferenceSupportMergeCounterexamples.historical_support_is_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMergeCounterexamples.historical_support_is_exact

/-- info: 'Minerva.Verification.InferenceSupportMergeCounterexamples.concurrent_reassertion_forces_without_retention' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMergeCounterexamples.concurrent_reassertion_forces_without_retention

/-- info: 'Minerva.Verification.InferenceSupportMergeCounterexamples.unrelated_add_breaks_live_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMergeCounterexamples.unrelated_add_breaks_live_forcing

/-- info: 'Minerva.Verification.InferenceSupportMergeCounterexamples.contexts_and_keys_cannot_decide_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMergeCounterexamples.contexts_and_keys_cannot_decide_forcing

/-- info: 'Minerva.Verification.InferenceSupportMergeCounterexamples.conflicting_bindings_reverse_exact_retention' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMergeCounterexamples.conflicting_bindings_reverse_exact_retention

/-- info: 'Minerva.Verification.InferenceSupportMergeCounterexamples.alternatives_have_no_common_countermodel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.InferenceSupportMergeCounterexamples.alternatives_have_no_common_countermodel
