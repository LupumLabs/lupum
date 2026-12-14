import MinervaOrder.SpineEvaluation

/-!
# Typed terminal probes

Only original terminals emit a finish observation. The fresh sink emits
nothing. Silent cleanup remains visible to the evaluation potential.
-/

namespace MinervaOrder.Spine

variable {S Z A O : Type*}

def LTS.completionProbe (T : LTS S A) (observe : S → O) : LTS (Option S) (A ⊕ O) where
  step p a q := match p, a, q with
    | some p, .inl a, some q => T.step p a q
    | some p, .inr o, none => T.Terminal p ∧ observe p = o
    | _, _, _ => False

def LTS.silentCompletionProbe (T : LTS Z (Option A)) (observe : Z → O) :
    LTS (Option Z) (Option (A ⊕ O)) where
  step p a q := match p, a, q with
    | some p, none, some q => T.step p none q
    | some p, some (.inl a), some q => T.step p (some a) q
    | some p, some (.inr o), none => T.Terminal p ∧ observe p = o
    | _, _, _ => False

namespace Evaluation

variable {T : LTS Z (Option A)} {U : LTS S A} (E : Evaluation T U)

def withCompletionProbe (observe : S → O) :
    Evaluation (T.silentCompletionProbe (observe ∘ E.decode)) (U.completionProbe observe) where
  decode := Option.map E.decode
  delay := E.delay
  remaining z := z.elim 0 E.remaining
  bounded z := by cases z with
    | none => exact Nat.zero_le _
    | some z => exact E.bounded z
  silent {z z'} step := by
    cases z with
    | none => cases z' <;> cases step
    | some z =>
      cases z' with
      | none => cases step
      | some z' => exact ⟨congrArg some (E.silent step).1, (E.silent step).2⟩
  visible {z a z'} step := by
    cases z with
    | none => cases a <;> cases z' <;> cases step
    | some z =>
      cases a with
      | inl a =>
        cases z' with
        | none => cases step
        | some z' => exact E.visible step
      | inr o =>
        cases z' with
        | none => exact ⟨(E.terminal_iff z).mp step.1 |>.2, step.2⟩
        | some z' => cases step
  progress z positive := by
    cases z with
    | none => exact False.elim (Nat.lt_irrefl _ positive)
    | some z =>
      obtain ⟨z', step⟩ := E.progress z positive
      exact ⟨some z', step⟩
  ready z zero a s step := by
    cases z with
    | none => cases a <;> cases s <;> cases step
    | some z =>
      cases a with
      | inl a =>
        cases s with
        | none => cases step
        | some s =>
          obtain ⟨z', hs, heq⟩ := E.ready z zero a s step
          exact ⟨some z', hs, congrArg some heq⟩
      | inr o =>
        cases s with
        | none => exact ⟨none, ⟨(E.terminal_iff z).mpr ⟨zero, step.1⟩, step.2⟩, rfl⟩
        | some s => cases step

theorem completion_probe_bisimulation (observe : S → O) :
    DivergencePreservingBisimulation
      (T.silentCompletionProbe (observe ∘ E.decode))
      ((U.completionProbe observe).relabel some) none
      (fun z s => z.map E.decode = s) :=
  (E.withCompletionProbe observe).explicit_divergence

end Evaluation

end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.Evaluation.completion_probe_bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.completion_probe_bisimulation

/-- info: 'MinervaOrder.Spine.Evaluation.withCompletionProbe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.withCompletionProbe
