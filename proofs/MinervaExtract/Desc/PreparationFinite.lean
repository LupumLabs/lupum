import Desc.Preparation
import MinervaOrder.InertPreparation

/-!
# Finite support at the returned packet

The support function is a supplied denotation. This contract does not implement
enumeration, budgets, or validation of a source description.
-/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Preparation.Finite

variable {P : RunResult.Success → Type} {Leaf : Sigma P → Type}

abbrev Supported (support : ∀ packet, Finset (Leaf packet)) (packet : Sigma P) :=
  {leaf // leaf ∈ support packet}

abbrev EmptyNow (support : ∀ packet, Finset (Leaf packet)) (packet : Sigma P) :=
  PLift (support packet = ∅)

abbrev Decision (support : ∀ packet, Finset (Leaf packet)) :=
  ∀ packet, core.result.Result (Supported support packet) (EmptyNow support packet)

theorem empty_decision {support : ∀ packet, Finset (Leaf packet)} (prepare : Decision support)
    (packet : Sigma P) (empty : support packet = ∅) :
    prepare packet = .Err ⟨empty⟩ := by
  cases checked : prepare packet with
  | Ok leaf =>
    have member := leaf.property
    simp [empty] at member
  | Err reason =>
    cases reason
    rfl

theorem nonempty_decision {support : ∀ packet, Finset (Leaf packet)} (prepare : Decision support)
    (packet : Sigma P) (live : (support packet).Nonempty) :
    ∃ leaf, prepare packet = .Ok leaf := by
  cases checked : prepare packet with
  | Ok leaf => exact ⟨leaf, rfl⟩
  | Err reason => exact (live.ne_empty reason.down).elim

theorem stage_empty {support : ∀ packet, Finset (Leaf packet)} (prepare : Decision support)
    (packet : Sigma P) (after : desc.Store) (empty : support packet = ∅) :
    stage prepare (ok (.Ok packet, after)) =
      ok (.Err (.preparation packet ⟨empty⟩), after) :=
  stage_stopped prepare packet after _ (empty_decision prepare packet empty)

theorem stage_nonempty {support : ∀ packet, Finset (Leaf packet)} (prepare : Decision support)
    (packet : Sigma P) (after : desc.Store) (live : (support packet).Nonempty) :
    ∃ leaf, stage prepare (ok (.Ok packet, after)) = ok (.Ok ⟨packet, leaf⟩, after) := by
  obtain ⟨leaf, checked⟩ := nonempty_decision prepare packet live
  exact ⟨leaf, stage_ready prepare packet after leaf checked⟩

/-- Exact zero emits the canonical preparation tag in the inert observation model. -/
theorem empty_observation {support : ∀ packet, Finset (Leaf packet)} (prepare : Decision support)
    {r : RunResult.Computation (Sigma P)} {packet : Sigma P} {after : desc.Store}
    {reason : EmptyNow support packet}
    (returned : stage prepare r = ok (.Err (.preparation packet reason), after))
    {O : Type} (body : Leaf packet → Set O) :
    MinervaOrder.InertPreparation.commit (support packet) body = {none} ∧
      r = ok (.Ok packet, after) := by
  refine ⟨?_, stopped_producer prepare returned⟩
  rw [reason.down]
  exact MinervaOrder.InertPreparation.materialize_empty _ _

end Desc.Preparation.Finite

/-- info: 'Desc.Preparation.Finite.Supported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Finite.Supported

/-- info: 'Desc.Preparation.Finite.EmptyNow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Finite.EmptyNow

/-- info: 'Desc.Preparation.Finite.Decision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Finite.Decision

/-- info: 'Desc.Preparation.Finite.empty_decision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Finite.empty_decision

/-- info: 'Desc.Preparation.Finite.nonempty_decision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Finite.nonempty_decision

/-- info: 'Desc.Preparation.Finite.stage_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Finite.stage_empty

/-- info: 'Desc.Preparation.Finite.stage_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Finite.stage_nonempty

/-- info: 'Desc.Preparation.Finite.empty_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Finite.empty_observation
