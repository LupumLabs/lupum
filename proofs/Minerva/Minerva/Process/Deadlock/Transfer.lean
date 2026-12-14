import Minerva.Process.Deadlock.Basic

/-!
# Directional deadlock transfer

Reachable endpoints need one related script witness. Blocking and finality
reflection apply to that same witness, at every reachable related pair.
Labels may differ; this law asserts no trace correspondence or termination.
-/

namespace Minerva.Process.Deadlock

open MinervaOrder.Spine

/-- Endpoint coverage and directional reflection transfer a model certificate. -/
theorem deadlockFree_of_endpoint_coverage {C S A B : Type*}
    (T : LTS C A) (U : LTS S B) (finalC : C → Prop) (finalS : S → Prop)
    (c₀ : C) (s₀ : S) (R : C → S → Prop)
    (coverage : ∀ ⦃c⦄, T.Reach c₀ c → ∃ s, U.Reach s₀ s ∧ R c s)
    (blocking : ∀ ⦃c s⦄, T.Reach c₀ c → U.Reach s₀ s → R c s →
      T.Terminal c → U.Terminal s)
    (finality : ∀ ⦃c s⦄, T.Reach c₀ c → U.Reach s₀ s → R c s →
      T.Terminal c → finalS s → finalC c)
    (certificate : DeadlockFree U finalS s₀) : DeadlockFree T finalC c₀ := by
  intro c hc hterminal
  obtain ⟨s, hs, hr⟩ := coverage hc
  exact finality hc hs hr hterminal (certificate hs (blocking hc hs hr hterminal))

end Minerva.Process.Deadlock

/-- info: 'Minerva.Process.Deadlock.deadlockFree_of_endpoint_coverage' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.deadlockFree_of_endpoint_coverage
