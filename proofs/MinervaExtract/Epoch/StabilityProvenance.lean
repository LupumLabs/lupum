/- Denotational provenance for generated stability-gated latching. -/
import Epoch.Proofs
import Epoch.StabilityOrder
import Epoch.StabilityReachability

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Epoch.StabilityProvenance

/-- A fresh latch compares the complete confirmation join below an ordered
    witnessed watermark when all retained reports satisfy the map contract. -/
theorem fresh_latch_denotational_provenance
    (window latched : minerva.metis.epoch.state.Window)
    (stability : minerva.metis.stability.Stability)
    (profile : minerva.metis.epoch.profile.EpochProfile)
    (carried : minerva.metis.version_vector.VersionVector)
    (winner : minerva.metis.epoch.state.LatchedWinner)
    (reportsOrdered : StabilityOrder.ReportsOrdered stability)
    (fresh : window.fixed = none)
    (latch : minerva.metis.epoch.run.Epochs.latch_winner
      window stability profile carried = ok latched)
    (fixed : latched.fixed = some winner) :
    ∃ join watermark,
      minerva.metis.epoch.state.Round.join_when_complete
        window.confirmations stability profile window.substitution carried =
          ok (some join) ∧
      minerva.metis.stability.Stability.watermark_cut stability =
        ok (some watermark) ∧
      VersionVector.Ordered watermark.counters.entries ∧
      VersionVector.EntriesLE join.counters.entries watermark.counters.entries ∧
      minerva.metis.epoch.state.Candidates.winner window.candidates =
        ok (some winner) := by
  obtain ⟨join, watermark, joinEq, watermarkEq, coveredEq, winnerEq⟩ :=
    Epoch.fresh_latch_provenance
      window latched stability profile carried winner fresh latch fixed
  obtain ⟨observed, observedEq, observedOrdered⟩ := WP.spec_imp_exists
    (StabilityOrder.watermark_cut_ordered stability reportsOrdered)
  rw [watermarkEq] at observedEq
  simp only [Result.ok.injEq] at observedEq
  subst observed
  have watermarkOrdered := observedOrdered watermark rfl
  have entriesLE :=
    (VersionVectorOrder.is_at_most_true_iff_entriesLE
      join watermark watermarkOrdered).mp coveredEq
  exact ⟨join, watermark, joinEq, watermarkEq, watermarkOrdered, entriesLE,
    winnerEq⟩

/-- A fresh latch over a generated-report history derives the retained-map
    premise from lifecycle provenance. -/
theorem reachable_fresh_latch_denotational_provenance
    (window latched : minerva.metis.epoch.state.Window)
    (stability : minerva.metis.stability.Stability)
    (profile : minerva.metis.epoch.profile.EpochProfile)
    (carried : minerva.metis.version_vector.VersionVector)
    (winner : minerva.metis.epoch.state.LatchedWinner)
    (reachable : StabilityReachability.Reachable stability)
    (fresh : window.fixed = none)
    (latch : minerva.metis.epoch.run.Epochs.latch_winner
      window stability profile carried = ok latched)
    (fixed : latched.fixed = some winner) :
    ∃ join watermark,
      minerva.metis.epoch.state.Round.join_when_complete
        window.confirmations stability profile window.substitution carried =
          ok (some join) ∧
      minerva.metis.stability.Stability.watermark_cut stability =
        ok (some watermark) ∧
      VersionVector.Ordered watermark.counters.entries ∧
      VersionVector.EntriesLE join.counters.entries watermark.counters.entries ∧
      minerva.metis.epoch.state.Candidates.winner window.candidates =
        ok (some winner) :=
  fresh_latch_denotational_provenance window latched stability profile carried
    winner (StabilityReachability.reachable_reportsOrdered reachable) fresh latch
    fixed

/-! ## Axiom footprint -/

/-- info: 'Epoch.StabilityProvenance.fresh_latch_denotational_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms fresh_latch_denotational_provenance

/-- info: 'Epoch.StabilityProvenance.reachable_fresh_latch_denotational_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms reachable_fresh_latch_denotational_provenance

end Epoch.StabilityProvenance
