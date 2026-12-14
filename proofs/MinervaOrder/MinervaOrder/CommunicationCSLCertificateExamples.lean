import MinervaOrder.CommunicationCSLCertificate
import MinervaOrder.CommunicationLifetimeExamples
import MinervaOrder.CommunicationFiberExamples

/-!
# Separated-record certificate regressions

Mixed and draining fibers retain independent events. Own-birth Site evidence
spends exact Pair facts. Malformed representatives and incomplete or forged
ledgers cannot obtain a certificate for the claimed record.
-/

namespace MinervaOrder.CommunicationHistory.CSLCertificateExamples

namespace Mixed

open LifetimeExamples.Mixed
open Boundary

def certificate : CSL.Certificate assembly := ⟨separated, execution⟩

theorem five_word_fiber :
    (execution.word.permutations'.filter (fun word => decide (HistoryFibers.Respects certificate.order word))).length = 5 := by
  decide

theorem accepts_independent_motion :
    (CSL.check assembly separated certificate.ledger [z, a, b, x, y]).isSome ∧
    (CSL.check assembly separated certificate.ledger [a, b, x, y, z]).isSome := by decide

theorem operational_exchange : assembly.PhysicalSwap execution.word [a, b, z, x, y] :=
  assembly.replay_swap_diamond ⟨[a, b], x, z, [y], rfl, rfl⟩ (by decide) (by decide)

theorem rejects_invalid_claims :
    CSL.check assembly separated certificate.ledger [a, b, y, x, z] = none ∧
    CSL.check assembly separated certificate.ledger [a, x, b, y, z] = none ∧
    CSL.check assembly separated certificate.ledger [a, b, x, y] = none ∧
    CSL.check assembly separated certificate.ledger [a, b, x, y, z, z] = none ∧
    CSL.check assembly separated ∅ execution.word = none ∧
    CSL.check assembly separated (insert (.lost (.pair false false) x) certificate.ledger) execution.word = none ∧
    CSL.check assembly separated (certificate.ledger.erase (.offer (.pair false true) (some b))) execution.word = none := by
  decide

end Mixed

namespace Draining

open LifetimeExamples.Draining

def certificate : CSL.Certificate assembly := ⟨separated, execution⟩

theorem three_word_fiber :
    (execution.word.permutations'.filter (fun word => decide (HistoryFibers.Respects certificate.order word))).length = 3 ∧
    (CSL.check assembly separated certificate.ledger [2, 0, 1]).isSome ∧
    CSL.check assembly separated (certificate.ledger.erase (.lost (.site (.inr none)) 1)) execution.word = none := by
  decide

end Draining

namespace OwnBirth

def assembly : Configuration Bool Unit (Fin 4) Unit where
  outputSubject _ := ()
  inputSubject _ := ()
  outputBirth o := some (if o then 1 else 0)
  inputBirth _ := some 2
  selected _ := none
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

def execution : CompleteRun assembly where
  word := [0, 2, 1, 3]
  support := by decide
  legal := by decide

def other : CompleteRun assembly where
  word := [1, 2, 0, 3]
  support := by decide
  legal := by decide

theorem separated : assembly.CSL := by
  intro e f same birth born death consumed
  cases f <;> simp [Configuration.ConsumesEndpoint, assembly] at consumed

def certificate : CSL.Certificate assembly := ⟨separated, execution⟩

theorem pair_facts_disambiguate :
    .offer (.site (.inr ())) (some 2) ∈ execution.ledger ∧
    .offer (.site (.inr ())) (some 2) ∈ other.ledger ∧
    .offer (.pair false ()) (some 2) ∈ execution.ledger ∧
    .offer (.pair false ()) (some 2) ∉ other.ledger ∧
    (CSL.check assembly separated certificate.ledger [0, 3, 2, 1]).isSome ∧
    CSL.check assembly separated certificate.ledger other.word = none := by decide

end OwnBirth

theorem restoring_configuration_unsupported :
    ¬Nonempty (CSL.Certificate LifetimeExamples.Restoration.assembly) := by
  rintro ⟨certificate⟩
  exact LifetimeExamples.Restoration.not_separated certificate.separated

namespace Interleaved

open FiberExamples

def serial : CompleteRun blocks := ⟨leftWord, by decide, by decide⟩
def overlapping : CompleteRun blocks := ⟨interleaved, by decide, by decide⟩

theorem proper_subset_outside_CSL : serial.ledger ⊂ overlapping.ledger := by decide

end Interleaved

end MinervaOrder.CommunicationHistory.CSLCertificateExamples

/-- info: 'MinervaOrder.CommunicationHistory.CSLCertificateExamples.Mixed.five_word_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSLCertificateExamples.Mixed.five_word_fiber

/-- info: 'MinervaOrder.CommunicationHistory.CSLCertificateExamples.Mixed.accepts_independent_motion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSLCertificateExamples.Mixed.accepts_independent_motion

/-- info: 'MinervaOrder.CommunicationHistory.CSLCertificateExamples.Mixed.rejects_invalid_claims' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSLCertificateExamples.Mixed.rejects_invalid_claims

/-- info: 'MinervaOrder.CommunicationHistory.CSLCertificateExamples.Draining.three_word_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSLCertificateExamples.Draining.three_word_fiber

/-- info: 'MinervaOrder.CommunicationHistory.CSLCertificateExamples.OwnBirth.separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSLCertificateExamples.OwnBirth.separated

/-- info: 'MinervaOrder.CommunicationHistory.CSLCertificateExamples.OwnBirth.pair_facts_disambiguate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSLCertificateExamples.OwnBirth.pair_facts_disambiguate

/-- info: 'MinervaOrder.CommunicationHistory.CSLCertificateExamples.restoring_configuration_unsupported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSLCertificateExamples.restoring_configuration_unsupported

/-- info: 'MinervaOrder.CommunicationHistory.CSLCertificateExamples.Interleaved.proper_subset_outside_CSL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSLCertificateExamples.Interleaved.proper_subset_outside_CSL

/-- info: 'MinervaOrder.CommunicationHistory.CSLCertificateExamples.Mixed.operational_exchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSLCertificateExamples.Mixed.operational_exchange
