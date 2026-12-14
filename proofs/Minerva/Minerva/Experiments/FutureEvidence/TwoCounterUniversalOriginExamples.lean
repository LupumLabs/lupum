import Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin
import Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples

/-!
# Universal origin examples

`allOriginsHit` is evaluated by `decide` on every fixture of the family and agrees
with the proved winning facts. One origin query can be a false hit: at the join and
at the hidden front the query at control `0` hits and the origin loses. In both
sources control `1` is the sink class of the proof; its origin query fails, so the
universal answer is exact.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples

open TwoCounterBackwardBasis TwoCounterBoxClosure TwoCounterActivation
  TwoCounterUniversalOrigin TwoCounterBackwardBasisExamples TwoCounterBoxClosureExamples
  TwoCounterActivationExamples

/-! ## Fixtures with a losing origin -/

theorem twoSeeds_allOrigins :
    allOriginsHit twoSeeds = false ∧ ¬ ∀ v, Win twoSeeds v (0, 0) :=
  ⟨by decide, fun h => twoSeeds_origin_loses (h 0)⟩

theorem threeSeeds_allOrigins :
    allOriginsHit threeSeeds = false ∧ ¬ ∀ v, Win threeSeeds v (0, 0) := by
  refine ⟨by decide, fun h => ?_⟩
  have := (threeSeeds_win_iff _).1 (h 0)
  simp only [Prod.mk_le_mk] at this
  omega

theorem cancelling_allOrigins :
    allOriginsHit cancelling = false ∧ ¬ ∀ v, Win cancelling v (0, 0) :=
  ⟨by decide, fun h => cancelling_origin_loses (h 0)⟩

theorem selfLoop_allOrigins :
    allOriginsHit selfLoop = false ∧ ¬ ∀ v, Win selfLoop v (0, 0) := by
  refine ⟨by decide, fun h => ?_⟩
  have := (selfLoop_win_iff _).1 (h 0)
  simp only [Prod.mk_le_mk] at this
  omega

theorem dropSrc_allOrigins : allOriginsHit dropSrc = false := by decide

/-- A source with no seed loses everywhere. -/
theorem guardLoop_allOrigins :
    allOriginsHit guardLoop = false ∧ ¬ ∀ v, Win guardLoop v (0, 0) := by
  refine ⟨by decide, fun h => ?_⟩
  obtain ⟨d, _, s, mem, _⟩ := h 0
  simp at mem

/-! ## Fixtures where every origin wins -/

theorem unguarded_allOrigins :
    allOriginsHit unguarded = true ∧ ∀ v, Win unguarded v (0, 0) := by
  refine ⟨by decide, fun v => ?_⟩
  match v with
  | 0 => exact unguarded_origin_wins
  | 1 => exact win_of_covers unguarded ⟨(0, 0), by simp, le_rfl⟩

/-- The universal answer agrees with the direct proof `pump_win`. -/
theorem pump_allOrigins :
    allOriginsHit pumpSrc = true ∧ ∀ v, Win pumpSrc v (0, 0) := by
  have hit : allOriginsHit pumpSrc = true := by decide
  refine ⟨hit, fun v => ?_⟩
  match v with
  | 0 => exact pump_win 100
  | 1 => exact allOriginsHit_iff.1 hit 1

theorem pump_large_allOrigins :
    allOriginsHit (pump 1000000000000) = true ∧ ∀ v, Win (pump 1000000000000) v (0, 0) := by
  have hit : allOriginsHit (pump 1000000000000) = true := by decide
  exact ⟨hit, allOriginsHit_iff.1 hit⟩

/-! ## A false hit and its sink -/

/-- Control `1` has no edge, so its origin reaches only itself. -/
theorem joinSrc_sink :
    OReach joinSrc 0 1 ∧ ¬ OReach joinSrc 1 0 ∧ ∀ w, OReach joinSrc 1 w → OReach joinSrc w 1 := by
  have out : ∀ {w y}, Relation.ReflTransGen (Step joinSrc) (1, (0, 0)) (w, y) → w = 1 := by
    intro w y p
    rcases p.cases_head with same | ⟨_, ⟨e, mem, src, _⟩, _⟩
    · exact (Prod.ext_iff.1 same).1.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp at src
  refine ⟨⟨(1, 0), .single ⟨⟨0, 1, (0, 0), (1, 0)⟩, List.mem_cons_self, rfl,
    ⟨Nat.zero_le _, Nat.zero_le _⟩, rfl⟩⟩, fun ⟨_, p⟩ => absurd (out p) (by decide), ?_⟩
  rintro w ⟨_, p⟩
  rw [out p]
  exact oreach_refl 1

/-- The origin at `0` loses only because its successor `1` loses. The query at `0`
is a false hit; the query at the sink `1` fails, and so does the universal check. -/
theorem joinSrc_allOrigins :
    activatedHit joinSrc 0 (0, 0) = true ∧ ¬ Win joinSrc 0 (0, 0) ∧
      activatedHit joinSrc 1 (0, 0) = false ∧ allOriginsHit joinSrc = false :=
  ⟨by decide, joinSrc_origin_loses, by decide, by decide⟩

/-- The hidden front of the activation examples: the query at `0` hits and the origin
loses, while the universal check fails at `1`. -/
theorem hiddenFront_allOrigins :
    activatedHit hiddenFront 0 (0, 0) = true ∧ ¬ Win hiddenFront 0 (0, 0) ∧
      (¬ ∀ v, activatedHit hiddenFront v (0, 0) = true) ∧ allOriginsHit hiddenFront = false :=
  ⟨by decide, hiddenFront_origin_loses, by decide, by decide⟩

end Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.twoSeeds_allOrigins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.twoSeeds_allOrigins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.threeSeeds_allOrigins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.threeSeeds_allOrigins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.cancelling_allOrigins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.cancelling_allOrigins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.selfLoop_allOrigins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.selfLoop_allOrigins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.dropSrc_allOrigins' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.dropSrc_allOrigins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.guardLoop_allOrigins' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.guardLoop_allOrigins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.unguarded_allOrigins' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.unguarded_allOrigins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.pump_allOrigins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.pump_allOrigins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.pump_large_allOrigins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.pump_large_allOrigins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.joinSrc_sink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.joinSrc_sink

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.joinSrc_allOrigins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.joinSrc_allOrigins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.hiddenFront_allOrigins' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOriginExamples.hiddenFront_allOrigins
