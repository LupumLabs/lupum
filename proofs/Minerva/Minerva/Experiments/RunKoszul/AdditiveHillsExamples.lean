import Minerva.Experiments.RunKoszul.AdditiveHills

/-! Positive residual slack, a complete normalized history, and one pair of hills
whose serial exchange allowance depends on the untouched axis. -/

namespace Minerva.Experiments.RunKoszul.AdditiveHillsExamples

open AdditiveSchedule AdditiveHills

private def unitHill : Profile := ⟨2, [0,1,0], by decide⟩
private def valley : Profile := ⟨6, [0,1,2,1,2,1,0], by decide⟩
private def model (cap : Nat) : Model := ⟨unitHill, valley, unitHill, cap⟩

private def peakOrdinal : Axis → Nat → Nat
  | .a, _ | .c, _ => 1
  | .b, i => if i ≤ 3 then 2 else 4

private def packet (cap : Nat) : Packets (model cap) where
  peak := peakOrdinal
  valid := by
    intro ax i pos bound
    cases ax <;> simp [peakOrdinal, model, unitHill, valley, Model.profile]
    split <;> decide
  ordered := by
    intro ax i j pos le bound
    cases ax <;> simp [peakOrdinal]
    split <;> split <;> omega
  fixed := by
    intro ax i pos bound
    cases ax <;> simp [peakOrdinal]
    split <;> decide
  phase := by
    rintro ⟨ax, i⟩ ⟨lo, hi⟩
    cases ax with
    | a => change 0 < i at lo; change i ≤ 2 at hi
           have cases : i = 1 ∨ i = 2 := by omega
           rcases cases with rfl | rfl <;> rfl
    | b => change 0 < i at lo; change i ≤ 6 at hi
           have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
           rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    | c => change 0 < i at lo; change i ≤ 2 at hi
           have cases : i = 1 ∨ i = 2 := by omega
           rcases cases with rfl | rfl <;> rfl

/-- At B's first peak, serialization includes its return to the positive valley.
At its second peak it includes the full return to zero. -/
theorem two_boundaries :
    (packet 2).boundary .b 2 = 3 ∧ valley.height 2 = 2 ∧ valley.height 3 = 1 ∧
    (packet 2).boundary .b 4 = 6 ∧ valley.height 4 = 2 ∧ valley.height 6 = 0 := by decide

/-- Two unit hills fit together initially and fail together at the stored B valley. -/
theorem background_changes_square :
    (model 2).automaton.declared .zero .a .c ∧
      ¬(model 2).automaton.declared ⟨0,3,0⟩ .a .c := by decide

private def mixed : List Axis := [.a,.b,.b,.a,.b,.c,.b,.b,.c,.b]
private def start : (model 3).Complete := (model 3).completeOf mixed (by decide)

/-- A concrete complete run with a positive valley serializes to four blocks.
The inversion budget is computed from its literal named events. -/
theorem mixed_normalizes :
    ∃ n ≤ 4, ∃ out : (model 3).Complete,
      out.1.word = [.a,.a,.b,.b,.b,.c,.c,.b,.b,.b] ∧ Actual (model 3) n start out := by
  obtain ⟨n, bound, out, word, route⟩ := normalize (packet 3) start
  refine ⟨n, bound.trans (by decide), out, word.trans (by decide), route⟩

end Minerva.Experiments.RunKoszul.AdditiveHillsExamples

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHillsExamples.two_boundaries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHillsExamples.two_boundaries

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHillsExamples.background_changes_square' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHillsExamples.background_changes_square

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHillsExamples.mixed_normalizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHillsExamples.mixed_normalizes
