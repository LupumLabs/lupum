import Minerva.Experiments.CutLogic.CoatomLoss
import Minerva.Transition.Composition

/-! The order of proper cuts carries persistent observations. These controls test
what pointwise and pairwise summaries can establish about exact continuations. -/

namespace Minerva.Experiments.CutLogic.AntimatroidReplay

open MinervaOrder.FloorFamily MinervaOrder.ResidualReindexing MinervaOrder.Spine
open Minerva.Transition (RecordedEdges)

abbrev Source := FeasiblePunctured disjunctive

private def observationFrame : Family (Fin 4) :=
  {{0}, {0, 1}, {0, 1, 2}, {0, 1, 3}}

abbrev World := Feasible observationFrame

private def a : Source := ⟨{0}, by decide⟩
private def b : Source := ⟨{1}, by decide⟩
private def ae : Source := ⟨{0, 2}, by decide⟩

private def root : World := ⟨{0}, by decide⟩
private def middle : World := ⟨{0, 1}, by decide⟩
private def bothCauses : World := ⟨{0, 1, 2}, by decide⟩
private def effect : World := ⟨{0, 1, 3}, by decide⟩

def observe (source : Source) : World :=
  if source.val = ∅ then root
  else if source.val.card = 1 then middle
  else if 2 ∈ source.val then effect
  else bothCauses

private instance : Fintype Source :=
  inferInstanceAs (Fintype {X : Finset (Fin 3) // X ∈ disjunctive ∧ X ≠ carrier disjunctive})

private instance : Fintype World :=
  inferInstanceAs (Fintype {X : Finset (Fin 4) // X ∈ observationFrame})

def observation : Source →o World :=
  ⟨observe, show ∀ s t : Source, s ≤ t → observe s ≤ observe t by decide⟩

theorem observation_lifts_and_surjects : UpLift observation ∧ Function.Surjective observation :=
  ⟨show ∀ s : Source, ∀ w : World, observe s ≤ w →
      ∃ t : Source, s ≤ t ∧ observe t = w by decide,
    show ∀ w : World, ∃ s : Source, observe s = w by decide⟩

theorem observation_is_image : IsImage Source World :=
  ⟨observation, observation_lifts_and_surjects⟩

/-- A step adds one event. Its decision can depend on both the old and reached cut. -/
def call (source : Source) (accepted : Bool) (target : Source) : Prop :=
  source ≤ target ∧ target.val.card = source.val.card + 1 ∧
    accepted = decide ((0 : Fin 3) ∈ source.val ↔ (2 : Fin 3) ∉ target.val)

private instance (s : Source) (accepted : Bool) (t : Source) : Decidable (call s accepted t) := by
  unfold call
  infer_instance

def execution : LTS Source Bool where
  step := call

def observedExecution : LTS World Bool where
  step source accepted target :=
    ∃ x y, observe x = source ∧ call x accepted y ∧ observe y = target

/-- The representatives agree on the observation and on both marginal future sets. -/
theorem same_marginal_futures :
    observe a = observe b ∧
    (∀ accepted, (∃ y, call a accepted y) ↔ ∃ y, call b accepted y) ∧
    (∀ target, (∃ accepted y, call a accepted y ∧ observe y = target) ↔
      ∃ accepted y, call b accepted y ∧ observe y = target) := by
  decide

/-- The projected refusal from `a` reaches the effect. The actual representative
`b` also permits a refusal, whose reached observation records both causes instead. -/
theorem refusal_record_has_no_lift :
    RecordedEdges.Valid observedExecution (observe b) [(false, effect)] ∧
    ¬∃ y, call b false y ∧ observe y = effect := by
  exact ⟨⟨⟨a, ae, rfl, by decide, rfl⟩, trivial⟩, by decide⟩

private abbrev Independent := FeasiblePunctured ((Finset.univ : Finset (Fin 3)).powerset)

private instance : Fintype Independent :=
  inferInstanceAs (Fintype {X : Finset (Fin 3) //
    X ∈ (Finset.univ : Finset (Fin 3)).powerset ∧
      X ≠ carrier ((Finset.univ : Finset (Fin 3)).powerset)})

private def unit (i : Fin 3) : Independent := ⟨{i}, by revert i; decide⟩

/-- Each pair of alternatives admits a joint proper future. The full join is the
completed cut and lies outside this observer's domain. -/
theorem pairwise_futures_do_not_amalgamate :
    (∀ i j, ∃ x : Independent, unit i ≤ x ∧ unit j ≤ x) ∧
    ¬∃ x : Independent, ∀ i, unit i ≤ x := by
  decide

end Minerva.Experiments.CutLogic.AntimatroidReplay

/-- info: 'Minerva.Experiments.CutLogic.AntimatroidReplay.observation_lifts_and_surjects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.AntimatroidReplay.observation_lifts_and_surjects

/-- info: 'Minerva.Experiments.CutLogic.AntimatroidReplay.observation_is_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.AntimatroidReplay.observation_is_image

/-- info: 'Minerva.Experiments.CutLogic.AntimatroidReplay.same_marginal_futures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.AntimatroidReplay.same_marginal_futures

/-- info: 'Minerva.Experiments.CutLogic.AntimatroidReplay.refusal_record_has_no_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.AntimatroidReplay.refusal_record_has_no_lift

/-- info: 'Minerva.Experiments.CutLogic.AntimatroidReplay.pairwise_futures_do_not_amalgamate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.AntimatroidReplay.pairwise_futures_do_not_amalgamate
