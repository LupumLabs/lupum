import Mathlib.Order.Closure

/-!
One concrete order-theoretic construction, inspired by Mary's test-relative
observer boundary. It is an example for Navier, not an identification of every
wavelet abstraction with this particular closure.

The carrier is the powerset of complete states ordered by inclusion. Closure
adds every state indistinguishable under the selected tests. More tests give a
smaller closure. No evolution law or finite-dimensionality follows from this
construction alone; computations retain their actual support separately.
-/

namespace Minerva.Navier

variable {State Test Observation : Type*}

def agreesOn (observe : Test → State → Observation) (tests : Set Test)
    (x y : State) : Prop := ∀ test ∈ tests, observe test x = observe test y

/-- Saturation by the observations available at this boundary. -/
def observationClosure (observe : Test → State → Observation) (tests : Set Test) :
    ClosureOperator (Set State) where
  toFun states := {y | ∃ x ∈ states, agreesOn observe tests x y}
  monotone' := by
    intro states larger included y witness
    obtain ⟨x, hx, same⟩ := witness
    exact ⟨x, included hx, same⟩
  le_closure' := by
    intro states x hx
    exact ⟨x, hx, fun _ _ => rfl⟩
  idempotent' := by
    intro states
    apply Set.ext
    intro z
    constructor
    · rintro ⟨y, ⟨x, hx, xy⟩, yz⟩
      exact ⟨x, hx, fun test ht => (xy test ht).trans (yz test ht)⟩
    · intro hz
      exact ⟨z, hz, fun _ _ => rfl⟩

theorem more_tests_smaller_closure (observe : Test → State → Observation)
    {small large : Set Test} (included : small ⊆ large) (states : Set State) :
    observationClosure observe large states ⊆ observationClosure observe small states := by
  rintro y ⟨x, hx, same⟩
  exact ⟨x, hx, fun test ht => same test (included ht)⟩

theorem finer_tests_cannot_recover_erased_information (observe : Test → State → Observation)
    {small large : Set Test} (included : small ⊆ large) (states : Set State) :
    observationClosure observe large (observationClosure observe small states) =
      observationClosure observe small states := by
  apply le_antisymm
  · exact (more_tests_smaller_closure observe included _).trans_eq
      ((observationClosure observe small).idempotent states)
  · exact (observationClosure observe large).le_closure _

/- Adding an intervention readout may separate states the current readout
cannot distinguish. The hidden Boolean represents a suspended packet location. -/
namespace PacketBoundary

def readout (afterRelease hiddenLocation : Bool) : Bool :=
  if afterRelease then hiddenLocation else false

theorem current_test_identifies_locations :
    agreesOn readout ({false} : Set Bool) false true := by
  intro test ht
  have : test = false := ht
  subst test
  rfl

theorem release_test_distinguishes_locations :
    ¬ agreesOn readout (Set.univ : Set Bool) false true := by
  intro same
  have impossible := same true (Set.mem_univ true)
  exact Bool.false_ne_true impossible

theorem no_release_readout_from_current_readout :
    ¬ ∃ upgrade : Bool → Bool, ∀ location, readout true location = upgrade (readout false location) := by
  rintro ⟨upgrade, agrees⟩
  exact Bool.false_ne_true ((agrees false).trans (agrees true).symm)

end PacketBoundary
end Minerva.Navier

/-- info: 'Minerva.Navier.observationClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.observationClosure
/-- info: 'Minerva.Navier.more_tests_smaller_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.more_tests_smaller_closure
/-- info: 'Minerva.Navier.PacketBoundary.current_test_identifies_locations' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Navier.PacketBoundary.current_test_identifies_locations
/-- info: 'Minerva.Navier.PacketBoundary.release_test_distinguishes_locations' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Navier.PacketBoundary.release_test_distinguishes_locations

/-- info: 'Minerva.Navier.finer_tests_cannot_recover_erased_information' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.finer_tests_cannot_recover_erased_information
/-- info: 'Minerva.Navier.PacketBoundary.no_release_readout_from_current_readout' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Navier.PacketBoundary.no_release_readout_from_current_readout
