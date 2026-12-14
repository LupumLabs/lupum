import Minerva.Experiments.RunKoszul.PrefixReachability
import Minerva.Experiments.RunKoszul.TerminalPrefixes

/-!
# Distinct-prefix targets for finite search

A successful test uses each requested label once in the initial block. Other
copies of a requested label may remain in the suffix.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability

universe u v

variable {State : Type u} {Event : Type v} [DecidableEq Event]
variable {A : Automaton State Event} {source : State}

/-- Match a set of distinct initial labels in any order. -/
def distinctPrefixTest (events : Finset Event) (word : List Event) : Bool :=
  let initial := word.take events.card
  decide (initial.Nodup ∧ initial.toFinset = events)

theorem distinctPrefixTest_eq_true_iff {events : Finset Event} {word : List Event} :
    distinctPrefixTest events word = true ↔
      ∃ initial suffix, initial.Nodup ∧ initial.toFinset = events ∧ word = initial ++ suffix := by
  simp only [distinctPrefixTest, decide_eq_true_eq]
  constructor
  · rintro ⟨distinct, labels⟩
    exact ⟨word.take events.card, word.drop events.card, distinct, labels,
      (List.take_append_drop _ _).symm⟩
  · rintro ⟨initial, suffix, distinct, labels, rfl⟩
    have length : events.card = initial.length := by
      rw [← labels, List.toFinset_card_of_nodup distinct]
    simpa [length] using And.intro distinct labels

theorem hasTarget_distinctPrefix_iff (seed : Run A source) (events : Finset Event) :
    HasTarget seed (distinctPrefixTest events) ↔ (RunClass.ofRun seed).HasDistinctPrefix events := by
  constructor
  · rintro ⟨run, same, accepted⟩
    obtain ⟨initial, suffix, distinct, labels, split⟩ := distinctPrefixTest_eq_true_iff.mp accepted
    exact ⟨run, initial, suffix, same, distinct, labels, split⟩
  · rintro ⟨run, initial, suffix, same, distinct, labels, split⟩
    exact ⟨run, same, distinctPrefixTest_eq_true_iff.mpr ⟨initial, suffix, distinct, labels, split⟩⟩

end Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.hasTarget_distinctPrefix_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.hasTarget_distinctPrefix_iff
