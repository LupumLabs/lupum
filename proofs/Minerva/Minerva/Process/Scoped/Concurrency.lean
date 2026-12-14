import Minerva.Process.Scoped.Support

/-!
# Physical squares for separately owned closures

The shared frame retains allocated names, including names referenced by both
steps. Separation concerns the consumed closures, not disjoint name support.
-/

namespace Minerva.Process.Scoped

theorem separated_consumers {left left' right right' : State} {a b : Action}
    (first : Step left a left') (second : Step right b right')
    (unique : (left.merge right).prefixes.Nodup) : Disjoint a.consumed b.consumed := by
  rw [State.prefixes_merge] at unique
  have separate : Disjoint left.prefixes right.prefixes := (Multiset.nodup_add.mp unique).2.2
  exact Multiset.disjoint_of_subset_right second.consumed_subset
    (Multiset.disjoint_of_subset_left first.consumed_subset separate)

theorem separated_square {left left' right right' : State} {a b : Action}
    (first : Step left a left') (second : Step right b right') (frame : State) :
    Step ((left.merge right).merge frame) a ((left'.merge right).merge frame) ∧
      Step ((left'.merge right).merge frame) b ((left'.merge right').merge frame) ∧
      Step ((left.merge right).merge frame) b ((left.merge right').merge frame) ∧
      Step ((left.merge right').merge frame) a ((left'.merge right').merge frame) := by
  refine ⟨(first.frame right).frame frame, ?_, ?_, (first.frame right').frame frame⟩
  · simpa only [State.merge_comm right left', State.merge_comm right' left'] using
      (second.frame left').frame frame
  · simpa only [State.merge_comm right left, State.merge_comm right' left] using
      (second.frame left).frame frame

theorem separated_paths {left left' right right' : State} {a b : Action}
    (first : Step left a left') (second : Step right b right') (frame : State) :
    system.Path [a, b] ((left.merge right).merge frame) ((left'.merge right').merge frame) ∧
      system.Path [b, a] ((left.merge right).merge frame) ((left'.merge right').merge frame) := by
  obtain ⟨aFirst, bLast, bFirst, aLast⟩ := separated_square first second frame
  exact ⟨.cons aFirst (.cons bLast (.nil _)), .cons bFirst (.cons aLast (.nil _))⟩

theorem Source.separated_paths (source : Source) {left left' right right' frame : State}
    {word : List Action} {a b : Action}
    (path : system.Path word source.initial ((left.merge right).merge frame))
    (first : Step left a left') (second : Step right b right') :
    Disjoint a.consumed b.consumed ∧
      system.Path [a, b] ((left.merge right).merge frame) ((left'.merge right').merge frame) ∧
      system.Path [b, a] ((left.merge right).merge frame) ((left'.merge right').merge frame) := by
  have unique := (source.run_invariants path).1
  rw [State.prefixes_merge] at unique
  exact ⟨separated_consumers first second (Multiset.nodup_add.mp unique).1,
    Minerva.Process.Scoped.separated_paths first second frame⟩

end Minerva.Process.Scoped

/-- info: 'Minerva.Process.Scoped.separated_consumers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.separated_consumers

/-- info: 'Minerva.Process.Scoped.separated_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.separated_square

/-- info: 'Minerva.Process.Scoped.separated_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.separated_paths

/-- info: 'Minerva.Process.Scoped.Source.separated_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Source.separated_paths
