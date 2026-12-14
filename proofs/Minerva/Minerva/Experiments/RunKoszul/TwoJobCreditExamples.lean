import Minerva.Experiments.RunKoszul.TwoJobCredit

/-!
# Controls for two named jobs

The delayed helper reaches joint credit only after a positive excursion.
The separated helper offers credit in both coordinates at different times.
The simultaneous helper reaches both requested credits at its second event.
-/

namespace Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Examples

/-- The final cut is valid, and neither count can exceed the number of names. -/
theorem empty_helper_cut_bounds :
    Cut 0 (parked .aabb 0) 4 0 ∧ ¬ Cut 0 (parked .aabb 0) 5 0 ∧
      ¬ Cut 0 (parked .aabb 0) 4 1 := by
  refine ⟨⟨le_rfl, le_rfl, fun e => ?_⟩, ?_, ?_⟩
  · cases e <;> decide
  · intro cut
    exact (by decide : ¬ 5 ≤ 4) cut.baseBound
  · intro cut
    exact (by decide : ¬ 1 ≤ 0) cut.helperBound

def delayed : List Load := [(1,1),(-1,-1),(-1,-1),(1,1)]
def separated : List Load := [(-1,0),(1,0),(0,-1),(0,1)]
def simultaneous : List Load := [(-1,0),(0,-1),(1,0),(0,1)]

private theorem noFour {H : List Load} {a b cap : Load} (four : H.length = 4)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (fits : a ⊔ b ≤ cap)
    (miss : ∀ i : Fin 5, ¬ ((prefixPoint H i.val).activation ≤ cap - (a ⊔ b) ∧
      (prefixPoint H i.val).load ≤ cap - a - b)) : ¬ Connected H a b cap := by
  intro path
  obtain ⟨j,hj,act,credit⟩ := necessary ha hb fits path
  exact miss ⟨j,by omega⟩ ⟨act,credit⟩

/-- The qualifying load exists, but its activation exceeds the slack at either mixed cap. -/
theorem delayed_attainment :
    prefixPoint delayed 3 = ⟨(1,1),(-1,-1)⟩ ∧
    ¬ Connected delayed (1,1) (1,1) (1,1) ∧
    ¬ Connected delayed (1,1) (1,1) (1,2) ∧
    ¬ Connected delayed (1,1) (1,1) (2,1) ∧
    Connected delayed (1,1) (1,1) (2,2) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · exact noFour rfl (by decide) (by decide) (by decide) (by decide)
  · exact noFour rfl (by decide) (by decide) (by decide) (by decide)
  · exact noFour rfl (by decide) (by decide) (by decide) (by decide)
  · exact sufficient (by decide) (by decide) (by decide) (j := 0) (by decide) (by decide) (by decide)

/-- Slack one admits the positive activation. At these footprints only index three can work. -/
theorem positive_activation_required :
    Connected delayed (2,2) (2,2) (3,3) ∧
      ∀ j : Fin 5, (prefixPoint delayed j.val).Within (1,1) (-1,-1) ↔ j.val = 3 := by
  refine ⟨?_,by decide⟩
  exact sufficient (by decide) (by decide) (by decide) (j := 3) (by decide) (by decide) (by decide)

/-- The separated helper connects at both relaxed caps and disconnects at their coordinatewise minimum. -/
theorem separated_caps :
    ¬ Connected separated (1,1) (1,1) (1,1) ∧
      Connected separated (1,1) (1,1) (1,2) ∧ Connected separated (1,1) (1,1) (2,1) := by
  refine ⟨noFour rfl (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
  · exact sufficient (by decide) (by decide) (by decide) (j := 1) (by decide) (by decide) (by decide)
  · exact sufficient (by decide) (by decide) (by decide) (j := 3) (by decide) (by decide) (by decide)

/-- The second helper event completes a joint credit that admits the named exchange. -/
theorem simultaneous_caps :
    (prefixPoint simultaneous 2).Within (0,0) (-1,-1) ∧
      Connected simultaneous (1,1) (1,1) (1,1) := by
  refine ⟨by decide, ?_⟩
  exact sufficient (by decide) (by decide) (by decide) (j := 2) (by decide) (by decide) (by decide)

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Examples.delayed_attainment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms delayed_attainment

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Examples.positive_activation_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_activation_required

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Examples.separated_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms separated_caps

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Examples.simultaneous_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simultaneous_caps

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Examples.empty_helper_cut_bounds' does not depend on any axioms -/
#guard_msgs in
#print axioms empty_helper_cut_bounds

end Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Examples
