import MinervaOrder.SpineOutcomes

/-!
# Relabeling without deleting executions

Hiding changes labels. Every original edge remains represented, including
silent loops and disabled-selection stutters when the source contains them.
-/

namespace MinervaOrder.Spine

variable {S S' A B O : Type*}

namespace LTS

def relabel (T : LTS S A) (labels : A → B) : LTS S B :=
  ⟨fun s b t => ∃ a, T.step s a t ∧ labels a = b⟩

theorem relabel_move_iff (T : LTS S A) (labels : A → B) (s t : S) :
    (T.relabel labels).Move s t ↔ T.Move s t := by
  constructor
  · rintro ⟨_, a, ha, _⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨labels a, a, ha, rfl⟩

theorem relabel_reach_iff (T : LTS S A) (labels : A → B) (s t : S) :
    (T.relabel labels).Reach s t ↔ T.Reach s t := by
  have hm : (T.relabel labels).Move = T.Move :=
    funext fun s => funext fun t => propext (relabel_move_iff T labels s t)
  simp only [Reach, hm]

theorem relabel_terminal_iff (T : LTS S A) (labels : A → B) (s : S) :
    (T.relabel labels).Terminal s ↔ T.Terminal s := by
  constructor
  · intro ht a t ha
    exact ht (labels a) t ⟨a, ha, rfl⟩
  · rintro ht _ t ⟨a, ha, _⟩
    exact ht a t ha

theorem relabel_outcomes (T : LTS S A) (labels : A → B) (observe : S → O) (s : S) :
    (T.relabel labels).outcomes observe s = T.outcomes observe s := by
  ext o
  simp only [outcomes, Set.mem_setOf_eq, relabel_reach_iff, relabel_terminal_iff]

end LTS

theorem Bisimulation.relabel {T : LTS S A} {U : LTS S' A} {R : S → S' → Prop}
    (h : Bisimulation T U R) (labels : A → B) :
    Bisimulation (T.relabel labels) (U.relabel labels) R := by
  constructor
  · rintro p q hpq _ p' ⟨a, ha, rfl⟩
    obtain ⟨q', hq, hr⟩ := h.1 hpq ha
    exact ⟨q', ⟨a, hq, rfl⟩, hr⟩
  · rintro q p hpq _ q' ⟨a, ha, rfl⟩
    obtain ⟨p', hp, hr⟩ := h.2 hpq ha
    exact ⟨p', ⟨a, hp, rfl⟩, hr⟩

end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.LTS.relabel_move_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.relabel_move_iff

/-- info: 'MinervaOrder.Spine.LTS.relabel_reach_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.relabel_reach_iff

/-- info: 'MinervaOrder.Spine.LTS.relabel_terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.relabel_terminal_iff

/-- info: 'MinervaOrder.Spine.LTS.relabel_outcomes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.relabel_outcomes

/-- info: 'MinervaOrder.Spine.Bisimulation.relabel' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.relabel
