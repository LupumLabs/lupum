import MinervaOrder.IntuitionisticFiniteCompletion
import MinervaOrder.IntuitionisticCompletionExamples

/-!
# Named filtration boundaries

Closed rows remain exact, cyclic known worlds stay distinct, and a failed
negation survives without selecting negation. Anonymous blocks can stitch
paths, so the projection is deliberately not a future-lifting frame map.
-/

namespace MinervaOrder.Intuitionistic.FiltrationExamples

open Completion.Filtration CompletionExamples

noncomputable def filtered : Completion partialChain :=
  completion extended (enumerate p) (vocabulary_adequate p)

theorem known_cycle_distinct :
    embed cycle.minimal (enumerate p) false ≠ embed cycle.minimal (enumerate p) true :=
  fun equal => Bool.false_ne_true ((embed cycle.minimal (enumerate p)).injective equal)

theorem closed_root_exact (target : filtered.World) :
    filtered.system.step (filtered.embed 0) () target ↔ filtered.embed 1 = target := by
  change (system extended (enumerate p)).step (embed extended (enumerate p) 0) () target ↔
    embed extended (enumerate p) 1 = target
  rw [closed_row extended (enumerate p) 0 rfl target]
  constructor
  · rintro ⟨next, edge, equal⟩
    have same : next = 1 := Fin.ext edge.symm
    subst next
    exact equal
  · intro equal
    exact ⟨1, rfl, equal⟩

theorem negation_not_selected : p.neg ∉ Set.range (enumerate p) := by
  rw [enumerate_range]
  decide

theorem negation_failure_retained : ¬filtered.Forces 0 p.neg :=
  not_negation extended (enumerate p) (vocabulary_adequate p) (query_selected p) 0
    closed_root_disagrees_on_negation.2.2

theorem small_bound : bound (Known := Fin 2) p = 4 := by decide

def endpoints : Exploration Bool Unit where
  system := ⟨fun _ _ _ => False⟩
  model := ⟨fun _ => ⊥⟩
  closed _ := False

def disconnected : Completion endpoints where
  World := Fin 4
  system := ⟨fun w _ v => (w = 0 ∧ v = 1) ∨ (w = 2 ∧ v = 3)⟩
  model := ⟨fun _ => ⊥⟩
  embed := ⟨fun known => if known then 3 else 0, by decide⟩
  steps h := False.elim h
  atoms _ _ := Iff.rfl
  closed _ h := False.elim h

private theorem anonymous_agree :
    project disconnected (enumerate p) (1 : Fin 4) = project disconnected (enumerate p) (2 : Fin 4) := by
  apply Subtype.ext
  change tag disconnected (enumerate p) (1 : Fin 4) = tag disconnected (enumerate p) (2 : Fin 4)
  have first : ¬∃ known, disconnected.embed known = (1 : Fin 4) := by
    change ¬∃ known : Bool, (if known then (3 : Fin 4) else 0) = 1
    decide
  have second : ¬∃ known, disconnected.embed known = (2 : Fin 4) := by
    change ¬∃ known : Bool, (if known then (3 : Fin 4) else 0) = 2
    decide
  simp only [tag, first, second, dite_false, Sum.inr.injEq]
  funext i
  have member : enumerate p i ∈ Set.range (enumerate p) := ⟨i, rfl⟩
  rw [enumerate_range] at member
  have entry : enumerate p i = p := by
    simpa [vocabulary, Formula.subformulas, p] using member
  unfold profile
  rw [entry]
  rfl

theorem new_path :
    (system disconnected (enumerate p)).Reach
      (project disconnected (enumerate p) (0 : Fin 4)) (project disconnected (enumerate p) (3 : Fin 4)) := by
  have first := step disconnected (enumerate p) (0 : Fin 4) (1 : Fin 4) (Or.inl ⟨rfl, rfl⟩)
  have second := step disconnected (enumerate p) (2 : Fin 4) (3 : Fin 4) (Or.inr ⟨rfl, rfl⟩)
  rw [anonymous_agree] at first
  exact Spine.LTS.Reach.tail (Spine.LTS.Reach.single first) second

theorem new_path_does_not_lift : ¬disconnected.system.Reach (0 : Fin 4) (3 : Fin 4) := by
  have confined : ∀ {world : Fin 4}, disconnected.system.Reach (0 : Fin 4) world → world = 0 ∨ world = 1 := by
    intro world path
    induction path with
    | refl => exact Or.inl rfl
    | tail _ move ih =>
      obtain ⟨_, edge⟩ := move
      change (_ = 0 ∧ _ = 1) ∨ (_ = 2 ∧ _ = 3) at edge
      rcases edge with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact Or.inr rfl
      · simp at ih
  intro path
  have impossible := confined path
  simp at impossible

end MinervaOrder.Intuitionistic.FiltrationExamples

/-- info: 'MinervaOrder.Intuitionistic.FiltrationExamples.known_cycle_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FiltrationExamples.known_cycle_distinct

/-- info: 'MinervaOrder.Intuitionistic.FiltrationExamples.closed_root_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FiltrationExamples.closed_root_exact

/-- info: 'MinervaOrder.Intuitionistic.FiltrationExamples.negation_not_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FiltrationExamples.negation_not_selected

/-- info: 'MinervaOrder.Intuitionistic.FiltrationExamples.negation_failure_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FiltrationExamples.negation_failure_retained

/-- info: 'MinervaOrder.Intuitionistic.FiltrationExamples.small_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FiltrationExamples.small_bound

/-- info: 'MinervaOrder.Intuitionistic.FiltrationExamples.new_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FiltrationExamples.new_path

/-- info: 'MinervaOrder.Intuitionistic.FiltrationExamples.new_path_does_not_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.FiltrationExamples.new_path_does_not_lift
