import MinervaOrder.PetriEvaluation
import MinervaOrder.OccurrenceHistory

/-!
# Selected histories through bounded silent evaluation

Reachability binds every ledger to its invocation. Silent phases retain the
same selected history; terminality is recovered after bounded cleanup.
-/

namespace MinervaOrder.OccurrenceEvaluation

open Spine OccurrenceHistory PetriNet

variable {ι P T : Type*} [DecidableEq ι] [Fintype ι] {h : ι → ℕ}
  {C : Context h} {N : PetriNet.Net P T}

abbrev Certificate (N : PetriNet.Net P T) (C : Context h) :=
  EvaluationCertificate N (OccurrenceHistory.system C) (seed C)

def initial (_E : Certificate N C) : ReachableMarking N × Ledger C :=
  (ReachableMarking.start N, initialLedger C)

def Represented (E : Certificate N C) :=
  {z : ReachableMarking N × Ledger C //
    (E.evaluation.observed (update C)).Reach (initial E) z}

namespace Represented

variable {E : Certificate N C}

def start (E : Certificate N C) : Represented E := ⟨initial E, .refl _ _⟩

def history (z : Represented E) : History C :=
  ⟨E.observe z.1, by
    obtain ⟨w, path⟩ := (LTS.reach_iff_path _).mp z.2
    have projected := (E.evaluation.withMonitor (update C)).path_project path
    have root := E.observed_initial (initialLedger C)
    have reach : (observed C).Reach (E.observe (initial E)) (E.observe z.1) := projected.reach
    change E.observe (initial E) = OccurrenceHistory.initial C at root
    rw [root] at reach
    exact reach⟩

def system (E : Certificate N C) : LTS (Represented E) (Option (Increment C)) :=
  ⟨fun z a z' => (E.evaluation.observed (update C)).step z.1 a z'.1⟩

def evaluation (E : Certificate N C) : Evaluation (system E) (History.transition C) where
  decode := history
  delay := E.evaluation.delay
  remaining z := E.evaluation.remaining z.1.1
  bounded z := E.evaluation.bounded z.1.1
  silent step := ⟨Subtype.ext ((E.evaluation.withMonitor (update C)).silent step).1,
    ((E.evaluation.withMonitor (update C)).silent step).2⟩
  visible step := (E.evaluation.withMonitor (update C)).visible step
  progress z positive := by
    obtain ⟨z', step⟩ := (E.evaluation.withMonitor (update C)).progress z.1 positive
    exact ⟨⟨z', z.2.tail step⟩, step⟩
  ready z zero a s step := by
    obtain ⟨z', hs, heq⟩ := (E.evaluation.withMonitor (update C)).ready z.1 zero a s.1 step
    exact ⟨⟨z', z.2.tail hs⟩, hs, Subtype.ext heq⟩

theorem history_start (E : Certificate N C) : (start E).history = History.start C :=
  Subtype.ext (E.observed_initial (initialLedger C))

theorem history_surjective (E : Certificate N C) :
    Function.Surjective (history (E := E)) := by
  intro q
  obtain ⟨w, path⟩ := (LTS.reach_iff_path _).mp (History.start_reach q)
  obtain ⟨v, z, _, _, heq⟩ := (evaluation E).path_lift (start E) (history_start E ▸ path)
  exact ⟨z, heq⟩

theorem history_eq_iff (z z' : Represented E) :
    z.history = z'.history ↔
      E.evaluation.decode z.1.1 = E.evaluation.decode z'.1.1 ∧ z.1.2 = z'.1.2 := by
  constructor
  · intro heq
    exact Prod.mk.inj (congrArg Subtype.val heq)
  · rintro ⟨hs, hL⟩
    exact Subtype.ext (Prod.ext hs hL)

theorem visible_length_bound {z z' : Represented E} {w : List (Option (Increment C))}
    (path : (system E).Path w z z') :
    (w.filterMap id).length ≤ Fintype.card (Increment C) := by
  have projected := (evaluation E).path_project path
  obtain ⟨s, hs, _⟩ := History.projection.1.path rfl projected
  exact OccurrenceHistory.path_length_bound hs

theorem path_length_bound {z z' : Represented E} {w : List (Option (Increment C))}
    (path : (system E).Path w z z') :
    w.length ≤ Fintype.card (Increment C) * (E.evaluation.delay + 1) + E.evaluation.delay := by
  have cost := (evaluation E).path_cost path
  have length := visible_length_bound path
  have bound := E.evaluation.bounded z.1.1
  have scaled := Nat.mul_le_mul_right (E.evaluation.delay + 1) length
  change w.length + E.evaluation.remaining z'.1.1 ≤
    (w.filterMap id).length * (E.evaluation.delay + 1) + E.evaluation.remaining z.1.1 at cost
  omega

theorem mustComplete (z : Represented E) : (system E).MustComplete z := by
  apply (evaluation E).mustComplete_of_path_bound z (Fintype.card (Increment C))
  intro w q path
  obtain ⟨s, hs, _⟩ := History.projection.1.path rfl path
  exact OccurrenceHistory.path_length_bound hs

end Represented

end MinervaOrder.OccurrenceEvaluation

/-- info: 'MinervaOrder.OccurrenceEvaluation.Represented.history_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceEvaluation.Represented.history_start

/-- info: 'MinervaOrder.OccurrenceEvaluation.Represented.history_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceEvaluation.Represented.history_surjective

/-- info: 'MinervaOrder.OccurrenceEvaluation.Represented.history_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceEvaluation.Represented.history_eq_iff

/-- info: 'MinervaOrder.OccurrenceEvaluation.Represented.visible_length_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceEvaluation.Represented.visible_length_bound

/-- info: 'MinervaOrder.OccurrenceEvaluation.Represented.path_length_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceEvaluation.Represented.path_length_bound

/-- info: 'MinervaOrder.OccurrenceEvaluation.Represented.mustComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceEvaluation.Represented.mustComplete

/-- info: 'MinervaOrder.OccurrenceEvaluation.Represented.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceEvaluation.Represented.evaluation
