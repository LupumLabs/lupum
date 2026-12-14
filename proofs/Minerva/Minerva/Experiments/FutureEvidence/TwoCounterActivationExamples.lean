import Minerva.Experiments.FutureEvidence.TwoCounterActivation
import Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples

/-!
# Activated box closure examples

`activatedHit` is evaluated by `decide` and compared with proved winning facts. The
pump family needs a guard of size `N` on a unit self-loop: activation reaches it in
one closure phase for every `N`, while a cap below `N` misses it. The guard-erasure
loop shows that activation tests the whole consume vector and that infinity appears
only in the coordinate with positive weight. The hidden-front family is outside W2:
there the activated hit is a box hit with no win, so `activatedHit_iff` is exact for
`Hit`, and `Hit` differs from `Win` off the W2 cone.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples

open TwoCounterBackwardBasis TwoCounterBoxClosure TwoCounterMaxPlus TwoCounterActivation
  TwoCounterBackwardBasisExamples TwoCounterBoxClosureExamples

/-! ## Earlier fixtures -/

theorem twoSeeds_activated :
    activatedHit twoSeeds 0 (0, 0) = false ∧ ¬ Win twoSeeds 0 (0, 0) ∧
      activatedHit twoSeeds 0 (0, 3) = true ∧ Win twoSeeds 0 (0, 3) :=
  ⟨by decide, twoSeeds_origin_loses, by decide, (twoSeeds_win_iff _).2 (Or.inl le_rfl)⟩

theorem threeSeeds_activated :
    activatedHit threeSeeds 0 (1, 1) = true ∧ Win threeSeeds 0 (1, 1) ∧
      activatedHit threeSeeds 0 (0, 2) = false := by
  refine ⟨by decide, (threeSeeds_win_iff _).2 (Or.inr (Or.inl le_rfl)), by decide⟩

theorem cancelling_activated :
    activatedHit cancelling 0 (0, 0) = false ∧ ¬ Win cancelling 0 (0, 0) ∧
      activatedHit cancelling 0 (3, 3) = true ∧ Win cancelling 0 (3, 3) :=
  ⟨by decide, cancelling_origin_loses, by decide, (cancelling_win_iff _).2 le_rfl⟩

theorem unguarded_activated :
    activatedHit unguarded 0 (0, 0) = true ∧ Win unguarded 0 (0, 0) :=
  ⟨by decide, unguarded_origin_wins⟩

theorem selfLoop_activated :
    activatedHit selfLoop 0 (2, 3) = false ∧ ¬ Win selfLoop 0 (2, 3) ∧
      activatedHit selfLoop 0 (3, 3) = true ∧ Win selfLoop 0 (3, 3) := by
  refine ⟨by decide, ?_, by decide, (selfLoop_win_iff _).2 le_rfl⟩
  rw [selfLoop_win_iff]
  simp only [Prod.mk_le_mk]
  omega

/-- The unnormalized join keeps its false hit; normalization by the proved minima
removes it. -/
theorem joinSrc_activated :
    activatedHit joinSrc 0 (0, 0) = true ∧ ¬ Win joinSrc 0 (0, 0) ∧
      activatedHit (normalize joinSrc joinBase) (0 : Fin 2) (0, 0) = false :=
  ⟨by decide, joinSrc_origin_loses, by decide⟩

/-- A cap is not needed before a decreasing edge. -/
theorem dropSrc_activated :
    activatedHit dropSrc 0 (2, 0) = true ∧ cappedHit dropSrc 1 0 (2, 0) = false :=
  ⟨by decide, by decide⟩

/-! ## A large guard behind a unit loop -/

/-- Control `0` has a self-loop that adds `(1,0)` and an edge to `1` that consumes
`(N,0)`. The seed `(0,0)` is at `1`. -/
abbrev pump (N : Nat) : Source :=
  ⟨2, [⟨0, 0, (0, 0), (1, 0)⟩, ⟨0, 1, (N, 0), (0, 0)⟩],
    fun v => if v = 1 then [(0, 0)] else []⟩

abbrev pumpSrc : Source := pump 100

/-- `N` loop steps, then the guarded edge, win from the origin. -/
theorem pump_win (N : Nat) : Win (pump N) 0 (0, 0) := by
  have loop : ∀ k, Relation.ReflTransGen (Step (pump N)) (0, (0, 0)) (0, (k, 0)) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih =>
      refine ih.tail ⟨⟨0, 0, (0, 0), (1, 0)⟩, List.mem_cons_self, rfl,
        ⟨Nat.zero_le _, Nat.zero_le _⟩, ?_⟩
      simp
  refine win_of_path (pump N) (d := (1, (0, 0))) ((loop N).tail ⟨⟨0, 1, (N, 0), (0, 0)⟩,
    List.mem_cons_of_mem _ List.mem_cons_self, rfl, le_rfl, ?_⟩) ⟨(0, 0), by simp, le_rfl⟩
  simp

/-- One closure phase tags the loop coordinate with infinity, so the guard `(100,0)`
activates. A cap below `100` misses the hit. -/
theorem pumpSrc_activated :
    activatedHit pumpSrc 0 (0, 0) = true ∧ Win pumpSrc 0 (0, 0) ∧
      cappedHit pumpSrc 99 0 (0, 0) = false :=
  ⟨by decide, pump_win 100, by decide +kernel⟩

/-- The same evaluation with the guard `(10^12, 0)`: the cost does not grow with the
magnitude. -/
theorem pump_large_activated :
    activatedHit (pump 1000000000000) 0 (0, 0) = true ∧ Win (pump 1000000000000) 0 (0, 0) :=
  ⟨by decide, pump_win _⟩

/-! ## A chain of guarded edges -/

/-- `N` edges in a line. Each edge consumes `(1,0)` and produces `(1,1)`; the seed
`(1,N)` is at the last control. Each pass activates the next edge, so the loop uses
`N` closure phases. -/
abbrev chain (N : Nat) : Source :=
  ⟨N + 1, (List.finRange N).map fun i => ⟨i.castSucc, i.succ, (1, 0), (1, 1)⟩,
    fun v => if v.val = N then [(1, N)] else []⟩

/-- Twelve edges: the start `(1,0)` reaches the seed; the start `(0,0)` activates no
edge. -/
theorem chain_activated :
    activatedHit (chain 12) 0 (1, 0) = true ∧ activatedHit (chain 12) 0 (0, 0) = false := by
  decide +kernel

/-! ## Guard erasure only after activation -/

/-- A self-loop that consumes `(100,100)` and has displacement `(1,-1)`. -/
abbrev guardLoop : Source := ⟨1, [⟨0, 0, (100, 100), (101, 99)⟩], fun _ => []⟩

/-- Below the guard in either coordinate the loop does not activate. At the guard it
activates; the first coordinate becomes infinite and the second is kept by the join. -/
theorem guardLoop_activation :
    activate guardLoop 0 (99, 100) 0 = some (.fin 99, .fin 100) ∧
      activate guardLoop 0 (100, 99) 0 = some (.fin 100, .fin 99) ∧
      activate guardLoop 0 (100, 100) 0 = some (.top, .fin 100) := by
  decide

/-! ## A hidden internal front outside W2 -/

/-- Control `1` has the seed `(3,0)` and two exchange loops; control `0` enters it
with `(2,0)`. The total resource at `1` is conserved. -/
abbrev hiddenFront : Source :=
  ⟨2, [⟨0, 1, (0, 0), (2, 0)⟩, ⟨1, 1, (1, 0), (0, 1)⟩, ⟨1, 1, (0, 1), (1, 0)⟩],
    fun v => if v = 1 then [(3, 0)] else []⟩

theorem hiddenFront_origin_loses : ¬ Win hiddenFront 0 (0, 0) := by
  rintro ⟨d, path, s, mem, le⟩
  have inv : ∀ {c}, Relation.ReflTransGen (Step hiddenFront) (0, (0, 0)) c →
      c = (0, (0, 0)) ∨ (c.1 = 1 ∧ c.2.1 + c.2.2 = 2) := by
    intro c p
    induction p with
    | refl => exact Or.inl rfl
    | tail _ step ih =>
      obtain ⟨e, emem, src, guard, rfl⟩ := step
      simp only [List.mem_cons, List.not_mem_nil, or_false] at emem
      right
      rcases ih with rfl | ⟨h1, h2⟩ <;> rcases emem with rfl | rfl | rfl <;>
        simp_all [Prod.le_def] <;> omega
  rcases inv path with rfl | ⟨h1, h2⟩
  · simp at mem
  · have : d.1 = 1 := h1
    simp only [this, if_true, List.mem_cons, List.not_mem_nil, or_false] at mem
    subst mem
    simp only [Prod.le_def] at le
    omega

/-- The box closure reaches infinity in both coordinates at `1` and hits the seed,
but the origin loses: `Hit` is not `Win` outside the W2 cone. -/
theorem hiddenFront_activated :
    activate hiddenFront 0 (0, 0) 1 = some (.top, .top) ∧
      activatedHit hiddenFront 0 (0, 0) = true ∧ Hit hiddenFront 0 (0, 0) ∧
      ¬ Win hiddenFront 0 (0, 0) := by
  have hit : activatedHit hiddenFront 0 (0, 0) = true := by decide
  exact ⟨by decide, hit, (activatedHit_iff _ _ _).1 hit, hiddenFront_origin_loses⟩

end Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.twoSeeds_activated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.twoSeeds_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.threeSeeds_activated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.threeSeeds_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.cancelling_activated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.cancelling_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.unguarded_activated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.unguarded_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.selfLoop_activated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.selfLoop_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.joinSrc_activated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.joinSrc_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.dropSrc_activated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.dropSrc_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.pump' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.pump

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.pumpSrc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.pumpSrc

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.pump_win' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.pump_win

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.pumpSrc_activated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.pumpSrc_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.pump_large_activated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.pump_large_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.chain' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.chain

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.chain_activated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.chain_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.guardLoop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.guardLoop

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.guardLoop_activation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.guardLoop_activation

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.hiddenFront' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.hiddenFront

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.hiddenFront_origin_loses' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.hiddenFront_origin_loses

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.hiddenFront_activated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivationExamples.hiddenFront_activated
