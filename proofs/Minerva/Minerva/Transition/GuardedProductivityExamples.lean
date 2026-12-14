import Minerva.Transition.GuardedProductivity

set_option autoImplicit false

/-! Full-edge controls distinguish invisible productivity from empty work,
thread actual changing memory, and reject unranked resets and environment loops. -/

namespace Minerva.Transition.GuardedProductivityExamples

open MinervaOrder.Spine InfiniteRecording InfiniteLifting GuardedProductivity

private def hidden {A : Type} : A → List Unit := fun _ => []
private def related {C D M : Type} : C → D → M → Prop := fun _ _ _ => True

private theorem hiddenLawful {C A D B M : Type}
    (selector : FragmentSelector C A D B M) (concrete : LTS C A) (abstract : LTS D B)
    (valid : ∀ first state memory event last,
      RecordedEdges.Valid abstract state (selector.reply first state memory event last).edges) :
    selector.Lawful concrete abstract related hidden hidden where
  realizes := by intro first last state memory event _ _; exact valid first state memory event last
  correct.step := by
    intro first last state memory _ event _
    refine ⟨RecordedEdges.path (valid first state memory event last), True.intro, ?_⟩
    have erased : (RecordedEdges.word (selector.reply first state memory event last).edges).flatMap
        hidden = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro _ _
      rfl
    exact erased.symm

private def counter : LTS Nat Unit where
  step first _ last := last = first + 1

private def inputRun : counter.InfiniteRun 0 where
  state n := n
  start := rfl
  next _ := ⟨(), rfl⟩

private def inputRecording : Recording inputRun where
  label _ := ()
  step _ := rfl

private def oneSelector : FragmentSelector Nat Unit Nat Unit Unit where
  reply _ state memory _ _ := ⟨[((), state + 1)], memory⟩

private def zeroRank : Nat → Nat → Unit → Nat := fun _ _ _ => 0

private theorem oneLawful : oneSelector.Lawful counter counter related hidden hidden :=
  hiddenLawful oneSelector counter counter (by intro _ _ _ _ _; exact ⟨rfl, True.intro⟩)

private theorem oneDescent : EmptyDescent oneSelector counter related zeroRank := by
  intro first last state memory event _ _
  dsimp only
  intro empty
  cases empty

private theorem oneProductive : Productive inputRecording oneSelector 0 () :=
  productive inputRecording oneSelector 0 () zeroRank oneLawful True.intro oneDescent

private def invisibleOutput : Recording
    (lift inputRecording oneSelector 0 () oneProductive oneLawful True.intro) :=
  outputRecording inputRecording oneSelector 0 () oneProductive oneLawful True.intro

/-- Real hidden transitions satisfy the rank-derived contract without publishing observations. -/
theorem invisible_productive_work :
    Productive inputRecording oneSelector 0 () ∧
      modulus inputRecording oneSelector 0 () zeroRank 3 = 3 ∧
      RecordedEdges.ofExecution (invisibleOutput.prefix 3) = [((), 1), ((), 2), ((), 3)] ∧
      (∀ n, (invisibleOutput.prefix n).word.flatMap hidden = []) := by
  refine ⟨oneProductive, rfl, ?_, ?_⟩
  · exact prefix_exact inputRecording oneSelector 0 () oneProductive oneLawful True.intro 3
  · intro n
    apply List.flatMap_eq_nil_iff.mpr
    intro _ _
    rfl

private def memorySelector : FragmentSelector Nat Unit Nat Unit Bool where
  reply _ state memory _ _ :=
    if memory then ⟨[], false⟩ else ⟨[((), state + 1)], true⟩

private def memoryRank : Nat → Nat → Bool → Nat := fun _ _ memory => if memory then 1 else 0

private theorem memoryLawful : memorySelector.Lawful counter counter related hidden hidden := by
  apply hiddenLawful
  intro first state memory event last
  cases memory with
  | false => exact ⟨rfl, True.intro⟩
  | true => exact True.intro

private theorem memoryDescent : EmptyDescent memorySelector counter related memoryRank := by
  intro first last state memory event _ _
  dsimp only
  intro empty
  cases memory with
  | false => cases empty
  | true => exact Nat.zero_lt_succ _

private theorem memoryProductive : Productive inputRecording memorySelector 0 true :=
  productive inputRecording memorySelector 0 true memoryRank memoryLawful True.intro memoryDescent

/-- An empty reply spends memory potential; the next nonempty reply may reset it. -/
theorem memory_descent_and_nonempty_reset :
    EmptyDescent memorySelector counter related memoryRank ∧
      inputRecording.selected memorySelector 0 true 1 = ⟨[], false⟩ ∧
      inputRecording.selected memorySelector 0 true 2 = ⟨[((), 1)], true⟩ ∧
      boundaryRank inputRecording memorySelector 0 true memoryRank 0 = 1 ∧
      boundaryRank inputRecording memorySelector 0 true memoryRank 1 = 0 ∧
      boundaryRank inputRecording memorySelector 0 true memoryRank 2 = 1 ∧
      modulus inputRecording memorySelector 0 true memoryRank 2 = 4 ∧
      Productive inputRecording memorySelector 0 true :=
  ⟨memoryDescent, rfl, rfl, rfl, rfl, rfl, rfl, memoryProductive⟩

private def halted : LTS Unit Unit where
  step _ _ _ := False

private def freezeSelector : FragmentSelector Nat Unit Unit Unit Bool where
  reply _ _ memory _ _ := ⟨[], !memory⟩

private theorem freezeLawful : freezeSelector.Lawful counter halted related hidden hidden :=
  hiddenLawful freezeSelector counter halted (by intro _ _ _ _ _; exact True.intro)

private theorem freeze_edges (n : Nat) :
    (inputRecording.selected freezeSelector () false n).edges = [] := by
  induction n with
  | zero => rw [Recording.selected_zero]
  | succ n ih => rw [Recording.selected_edges_succ, ih]; rfl

/-- T1 allows an all-empty memory-changing freeze, but no global natural empty rank can certify it. -/
theorem all_empty_freeze_rejects_rank :
    (∀ n, RecordedEdges.Valid halted () (inputRecording.selected freezeSelector () false n).edges) ∧
      ¬ Productive inputRecording freezeSelector () false ∧
      (∀ rank : Nat → Unit → Bool → Nat, ¬ EmptyDescent freezeSelector counter related rank) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (inputRecording.selected_lawful freezeLawful True.intro n).1
  · intro productive
    obtain ⟨n, enough⟩ := productive 1
    rw [freeze_edges] at enough
    exact Nat.not_succ_le_zero _ enough
  · intro rank descent
    have impossible := gap_growth inputRecording freezeSelector () false rank freezeLawful True.intro descent 0
    simp only [freeze_edges, List.length_nil] at impossible
    exact Nat.not_succ_le_zero _ impossible

private inductive Carousel where
  | pWork | pDone | qWork | qDone

private def Carousel.next : Carousel → Carousel
  | .pWork => .pDone
  | .pDone => .qWork
  | .qWork => .qDone
  | .qDone => .pWork

private def carousel : LTS Carousel Unit where
  step first _ last := last = first.next

private def erasedSelector {C A : Type} : FragmentSelector C A Unit Unit Unit where
  reply _ _ _ _ _ := ⟨[], ()⟩

private def localRank : Carousel → Nat
  | .pWork | .qWork => 1
  | .pDone | .qDone => 0

/-- Both local phases decrease, but the empty handoff cycle admits no global descent potential. -/
theorem local_reset_carousel_rejects_global_descent :
    localRank .pDone < localRank .pWork ∧ localRank .qDone < localRank .qWork ∧
      (∀ rank : Carousel → Unit → Unit → Nat,
        ¬ EmptyDescent erasedSelector carousel related rank) := by
  refine ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, ?_⟩
  intro rank descent
  have one : rank .pDone () () < rank .pWork () () :=
    descent (first := .pWork) (last := .pDone) (state := ()) (memory := ()) (event := ()) True.intro rfl rfl
  have two : rank .qWork () () < rank .pDone () () :=
    descent (first := .pDone) (last := .qWork) (state := ()) (memory := ()) (event := ()) True.intro rfl rfl
  have three : rank .qDone () () < rank .qWork () () :=
    descent (first := .qWork) (last := .qDone) (state := ()) (memory := ()) (event := ()) True.intro rfl rfl
  have four : rank .pWork () () < rank .qDone () () :=
    descent (first := .qDone) (last := .pWork) (state := ()) (memory := ()) (event := ()) True.intro rfl rfl
  exact Nat.lt_irrefl _ (Nat.lt_trans four (Nat.lt_trans three (Nat.lt_trans two one)))

private def environment : LTS Nat Bool where
  step first heartbeat last := if heartbeat then last = first else last + 1 = first

/-- An empty heartbeat preserves private fuel and may repeat; global descent must cover it too. -/
theorem repeatable_empty_environment_heartbeat_rejects_rank :
    environment.step 1 false 0 ∧ environment.step 0 true 0 ∧
      (0 < 1) ∧
      (∀ rank : Nat → Unit → Unit → Nat,
        ¬ EmptyDescent erasedSelector environment related rank) := by
  refine ⟨rfl, rfl, Nat.zero_lt_succ _, ?_⟩
  intro rank descent
  have impossible : rank 0 () () < rank 0 () () :=
    descent (first := 0) (last := 0) (state := ()) (memory := ()) (event := true) True.intro rfl rfl
  exact Nat.lt_irrefl _ impossible

end Minerva.Transition.GuardedProductivityExamples

/-- info: 'Minerva.Transition.GuardedProductivityExamples.invisible_productive_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivityExamples.invisible_productive_work

/-- info: 'Minerva.Transition.GuardedProductivityExamples.memory_descent_and_nonempty_reset' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivityExamples.memory_descent_and_nonempty_reset

/-- info: 'Minerva.Transition.GuardedProductivityExamples.all_empty_freeze_rejects_rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivityExamples.all_empty_freeze_rejects_rank

/-- info: 'Minerva.Transition.GuardedProductivityExamples.local_reset_carousel_rejects_global_descent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivityExamples.local_reset_carousel_rejects_global_descent

/-- info: 'Minerva.Transition.GuardedProductivityExamples.repeatable_empty_environment_heartbeat_rejects_rank' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivityExamples.repeatable_empty_environment_heartbeat_rejects_rank
