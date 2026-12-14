import Minerva.Transition.InfiniteComposition

set_option autoImplicit false

/-! Supplied invisible runs test full data agreement and both threaded memories.
Erasure, memory reset, and stage omission do not acquire progress from composition. -/

namespace Minerva.Transition.InfiniteCompositionExamples

open MinervaOrder.Spine InfiniteRecording

private def concrete : LTS Nat Unit where
  step first _ last := last = first + 1

private def inputRun : concrete.InfiniteRun 0 where
  state n := n
  start := rfl
  next _ := ⟨(), rfl⟩

private def recording : Recording inputRun where
  label _ := ()
  step _ := rfl

private inductive MiddleEvent where
  | stage
  | send

private inductive MiddleStep : (Nat × Bool) → MiddleEvent → (Nat × Bool) → Prop where
  | stage (count : Nat) : MiddleStep (count, false) .stage (count, true)
  | send (count : Nat) : MiddleStep (count, true) .send (count + 1, false)

private def middle : LTS (Nat × Bool) MiddleEvent := ⟨MiddleStep⟩

private def finalSystem : LTS Nat Nat where
  step first _ last := last = first + 1

private def hidden {T : Type} (_ : T) : List Unit := []

private def first : FragmentSelector Nat Unit (Nat × Bool) MiddleEvent Nat where
  reply source state memory _ _ :=
    if source % 2 = 0 then ⟨[], memory + 1⟩
    else ⟨[(.stage, (state.1, true)), (.send, (state.1 + 1, false))], memory + 1⟩

private def relatedFirst (source : Nat) (state : Nat × Bool) (memory : Nat) : Prop :=
  state = (source / 2, false) ∧ memory = source

private def second : FragmentSelector (Nat × Bool) MiddleEvent Nat Nat (Nat × Bool) where
  reply _ _ memory event _ := match event with
    | .stage => ⟨[], (memory.1, true)⟩
    | .send => if memory.2 then ⟨[(memory.1, memory.1 + 1)], (memory.1 + 1, false)⟩
        else ⟨[], memory⟩

private def relatedSecond (source : Nat × Bool) (state : Nat) (memory : Nat × Bool) : Prop :=
  state = source.1 ∧ memory = source

private theorem first_valid (source count memory : Nat) (event : Unit) (last : Nat) :
    RecordedEdges.Valid middle (count, false)
      (first.reply source (count, false) memory event last).edges := by
  by_cases even : source % 2 = 0
  · simp only [first, even, if_pos, RecordedEdges.Valid]
  · simp only [first, even, if_false, RecordedEdges.Valid]
    exact ⟨.stage _, ⟨.send _, True.intro⟩⟩

private theorem firstLawful : first.Lawful concrete middle relatedFirst hidden hidden where
  realizes := by
    intro source last state memory event aligned _
    rcases aligned with ⟨stateEqual, memoryEqual⟩
    subst state
    subst memory
    exact first_valid source (source / 2) source event last
  correct.step := by
    intro source last state memory aligned event legal
    rcases aligned with ⟨stateEqual, memoryEqual⟩
    subst state
    subst memory
    change last = source + 1 at legal
    subst last
    refine ⟨RecordedEdges.path (first_valid source (source / 2) source event (source + 1)), ?_, ?_⟩
    · by_cases even : source % 2 = 0
      · change relatedFirst (source + 1)
          (RecordedEdges.finish (source / 2, false)
            (first.reply source (source / 2, false) source event (source + 1)).edges)
          (first.reply source (source / 2, false) source event (source + 1)).memory
        simp only [first, even, if_pos, RecordedEdges.finish, relatedFirst]
        exact ⟨congrArg (fun count => (count, false)) (by omega), True.intro⟩
      · change relatedFirst (source + 1)
          (RecordedEdges.finish (source / 2, false)
            (first.reply source (source / 2, false) source event (source + 1)).edges)
          (first.reply source (source / 2, false) source event (source + 1)).memory
        simp only [first, even, if_false, RecordedEdges.finish, relatedFirst]
        exact ⟨congrArg (fun count => (count, false)) (by omega), True.intro⟩
    · by_cases even : source % 2 = 0 <;>
        simp [FragmentSelector.toSelector, FragmentReply.toReply, first, even, RecordedEdges.word, hidden]

private theorem secondLawful : second.Lawful middle finalSystem relatedSecond hidden hidden where
  realizes := by
    intro source last state memory event aligned legal
    change MiddleStep source event last at legal
    cases legal <;> rcases aligned with ⟨rfl, rfl⟩
    · exact True.intro
    · exact ⟨rfl, True.intro⟩
  correct.step := by
    intro source last state memory aligned event legal
    change MiddleStep source event last at legal
    cases legal <;> rcases aligned with ⟨rfl, rfl⟩
    · exact ⟨.nil _, ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨.cons rfl (.nil _), ⟨rfl, rfl⟩, rfl⟩

private theorem firstReached : relatedFirst 0 (0, false) 0 := ⟨rfl, rfl⟩
private theorem secondReached : relatedSecond (0, false) 0 (0, false) := ⟨rfl, rfl⟩
private theorem composedReached :
    CompositionMemory.Related relatedFirst relatedSecond 0 0 ⟨(0, false), 0, (0, false)⟩ :=
  ⟨firstReached, secondReached⟩

private theorem first_length (n : Nat) :
    (recording.selected first (0, false) 0 n).edges.length = 2 * (n / 2) := by
  induction n with
  | zero => rw [Recording.selected_zero]; rfl
  | succ n ih =>
      rw [Recording.selected_edges_succ, List.length_append, ih]
      by_cases even : n % 2 = 0
      · simp only [first, recording, inputRun, even, if_pos, List.length_nil, Nat.add_zero]
        omega
      · simp only [first, recording, inputRun, even, if_false, List.length_cons, List.length_nil]
        omega

private def muFirst (k : Nat) : Nat := 2 * k
private def muSecond (k : Nat) : Nat := 2 * k

private theorem firstEnough (k : Nat) :
    k ≤ (recording.selected first (0, false) 0 (muFirst k)).edges.length := by
  rw [first_length]
  dsimp only [muFirst]
  omega

private theorem firstProductive : InfiniteLifting.Productive recording first (0, false) 0 := by
  intro k
  exact ⟨muFirst k, firstEnough k⟩

private def middleRecording :=
  InfiniteLifting.outputRecording recording first (0, false) 0 firstProductive firstLawful firstReached

private def initialMemory : CompositionMemory (Nat × Bool) Nat (Nat × Bool) :=
  ⟨(0, false), 0, (0, false)⟩

private def delivered : Nat → RecordedEdges Nat Nat
  | 0 => []
  | n + 1 => delivered n ++ [(n, n + 1)]

private theorem delivered_finish (n : Nat) : RecordedEdges.finish 0 (delivered n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [delivered, RecordedEdges.finish_append, ih]; rfl

private theorem delivered_length (n : Nat) : (delivered n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [delivered, List.length_append, ih]; rfl

private theorem paired_selected (n : Nat) :
    recording.selected (first.compose second) 0 initialMemory (2 * n) =
      ⟨delivered n, ⟨(n, false), 2 * n, (n, false)⟩⟩ := by
  induction n with
  | zero => rw [Recording.selected_zero]; rfl
  | succ n ih =>
      have index : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have even : 2 * n % 2 = 0 := by omega
      have odd : (2 * n + 1) % 2 ≠ 0 := by omega
      rw [index, Recording.selected_succ, Recording.selected_succ, ih]
      simp only [recording, inputRun, FragmentSelector.compose, first, even, odd, if_pos, if_false,
        FragmentSelector.runEdges, second, RecordedEdges.finish, FragmentReply.append,
        delivered_finish, List.append_nil, List.nil_append]
      rfl

private theorem secondEnough (k : Nat) :
    k ≤ (middleRecording.selected second 0 (0, false) (muSecond k)).edges.length := by
  have counts := InfiniteComposition.length_compose recording first second (0, false) 0
    firstProductive firstLawful firstReached 0 (0, false) (2 * k)
  have firstCount : (recording.selected first (0, false) 0 (2 * k)).edges.length = 2 * k := by
    rw [first_length]
    omega
  have finalCount :
      (recording.selected (first.compose second) 0 initialMemory (2 * k)).edges.length = k := by
    rw [paired_selected, delivered_length]
  change k ≤ (middleRecording.selected second 0 (0, false) (2 * k)).edges.length
  change (recording.selected (first.compose second) 0 initialMemory (2 * k)).edges.length =
    (middleRecording.selected second 0 (0, false)
      (recording.selected first (0, false) 0 (2 * k)).edges.length).edges.length at counts
  rw [firstCount, finalCount] at counts
  exact le_of_eq counts

private theorem secondProductive :
    InfiniteLifting.Productive middleRecording second 0 (0, false) := by
  intro k
  exact ⟨muSecond k, secondEnough k⟩

private theorem compositeProductive :
    InfiniteLifting.Productive recording (first.compose second) 0 initialMemory :=
  InfiniteComposition.productive recording first second (0, false) 0 firstProductive firstLawful
    firstReached 0 (0, false) secondProductive

private def directRun : finalSystem.InfiniteRun 0 :=
  InfiniteLifting.lift recording (first.compose second) 0 initialMemory compositeProductive
    (firstLawful.compose secondLawful) composedReached

private def directRecording : Recording directRun :=
  InfiniteLifting.outputRecording recording (first.compose second) 0 initialMemory compositeProductive
    (firstLawful.compose secondLawful) composedReached

private def twiceRun : finalSystem.InfiniteRun 0 :=
  InfiniteLifting.lift middleRecording second 0 (0, false) secondProductive secondLawful secondReached

private def twiceRecording : Recording twiceRun :=
  InfiniteLifting.outputRecording middleRecording second 0 (0, false) secondProductive secondLawful
    secondReached

private theorem middle_one : middleRecording.edges 1 = [(MiddleEvent.stage, (0, true))] :=
  InfiniteLifting.output_edges_take recording first (0, false) 0 firstProductive firstLawful
    firstReached 2 1 (by decide)

private theorem middle_two : middleRecording.edges 2 =
    [(MiddleEvent.stage, (0, true)), (.send, (1, false))] :=
  InfiniteLifting.prefix_exact recording first (0, false) 0 firstProductive firstLawful firstReached 2

/-- An empty first reply updates its own memory and makes no second-stage call. -/
theorem empty_first_preserves_second_memory :
    recording.selected (first.compose second) 0 initialMemory 1 =
      ⟨[], ⟨(0, false), 1, (0, false)⟩⟩ ∧
      (recording.selected first (0, false) 0 1).edges = [] := ⟨rfl, rfl⟩

/-- The invisible staging edge is retained and its empty reply changes the second memory. -/
theorem invisible_stage_threads_changed_memory :
    middleRecording.edges 2 = [(MiddleEvent.stage, (0, true)), (.send, (1, false))] ∧
      hidden MiddleEvent.stage = [] ∧
      middleRecording.selected second 0 (0, false) 1 = ⟨[], (0, true)⟩ ∧
      middleRecording.selected second 0 (0, false) 2 = ⟨[(0, 1)], (1, false)⟩ := by
  refine ⟨middle_two, rfl, ?_, ?_⟩
  · change second.runEdges (0, false) (middleRecording.edges 1) 0 (0, false) = _
    rw [middle_one]
    rfl
  · change second.runEdges (0, false) (middleRecording.edges 2) 0 (0, false) = _
    rw [middle_two]
    rfl

/-- Both infinite constructions retain every exact prefix, reached state, label, and modulus bound. -/
theorem productive_exact_prefixes_and_lifted_agreement :
    (∀ n, recording.selected (first.compose second) 0 initialMemory (2 * n) =
      ⟨delivered n, ⟨(n, false), 2 * n, (n, false)⟩⟩ ∧
      directRecording.edges n = delivered n ∧ twiceRecording.edges n = delivered n ∧
      directRun.state n = n) ∧
    (∀ k, directRecording.label k = twiceRecording.label k ∧ directRun.state k = twiceRun.state k) ∧
    (∀ k, k ≤ (recording.selected (first.compose second) 0 initialMemory
      (InfiniteComposition.composeModulus muFirst muSecond k)).edges.length) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have directPrefix : directRecording.edges n = delivered n := by
      have exactPrefix := InfiniteLifting.prefix_exact recording (first.compose second) 0 initialMemory
        compositeProductive (firstLawful.compose secondLawful) composedReached (2 * n)
      rw [paired_selected] at exactPrefix
      change directRecording.edges (delivered n).length = delivered n at exactPrefix
      simpa only [delivered_length] using exactPrefix
    have prefixes := InfiniteComposition.lifted_prefix_eq recording first second (0, false) 0
      firstProductive firstLawful firstReached 0 (0, false) secondProductive secondLawful secondReached n
    have endpoint := InfiniteLifting.prefix_endpoint recording (first.compose second) 0 initialMemory
      compositeProductive (firstLawful.compose secondLawful) composedReached (2 * n)
    refine ⟨paired_selected n, directPrefix, prefixes.symm.trans directPrefix, ?_⟩
    rw [paired_selected] at endpoint
    change directRun.state (delivered n).length = RecordedEdges.finish 0 (delivered n) at endpoint
    simpa only [delivered_length, delivered_finish] using endpoint
  · intro k
    exact ⟨InfiniteComposition.lifted_label_eq recording first second (0, false) 0 firstProductive
      firstLawful firstReached 0 (0, false) secondProductive secondLawful secondReached k,
      InfiniteComposition.lifted_state_eq recording first second (0, false) 0 firstProductive
        firstLawful firstReached 0 (0, false) secondProductive secondLawful secondReached k⟩
  · exact InfiniteComposition.modulus_enough recording first second (0, false) 0 firstProductive
      firstLawful firstReached 0 (0, false) muFirst muSecond firstEnough secondEnough

private def halted : LTS Nat Unit := ⟨fun _ _ _ => False⟩
private def erased : FragmentSelector (Nat × Bool) MiddleEvent Nat Unit Unit where
  reply _ _ memory _ _ := ⟨[], memory⟩
private def relatedErased : (Nat × Bool) → Nat → Unit → Prop := fun _ _ _ => True

private theorem erasedLawful : erased.Lawful middle halted relatedErased hidden hidden where
  realizes := by intros; exact True.intro
  correct.step := by intros; exact ⟨.nil _, True.intro, rfl⟩

private theorem erased_fold (source : Nat × Bool) (edges : RecordedEdges (Nat × Bool) MiddleEvent)
    (state : Nat) : erased.runEdges source edges state () = ⟨[], ()⟩ := by
  induction edges generalizing source with
  | nil => rfl
  | cons edge rest ih =>
      simpa only [FragmentSelector.runEdges, erased, FragmentReply.append, RecordedEdges.finish,
        List.nil_append] using ih edge.2

private theorem erased_edges (n : Nat) :
    (recording.selected (first.compose erased) 0 ⟨(0, false), 0, ()⟩ n).edges = [] := by
  change ((first.compose erased).run (recording.prefix n) 0 ⟨(0, false), 0, ()⟩).edges = []
  rw [FragmentSelector.run_compose]
  dsimp only
  rw [erased_fold]

/-- A productive first layer and a lawful wholly erased second layer still give only finite safety. -/
theorem erased_second_is_safe_without_productivity :
    InfiniteLifting.Productive recording first (0, false) 0 ∧
      (∀ n, let reply := recording.selected (first.compose erased) 0 ⟨(0, false), 0, ()⟩ n
        RecordedEdges.Valid halted 0 reply.edges ∧ reply.edges = []) ∧
      ¬ InfiniteLifting.Productive recording (first.compose erased) 0 ⟨(0, false), 0, ()⟩ := by
  refine ⟨firstProductive, ?_, ?_⟩
  · intro n
    exact ⟨(recording.selected_lawful (firstLawful.compose erasedLawful) ⟨firstReached, True.intro⟩ n).1,
      erased_edges n⟩
  · intro productive
    obtain ⟨n, enough⟩ := productive 1
    rw [erased_edges] at enough
    exact Nat.not_succ_le_zero _ enough

/-- Equal intermediate inputs do not justify a different initialization or resetting reached memory. -/
theorem wrong_initialization_and_reset_are_rejected :
    (middleRecording.selected second 0 (7, false) 2).edges = [(7, 8)] ∧
      (middleRecording.selected second 0 (7, false) 2).edges ≠
        (middleRecording.selected second 0 (0, false) 2).edges ∧
      ¬ relatedSecond (0, false) 0 (7, false) ∧
      (second.runEdges (1, false) [(MiddleEvent.stage, (1, true)), (.send, (2, false))]
        1 (0, false)).edges ≠
      (second.runEdges (1, false) [(MiddleEvent.stage, (1, true)), (.send, (2, false))]
        1 (1, false)).edges := by
  change (second.runEdges (0, false) (middleRecording.edges 2) 0 (7, false)).edges = [(7, 8)] ∧
    (second.runEdges (0, false) (middleRecording.edges 2) 0 (7, false)).edges ≠
      (second.runEdges (0, false) (middleRecording.edges 2) 0 (0, false)).edges ∧ _
  rw [middle_two]
  exact ⟨rfl, by decide, by dsimp only [relatedSecond]; decide, by decide⟩

/-- Dropping a legal invisible stage loses its empty reply's memory update and the later full edge. -/
theorem dropping_invisible_stage_is_rejected :
    RecordedEdges.Valid middle (0, false) [(MiddleEvent.stage, (0, true)), (.send, (1, false))] ∧
      hidden MiddleEvent.stage = [] ∧
      (second.runEdges (0, false) [(MiddleEvent.stage, (0, true)), (.send, (1, false))]
        0 (0, false)).edges = [(0, 1)] ∧
      (second.runEdges (0, true) [(MiddleEvent.send, (1, false))] 0 (0, false)).edges = [] ∧
      ¬ relatedSecond (0, true) 0 (0, false) :=
  ⟨⟨.stage _, ⟨.send _, True.intro⟩⟩, rfl, rfl, rfl, by dsimp only [relatedSecond]; decide⟩

end Minerva.Transition.InfiniteCompositionExamples

/-- info: 'Minerva.Transition.InfiniteCompositionExamples.empty_first_preserves_second_memory' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteCompositionExamples.empty_first_preserves_second_memory

/-- info: 'Minerva.Transition.InfiniteCompositionExamples.invisible_stage_threads_changed_memory' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteCompositionExamples.invisible_stage_threads_changed_memory

/-- info: 'Minerva.Transition.InfiniteCompositionExamples.productive_exact_prefixes_and_lifted_agreement' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteCompositionExamples.productive_exact_prefixes_and_lifted_agreement

/-- info: 'Minerva.Transition.InfiniteCompositionExamples.erased_second_is_safe_without_productivity' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteCompositionExamples.erased_second_is_safe_without_productivity

/-- info: 'Minerva.Transition.InfiniteCompositionExamples.wrong_initialization_and_reset_are_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteCompositionExamples.wrong_initialization_and_reset_are_rejected

/-- info: 'Minerva.Transition.InfiniteCompositionExamples.dropping_invisible_stage_is_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteCompositionExamples.dropping_invisible_stage_is_rejected
