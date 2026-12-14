import Minerva.Transition.InfiniteLifting

set_option autoImplicit false

/-! T2 controls over supplied data. Observation productivity, fairness, and native divergence
are outside these examples. The halted control makes the missing productivity premise explicit. -/

namespace Minerva.Transition.InfiniteLiftingExamples

open MinervaOrder.Spine InfiniteRecording InfiniteLifting

private def concrete : LTS Nat Unit where
  step first _ last := last = first + 1

private def inputRun : concrete.InfiniteRun 0 where
  state n := n
  start := rfl
  next _ := ⟨(), rfl⟩

private def inputRecording : Recording inputRun where
  label _ := ()
  step _ := rfl

private def abstract : LTS Nat Bool where
  step first _ last := last = first + 1

private def hiddenConcrete : Unit → List Unit := fun _ => []
private def hiddenAbstract : Bool → List Unit := fun _ => []
private def related : Nat → Nat → Unit → Prop := fun _ _ _ => True

/-- Every even-numbered input edge returns nothing; every odd-numbered edge returns two steps. -/
private def mixedSelector : FragmentSelector Nat Unit Nat Bool Unit where
  reply first current memory _ _ :=
    if first % 2 = 0 then ⟨[], memory⟩
    else ⟨[(false, current + 1), (true, current + 2)], memory⟩

private theorem mixed_reply_valid (first current : Nat) (memory : Unit) (event : Unit) (last : Nat) :
    RecordedEdges.Valid abstract current (mixedSelector.reply first current memory event last).edges := by
  by_cases even : first % 2 = 0
  · simp only [mixedSelector, even, if_pos, RecordedEdges.Valid]
  · simp only [mixedSelector, even, if_false, RecordedEdges.Valid, abstract]
    exact ⟨True.intro, True.intro, True.intro⟩

private theorem mixedLawful :
    mixedSelector.Lawful concrete abstract related hiddenConcrete hiddenAbstract where
  realizes := by
    intro first last current memory event _ _
    exact mixed_reply_valid first current memory event last
  correct.step := by
    intro first last current memory _ event _
    change abstract.Path
      (RecordedEdges.word (mixedSelector.reply first current memory event last).edges) current
      (RecordedEdges.finish current (mixedSelector.reply first current memory event last).edges) ∧
      True ∧ [] = (RecordedEdges.word
        (mixedSelector.reply first current memory event last).edges).flatMap hiddenAbstract
    refine ⟨RecordedEdges.path (mixed_reply_valid first current memory event last), True.intro, ?_⟩
    by_cases even : first % 2 = 0
    · simp only [mixedSelector, even, if_pos, RecordedEdges.word, List.map_nil, List.flatMap_nil]
    · simp only [mixedSelector, even, if_false, RecordedEdges.word, hiddenAbstract,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.nil_append]

private theorem mixed_selected_length (n : Nat) :
    (inputRecording.selected mixedSelector 0 () n).edges.length = 2 * (n / 2) := by
  induction n with
  | zero => rw [Recording.selected_zero]; rfl
  | succ n ih =>
      rw [Recording.selected_edges_succ, List.length_append, ih]
      by_cases even : n % 2 = 0
      · simp only [mixedSelector, inputRecording, inputRun, even, if_pos, List.length_nil,
          Nat.add_zero]
        omega
      · simp only [mixedSelector, inputRecording, inputRun, even, if_false, List.length_cons,
          List.length_nil]
        omega

private theorem mixedProductive : Productive inputRecording mixedSelector 0 () := by
  intro k
  refine ⟨2 * k, ?_⟩
  rw [mixed_selected_length]
  omega

private def output : abstract.InfiniteRun 0 :=
  lift inputRecording mixedSelector 0 () mixedProductive mixedLawful True.intro

private def outputLabels : Recording output :=
  outputRecording inputRecording mixedSelector 0 () mixedProductive mixedLawful True.intro

/-- Empty replies between outputs do not add transitions or alter the retained prefix. -/
theorem empty_fragments_between_outputs :
    (inputRecording.selected mixedSelector 0 () 1).edges = [] ∧
      (inputRecording.selected mixedSelector 0 () 2).edges = [(false, 1), (true, 2)] ∧
      (inputRecording.selected mixedSelector 0 () 3).edges = [(false, 1), (true, 2)] ∧
      RecordedEdges.ofExecution (outputLabels.prefix 2) = [(false, 1), (true, 2)] := by
  have exactPrefix := prefix_exact inputRecording mixedSelector 0 () mixedProductive mixedLawful True.intro 3
  exact ⟨rfl, rfl, rfl, exactPrefix⟩

/-- Two multi-edge replies retain all four labels and intermediate reached states in order. -/
theorem multi_edge_fragments :
    RecordedEdges.ofExecution (outputLabels.prefix 4) =
      [(false, 1), (true, 2), (false, 3), (true, 4)] ∧ output.state 4 = 4 := by
  have exactPrefix := prefix_exact inputRecording mixedSelector 0 () mixedProductive mixedLawful True.intro 4
  have exactEndpoint := prefix_endpoint inputRecording mixedSelector 0 () mixedProductive mixedLawful True.intro 4
  exact ⟨exactPrefix, exactEndpoint⟩

/-- The first edge appears at input prefix two, and the third at prefix four. -/
theorem least_adequate_prefixes :
    leastAdequate inputRecording mixedSelector 0 () mixedProductive 1 = 2 ∧
      leastAdequate inputRecording mixedSelector 0 () mixedProductive 3 = 4 := by
  constructor
  · apply Nat.le_antisymm
    · exact Nat.find_min' (mixedProductive 1) (by decide)
    · have enough := leastAdequate_spec inputRecording mixedSelector 0 () mixedProductive 1
      rw [mixed_selected_length] at enough
      omega
  · apply Nat.le_antisymm
    · exact Nat.find_min' (mixedProductive 3) (by decide)
    · have enough := leastAdequate_spec inputRecording mixedSelector 0 () mixedProductive 3
      rw [mixed_selected_length] at enough
      omega

/-- Infinitely many output transitions coexist with completely empty observation streams. -/
theorem productive_entirely_invisible_work :
    Productive inputRecording mixedSelector 0 () ∧
      (∀ n, (inputRecording.prefix n).word.flatMap hiddenConcrete = []) ∧
      (∀ n, (outputLabels.prefix n).word.flatMap hiddenAbstract = []) ∧
      (∀ n, abstract.step (output.state n) (outputLabels.label n) (output.state (n + 1))) := by
  refine ⟨mixedProductive, ?_, ?_, outputLabels.step⟩
  · intro n
    simp only [hiddenConcrete, List.flatMap_eq_nil_iff]
    intro _ _
    exact True.intro
  · intro n
    simp only [hiddenAbstract, List.flatMap_eq_nil_iff]
    intro _ _
    exact True.intro

private def visibleObserve : Unit → List Unit := fun _ => [()]

private def countedRelated (first current memory : Nat) : Prop :=
  current = first ∧ memory = first

private def identitySelector : FragmentSelector Nat Unit Nat Unit Nat where
  reply _ _ memory event last := ⟨[(event, last)], memory + 1⟩

private theorem identityLawful :
    identitySelector.Lawful concrete concrete countedRelated visibleObserve visibleObserve where
  realizes := by
    intro first last current memory event agreement legal
    change concrete.step current event last ∧ True
    exact ⟨by simpa only [agreement.1] using legal, True.intro⟩
  correct.step := by
    intro first last current memory agreement event legal
    change concrete.Path [event] current last ∧
      (last = last ∧ memory + 1 = last) ∧ [()] = [()]
    exact ⟨.cons (by simpa only [agreement.1] using legal) (.nil last),
      ⟨rfl, (congrArg (fun n : Nat => n + 1) agreement.2).trans legal.symm⟩, rfl⟩

private theorem identity_selected_length (n : Nat) :
    (inputRecording.selected identitySelector 0 0 n).edges.length = n := by
  induction n with
  | zero => rw [Recording.selected_zero]; rfl
  | succ n ih =>
      rw [Recording.selected_edges_succ, List.length_append, ih]
      rfl

private theorem identityProductive : Productive inputRecording identitySelector 0 0 := by
  intro k
  refine ⟨k, ?_⟩
  rw [identity_selected_length]

private def visibleOutput : concrete.InfiniteRun 0 :=
  lift inputRecording identitySelector 0 0 identityProductive identityLawful ⟨rfl, rfl⟩

private def visibleRecording : Recording visibleOutput :=
  outputRecording inputRecording identitySelector 0 0 identityProductive identityLawful ⟨rfl, rfl⟩

/-- Public correspondence checks reached state, retained counter memory, and the visible word together. -/
theorem visible_prefix_correspondence :
    visibleOutput.state 4 = 4 ∧
      (inputRecording.selected identitySelector 0 0 4).memory = 4 ∧
      (inputRecording.prefix 4).word.flatMap visibleObserve =
        (visibleRecording.prefix 4).word.flatMap visibleObserve ∧
      (visibleRecording.prefix 4).word.flatMap visibleObserve = [(), (), (), ()] := by
  have agreement := prefix_correspondence inputRecording identitySelector 0 0
    identityProductive identityLawful ⟨rfl, rfl⟩ 4
  dsimp only at agreement
  rw [identity_selected_length] at agreement
  exact ⟨agreement.1.1, agreement.1.2, agreement.2, agreement.2.symm.trans rfl⟩

private def halted : LTS Unit Unit where
  step _ _ _ := False

private def emptySelector : FragmentSelector Nat Unit Unit Unit Unit where
  reply _ _ memory _ _ := ⟨[], memory⟩

private def emptyRelated : Nat → Unit → Unit → Prop := fun _ _ _ => True

private theorem emptyLawful :
    emptySelector.Lawful concrete halted emptyRelated hiddenConcrete hiddenConcrete where
  realizes := by intro _ _ _ _ _ _ _; exact True.intro
  correct.step := by
    intro _ _ current _ _ _ _
    exact ⟨.nil current, True.intro, rfl⟩

private theorem empty_selected (n : Nat) :
    (inputRecording.selected emptySelector () () n).edges = [] := by
  induction n with
  | zero => rw [Recording.selected_zero]
  | succ n ih =>
      rw [Recording.selected_edges_succ, ih]
      rfl

/-- All-empty infinite input retains T1 but cannot meet transition productivity or yield a halted run. -/
theorem all_empty_t1_without_t2 :
    (∀ n, RecordedEdges.Valid halted () (inputRecording.selected emptySelector () () n).edges ∧
      (inputRecording.prefix n).word.flatMap hiddenConcrete =
        (RecordedEdges.word (inputRecording.selected emptySelector () () n).edges).flatMap hiddenConcrete) ∧
      ¬ Productive inputRecording emptySelector () () ∧ ¬ Nonempty (halted.InfiniteRun ()) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have t1 := inputRecording.selected_lawful emptyLawful (state := ()) (memory := ()) True.intro n
    exact ⟨t1.1, t1.2.2⟩
  · intro productive
    obtain ⟨n, enough⟩ := productive 1
    rw [empty_selected] at enough
    simp at enough
  · rintro ⟨run⟩
    obtain ⟨_, impossible⟩ := run.next 0
    exact impossible

end Minerva.Transition.InfiniteLiftingExamples

/-- info: 'Minerva.Transition.InfiniteLiftingExamples.empty_fragments_between_outputs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLiftingExamples.empty_fragments_between_outputs

/-- info: 'Minerva.Transition.InfiniteLiftingExamples.multi_edge_fragments' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLiftingExamples.multi_edge_fragments

/-- info: 'Minerva.Transition.InfiniteLiftingExamples.least_adequate_prefixes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLiftingExamples.least_adequate_prefixes

/-- info: 'Minerva.Transition.InfiniteLiftingExamples.productive_entirely_invisible_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLiftingExamples.productive_entirely_invisible_work

/-- info: 'Minerva.Transition.InfiniteLiftingExamples.visible_prefix_correspondence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLiftingExamples.visible_prefix_correspondence

/-- info: 'Minerva.Transition.InfiniteLiftingExamples.all_empty_t1_without_t2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLiftingExamples.all_empty_t1_without_t2
