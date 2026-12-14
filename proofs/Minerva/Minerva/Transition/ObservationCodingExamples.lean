import Minerva.Transition.ObservationCoding

/-! Small supports that distinguish one-shot coding from local executability. -/

namespace Minerva.Transition.ObservationCoding.Examples

inductive Tag where
  | a | b | c
  deriving DecidableEq

private def tags : List Tag := [.a, .b, .c]

private theorem tag_mem (tag : Tag) : tag ∈ tags := by cases tag <;> decide

private theorem binary_collision {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

section FuturePair

inductive Pair where
  | ab | bc | ac
  deriving DecidableEq

def futurePair : List (ObservationRow Tag Pair Unit Bool) :=
  [⟨.a, .ab, (), false⟩, ⟨.b, .ab, (), true⟩,
   ⟨.b, .bc, (), false⟩, ⟨.c, .bc, (), true⟩,
   ⟨.a, .ac, (), false⟩, ⟨.c, .ac, (), true⟩]

private theorem futurePair_ab : Conflicts futurePair .a .b :=
  ⟨.ab, (), false, true, by decide, by decide, by decide⟩

private theorem futurePair_bc : Conflicts futurePair .b .c :=
  ⟨.bc, (), false, true, by decide, by decide, by decide⟩

private theorem futurePair_ac : Conflicts futurePair .a .c :=
  ⟨.ac, (), false, true, by decide, by decide, by decide⟩

/-- Each actual history can be paired with either of two other histories.
Any binary encoder merges endpoints of a feasible pair. -/
theorem futurePair_no_binary :
    ¬ ∃ (encode : Tag → Bool), ∃ decode, Decodes futurePair encode decode := by
  rintro ⟨encode, _, decodes⟩
  have proper := decodes.separates
  exact proper futurePair_ac (binary_collision (proper futurePair_ab) (proper futurePair_bc))

theorem futurePair_three_tags : Decodes futurePair id (decoder futurePair id) := by
  intro row member
  simp [futurePair] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The disclosed pair participates in the issuer observation while it stays
available as decoder input. -/
def sharedPair : List (ObservationRow (Tag × Pair) Pair Unit Bool) :=
  futurePair.map fun row => ⟨(row.state, row.side), row.side, row.query, row.reply⟩

def position : Tag × Pair → Bool
  | (.b, .ab) | (.c, .bc) | (.c, .ac) => true
  | _ => false

theorem sharedPair_binary : Decodes sharedPair position (decoder sharedPair position) := by
  intro row member
  obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
  simp [futurePair] at sourceMember
  rcases sourceMember with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sharedPair_no_singleton :
    ¬ ∃ (encode : Tag × Pair → Unit), ∃ decode, Decodes sharedPair encode decode := by
  rintro ⟨encode, _, decodes⟩
  have conflict : Conflicts sharedPair (.a, .ab) (.b, .ab) :=
    ⟨.ab, (), false, true, by decide, by decide, by decide⟩
  exact decodes.separates conflict (Subsingleton.elim _ _)

end FuturePair

section TwoCuts

private def answer : Bool → Tag → Bool
  | false, tag => decide (tag = .b)
  | true, tag => decide (tag = .a)

def cutQueries (phase : Bool) : List (ObservationRow Tag Unit Unit Bool) :=
  tags.map fun tag => ⟨tag, (), (), answer phase tag⟩

private theorem cut_member (phase : Bool) (tag : Tag) :
    ⟨tag, (), (), answer phase tag⟩ ∈ cutQueries phase :=
  List.mem_map.mpr ⟨tag, tag_mem tag, rfl⟩

theorem cut_exactly_binary (phase : Bool) :
    (∃ (encode : Tag → Bool), ∃ decode, Decodes (cutQueries phase) encode decode) ∧
      ¬ ∃ (encode : Tag → Unit), ∃ decode, Decodes (cutQueries phase) encode decode := by
  constructor
  · refine ⟨answer phase, fun bit _ _ => some bit, ?_⟩
    intro row member
    obtain ⟨tag, _, rfl⟩ := List.mem_map.mp member
    rfl
  · rintro ⟨encode, _, exactness⟩
    have conflict : Conflicts (cutQueries phase) .a .b :=
      ⟨(), (), _, _, cut_member phase .a, cut_member phase .b, by cases phase <;> decide⟩
    exact exactness.separates conflict (Subsingleton.elim _ _)

/-- A phase change replaces the available query and supplies a constant input. -/
def twoCuts : Lifecycle Bool Tag Tag Unit Unit Bool Unit where
  starts := tags.map fun tag => (tag, (false, tag))
  queries := [false, true].flatMap fun phase =>
    (cutQueries phase).map fun row => ⟨(phase, row.state), row.side, row.query, row.reply⟩
  steps := tags.map fun tag => ⟨(false, tag), (), (true, tag)⟩

private theorem twoCuts_query (phase : Bool) (tag : Tag) :
    ⟨(phase, tag), (), (), answer phase tag⟩ ∈ twoCuts.queries :=
  List.mem_flatMap.mpr ⟨phase, by cases phase <;> decide,
    List.mem_map.mpr ⟨_, cut_member phase tag, rfl⟩⟩

private theorem twoCuts_step (tag : Tag) : ⟨(false, tag), (), (true, tag)⟩ ∈ twoCuts.steps :=
  List.mem_map.mpr ⟨tag, tag_mem tag, rfl⟩

private theorem twoCuts_separates {Symbol : Type} {encode : Bool × Tag → Symbol}
    (valid : twoCuts.Valid encode) (phase : Bool) {left right : Tag}
    (different : answer phase left ≠ answer phase right) :
    encode (phase, left) ≠ encode (phase, right) := by
  intro equal
  exact valid.queries ⟨(), (), _, _, twoCuts_query phase left, twoCuts_query phase right, different⟩
    (Prod.ext rfl equal)

/-- The old symbols must already distinguish all three histories, irrespective
of the chosen code meanings at the next cut. -/
theorem twoCuts_three_distinct {Symbol : Type} {encode : Bool × Tag → Symbol}
    (valid : twoCuts.Valid encode) :
    encode (false, .a) ≠ encode (false, .b) ∧
      encode (false, .b) ≠ encode (false, .c) ∧ encode (false, .a) ≠ encode (false, .c) := by
  refine ⟨twoCuts_separates valid false (by decide), twoCuts_separates valid false (by decide), ?_⟩
  intro equal
  have next := valid.steps (twoCuts_step .a) (twoCuts_step .c) (Prod.ext rfl equal) rfl
  exact twoCuts_separates valid true (left := .a) (right := .c) (by decide) next

theorem twoCuts_no_binary :
    ¬ ∃ (encode : Bool × Tag → Bool), ∃ machine, twoCuts.Correct encode machine := by
  rintro ⟨encode, machine, correct⟩
  obtain ⟨ab, bc, ac⟩ := twoCuts_three_distinct ((twoCuts.implements_iff encode).mp ⟨machine, correct⟩)
  exact ac (binary_collision ab bc)

private def stable : Machine Bool Tag Unit Unit Bool Unit Tag where
  issue := some
  query := fun (phase, tag) _ _ => some (answer phase tag)
  update := fun (_, tag) _ => some tag

private theorem stable_correct : twoCuts.Correct Prod.snd stable := by
  constructor
  · intro key value member
    obtain ⟨start, present, equal⟩ := List.mem_map.mp member
    obtain ⟨tag, _, same⟩ := List.mem_map.mp present
    rw [← same] at equal
    cases equal
    rfl
  · intro row member
    obtain ⟨phase, _, atPhase⟩ := List.mem_flatMap.mp member
    obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp atPhase
    obtain ⟨tag, _, rfl⟩ := List.mem_map.mp sourceMember
    rfl
  · intro step member
    obtain ⟨tag, _, rfl⟩ := List.mem_map.mp member
    rfl

def threeTagMachine := twoCuts.synthesize (Symbol := Tag) Prod.snd

theorem threeTagMachine_correct : twoCuts.Correct Prod.snd threeTagMachine :=
  twoCuts.synthesize_correct ((twoCuts.implements_iff _).mp ⟨stable, stable_correct⟩)

theorem threeTagMachine_runs (tag : Tag) :
    (threeTagMachine.run tag [(false, ())]).bind (fun code => threeTagMachine.query (true, code) () ()) =
      some (answer true tag) := by
  have start : (tag, (false, tag)) ∈ twoCuts.starts := List.mem_map.mpr ⟨tag, tag_mem tag, rfl⟩
  exact threeTagMachine_correct.run_answers start (.cons (twoCuts_step tag) (.nil _)) (twoCuts_query true tag)

end TwoCuts

/-- Two different target bits from the same source and supplied input
cannot be recovered by enlarging the old alphabet. -/
theorem hidden_outcome_no_update {Symbol : Type} (encode : Unit → Symbol) :
    ¬ ∃ update, Updates
      ([⟨(), (), false⟩, ⟨(), (), true⟩] : List (TransitionRow Unit Unit Bool)) encode id update := by
  rintro ⟨update, correct⟩
  have first := correct.compatible
    (left := ⟨(), (), false⟩) (right := ⟨(), (), true⟩) (by decide) (by decide) rfl rfl
  cases first

private def disclosedOutcome : List (TransitionRow Unit Bool Bool) :=
  [⟨(), false, false⟩, ⟨(), true, true⟩]

theorem disclosed_outcome_updates :
    Updates disclosedOutcome (fun _ => ()) id (updater disclosedOutcome (fun _ => ()) id) := by
  intro row member
  simp [disclosedOutcome] at member
  rcases member with rfl | rfl <;> rfl

end Minerva.Transition.ObservationCoding.Examples

/-- info: 'Minerva.Transition.ObservationCoding.Examples.futurePair_no_binary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.futurePair_no_binary

/-- info: 'Minerva.Transition.ObservationCoding.Examples.futurePair_three_tags' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.futurePair_three_tags

/-- info: 'Minerva.Transition.ObservationCoding.Examples.sharedPair_binary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.sharedPair_binary

/-- info: 'Minerva.Transition.ObservationCoding.Examples.sharedPair_no_singleton' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.sharedPair_no_singleton

/-- info: 'Minerva.Transition.ObservationCoding.Examples.cut_exactly_binary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.cut_exactly_binary

/-- info: 'Minerva.Transition.ObservationCoding.Examples.twoCuts_three_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.twoCuts_three_distinct

/-- info: 'Minerva.Transition.ObservationCoding.Examples.twoCuts_no_binary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.twoCuts_no_binary

/-- info: 'Minerva.Transition.ObservationCoding.Examples.threeTagMachine_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.threeTagMachine_correct

/-- info: 'Minerva.Transition.ObservationCoding.Examples.threeTagMachine_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.threeTagMachine_runs

/-- info: 'Minerva.Transition.ObservationCoding.Examples.hidden_outcome_no_update' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.hidden_outcome_no_update

/-- info: 'Minerva.Transition.ObservationCoding.Examples.disclosed_outcome_updates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Examples.disclosed_outcome_updates
