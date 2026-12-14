import Minerva.Transition.ObservationCover

/-! Exact overlap and fixed-code bounds on the same three-state lifecycle,
and a rejected successor witness for a nondeterministic lifecycle. -/

namespace Minerva.Transition.ObservationCover.Examples

open ObservationCoding

inductive Tag where
  | a | b | c
  deriving DecidableEq

private def tags : List Tag := [.a, .b, .c]

def move (tag : Tag) (input : Bool) : Tag :=
  match tag with
  | .b => .b
  | .a | .c => if input then .c else .a

/-- Both moves are available everywhere. The updater receives only the move
(`true` for x, `false` for y). Decoder side `false` is the ordinary key
at A and C. Side `true` is the special key at B. -/
def threeState : Lifecycle Unit Tag Tag Bool Unit Bool Bool where
  starts := tags.map fun tag => (tag, ((), tag))
  steps := tags.flatMap fun tag =>
    [false, true].map fun input => ⟨((), tag), input, ((), move tag input)⟩
  queries := [⟨((), .a), false, (), false⟩, ⟨((), .b), true, (), false⟩, ⟨((), .c), false, (), true⟩]

theorem threeState_total (tag : Tag) (input : Bool) :
    ⟨((), tag), input, ((), move tag input)⟩ ∈ threeState.steps := by
  cases tag <;> cases input <;> decide

theorem threeState_reachable (cut : Unit × Tag) : Reachable threeState cut := by
  rcases cut with ⟨⟨⟩, tag⟩
  exact ⟨tag, ((), tag), [], by cases tag <;> decide, .nil _⟩

def binaryCertificate : Certificate Unit Tag Tag Bool Bool where
  members := [(((), .a), false), (((), .b), false), (((), .b), true), (((), .c), true)]
  issues := [(.a, false), (.b, false), (.c, true)]
  updates := [((((), false), false), false), ((((), false), true), true),
    ((((), true), false), false), ((((), true), true), true)]

def binaryMachine : Machine Unit Tag Bool Unit Bool Bool Bool :=
  binaryCertificate.machine threeState

theorem binaryCertificate_accepted : binaryCertificate.check threeState = true := by decide

theorem threeState_binary : PathCorrect threeState binaryMachine :=
  binaryCertificate.check_sound binaryCertificate_accepted

/-- Both distinct codes actually reach the same B cut, even with a fixed
issuer observation. -/
theorem threeState_B_reached_twice :
    ReachedWith threeState binaryMachine ((), .b) false ∧
    ReachedWith threeState binaryMachine ((), .b) true := by
  have start : (.b, ((), .b)) ∈ threeState.starts := by decide
  exact
    ⟨⟨.b, ((), .b), [((), false)], start, .cons (threeState_total .b false) (.nil _), by decide⟩,
     ⟨.b, ((), .b), [((), true)], start, .cons (threeState_total .b true) (.nil _), by decide⟩⟩

/-- Every correct machine must realize two distinct symbols at issuance. -/
theorem threeState_requires_two {Symbol : Type} {machine : Machine Unit Tag Bool Unit Bool Bool Symbol}
    (correct : PathCorrect threeState machine) :
    ∃ low high, machine.issue .a = some low ∧ machine.issue .c = some high ∧ low ≠ high := by
  have cover := correct.closedCover
  have aStart : (.a, ((), .a)) ∈ threeState.starts := by decide
  have cStart : (.c, ((), .c)) ∈ threeState.starts := by decide
  obtain ⟨low, issueLow, lowReached⟩ := cover.issue aStart
  obtain ⟨high, issueHigh, highReached⟩ := cover.issue cStart
  refine ⟨low, high, issueLow, issueHigh, ?_⟩
  intro same
  have aReply := cover.query ⟨((), .a), false, (), false⟩ (by decide) lowReached
  have cReply := cover.query ⟨((), .c), false, (), true⟩ (by decide) highReached
  rw [same] at aReply
  cases Option.some.inj (aReply.symm.trans cReply)

/-- Every fixed assignment must separate A, B and C. The same x or y moves
that fix B force a contradiction when B shares either ordinary state's code. -/
theorem threeState_fixed_requires_three {Symbol : Type} {encode : Unit × Tag → Symbol}
    (valid : threeState.Valid encode) :
    encode ((), .a) ≠ encode ((), .b) ∧
      encode ((), .b) ≠ encode ((), .c) ∧ encode ((), .a) ≠ encode ((), .c) := by
  have conflict : Conflicts threeState.queries ((), .a) ((), .c) :=
    ⟨false, (), false, true, by decide, by decide, by decide⟩
  have ac : encode ((), .a) ≠ encode ((), .c) := fun same =>
    valid.queries conflict (Prod.ext rfl same)
  refine ⟨?_, ?_, ac⟩
  · intro ab
    have cb : encode ((), .c) = encode ((), .b) :=
      valid.steps (threeState_total .a true) (threeState_total .b true) (Prod.ext rfl ab) rfl
    exact ac (ab.trans cb.symm)
  · intro bc
    have ba : encode ((), .b) = encode ((), .a) :=
      valid.steps (threeState_total .b false) (threeState_total .c false) (Prod.ext rfl bc) rfl
    exact ac (ba.symm.trans bc)

theorem threeState_fixed_no_binary :
    ¬ ∃ (encode : Unit × Tag → Bool), ∃ machine, threeState.Correct encode machine := by
  rintro ⟨encode, machine, correct⟩
  obtain ⟨ab, bc, ac⟩ := threeState_fixed_requires_three
    ((threeState.implements_iff encode).mp ⟨machine, correct⟩)
  cases hA : encode ((), .a) <;> cases hB : encode ((), .b) <;>
    cases hC : encode ((), .c) <;> simp_all

theorem threeState_fixed_history_no_binary (encode : Unit × Tag → Bool)
    (machine : Machine Unit Tag Bool Unit Bool Bool Bool)
    (correct : PathCorrect threeState machine)
    (stable : ∀ ⦃cut symbol⦄, ReachedWith threeState machine cut symbol → symbol = encode cut) :
    False :=
  let fixed := (fixedHistory_iff_correct encode
    (fun step _ => threeState_reachable step.source)
    (fun row _ => threeState_reachable row.state)).mp ⟨correct, stable⟩
  threeState_fixed_no_binary ⟨encode, machine, fixed⟩

private def fixedCertificate : Certificate Unit Tag Tag Bool Tag where
  members := tags.map fun tag => (((), tag), tag)
  issues := tags.map fun tag => (tag, tag)
  updates := threeState.steps.map fun step => ((((), step.source.2), step.input), step.target.2)

def fixedMachine : Machine Unit Tag Bool Unit Bool Bool Tag :=
  fixedCertificate.machine threeState

theorem threeState_fixed_three : threeState.Correct Prod.snd fixedMachine := by
  have checked : fixedCertificate.check threeState = true := by decide
  have cover := (fixedCertificate.check_iff_closedCover (model := threeState)).mp checked
  have graph : fixedCertificate.Member = (fun cut symbol => symbol = cut.2) := by
    funext cut symbol
    apply propext
    rcases cut with ⟨⟨⟩, tag⟩
    change (((), tag), symbol) ∈ fixedCertificate.members ↔ symbol = tag
    cases tag <;> cases symbol <;> decide
  rw [graph] at cover
  exact (fixed_iff_closedCover Prod.snd).mpr cover

/-- One supplied action has two supported targets, with incompatible replies
on a common decoder key in the same phase. -/
def hiddenSuccessors : Lifecycle Unit Tag Unit Unit Unit Bool Unit where
  starts := [((), ((), .a))]
  steps := [⟨((), .a), (), ((), .b)⟩, ⟨((), .a), (), ((), .c)⟩]
  queries := [⟨((), .b), (), (), false⟩, ⟨((), .c), (), (), true⟩]

def splitSuccessorCertificate (next : Bool) : Certificate Unit Tag Unit Unit Bool where
  members := [(((), .a), false), (((), .b), false), (((), .c), true)]
  issues := [((), false)]
  updates := [((((), false), ()), next)]

/-- Each target has a proposed symbol and the selected update executes on the
common log. The checker rejects either choice because closure requires both
targets in one successor block. -/
theorem hiddenSuccessors_wrong_witness (next : Bool) :
    (∀ step ∈ hiddenSuccessors.steps, ∃ symbol, (splitSuccessorCertificate next).Member step.target symbol) ∧
      ((splitSuccessorCertificate next).machine hiddenSuccessors).run () [((), ())] = some next ∧
      (splitSuccessorCertificate next).check hiddenSuccessors = false := by
  refine ⟨?_, by cases next <;> decide, by cases next <;> decide⟩
  intro step present
  simp [hiddenSuccessors] at present
  rcases present with rfl | rfl
  · refine ⟨false, ?_⟩
    unfold Certificate.Member
    cases next <;> decide
  · refine ⟨true, ?_⟩
    unfold Certificate.Member
    cases next <;> decide

/-- No alphabet can distinguish those outcomes on the same supported log. -/
theorem hiddenSuccessors_impossible {Symbol : Type}
    (machine : Machine Unit Unit Unit Unit Bool Unit Symbol) :
    ¬ PathCorrect hiddenSuccessors machine := by
  intro correct
  have start : ((), ((), Tag.a)) ∈ hiddenSuccessors.starts := by decide
  have leftPath : hiddenSuccessors.Path ((), .a) [((), ())] ((), .b) :=
    .cons (step := ⟨((), Tag.a), (), ((), Tag.b)⟩) (by decide) (.nil _)
  have rightPath : hiddenSuccessors.Path ((), .a) [((), ())] ((), .c) :=
    .cons (step := ⟨((), Tag.a), (), ((), Tag.c)⟩) (by decide) (.nil _)
  obtain ⟨left, leftRun, leftAnswers⟩ := correct start leftPath
  obtain ⟨right, rightRun, rightAnswers⟩ := correct start rightPath
  have leftRead := leftAnswers ⟨((), .b), (), (), false⟩ (by decide) rfl
  have rightRead := rightAnswers ⟨((), .c), (), (), true⟩ (by decide) rfl
  rw [Option.some.inj (leftRun.symm.trans rightRun)] at leftRead
  cases Option.some.inj (leftRead.symm.trans rightRead)

end Minerva.Transition.ObservationCover.Examples

/-- info: 'Minerva.Transition.ObservationCover.Examples.threeState_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.threeState_total

/-- info: 'Minerva.Transition.ObservationCover.Examples.threeState_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.threeState_reachable

/-- info: 'Minerva.Transition.ObservationCover.Examples.binaryCertificate_accepted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.binaryCertificate_accepted

/-- info: 'Minerva.Transition.ObservationCover.Examples.threeState_binary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.threeState_binary

/-- info: 'Minerva.Transition.ObservationCover.Examples.threeState_B_reached_twice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.threeState_B_reached_twice

/-- info: 'Minerva.Transition.ObservationCover.Examples.threeState_requires_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.threeState_requires_two

/-- info: 'Minerva.Transition.ObservationCover.Examples.threeState_fixed_requires_three' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.threeState_fixed_requires_three

/-- info: 'Minerva.Transition.ObservationCover.Examples.threeState_fixed_no_binary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.threeState_fixed_no_binary

/-- info: 'Minerva.Transition.ObservationCover.Examples.threeState_fixed_history_no_binary' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.threeState_fixed_history_no_binary

/-- info: 'Minerva.Transition.ObservationCover.Examples.threeState_fixed_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.threeState_fixed_three

/-- info: 'Minerva.Transition.ObservationCover.Examples.hiddenSuccessors_wrong_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.hiddenSuccessors_wrong_witness

/-- info: 'Minerva.Transition.ObservationCover.Examples.hiddenSuccessors_impossible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Examples.hiddenSuccessors_impossible
