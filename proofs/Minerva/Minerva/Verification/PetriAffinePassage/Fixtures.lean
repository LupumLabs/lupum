import Petri.AffineCaller

/-! Generated affine caller fixtures for passage examples. Every owner and record uses the
canonical extraction types; candidate scratch remains part of the full owner. -/

namespace Minerva.Verification.PetriAffinePassage.Fixtures

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Petri.Execution Petri.AffineExecution Petri.AffineSupport

abbrev quarter : affine.AffineContent := ⟨⟨1#u64, 4#u64⟩⟩
abbrev half : affine.AffineContent := ⟨⟨1#u64, 2#u64⟩⟩
abbrev middle : affine.AffineContent := ⟨⟨3#u64, 4#u64⟩⟩
abbrev contact : affine.AffineContent := ⟨⟨1#u64, 1#u64⟩⟩
abbrev quarterDuration : affine.AffineDuration := ⟨1#u64, 4#u64⟩
abbrev halfDuration : affine.AffineDuration := ⟨1#u64, 2#u64⟩
abbrev threeQuarterDuration : affine.AffineDuration := ⟨3#u64, 4#u64⟩
abbrev wholeDuration : affine.AffineDuration := ⟨1#u64, 1#u64⟩

abbrev initial : Slice Std.U64 := ⟨[1#u64, 0#u64], by scalar_tac⟩
abbrev finalMarking : Slice Std.U64 := ⟨[0#u64, 1#u64], by scalar_tac⟩
abbrev transitions : Slice PetriTransition := ⟨[⟨initial, finalMarking⟩], by scalar_tac⟩
abbrev net : PetriNet := ⟨initial, transitions⟩
abbrev scratchZero : alloc.vec.Vec Std.U64 := ⟨[0#u64, 0#u64], by scalar_tac⟩
abbrev scratchOne : alloc.vec.Vec Std.U64 := ⟨[0#u64, 1#u64], by scalar_tac⟩

def owner (content : affine.AffineContent) (candidate : alloc.vec.Vec Std.U64)
    (budget : Std.U64) : State :=
  ⟨net, ⟨vector initial, candidate, content, budget⟩⟩

abbrev sourceA := owner quarter scratchZero 1#u64
abbrev sourceB := owner quarter scratchOne 1#u64

private theorem local_returned (content : affine.AffineContent)
    (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) :
    execution.PetriExecution.local (owner content candidate budget) = ok content := rfl

def selectedRecord (nextCommit : Bool) (handoff : hybrid.Handoff) : hybrid.contact.Record :=
  ⟨.Delay halfDuration, true, nextCommit,
    .Selected quarter middle 1#u64 quarterDuration handoff⟩

private theorem content_ext (first last : affine.AffineContent)
    (numerator : first.fraction.numerator = last.fraction.numerator)
    (denominator : first.fraction.denominator = last.fraction.denominator) : first = last := by
  rcases first with ⟨⟨firstNumerator, firstDenominator⟩⟩
  rcases last with ⟨⟨lastNumerator, lastDenominator⟩⟩
  cases numerator
  cases denominator
  rfl

private theorem duration_ext (first last : affine.AffineDuration)
    (numerator : first.numerator = last.numerator)
    (denominator : first.denominator = last.denominator) : first = last := by
  rcases first with ⟨firstNumerator, firstDenominator⟩
  rcases last with ⟨lastNumerator, lastDenominator⟩
  cases numerator
  cases denominator
  rfl

private theorem duration_known (numerator denominator : Std.U64)
    (expected : affine.AffineDuration) (positive : 0 < numerator.val) (nonzero : 0 < denominator.val)
    (numeratorEq : numerator.val / Nat.gcd numerator.val denominator.val = expected.numerator.val)
    (denominatorEq : denominator.val / Nat.gcd numerator.val denominator.val = expected.denominator.val) :
    affine.AffineDuration.new numerator denominator = ok (.Ok expected) := by
  obtain ⟨result, returned, specification⟩ := Petri.Affine.duration_spec numerator denominator
  cases result with
  | Err error =>
      cases error <;> simp only [Petri.Affine.DurationResult] at specification <;> omega
  | Ok duration =>
      obtain ⟨_, _, reduced⟩ := specification
      have same : duration = expected := duration_ext _ _
        (UScalar.eq_of_val_eq (reduced.numerator_eq.trans numeratorEq))
        (UScalar.eq_of_val_eq (reduced.denominator_eq.trans denominatorEq))
      simpa only [same] using returned

private theorem advance_known (source : affine.AffineContent) (duration : affine.AffineDuration)
    (expected : affine.AffineContent) (valid : ContentValid source)
    (positive : 0 < duration.denominator.val)
    (inside : Petri.Affine.endpointNumerator source duration ≤ Petri.Affine.endpointDenominator source duration)
    (numeratorEq : Petri.Affine.endpointNumerator source duration /
      Nat.gcd (Petri.Affine.endpointNumerator source duration) (Petri.Affine.endpointDenominator source duration) =
      expected.fraction.numerator.val)
    (denominatorEq : Petri.Affine.endpointDenominator source duration /
      Nat.gcd (Petri.Affine.endpointNumerator source duration) (Petri.Affine.endpointDenominator source duration) =
      expected.fraction.denominator.val) :
    affine.AffineContent.advance source duration = ok (.Ok ⟨source, duration, expected⟩) := by
  obtain ⟨result, returned, specification⟩ := Petri.Affine.advance_spec source duration
    valid.denominator valid.bound positive
  cases result with
  | Err error =>
      cases error with
      | OutsideDomain =>
          exact False.elim (Nat.not_lt_of_ge inside specification)
      | Representation =>
          rcases specification with ⟨_, tooLarge | tooLarge⟩
          · rw [numeratorEq] at tooLarge
            have bound : expected.fraction.numerator.val ≤ U64.max := by scalar_tac
            exact False.elim (Nat.not_lt_of_ge bound tooLarge)
          · rw [denominatorEq] at tooLarge
            have bound : expected.fraction.denominator.val ≤ U64.max := by scalar_tac
            exact False.elim (Nat.not_lt_of_ge bound tooLarge)
  | Ok segment =>
      obtain ⟨sourceEq, durationEq, _, reduced⟩ := specification
      have targetEq : segment.target = expected := content_ext _ _
        (UScalar.eq_of_val_eq (reduced.numerator_eq.trans numeratorEq))
        (UScalar.eq_of_val_eq (reduced.denominator_eq.trans denominatorEq))
      have same : segment = ⟨source, duration, expected⟩ := by
        cases segment
        cases sourceEq
        cases durationEq
        cases targetEq
        rfl
      simpa only [same] using returned

private theorem quarter_valid : ContentValid quarter := by constructor <;> decide
private theorem middle_valid : ContentValid middle := by constructor <;> decide

theorem delay_two_fourths_normalizes :
    affine.AffineDuration.new 2#u64 4#u64 = ok (.Ok halfDuration) :=
  duration_known _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem selected_quarter_constructed :
    affine.AffineDuration.new 1#u64 4#u64 = ok (.Ok quarterDuration) :=
  duration_known _ _ _ (by decide) (by decide) (by decide) (by decide)

private theorem quarter_half_advanced :
    affine.AffineContent.advance quarter halfDuration = ok (.Ok ⟨quarter, halfDuration, middle⟩) :=
  advance_known _ _ _ quarter_valid (by decide) (by decide) (by decide) (by decide)

private theorem quarter_three_quarters_advanced :
    affine.AffineContent.advance quarter threeQuarterDuration =
      ok (.Ok ⟨quarter, threeQuarterDuration, contact⟩) :=
  advance_known _ _ _ quarter_valid (by decide) (by decide) (by decide) (by decide)

private theorem quarter_quarter_advanced :
    affine.AffineContent.advance quarter quarterDuration = ok (.Ok ⟨quarter, quarterDuration, half⟩) :=
  advance_known _ _ _ quarter_valid (by decide) (by decide) (by decide) (by decide)

private theorem middle_quarter_advanced :
    affine.AffineContent.advance middle quarterDuration = ok (.Ok ⟨middle, quarterDuration, contact⟩) :=
  advance_known _ _ _ middle_valid (by decide) (by decide) (by decide) (by decide)

private theorem quarter_whole_refused :
    affine.AffineContent.advance quarter wholeDuration = ok (.Err .OutsideDomain) := by
  obtain ⟨result, returned, specification⟩ := Petri.Affine.advance_spec quarter wholeDuration
    quarter_valid.denominator quarter_valid.bound (by decide)
  cases result with
  | Err error =>
      cases error with
      | OutsideDomain => exact returned
      | Representation =>
          have impossible := specification.1
          norm_num [Petri.Affine.endpointNumerator, Petri.Affine.endpointDenominator] at impossible
  | Ok segment =>
      have impossible := specification.2.2.1
      norm_num [Petri.Affine.endpointNumerator, Petri.Affine.endpointDenominator] at impossible

theorem first_half_returned (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) :
    hybrid.execute (owner quarter candidate budget) (.Delay halfDuration) true =
      ok (owner middle candidate budget, .Committed quarter) := by
  simp [hybrid.execute, hybrid.PetriExecution0AffineContent.prepare_affine, owner,
    quarter_half_advanced, hybrid.AffineStep.commit, affine.AffineSegment.impl.target, core.mem.replace]

theorem second_quarter_cancelled (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) :
    hybrid.execute (owner middle candidate budget) (.Delay quarterDuration) false =
      ok (owner middle candidate budget, .Cancelled) := by
  simp [hybrid.execute, hybrid.PetriExecution0AffineContent.prepare_affine, owner, middle_quarter_advanced]

theorem second_quarter_committed (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) :
    hybrid.execute (owner middle candidate budget) (.Delay quarterDuration) true =
      ok (owner contact candidate budget, .Committed middle) := by
  simp [hybrid.execute, hybrid.PetriExecution0AffineContent.prepare_affine, owner,
    middle_quarter_advanced, hybrid.AffineStep.commit, affine.AffineSegment.impl.target, core.mem.replace]

theorem first_quarter_cancelled (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) :
    hybrid.execute (owner quarter candidate budget) (.Delay quarterDuration) false =
      ok (owner quarter candidate budget, .Cancelled) := by
  simp [hybrid.execute, hybrid.PetriExecution0AffineContent.prepare_affine, owner, quarter_quarter_advanced]

theorem first_whole_refused (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) (commit : Bool) :
    hybrid.execute (owner quarter candidate budget) (.Delay wholeDuration) commit =
      ok (owner quarter candidate budget, .Refused (.Delay .OutsideDomain)) := by
  simp [hybrid.execute, hybrid.PetriExecution0AffineContent.prepare_affine, owner, quarter_whole_refused]

theorem first_contact_returned (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) :
    hybrid.execute (owner quarter candidate budget) (.Delay threeQuarterDuration) true =
      ok (owner contact candidate budget, .Committed quarter) := by
  simp [hybrid.execute, hybrid.PetriExecution0AffineContent.prepare_affine, owner,
    quarter_three_quarters_advanced, hybrid.AffineStep.commit, affine.AffineSegment.impl.target, core.mem.replace]

theorem first_cancelled (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) (nextCommit : Bool) :
    hybrid.contact.execute (owner quarter candidate budget) (.Delay quarterDuration) false nextCommit =
      ok (owner quarter candidate budget, ⟨.Delay quarterDuration, false, nextCommit, .Cancelled⟩) := by
  simp only [hybrid.contact.execute, first_quarter_cancelled, bind_tc_ok, uncurry_apply_pair]

theorem first_domain_refused (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64)
    (commit nextCommit : Bool) :
    hybrid.contact.execute (owner quarter candidate budget) (.Delay wholeDuration) commit nextCommit =
      ok (owner quarter candidate budget,
        ⟨.Delay wholeDuration, commit, nextCommit, .Refused (.Delay .OutsideDomain)⟩) := by
  simp only [hybrid.contact.execute, first_whole_refused, bind_tc_ok, uncurry_apply_pair]

theorem first_contact_selection_refused (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64)
    (nextCommit : Bool) :
    hybrid.contact.execute (owner quarter candidate budget) (.Delay threeQuarterDuration) true nextCommit =
      ok (owner contact candidate budget,
        ⟨.Delay threeQuarterDuration, true, nextCommit, .SelectionRefused quarter contact .Zero⟩) := by
  have subtracted : (1#u64) - (1#u64) = ok 0#u64 := rfl
  have zeroRefused : affine.AffineDuration.new 0#u64 1#u64 = ok (.Err .Zero) := rfl
  simp only [hybrid.contact.execute, first_contact_returned, bind_tc_ok, uncurry_apply_pair, local_returned,
    affine.AffineContent.denominator, affine.AffineContent.numerator,
    affine.rational.Positive.get, subtracted, zeroRefused]

theorem selected_second_cancelled (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) :
    hybrid.contact.execute (owner quarter candidate budget) (.Delay halfDuration) true false =
      ok (owner middle candidate budget, selectedRecord false .Cancelled) := by
  have subtracted : (4#u64) - (3#u64) = ok 1#u64 := rfl
  simp only [hybrid.contact.execute, first_half_returned, bind_tc_ok, uncurry_apply_pair,
    local_returned, affine.AffineContent.denominator, affine.AffineContent.numerator,
    affine.rational.Positive.get, subtracted, selected_quarter_constructed,
    second_quarter_cancelled, selectedRecord]

theorem selected_second_committed (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) :
    hybrid.contact.execute (owner quarter candidate budget) (.Delay halfDuration) true true =
      ok (owner contact candidate budget, selectedRecord true (.Committed middle)) := by
  have subtracted : (4#u64) - (3#u64) = ok 1#u64 := rfl
  simp only [hybrid.contact.execute, first_half_returned, bind_tc_ok, uncurry_apply_pair,
    local_returned, affine.AffineContent.denominator, affine.AffineContent.numerator,
    affine.rational.Positive.get, subtracted, selected_quarter_constructed,
    second_quarter_committed, selectedRecord]

def tokens : MinervaOrder.PetriNet.Net (Fin 2) Std.Usize where
  pre p action := match transitions.val[action.val]? with
    | some transition => Petri.count transition.pre p.val
    | none => 0
  post p action := match transitions.val[action.val]? with
    | some transition => Petri.count transition.post p.val
    | none => 0
  initial p := Petri.count initial p.val

private theorem owner_shape (content : affine.AffineContent)
    (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) (width : candidate.val.length = 2) :
    Shape (owner content candidate budget) := by
  refine ⟨rfl, width, ?_⟩
  intro index inside
  have bound : index < 1 := by simpa [owner] using inside
  have zero : index = 0 := by omega
  subst index
  exact ⟨rfl, rfl⟩

private theorem owner_model (content : affine.AffineContent)
    (candidate : alloc.vec.Vec Std.U64) (budget : Std.U64) :
    TokenModel (owner content candidate budget) 2 tokens := by
  refine ⟨rfl, ?_, ?_⟩
  · intro action transition selected p
    change transitions.val[action.val]? = some transition at selected
    change (match transitions.val[action.val]? with
      | some transition => Petri.count transition.pre p.val
      | none => 0) = _
    rw [selected]
  · intro action transition selected p
    change transitions.val[action.val]? = some transition at selected
    change (match transitions.val[action.val]? with
      | some transition => Petri.count transition.post p.val
      | none => 0) = _
    rw [selected]

def admittedA : ValidState tokens :=
  ⟨sourceA, owner_shape _ _ _ rfl, quarter_valid, owner_model _ _ _⟩

def admittedB : ValidState tokens :=
  ⟨sourceB, owner_shape _ _ _ rfl, quarter_valid, owner_model _ _ _⟩

def admittedZero : ValidState tokens :=
  ⟨owner quarter scratchZero 0#u64, owner_shape _ _ _ rfl, quarter_valid, owner_model _ _ _⟩

def quarterRequest : Request := ⟨.Delay quarterDuration, by constructor <;> decide⟩
def halfRequest : Request := ⟨.Delay halfDuration, by constructor <;> decide⟩
def threeQuarterRequest : Request := ⟨.Delay threeQuarterDuration, by constructor <;> decide⟩
def wholeRequest : Request := ⟨.Delay wholeDuration, by constructor <;> decide⟩

def middleA : ValidState tokens := admittedA.after halfRequest true
  (owner middle scratchZero 1#u64) (.Committed quarter) (first_half_returned _ _)

def middleB : ValidState tokens := admittedB.after halfRequest true
  (owner middle scratchOne 1#u64) (.Committed quarter) (first_half_returned _ _)

def selectionA : ContactSelection middleA where
  numerator := 1#u64
  duration := quarterDuration
  subtracted := rfl
  constructed := selected_quarter_constructed
  positive := by constructor <;> decide
  amount := by
    change (1 : ℚ) / 4 = 1 - (3 : ℚ) / 4
    norm_num

def selectionB : ContactSelection middleB where
  numerator := 1#u64
  duration := quarterDuration
  subtracted := rfl
  constructed := selected_quarter_constructed
  positive := by constructor <;> decide
  amount := by
    change (1 : ℚ) / 4 = 1 - (3 : ℚ) / 4
    norm_num

private theorem scratch_owners_unequal (content : affine.AffineContent) (budget : Std.U64) :
    owner content scratchZero budget ≠ owner content scratchOne budget := by
  intro equal
  have scratch := congrArg (fun result : State => result.state.candidate.val) equal
  have unequal : ([0#u64, 0#u64] : List Std.U64) ≠ [0#u64, 1#u64] := by decide
  exact unequal scratch

theorem equal_physical_distinct_owners :
    admittedA.physical = admittedB.physical ∧ admittedA.owner ≠ admittedB.owner :=
  ⟨rfl, scratch_owners_unequal _ _⟩

theorem equal_physical_distinct_middle_owners :
    middleA.physical = middleB.physical ∧ middleA.owner ≠ middleB.owner :=
  ⟨rfl, scratch_owners_unequal _ _⟩

theorem equal_physical_unequal_first_returns :
    admittedA.physical = admittedB.physical ∧
      hybrid.execute admittedA.owner halfRequest.val true ≠
        hybrid.execute admittedB.owner halfRequest.val true := by
  refine ⟨rfl, ?_⟩
  change hybrid.execute sourceA (.Delay halfDuration) true ≠
    hybrid.execute sourceB (.Delay halfDuration) true
  rw [first_half_returned, first_half_returned]
  intro equal
  exact scratch_owners_unequal _ _ (congrArg Prod.fst (Result.ok.inj equal))

theorem equal_physical_unequal_second_returns :
    middleA.physical = middleB.physical ∧
      hybrid.execute middleA.owner quarterRequest.val false ≠
        hybrid.execute middleB.owner quarterRequest.val false ∧
      hybrid.execute middleA.owner quarterRequest.val true ≠
        hybrid.execute middleB.owner quarterRequest.val true := by
  refine ⟨rfl, ?_, ?_⟩
  · change hybrid.execute (owner middle scratchZero 1#u64) (.Delay quarterDuration) false ≠
      hybrid.execute (owner middle scratchOne 1#u64) (.Delay quarterDuration) false
    rw [second_quarter_cancelled, second_quarter_cancelled]
    intro equal
    exact scratch_owners_unequal _ _ (congrArg Prod.fst (Result.ok.inj equal))
  · change hybrid.execute (owner middle scratchZero 1#u64) (.Delay quarterDuration) true ≠
      hybrid.execute (owner middle scratchOne 1#u64) (.Delay quarterDuration) true
    rw [second_quarter_committed, second_quarter_committed]
    intro equal
    exact scratch_owners_unequal _ _ (congrArg Prod.fst (Result.ok.inj equal))

theorem equal_physical_unequal_caller_returns :
    admittedA.physical = admittedB.physical ∧
      hybrid.contact.execute admittedA.owner halfRequest.val true false ≠
        hybrid.contact.execute admittedB.owner halfRequest.val true false ∧
      hybrid.contact.execute admittedA.owner halfRequest.val true true ≠
        hybrid.contact.execute admittedB.owner halfRequest.val true true := by
  refine ⟨rfl, ?_, ?_⟩
  · change hybrid.contact.execute sourceA (.Delay halfDuration) true false ≠
      hybrid.contact.execute sourceB (.Delay halfDuration) true false
    rw [selected_second_cancelled, selected_second_cancelled]
    intro equal
    exact scratch_owners_unequal _ _ (congrArg Prod.fst (Result.ok.inj equal))
  · change hybrid.contact.execute sourceA (.Delay halfDuration) true true ≠
      hybrid.contact.execute sourceB (.Delay halfDuration) true true
    rw [selected_second_committed, selected_second_committed]
    intro equal
    exact scratch_owners_unequal _ _ (congrArg Prod.fst (Result.ok.inj equal))

theorem zero_budget_contact_refusal_has_run :
    hybrid.contact.execute admittedZero.owner threeQuarterRequest.val true true =
      ok (owner contact scratchZero 0#u64,
        ⟨.Delay threeQuarterDuration, true, true, .SelectionRefused quarter contact .Zero⟩) ∧
      ∃ run : Petri.AffineCaller.Run admittedZero threeQuarterRequest true true,
        run.target.owner = owner contact scratchZero 0#u64 ∧
          run.record = ⟨.Delay threeQuarterDuration, true, true, .SelectionRefused quarter contact .Zero⟩ := by
  have returned := first_contact_selection_refused scratchZero 0#u64 true
  exact ⟨returned, Petri.AffineCaller.execute_result _ _ _ _ _ _ returned⟩

theorem selected_cancelled_has_run :
    ∃ run : Petri.AffineCaller.Run admittedA halfRequest true false,
      run.target.owner = middleA.owner ∧ run.record = selectedRecord false .Cancelled :=
  Petri.AffineCaller.execute_result _ _ _ _ _ _ (selected_second_cancelled scratchZero 1#u64)

theorem selected_committed_has_run :
    ∃ run : Petri.AffineCaller.Run admittedA halfRequest true true,
      run.target.owner = owner contact scratchZero 1#u64 ∧
        run.record = selectedRecord true (.Committed middle) :=
  Petri.AffineCaller.execute_result _ _ _ _ _ _ (selected_second_committed scratchZero 1#u64)

end Minerva.Verification.PetriAffinePassage.Fixtures

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.quarter

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.half

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.middle

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.contact

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.quarterDuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.quarterDuration

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.halfDuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.halfDuration

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.threeQuarterDuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.threeQuarterDuration

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.wholeDuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.wholeDuration

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.initial

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.finalMarking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.finalMarking

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.transitions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.transitions

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.net

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.scratchZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.scratchZero

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.scratchOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.scratchOne

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.owner

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.sourceA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.sourceA

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.sourceB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.sourceB

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.selectedRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.selectedRecord

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.delay_two_fourths_normalizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.delay_two_fourths_normalizes

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.selected_quarter_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.selected_quarter_constructed

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.first_half_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.first_half_returned

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.second_quarter_cancelled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.second_quarter_cancelled

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.second_quarter_committed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.second_quarter_committed

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.first_quarter_cancelled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.first_quarter_cancelled

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.first_whole_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.first_whole_refused

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.first_contact_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.first_contact_returned

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.first_cancelled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.first_cancelled

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.first_domain_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.first_domain_refused

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.first_contact_selection_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.first_contact_selection_refused

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.selected_second_cancelled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.selected_second_cancelled

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.selected_second_committed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.selected_second_committed

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.tokens

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.admittedA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.admittedA

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.admittedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.admittedB

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.admittedZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.admittedZero

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.quarterRequest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.quarterRequest

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.halfRequest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.halfRequest

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.threeQuarterRequest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.threeQuarterRequest

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.wholeRequest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.wholeRequest

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.middleA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.middleA

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.middleB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.middleB

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.selectionA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.selectionA

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.selectionB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.selectionB

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.equal_physical_distinct_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.equal_physical_distinct_owners

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.equal_physical_distinct_middle_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.equal_physical_distinct_middle_owners

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.equal_physical_unequal_first_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.equal_physical_unequal_first_returns

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.equal_physical_unequal_second_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.equal_physical_unequal_second_returns

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.equal_physical_unequal_caller_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.equal_physical_unequal_caller_returns

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.zero_budget_contact_refusal_has_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.zero_budget_contact_refusal_has_run

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.selected_cancelled_has_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.selected_cancelled_has_run

/-- info: 'Minerva.Verification.PetriAffinePassage.Fixtures.selected_committed_has_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Fixtures.selected_committed_has_run
