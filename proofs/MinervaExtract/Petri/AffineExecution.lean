import Petri.Affine
import Petri.Execution

/-! Checked physical replacements stay bound to the returned execution. -/

namespace Petri.AffineExecution

open Aeneas Aeneas.Std Result WP
open minerva.metis.petri
open Petri.Execution

private theorem deref_mut_eq (values : alloc.vec.Vec Std.U64) :
    alloc.vec.Vec.deref_mut values = (row values, vector) := rfl

def zero : affine.AffineContent := ⟨⟨0#u64, 1#u64⟩⟩

def withLocal (state : State) (content : affine.AffineContent) : State :=
  { state with state := { state.state with «local» := content } }

structure ContentValid (content : affine.AffineContent) : Prop where
  denominator : 0 < content.fraction.denominator.val
  bound : content.fraction.numerator.val ≤ content.fraction.denominator.val

structure DurationValid (duration : affine.AffineDuration) : Prop where
  numerator : 0 < duration.numerator.val
  denominator : 0 < duration.denominator.val

def RequestValid : hybrid.AffineRequest → Prop
  | .Reset _ => True
  | .Delay duration => DurationValid duration

def Contact (content : affine.AffineContent) : Prop :=
  content.fraction.numerator = content.fraction.denominator

inductive HandoffSpec (source : State) :
    hybrid.AffineRequest → Bool → State → hybrid.Handoff → Prop where
  | selection (action : Std.Usize) (commit : Bool) (error : execution.PetriSelectionError)
      (scratch : Slice Std.U64) (prepared : Preparation source action (.Err error) scratch) :
      HandoffSpec source (.Reset action) commit (withScratch source scratch) (.Refused (.Selection error))
  | guard (action : Std.Usize) (commit : Bool) (scratch : Slice Std.U64)
      (prepared : Preparation source action (.Ok ()) scratch)
      (blocked : ¬Contact source.state.«local») :
      HandoffSpec source (.Reset action) commit (withScratch source scratch) (.Refused .Guard)
  | cancelledReset (action : Std.Usize) (scratch : Slice Std.U64)
      (prepared : Preparation source action (.Ok ()) scratch)
      (contact : Contact source.state.«local») :
      HandoffSpec source (.Reset action) false (withScratch source scratch) .Cancelled
  | reset (action : Std.Usize) (scratch : Slice Std.U64) (remaining : Std.U64)
      (prepared : Preparation source action (.Ok ()) scratch)
      (contact : Contact source.state.«local»)
      (charged : remaining.val + 1 = source.state.remaining.val) :
      HandoffSpec source (.Reset action) true (committed source scratch zero remaining)
        (.Committed source.state.«local»)
  | refusedDelay (duration : affine.AffineDuration) (commit : Bool) (error : affine.AffineDelayError)
      (checked : Petri.Affine.SegmentResult source.state.«local» duration (.Err error)) :
      HandoffSpec source (.Delay duration) commit source (.Refused (.Delay error))
  | cancelledDelay (duration : affine.AffineDuration) (segment : affine.AffineSegment)
      (checked : Petri.Affine.SegmentResult source.state.«local» duration (.Ok segment)) :
      HandoffSpec source (.Delay duration) false source .Cancelled
  | delay (duration : affine.AffineDuration) (segment : affine.AffineSegment)
      (checked : Petri.Affine.SegmentResult source.state.«local» duration (.Ok segment)) :
      HandoffSpec source (.Delay duration) true (withLocal source segment.target)
        (.Committed source.state.«local»)

theorem execute_delay_spec (source : State) (valid : ContentValid source.state.«local»)
    (duration : affine.AffineDuration) (positive : 0 < duration.denominator.val) (commit : Bool) :
    ∃ target outcome, hybrid.execute source (.Delay duration) commit = ok (target, outcome) ∧
      HandoffSpec source (.Delay duration) commit target outcome := by
  obtain ⟨result, returned, checked⟩ := Petri.Affine.advance_spec source.state.«local» duration
    valid.denominator valid.bound positive
  unfold hybrid.execute hybrid.PetriExecution0AffineContent.prepare_affine
  simp only [returned, bind_tc_ok]
  cases result with
  | Err error => exact ⟨_, _, rfl, .refusedDelay duration commit error checked⟩
  | Ok segment =>
    cases commit with
    | false => exact ⟨_, _, rfl, .cancelledDelay duration segment checked⟩
    | true =>
      refine ⟨_, _, ?_, .delay duration segment checked⟩
      simp [hybrid.AffineStep.commit, affine.AffineSegment.impl.target, core.mem.replace,
        withLocal]

theorem execute_reset_spec (source : State) (shape : Shape source) (action : Std.Usize)
    (commit : Bool) :
    ∃ target outcome, hybrid.execute source (.Reset action) commit = ok (target, outcome) ∧
      HandoffSpec source (.Reset action) commit target outcome := by
  by_cases inside : action.val < source.net.transitions.val.length
  · let transition := source.net.transitions.val[action.val]
    have selected : source.net.transitions.val[action.val]? = some transition :=
      List.getElem?_eq_getElem inside
    obtain ⟨_, indexed, rfl⟩ := spec_imp_exists
      (Slice.index_usize_spec source.net.transitions action inside)
    have allowed : ¬action >= Slice.len source.net.transitions := by simpa using inside
    have lookup : PetriNet.transition source.net action = ok (.Ok transition) := by
      simp [PetriNet.transition, allowed, indexed, transition]
    obtain ⟨result, scratch, returned, prepared⟩ := dense_preparation source action transition
      selected (shape.arcs action.val inside).1 (shape.arcs action.val inside).2 shape.scratch
    unfold hybrid.execute hybrid.PetriExecution0AffineContent.prepare_affine
    simp only [affine.AffineContent.zero, affine.rational.Fraction.zero,
      affine.AffineContent.numerator, affine.AffineContent.denominator,
      affine.rational.Positive.get, execution.PetriExecution.prepare,
      lookup, bind_tc_ok, lift, deref_mut_eq, uncurry_apply_pair]
    erw [returned]
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases result with
    | Err error => exact ⟨_, _, rfl, .selection action commit error scratch prepared⟩
    | Ok value =>
      cases value
      by_cases contact : Contact source.state.«local»
      · have eq := contact
        unfold Contact at eq
        simp only [eq, ↓reduceIte]
        cases commit with
        | false => exact ⟨_, _, rfl, .cancelledReset action scratch prepared contact⟩
        | true =>
          have budget : source.state.remaining ≠ 0#u64 := by cases prepared; assumption
          have positive : 1 ≤ source.state.remaining.val := by scalar_tac
          obtain ⟨remaining, decremented, amount⟩ := spec_imp_exists
            (U64.sub_spec (x := source.state.remaining) (y := 1#u64) (by simpa using positive))
          refine ⟨_, _, ?_, .reset action scratch remaining prepared contact (by scalar_tac)⟩
          simp [hybrid.AffineStep.commit, execution.ExecutionState.commit_firing,
            core.mem.replace, core.mem.swap, decremented, committed, zero, vector]
      · have ne := contact
        unfold Contact at ne
        simp only [ne, ↓reduceIte]
        exact ⟨_, _, rfl, .guard action commit scratch prepared contact⟩
  · have outside : action >= Slice.len source.net.transitions := by simpa using not_lt.mp inside
    refine ⟨source, .Refused (.Selection .Action), ?_, ?_⟩
    · simp [hybrid.execute, hybrid.PetriExecution0AffineContent.prepare_affine,
        affine.AffineContent.zero, affine.rational.Fraction.zero,
        affine.AffineContent.numerator, affine.AffineContent.denominator,
        affine.rational.Positive.get, execution.PetriExecution.prepare, PetriNet.transition, outside]
    · simpa [withScratch, vector, row, alloc.vec.Vec.deref] using
        (HandoffSpec.selection (source := source) action commit .Action (row source.state.candidate)
          (.action (not_lt.mp inside)))

theorem execute_spec (source : State) (shape : Shape source)
    (valid : ContentValid source.state.«local») (request : hybrid.AffineRequest)
    (requestValid : RequestValid request) (commit : Bool) :
    ∃ target outcome, hybrid.execute source request commit = ok (target, outcome) ∧
      HandoffSpec source request commit target outcome := by
  cases request with
  | Reset action => exact execute_reset_spec source shape action commit
  | Delay duration => exact execute_delay_spec source valid duration requestValid.denominator commit

theorem execute_result (source target : State) (shape : Shape source)
    (valid : ContentValid source.state.«local») (request : hybrid.AffineRequest)
    (requestValid : RequestValid request) (commit : Bool) (outcome : hybrid.Handoff)
    (returned : hybrid.execute source request commit = ok (target, outcome)) :
    HandoffSpec source request commit target outcome := by
  obtain ⟨target', outcome', actual, specification⟩ :=
    execute_spec source shape valid request requestValid commit
  rw [returned] at actual
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok.inj actual)
  exact specification

theorem HandoffSpec.shape {source target : State} {request : hybrid.AffineRequest}
    {commit : Bool} {outcome : hybrid.Handoff}
    (specification : HandoffSpec source request commit target outcome) (shape : Shape source) :
    Shape target := by
  cases specification with
  | selection action commit error scratch prepared
  | guard action commit scratch prepared blocked
  | cancelledReset action scratch prepared contact =>
    exact ⟨shape.marking, prepared.width shape, shape.arcs⟩
  | reset action scratch remaining prepared contact charged =>
    have width := prepared.width shape
    refine ⟨width.trans shape.marking, width.symm, ?_⟩
    intro i h
    exact ⟨(shape.arcs i h).1.trans width.symm, (shape.arcs i h).2.trans width.symm⟩
  | refusedDelay | cancelledDelay => exact shape
  | delay => exact ⟨shape.marking, shape.scratch, shape.arcs⟩

theorem HandoffSpec.content {source target : State} {request : hybrid.AffineRequest}
    {commit : Bool} {outcome : hybrid.Handoff}
    (specification : HandoffSpec source request commit target outcome)
    (valid : ContentValid source.state.«local») (requestValid : RequestValid request) :
    ContentValid target.state.«local» := by
  cases specification with
  | selection | guard | cancelledReset | refusedDelay | cancelledDelay => exact valid
  | reset => constructor <;> norm_num [committed, zero]
  | delay duration segment checked =>
    obtain ⟨_, _, admitted, reduced⟩ := checked
    have positive := Nat.mul_pos valid.denominator requestValid.denominator
    refine ⟨reduced.positive positive, ?_⟩
    change segment.target.fraction.numerator.val ≤ segment.target.fraction.denominator.val
    rw [reduced.numerator_eq, reduced.denominator_eq]
    exact Nat.div_le_div_right admitted

theorem HandoffSpec.refusal_frame {source target : State} {request : hybrid.AffineRequest}
    {commit : Bool} {outcome : hybrid.Handoff}
    (specification : HandoffSpec source request commit target outcome)
    (notCommitted : ∀ retired, outcome ≠ .Committed retired) : CommittedFrame source target := by
  cases specification <;> simp_all [CommittedFrame, withScratch]

theorem execute_then_spec (source : State) (shape : Shape source)
    (valid : ContentValid source.state.«local») (request : hybrid.AffineRequest)
    (requestValid : RequestValid request) (commit : Bool)
    (nextRequest : State → hybrid.AffineRequest)
    (nextValid : ∀ middle, Shape middle → ContentValid middle.state.«local» →
      RequestValid (nextRequest middle)) (nextCommit : State → Bool) :
    ∃ middle first target last,
      hybrid.execute source request commit = ok (middle, first) ∧
      hybrid.execute middle (nextRequest middle) (nextCommit middle) = ok (target, last) ∧
      HandoffSpec source request commit middle first ∧
      HandoffSpec middle (nextRequest middle) (nextCommit middle) target last ∧
      Shape target ∧ ContentValid target.state.«local» ∧
      ((∀ retired, last ≠ .Committed retired) → CommittedFrame middle target) := by
  obtain ⟨middle, first, firstReturned, firstSpec⟩ :=
    execute_spec source shape valid request requestValid commit
  have middleShape := firstSpec.shape shape
  have middleValid := firstSpec.content valid requestValid
  have next := nextValid middle middleShape middleValid
  obtain ⟨target, last, lastReturned, lastSpec⟩ :=
    execute_spec middle middleShape middleValid (nextRequest middle) next (nextCommit middle)
  exact ⟨middle, first, target, last, firstReturned, lastReturned, firstSpec, lastSpec,
    lastSpec.shape middleShape, lastSpec.content middleValid next, lastSpec.refusal_frame⟩

noncomputable def decode (content : affine.AffineContent) : ℝ :=
  (Petri.Affine.fractionValue content.fraction : ℝ)

theorem ContentValid.interval {content : affine.AffineContent} (valid : ContentValid content) :
    decode content ∈ Set.Icc (0 : ℝ) 1 := by
  have lower : 0 ≤ Petri.Affine.fractionValue content.fraction := by
    unfold Petri.Affine.fractionValue
    positivity
  have upper : Petri.Affine.fractionValue content.fraction ≤ 1 := by
    apply (div_le_one (by exact_mod_cast valid.denominator)).mpr
    exact_mod_cast valid.bound
  change 0 ≤ (Petri.Affine.fractionValue content.fraction : ℝ) ∧
    (Petri.Affine.fractionValue content.fraction : ℝ) ≤ 1
  exact ⟨by exact_mod_cast lower, by exact_mod_cast upper⟩

theorem Contact.value {content : affine.AffineContent}
    (valid : ContentValid content) (contact : Contact content) : decode content = 1 := by
  have nonzero : (content.fraction.denominator.val : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_zero_of_lt valid.denominator)
  unfold Contact at contact
  simp [decode, Petri.Affine.fractionValue, contact, nonzero]

noncomputable def time (duration : affine.AffineDuration) (valid : DurationValid duration) :
    MinervaOrder.PetriNet.Hybrid.PositiveDuration :=
  have positive : 0 < Petri.Affine.durationValue duration :=
    div_pos (by exact_mod_cast valid.numerator) (by exact_mod_cast valid.denominator)
  ⟨⟨(Petri.Affine.durationValue duration : ℝ), by exact_mod_cast positive.le⟩,
    by change 0 < (Petri.Affine.durationValue duration : ℝ); exact_mod_cast positive⟩

theorem segment_sound {source : affine.AffineContent} {duration : affine.AffineDuration}
    {segment : affine.AffineSegment} (valid : ContentValid source)
    (positive : DurationValid duration)
    (checked : Petri.Affine.SegmentResult source duration (.Ok segment))
    {P A : Type*} (tokens : MinervaOrder.PetriNet.Net P A) (marking : P → ℕ) :
    (MinervaOrder.PetriNet.Hybrid.Affine.profile tokens).Segment marking
      (time duration positive).val (decode source) (decode segment.target) := by
  obtain ⟨_, _, admitted, reduced⟩ := checked
  have denominatorPositive := Nat.mul_pos valid.denominator positive.denominator
  have endpoint := reduced.value_eq denominatorPositive
  rw [Petri.Affine.endpoint_value source duration valid.denominator positive.denominator] at endpoint
  have upper : Petri.Affine.fractionValue source.fraction + Petri.Affine.durationValue duration ≤ 1 := by
    rw [← Petri.Affine.endpoint_value source duration valid.denominator positive.denominator]
    apply (div_le_one (by exact_mod_cast denominatorPositive)).mpr
    exact_mod_cast admitted
  apply (MinervaOrder.PetriNet.Hybrid.Affine.profile_segment_iff tokens marking _ _ _).mpr
  refine ⟨?_, valid.interval.1, ?_⟩
  · change (Petri.Affine.fractionValue segment.target.fraction : ℝ) =
      (Petri.Affine.fractionValue source.fraction : ℝ) + (Petri.Affine.durationValue duration : ℝ)
    exact_mod_cast endpoint
  · change (Petri.Affine.fractionValue source.fraction : ℝ) +
      (Petri.Affine.durationValue duration : ℝ) ≤ 1
    exact_mod_cast upper

/-- Token interpretation is fixed before execution; it supplies no physical premises. -/
structure TokenModel (source : State) (places : ℕ)
    (tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize) : Prop where
  width : source.state.marking.val.length = places
  pre : ∀ action transition, source.net.transitions.val[action.val]? = some transition →
    ∀ p, tokens.pre p action = count transition.pre p.val
  post : ∀ action transition, source.net.transitions.val[action.val]? = some transition →
    ∀ p, tokens.post p action = count transition.post p.val

noncomputable def label (request : hybrid.AffineRequest) (valid : RequestValid request) :
    MinervaOrder.PetriNet.Hybrid.Label Std.Usize :=
  match request with
  | .Reset action => .action action
  | .Delay duration => .delay (time duration valid)

noncomputable def state {places : ℕ} (tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize)
    (execution : State) (valid : ContentValid execution.state.«local») :
    (MinervaOrder.PetriNet.Hybrid.Affine.profile tokens).State :=
  ⟨((fun p => count (row execution.state.marking) p.val), decode execution.state.«local»), valid.interval⟩

/-- Acceptance targets the actual returned owner; guard and reset facts are derived. -/
noncomputable def accepted_commit {places : ℕ} (source target : State) (shape : Shape source)
    (valid : ContentValid source.state.«local») (request : hybrid.AffineRequest)
    (requestValid : RequestValid request) (commit : Bool) (retired : affine.AffineContent)
    (returned : hybrid.execute source request commit = ok (target, .Committed retired))
    (tokens : MinervaOrder.PetriNet.Net (Fin places) Std.Usize) (model : TokenModel source places tokens) :
    let targetValid := (execute_result source target shape valid request requestValid commit
      (.Committed retired) returned).content valid requestValid
    { accepted : MinervaOrder.PetriNet.Hybrid.Accepted
        (MinervaOrder.PetriNet.Hybrid.Affine.profile tokens) (state tokens source valid)
        (label request requestValid) // accepted.target = state tokens target targetValid } := by
  intro targetValid
  refine ⟨⟨state tokens target targetValid, ?_⟩, rfl⟩
  have specification := execute_result source target shape valid request requestValid commit
    (.Committed retired) returned
  cases specification with
  | reset action scratch remaining prepared contact charged =>
    cases prepared with
    | ready transition scratch selected available budget written =>
      refine ⟨⟨?_, ?_⟩, contact.value valid, ?_⟩
      · intro p
        change tokens.pre p action ≤ count (row source.state.marking) p.val
        rw [model.pre action transition selected]
        exact available p.val (by simp [row, alloc.vec.Vec.deref, model.width])
      · funext p
        change count scratch p.val = _
        rw [written.before p.val (by simp [model.width])]
        simp [balance, MinervaOrder.PetriNet.fire, model.pre action transition selected,
          model.post action transition selected, state, MinervaOrder.PetriNet.Hybrid.Affine.profile]
      · change some (0 : ℝ) = some (decode zero)
        simp [decode, zero, Petri.Affine.fractionValue]
  | delay duration segment checked =>
    exact ⟨rfl, segment_sound valid requestValid checked tokens _⟩

theorem contact_duration (content : affine.AffineContent) (valid : ContentValid content)
    (below : content.fraction.numerator.val < content.fraction.denominator.val) :
    ∃ numerator duration,
      content.fraction.denominator - content.fraction.numerator = ok numerator ∧
      affine.AffineDuration.new numerator content.fraction.denominator = ok (.Ok duration) ∧
      DurationValid duration ∧
      Petri.Affine.durationValue duration = 1 - Petri.Affine.fractionValue content.fraction := by
  obtain ⟨numerator, subtracted, amount⟩ := spec_imp_exists
    (U64.sub_spec (x := content.fraction.denominator) (y := content.fraction.numerator) valid.bound)
  obtain ⟨result, returned, specification⟩ :=
    Petri.Affine.duration_spec numerator content.fraction.denominator
  have numeratorPositive : 0 < numerator.val := by omega
  cases result with
  | Err error =>
    cases error with
    | Denominator =>
      change content.fraction.denominator.val = 0 at specification
      omega
    | Zero =>
      change 0 < content.fraction.denominator.val ∧ numerator.val = 0 at specification
      omega
  | Ok duration =>
    obtain ⟨_, _, reduced⟩ := specification
    refine ⟨numerator, duration, subtracted, returned,
      ⟨?_, reduced.positive valid.denominator⟩, ?_⟩
    · rw [reduced.numerator_eq]
      exact Nat.div_gcd_pos_of_pos_left _ numeratorPositive
    · have value := reduced.value_eq valid.denominator
      change Petri.Affine.durationValue duration = _ at value
      rw [value]
      have amount' : (numerator.val : ℚ) =
          (content.fraction.denominator.val : ℚ) - content.fraction.numerator.val := by
        rw [amount.1, Nat.cast_sub valid.bound]
      rw [amount']
      unfold Petri.Affine.fractionValue
      have nonzero : (content.fraction.denominator.val : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.ne_zero_of_lt valid.denominator)
      field_simp

theorem execute_then_contact_spec (source : State) (shape : Shape source)
    (valid : ContentValid source.state.«local») (request : hybrid.AffineRequest)
    (requestValid : RequestValid request) (commit nextCommit : Bool) :
    ∃ middle first,
      hybrid.execute source request commit = ok (middle, first) ∧
      HandoffSpec source request commit middle first ∧
      (middle.state.«local».fraction.numerator.val < middle.state.«local».fraction.denominator.val →
        ∃ numerator duration target last,
          middle.state.«local».fraction.denominator - middle.state.«local».fraction.numerator = ok numerator ∧
          affine.AffineDuration.new numerator middle.state.«local».fraction.denominator = ok (.Ok duration) ∧
          DurationValid duration ∧
          Petri.Affine.durationValue duration = 1 - Petri.Affine.fractionValue middle.state.«local».fraction ∧
          hybrid.execute middle (.Delay duration) nextCommit = ok (target, last) ∧
          HandoffSpec middle (.Delay duration) nextCommit target last ∧
          ((∀ retired, last ≠ .Committed retired) → CommittedFrame middle target)) := by
  obtain ⟨middle, first, firstReturned, firstSpec⟩ :=
    execute_spec source shape valid request requestValid commit
  refine ⟨middle, first, firstReturned, firstSpec, ?_⟩
  intro below
  have middleValid := firstSpec.content valid requestValid
  obtain ⟨numerator, duration, subtracted, selected, positive, correspondence⟩ :=
    contact_duration middle.state.«local» middleValid below
  obtain ⟨target, last, returned, specification⟩ :=
    execute_delay_spec middle middleValid duration positive.denominator nextCommit
  exact ⟨numerator, duration, target, last, subtracted, selected, positive, correspondence,
    returned, specification, specification.refusal_frame⟩

end Petri.AffineExecution

/-- info: 'Petri.AffineExecution.execute_delay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.execute_delay_spec

/-- info: 'Petri.AffineExecution.execute_reset_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.execute_reset_spec

/-- info: 'Petri.AffineExecution.execute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.execute_spec

/-- info: 'Petri.AffineExecution.execute_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.execute_result

/-- info: 'Petri.AffineExecution.HandoffSpec.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.HandoffSpec.shape

/-- info: 'Petri.AffineExecution.HandoffSpec.content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.HandoffSpec.content

/-- info: 'Petri.AffineExecution.HandoffSpec.refusal_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.HandoffSpec.refusal_frame

/-- info: 'Petri.AffineExecution.execute_then_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.execute_then_spec

/-- info: 'Petri.AffineExecution.ContentValid.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.ContentValid.interval

/-- info: 'Petri.AffineExecution.Contact.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.Contact.value

/-- info: 'Petri.AffineExecution.segment_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.segment_sound

/-- info: 'Petri.AffineExecution.contact_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.contact_duration

/-- info: 'Petri.AffineExecution.execute_then_contact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.execute_then_contact_spec

/-- info: 'Petri.AffineExecution.accepted_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineExecution.accepted_commit
