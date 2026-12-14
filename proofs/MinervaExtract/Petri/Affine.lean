import Petri.Funs
import MinervaOrder.PetriHybridAffine

/-! Exact bounded rationals at the generated affine delay boundary. -/

namespace Petri.Affine

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva.metis.petri.affine

theorem gcd_spec (left right : Std.U128) :
    ∃ value, rational.gcd left right = ok value ∧
      value.val = Nat.gcd left.val right.val := by
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun pair : Std.U128 × Std.U128 => pair.2.val)
    (inv := fun pair => Nat.gcd pair.1.val pair.2.val = Nat.gcd left.val right.val)
  · rintro ⟨a, b⟩ invariant
    unfold rational.gcd_loop.body
    by_cases zero : b = 0#u128
    · subst b
      simpa using invariant
    · have positive : 0 < b.val := by scalar_tac
      obtain ⟨next, returned, value⟩ := spec_imp_exists (U128.rem_spec a (by omega : b.val ≠ 0))
      simp only [bne_iff_ne, if_pos zero, returned, bind_tc_ok, spec_ok]
      refine ⟨?_, ?_⟩
      · rw [value, Nat.gcd_comm b.val, ← Nat.gcd_rec]
        simpa only [Nat.gcd_comm] using invariant
      · simpa only [value] using Nat.mod_lt a.val positive
  · rfl

theorem narrow_spec (value : Std.U128) :
    ∃ result, rational.narrow value = ok result ∧
      match result with
      | none => U64.max < value.val
      | some small => small.val = value.val := by
  unfold rational.narrow
  simp only [lift, bind_tc_ok]
  by_cases fits : value.val ≤ U64.max
  · have bound : ¬value > UScalar.cast .U128 core.num.U64.MAX := by
      simpa [U64.max, U64.rMax, U64.numBits] using (not_lt.mpr fits)
    refine ⟨some (UScalar.cast .U64 value), by simp [bound], ?_⟩
    simp only [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  · have bound : value > UScalar.cast .U128 core.num.U64.MAX := by
      simpa [U64.max, U64.rMax, U64.numBits] using (not_le.mp fits)
    exact ⟨none, by simp [bound], not_le.mp fits⟩

structure Reduced (numerator denominator : ℕ) (value : rational.Fraction) : Prop where
  numerator_eq : value.numerator.val = numerator / Nat.gcd numerator denominator
  denominator_eq : value.denominator.val = denominator / Nat.gcd numerator denominator

theorem fraction_new_spec (numerator denominator : Std.U64) (positive : 0 < denominator.val) :
    ∃ value, rational.Fraction.new numerator denominator = ok value ∧
      Reduced numerator.val denominator.val value := by
  obtain ⟨common, gcdReturned, commonEq⟩ := gcd_spec
    (core.convert.num.FromU128U64.from numerator) (core.convert.num.FromU128U64.from denominator)
  simp only [core.convert.num.FromU128U64.from_val_eq] at commonEq
  have commonPositive : 0 < common.val := by
    rw [commonEq]
    exact Nat.gcd_pos_of_pos_right _ positive
  have commonBound : common.val ≤ U64.max := by
    rw [commonEq]
    have := Nat.gcd_le_right numerator.val positive
    have := denominator.hBounds
    scalar_tac
  obtain ⟨small, narrowReturned, smallSpec⟩ := narrow_spec common
  cases small with
  | none => omega
  | some small =>
    obtain ⟨n, nReturned, nEq⟩ := UScalar.div_spec numerator (by omega : small.val ≠ 0)
    obtain ⟨d, dReturned, dEq⟩ := UScalar.div_spec denominator (by omega : small.val ≠ 0)
    refine ⟨⟨n, d⟩, ?_, ?_⟩
    · simp [rational.Fraction.new, rational.Positive.get, lift, gcdReturned, narrowReturned,
        nReturned, dReturned]
    · constructor <;> simp_all

theorem fraction_wide_spec (numerator denominator : Std.U128) (positive : 0 < denominator.val) :
    ∃ result, rational.Fraction.from_wide numerator denominator = ok result ∧
      match result with
      | none => U64.max < numerator.val / Nat.gcd numerator.val denominator.val ∨
          U64.max < denominator.val / Nat.gcd numerator.val denominator.val
      | some value => Reduced numerator.val denominator.val value := by
  obtain ⟨common, gcdReturned, commonEq⟩ := gcd_spec numerator denominator
  have commonPositive : 0 < common.val := by
    rw [commonEq]
    exact Nat.gcd_pos_of_pos_right _ positive
  obtain ⟨n, nReturned, nEq⟩ := UScalar.div_spec numerator (by omega : common.val ≠ 0)
  obtain ⟨d, dReturned, dEq⟩ := UScalar.div_spec denominator (by omega : common.val ≠ 0)
  obtain ⟨smallN, smallNReturned, smallNSpec⟩ := narrow_spec n
  have nonzero : denominator ≠ 0#u128 := by scalar_tac
  cases smallN with
  | none =>
    refine ⟨none, ?_, Or.inl ?_⟩
    · simp [rational.Fraction.from_wide, nonzero, gcdReturned, nReturned, smallNReturned]
    · simpa [nEq, commonEq] using smallNSpec
  | some smallN =>
    obtain ⟨smallD, smallDReturned, smallDSpec⟩ := narrow_spec d
    cases smallD with
    | none =>
      refine ⟨none, ?_, Or.inr ?_⟩
      · simp [rational.Fraction.from_wide, nonzero, gcdReturned, nReturned, smallNReturned,
          dReturned, smallDReturned]
      · simpa [dEq, commonEq] using smallDSpec
    | some smallD =>
      refine ⟨some ⟨smallN, smallD⟩, ?_, ?_⟩
      · simp [rational.Fraction.from_wide, nonzero, gcdReturned, nReturned, smallNReturned,
          dReturned, smallDReturned]
      · constructor <;> simp_all

theorem Reduced.positive {n d : ℕ} {value : rational.Fraction}
    (reduced : Reduced n d value) (positive : 0 < d) : 0 < value.denominator.val := by
  rw [reduced.denominator_eq]
  exact Nat.div_gcd_pos_of_pos_right _ positive

theorem Reduced.coprime {n d : ℕ} {value : rational.Fraction}
    (reduced : Reduced n d value) (positive : 0 < d) :
    Nat.Coprime value.numerator.val value.denominator.val := by
  rw [reduced.numerator_eq, reduced.denominator_eq]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ positive)

def fractionValue (value : rational.Fraction) : ℚ :=
  value.numerator.val / value.denominator.val

theorem Reduced.value_eq {n d : ℕ} {value : rational.Fraction}
    (reduced : Reduced n d value) (positive : 0 < d) :
    fractionValue value = (n : ℚ) / d := by
  have denominatorPositive := reduced.positive positive
  have numeratorEq : value.numerator.val * Nat.gcd n d = n := by
    rw [reduced.numerator_eq]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have denominatorEq : value.denominator.val * Nat.gcd n d = d := by
    rw [reduced.denominator_eq]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  unfold fractionValue
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast (show value.numerator.val * d = n * value.denominator.val by
    calc
      _ = value.numerator.val * (value.denominator.val * Nat.gcd n d) :=
        congrArg (value.numerator.val * ·) denominatorEq.symm
      _ = (value.numerator.val * Nat.gcd n d) * value.denominator.val := by ring
      _ = _ := congrArg (· * value.denominator.val) numeratorEq)

def ContentResult (n d : ℕ) : core.result.Result AffineContent AffineContentError → Prop
  | .Err .Denominator => d = 0
  | .Err .OutsideDomain => 0 < d ∧ d < n
  | .Ok content => 0 < d ∧ n ≤ d ∧ Reduced n d content.fraction

theorem content_spec (n d : Std.U64) :
    ∃ result, AffineContent.new n d = ok result ∧ ContentResult n.val d.val result := by
  by_cases zero : d = 0#u64
  · subst d
    exact ⟨.Err .Denominator, by simp [AffineContent.new, rational.Positive.new], rfl⟩
  · have positive : 0 < d.val := by scalar_tac
    by_cases outside : n.val > d.val
    · exact ⟨.Err .OutsideDomain, by simp [AffineContent.new, rational.Positive.new,
        rational.Positive.get, zero, outside], positive, outside⟩
    · obtain ⟨value, returned, reduced⟩ := fraction_new_spec n d positive
      exact ⟨.Ok ⟨value⟩, by simp [AffineContent.new, rational.Positive.new,
        rational.Positive.get, zero, outside, returned], positive, by scalar_tac, reduced⟩

def DurationResult (n d : ℕ) : core.result.Result AffineDuration AffineDurationError → Prop
  | .Err .Denominator => d = 0
  | .Err .Zero => 0 < d ∧ n = 0
  | .Ok duration => 0 < d ∧ 0 < n ∧ Reduced n d ⟨duration.numerator, duration.denominator⟩

theorem duration_spec (n d : Std.U64) :
    ∃ result, AffineDuration.new n d = ok result ∧ DurationResult n.val d.val result := by
  by_cases zero : d = 0#u64
  · subst d
    exact ⟨.Err .Denominator, by simp [AffineDuration.new, rational.Positive.new], rfl⟩
  · have positive : 0 < d.val := by scalar_tac
    by_cases nzero : n = 0#u64
    · subst n
      exact ⟨.Err .Zero, by simp [AffineDuration.new, rational.Positive.new, zero], positive, rfl⟩
    · obtain ⟨value, returned, reduced⟩ := fraction_new_spec n d positive
      exact ⟨.Ok ⟨value.numerator, value.denominator⟩,
        by simp [AffineDuration.new, rational.Positive.new, rational.Positive.reduce,
          rational.Positive.get, zero, nzero, returned], positive, by scalar_tac, reduced⟩

def endpointNumerator (content : AffineContent) (duration : AffineDuration) : ℕ :=
  content.fraction.numerator.val * duration.denominator.val +
    duration.numerator.val * content.fraction.denominator.val

def endpointDenominator (content : AffineContent) (duration : AffineDuration) : ℕ :=
  content.fraction.denominator.val * duration.denominator.val

def SegmentResult (content : AffineContent) (duration : AffineDuration) :
    core.result.Result AffineSegment AffineDelayError → Prop
  | .Err .OutsideDomain => endpointDenominator content duration < endpointNumerator content duration
  | .Err .Representation =>
      endpointNumerator content duration ≤ endpointDenominator content duration ∧
      (U64.max < endpointNumerator content duration /
          Nat.gcd (endpointNumerator content duration) (endpointDenominator content duration) ∨
       U64.max < endpointDenominator content duration /
          Nat.gcd (endpointNumerator content duration) (endpointDenominator content duration))
  | .Ok segment => segment.source = content ∧ segment.duration = duration ∧
      endpointNumerator content duration ≤ endpointDenominator content duration ∧
      Reduced (endpointNumerator content duration) (endpointDenominator content duration)
        segment.target.fraction

private def wide (value : Std.U64) : Std.U128 := core.convert.num.FromU128U64.from value

private theorem wide_val (value : Std.U64) : (wide value).val = value.val := by simp [wide]

private theorem product_fits (a b : Std.U64) : a.val * b.val ≤ U128.max := by
  have ha := a.hBounds
  have hb := b.hBounds
  norm_num [UScalarTy.numBits, U128.max, U128.numBits] at *
  nlinarith

theorem advance_spec (content : AffineContent) (duration : AffineDuration)
    (contentPositive : 0 < content.fraction.denominator.val)
    (contentBound : content.fraction.numerator.val ≤ content.fraction.denominator.val)
    (durationPositive : 0 < duration.denominator.val) :
    ∃ result, AffineContent.advance content duration = ok result ∧ SegmentResult content duration result := by
  let n := content.fraction.numerator
  let d := content.fraction.denominator
  let p := duration.numerator
  let q := duration.denominator
  obtain ⟨added, addedReturned, addedEq⟩ := spec_imp_exists
    (U128.mul_spec (x := wide p) (y := wide d) (by simpa [wide_val] using product_fits p d))
  obtain ⟨roomBase, baseReturned, baseEq, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := d) (y := n) contentBound)
  obtain ⟨room, roomReturned, roomEq⟩ := spec_imp_exists
    (U128.mul_spec (x := wide roomBase) (y := wide q) (by simpa [wide_val] using product_fits roomBase q))
  simp only [wide_val] at addedEq roomEq
  have splitProduct : n.val * q.val + room.val = d.val * q.val := by
    rw [roomEq, baseEq, ← Nat.add_mul, Nat.add_sub_of_le contentBound]
  have stepEq : AffineContent.advance content duration =
      (do
        if added > room then ok (.Err .OutsideDomain)
        else
          let initialTerm ← wide n * wide q
          let numerator ← initialTerm + added
          let denominator ← wide d * wide q
          let target ← rational.Fraction.from_wide numerator denominator
          match target with
          | none => ok (.Err .Representation)
          | some value => ok (.Ok ⟨content, duration, ⟨value⟩⟩)) := by
    simp only [wide, n, d, p, q] at addedReturned baseReturned roomReturned
    simp [AffineContent.advance, AffineContent.denominator, AffineContent.numerator,
      AffineDuration.impl.denominator, AffineDuration.impl.numerator, rational.Positive.get,
      lift, wide, n, d, q, addedReturned, baseReturned, roomReturned]
    rfl
  rw [stepEq]
  by_cases outside : added.val > room.val
  · refine ⟨.Err .OutsideDomain, by simp [outside], ?_⟩
    change d.val * q.val < n.val * q.val + p.val * d.val
    omega
  · have admitted : endpointNumerator content duration ≤ endpointDenominator content duration := by
      change n.val * q.val + p.val * d.val ≤ d.val * q.val
      omega
    obtain ⟨initialTerm, initialTermReturned, initialTermEq⟩ := spec_imp_exists
      (U128.mul_spec (x := wide n) (y := wide q) (by simpa [wide_val] using product_fits n q))
    simp only [wide_val] at initialTermEq
    have sumBound : initialTerm.val + added.val ≤ U128.max := by
      calc
        _ = endpointNumerator content duration := by dsimp [endpointNumerator, n, p, d, q] at *; omega
        _ ≤ endpointDenominator content duration := admitted
        _ ≤ _ := product_fits d q
    obtain ⟨numerator, numeratorReturned, numeratorEq⟩ := spec_imp_exists
      (U128.add_spec (x := initialTerm) (y := added) sumBound)
    obtain ⟨denominator, denominatorReturned, denominatorEq⟩ := spec_imp_exists
      (U128.mul_spec (x := wide d) (y := wide q) (by simpa [wide_val] using product_fits d q))
    have numeratorValue : numerator.val = endpointNumerator content duration := by
      change numerator.val = n.val * q.val + p.val * d.val
      omega
    have denominatorValue : denominator.val = endpointDenominator content duration := by
      change denominator.val = d.val * q.val
      simpa only [wide_val] using denominatorEq
    have denominatorPositive : 0 < denominator.val := by
      rw [denominatorValue]
      exact Nat.mul_pos contentPositive durationPositive
    obtain ⟨target, targetReturned, targetSpec⟩ := fraction_wide_spec numerator denominator denominatorPositive
    cases target with
    | none =>
      refine ⟨.Err .Representation, ?_, admitted, ?_⟩
      · simp [outside, initialTermReturned, numeratorReturned, denominatorReturned, targetReturned]
      · simpa only [numeratorValue, denominatorValue] using targetSpec
    | some value =>
      refine ⟨.Ok ⟨content, duration, ⟨value⟩⟩, ?_, rfl, rfl, admitted, ?_⟩
      · simp [outside, initialTermReturned, numeratorReturned, denominatorReturned, targetReturned]
      · simpa only [numeratorValue, denominatorValue] using targetSpec

def CheckResult (n d p q : ℕ) : core.result.Result AffineSegment AffineCheckError → Prop
  | .Err (.Content error) => ContentResult n d (.Err error)
  | .Err (.Duration error) => 0 < d ∧ n ≤ d ∧ DurationResult p q (.Err error)
  | .Err (.Delay error) => ∃ content duration, ContentResult n d (.Ok content) ∧
      DurationResult p q (.Ok duration) ∧ SegmentResult content duration (.Err error)
  | .Ok segment => ContentResult n d (.Ok segment.source) ∧
      DurationResult p q (.Ok segment.duration) ∧ SegmentResult segment.source segment.duration (.Ok segment)

theorem check_spec (n d p q : Std.U64) :
    ∃ result, AffineSegment.check n d p q = ok result ∧ CheckResult n.val d.val p.val q.val result := by
  obtain ⟨content, contentReturned, contentSpec⟩ := content_spec n d
  cases content with
  | Err error =>
    exact ⟨.Err (.Content error), by simp [AffineSegment.check, contentReturned], contentSpec⟩
  | Ok content =>
    obtain ⟨duration, durationReturned, durationSpec⟩ := duration_spec p q
    cases duration with
    | Err error =>
      exact ⟨.Err (.Duration error), by simp [AffineSegment.check, contentReturned, durationReturned],
        contentSpec.1, contentSpec.2.1, durationSpec⟩
    | Ok duration =>
      have bound : content.fraction.numerator.val ≤ content.fraction.denominator.val := by
        rw [contentSpec.2.2.numerator_eq, contentSpec.2.2.denominator_eq]
        exact Nat.div_le_div_right contentSpec.2.1
      obtain ⟨result, returned, specification⟩ := advance_spec content duration
        (contentSpec.2.2.positive contentSpec.1) bound (durationSpec.2.2.positive durationSpec.1)
      cases result with
      | Err error =>
        exact ⟨.Err (.Delay error), by simp [AffineSegment.check, contentReturned, durationReturned, returned],
          content, duration, contentSpec, durationSpec, specification⟩
      | Ok segment =>
        obtain ⟨sourceEq, durationEq, admitted, reduced⟩ := specification
        exact ⟨.Ok segment, by simp [AffineSegment.check, contentReturned, durationReturned, returned],
          by simpa [sourceEq] using contentSpec, by simpa [durationEq] using durationSpec,
          rfl, rfl, by simpa [sourceEq, durationEq] using admitted,
          by simpa [sourceEq, durationEq] using reduced⟩

def durationValue (duration : AffineDuration) : ℚ :=
  fractionValue ⟨duration.numerator, duration.denominator⟩

theorem endpoint_value (content : AffineContent) (duration : AffineDuration)
    (contentPositive : 0 < content.fraction.denominator.val)
    (durationPositive : 0 < duration.denominator.val) :
    (endpointNumerator content duration : ℚ) / endpointDenominator content duration =
      fractionValue content.fraction + durationValue duration := by
  have hd : (content.fraction.denominator.val : ℚ) ≠ 0 := by positivity
  have hq : (duration.denominator.val : ℚ) ≠ 0 := by positivity
  simp only [endpointNumerator, endpointDenominator, fractionValue, durationValue,
    Nat.cast_add, Nat.cast_mul]
  field_simp

theorem check_sound (n d p q : Std.U64) (segment : AffineSegment)
    (returned : AffineSegment.check n d p q = ok (.Ok segment)) :
    fractionValue segment.source.fraction = (n.val : ℚ) / d.val ∧
    durationValue segment.duration = (p.val : ℚ) / q.val ∧
    ∃ time : MinervaOrder.PetriNet.Hybrid.PositiveDuration,
      (time.val : ℝ) = (durationValue segment.duration : ℝ) ∧
      ∀ marking, MinervaOrder.PetriNet.Hybrid.Affine.model.Segment marking time.val
        (fractionValue segment.source.fraction : ℝ) (fractionValue segment.target.fraction : ℝ) := by
  obtain ⟨result, resultReturned, specification⟩ := check_spec n d p q
  rw [returned] at resultReturned
  cases resultReturned
  obtain ⟨⟨hd, hn, source⟩, ⟨hq, hp, duration⟩, _, _, admitted, target⟩ := specification
  have sourcePositive := source.positive hd
  have durationDenPositive := duration.positive hq
  have durationNumPositive : 0 < segment.duration.numerator.val := by
    rw [duration.numerator_eq]
    exact Nat.div_gcd_pos_of_pos_left _ hp
  have timePositive : 0 < durationValue segment.duration := by
    exact div_pos (by exact_mod_cast durationNumPositive) (by exact_mod_cast durationDenPositive)
  have denominatorPositive : 0 < endpointDenominator segment.source segment.duration :=
    Nat.mul_pos sourcePositive durationDenPositive
  have endpoint := target.value_eq denominatorPositive
  rw [endpoint_value segment.source segment.duration sourcePositive durationDenPositive] at endpoint
  have lower : 0 ≤ fractionValue segment.source.fraction := by
    unfold fractionValue
    positivity
  have upper : fractionValue segment.source.fraction + durationValue segment.duration ≤ 1 := by
    rw [← endpoint_value segment.source segment.duration sourcePositive durationDenPositive]
    apply (div_le_one (by exact_mod_cast denominatorPositive)).mpr
    exact_mod_cast admitted
  let time : MinervaOrder.PetriNet.Hybrid.PositiveDuration :=
    ⟨⟨(durationValue segment.duration : ℝ), by exact_mod_cast timePositive.le⟩,
      by change 0 < (durationValue segment.duration : ℝ); exact_mod_cast timePositive⟩
  refine ⟨source.value_eq hd, duration.value_eq hq, time, rfl, ?_⟩
  intro marking
  apply (MinervaOrder.PetriNet.Hybrid.Affine.segment_iff _ _ _ _).mpr
  change (fractionValue segment.target.fraction : ℝ) =
      (fractionValue segment.source.fraction : ℝ) + (durationValue segment.duration : ℝ) ∧
    0 ≤ (fractionValue segment.source.fraction : ℝ) ∧
    (fractionValue segment.source.fraction : ℝ) + (durationValue segment.duration : ℝ) ≤ 1
  exact ⟨by exact_mod_cast endpoint, by exact_mod_cast lower, by exact_mod_cast upper⟩

theorem check_canonical (n d p q : Std.U64) (segment : AffineSegment)
    (returned : AffineSegment.check n d p q = ok (.Ok segment)) :
    Nat.Coprime segment.source.fraction.numerator.val segment.source.fraction.denominator.val ∧
    Nat.Coprime segment.duration.numerator.val segment.duration.denominator.val ∧
    Nat.Coprime segment.target.fraction.numerator.val segment.target.fraction.denominator.val := by
  obtain ⟨result, resultReturned, specification⟩ := check_spec n d p q
  rw [returned] at resultReturned
  cases resultReturned
  obtain ⟨⟨hd, _, source⟩, ⟨hq, _, duration⟩, _, _, _, target⟩ := specification
  exact ⟨source.coprime hd, duration.coprime hq,
    target.coprime (Nat.mul_pos (source.positive hd) (duration.positive hq))⟩

end Petri.Affine

/-- info: 'Petri.Affine.gcd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.gcd_spec

/-- info: 'Petri.Affine.narrow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.narrow_spec

/-- info: 'Petri.Affine.fraction_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.fraction_new_spec

/-- info: 'Petri.Affine.fraction_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.fraction_wide_spec

/-- info: 'Petri.Affine.Reduced.positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.Reduced.positive

/-- info: 'Petri.Affine.Reduced.coprime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.Reduced.coprime

/-- info: 'Petri.Affine.Reduced.value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.Reduced.value_eq

/-- info: 'Petri.Affine.content_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.content_spec

/-- info: 'Petri.Affine.duration_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.duration_spec

/-- info: 'Petri.Affine.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.advance_spec

/-- info: 'Petri.Affine.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.check_spec

/-- info: 'Petri.Affine.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.check_sound

/-- info: 'Petri.Affine.check_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.check_canonical

/-- info: 'Petri.Affine.endpoint_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Affine.endpoint_value
