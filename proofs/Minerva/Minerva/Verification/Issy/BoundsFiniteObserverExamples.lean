import Minerva.Verification.Issy.BoundsFiniteObserver

/-! Actual evaluator returns and counterexamples to incomplete selected coverage. -/

namespace Minerva.Verification.Issy.BoundsFiniteObserverExamples

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed BoundsFiniteObserver
open MinervaOrder.Intuitionistic

private def absent : Borrowed Bounds Unit := ⟨⟨⟨0#u32, 0#u32⟩⟩, ()⟩
private def present : Borrowed Bounds Unit := ⟨⟨⟨0#u32, 1#u32⟩⟩, ()⟩
private def invalid : Borrowed Bounds Unit := ⟨⟨⟨5#u32, 2#u32⟩⟩, ()⟩

private def atomNodes : Slice intuit.formula.Node := ⟨[.Atom 0#usize], by scalar_tac⟩
private def scratch : Slice Bool := ⟨[false, false, true], by scalar_tac⟩
private def limits : intuit.error.Limits := ⟨2#usize, 1#usize, 3#usize, 8#usize, 32#usize⟩

private theorem atom_valid : Intuit.Formula.Valid 1 atomNodes := by
  intro ⟨i, hi⟩
  change i < 1 at hi
  have zero : i = 0 := by omega
  subst i
  change (0 : Nat) < 1
  decide

private theorem atom_query (bit : Bool) :
    intuit.query.Model.query observerModel ⟨1#usize, atomNodes⟩
      (if bit then 1#usize else 0#usize) = .ok (.Ok (queryFor atomNodes bit 2#usize)) := by
  apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
  · cases bit <;> decide
  · change (2 : Nat) ≤ core.num.Usize.MAX.val
    scalar_tac

private abbrev atom_checked (bit : Bool) :=
  query_checked atomNodes bit 2#usize atom_valid (by decide) (atom_query bit)

private theorem atom_root (bit : Bool) :
    Intuit.Evaluation.rootFormula (atom_checked bit).subject =
      (Formula.atom (⟨0, by decide⟩ : Fin 1)) := rfl

private theorem atom_work (bit : Bool) :
    Intuit.Evaluation.work (queryFor atomNodes bit 2#usize) observerModel_valid (atom_checked bit) =
      if bit then 3 else 5 := by
  cases bit <;> rfl

private theorem atom_ready (bit : Bool) :
    Intuit.Evaluation.Ready (queryFor atomNodes bit 2#usize) observerModel_valid (atom_checked bit)
      scratch limits := by
  refine ⟨?_, ?_⟩
  · constructor <;> simp [queryFor, observerModel, observerFrame, atomNodes, scratch, limits]
  rw [atom_work]
  cases bit <;> decide

private theorem negation_absent (owner : Borrowed Bounds Unit) (index : U32) :
    ¬ (selectedModel index).Forces ⟨owner⟩ (Formula.atom (⟨0, by decide⟩ : Fin 1)).neg := by
  intro negation
  let returned := BoundsObservation.complete owner 0#u32 4294967295#u32 true
  have actual : expand_observe owner 0#u32 4294967295#u32 true = .ok returned := by
    simpa [returned, BoundsObservation.complete, BoundsObservation.renewal,
      BoundsObservation.outcome, BoundsObservation.next, BoundsObservation.snapshot]
      using full_range_return owner
  have future := MinervaOrder.Spine.LTS.Reach.single
    (BoundsExpansionIntuit.step_of_return owner _ _ _ returned actual)
  exact negation ⟨returned.2.1⟩ future (full_range_member owner index)

private theorem atom_evaluation (owner : Borrowed Bounds Unit) (bit : Bool)
    (read : Bounds.contains_index owner.resource 1#u32 = .ok bit) :
    ∃ judgement updated,
      intuit.evaluate.Query.evaluate (queryFor atomNodes bit 2#usize) scratch limits =
        .ok (.Ok judgement, updated) ∧
      judgement.query = queryFor atomNodes bit 2#usize ∧
      judgement.work.val = (if bit then 3 else 5) ∧
      Intuit.Preserves scratch updated 0 2 ∧
      judgement.truth = (if bit then .Forced else .Neither) := by
  obtain ⟨⟨result, updated⟩, actual, outcome, classified⟩ := evaluate_selected owner owner
    owner.resource (BoundsObservation.restore owner) 1#u32 bit
    (BoundsObservation.observe_exact owner) read atomNodes 2#usize atom_valid (by decide)
    (atom_query bit) scratch limits
  cases result with
  | Err error => exact False.elim (outcome.2 (atom_ready bit))
  | Ok judgement =>
    have typed := classified judgement rfl
    rw [atom_root] at typed
    have success := outcome.2.2.2
    refine ⟨judgement, updated, actual, success.1, ?_, outcome.1, ?_⟩
    · exact success.2.1.trans (atom_work bit)
    · cases bit with
      | false =>
        have absent_member : ¬BoundsExpansion.Member owner.resource 1#u32 := by
          intro member
          have one := (membershipWorld_one_iff 1#u32 ⟨owner⟩).mpr member
          have zero := (readback_selected owner owner owner.resource (BoundsObservation.restore owner)
            1#u32 false (BoundsObservation.observe_exact owner) read).2.2.2.2
          have impossible : (1 : Nat) = 0 := one.symm.trans zero
          contradiction
        cases truth : judgement.truth with
        | Forced =>
          have forced : (selectedModel 1#u32).Forces ⟨owner⟩ (.atom ⟨0, by decide⟩) := by
            simpa only [truth, Intuit.ForcesTruth] using typed
          have original : BoundsExpansionIntuit.model.Forces ⟨owner⟩ (.atom 1#u32) := forced
          exact False.elim (absent_member ((BoundsExpansionIntuit.atom_iff owner 1#u32).mp original))
        | Neither => rfl
        | NegationForced => exact False.elim (negation_absent owner 1#u32 (by
            simpa only [truth, Intuit.ForcesTruth] using typed))
      | true =>
        have member : BoundsExpansion.Member owner.resource 1#u32 := by
          apply (membershipWorld_one_iff 1#u32 ⟨owner⟩).mp
          exact (readback_selected owner owner owner.resource (BoundsObservation.restore owner)
            1#u32 true (BoundsObservation.observe_exact owner) read).2.2.2.2
        cases truth : judgement.truth with
        | Forced => rfl
        | Neither =>
          have neither : Intuit.ForcesTruth (selectedModel 1#u32) ⟨owner⟩
              (Formula.atom (⟨0, by decide⟩ : Fin 1)) .Neither := by
            simpa only [truth] using typed
          exact False.elim (neither.1 member)
        | NegationForced => exact False.elim (negation_absent owner 1#u32 (by
            simpa only [truth, Intuit.ForcesTruth] using typed))

theorem absent_evaluates_neither :
    ∃ judgement updated,
      intuit.evaluate.Query.evaluate (queryFor atomNodes false 2#usize) scratch limits =
        .ok (.Ok judgement, updated) ∧
      judgement.query = queryFor atomNodes false 2#usize ∧ judgement.work.val = 5 ∧
      Intuit.Preserves scratch updated 0 2 ∧ judgement.truth = .Neither := by
  apply atom_evaluation absent false
  rw [contains_index_exact]
  rfl

theorem present_evaluates_forced :
    ∃ judgement updated,
      intuit.evaluate.Query.evaluate (queryFor atomNodes true 2#usize) scratch limits =
        .ok (.Ok judgement, updated) ∧
      judgement.query = queryFor atomNodes true 2#usize ∧ judgement.work.val = 3 ∧
      Intuit.Preserves scratch updated 0 2 ∧ judgement.truth = .Forced := by
  apply atom_evaluation present true
  rw [contains_index_exact]
  rfl

theorem actual_full_range_changes_world :
    let returned := BoundsObservation.complete absent 0#u32 4294967295#u32 true
    expand_observe absent 0#u32 4294967295#u32 true = .ok returned ∧
      (membershipMap 1#u32 ⟨absent⟩).index.val = 0 ∧
      (membershipMap 1#u32 ⟨returned.2.1⟩).index.val = 1 ∧
      returned.1.before ≠ returned.1.after ∧
      returned.2.2 returned.2.1 = returned.2.1 := by
  intro returned
  refine ⟨?_, (membershipWorld_zero_iff 1#u32 ⟨absent⟩).mpr
    (by unfold BoundsExpansion.Member absent; decide),
    (membershipWorld_one_iff 1#u32 ⟨returned.2.1⟩).mpr (full_range_member absent 1#u32), ?_, rfl⟩
  · simpa [returned, BoundsObservation.complete, BoundsObservation.renewal,
      BoundsObservation.outcome, BoundsObservation.next, BoundsObservation.snapshot]
      using full_range_return absent
  · intro equal
    have impossible : (0 : Nat) = 4294967295 :=
      congrArg (fun snapshot : BoundsSnapshot => snapshot.upper.val) equal
    contradiction

theorem policy_and_shrink_refusal_keep_complete_return :
    let refused : BoundsObservation.Returned Unit :=
      (⟨⟨0#u32, 1#u32⟩, .Err ⟨0#u32⟩, ⟨0#u32, 1#u32⟩⟩,
        present, BoundsObservation.restore present)
    expand_observe present 0#u32 2#u32 false = .ok refused ∧
      expand_observe present 1#u32 1#u32 true = .ok refused ∧
      Bounds.contains_index refused.2.1.resource 1#u32 = .ok true ∧
      refused.2.2 refused.2.1 = refused.2.1 :=
  ⟨BoundsExpansion.policy_refusal_exact present _ _,
    BoundsExpansion.nonexpansion_refusal_exact present _ _ _ (by decide), rfl, rfl⟩

theorem invalid_refusal_then_full_range_repair :
    let refused : BoundsObservation.Returned Unit :=
      (⟨⟨5#u32, 2#u32⟩, .Err ⟨5#u32⟩, ⟨5#u32, 2#u32⟩⟩,
        invalid, BoundsObservation.restore invalid)
    expand_observe invalid 4#u32 3#u32 true = .ok refused ∧
      ¬BoundsObservation.Valid refused.2.1.resource ∧
      expand_observe refused.2.1 0#u32 4294967295#u32 true = .ok
        (BoundsObservation.complete refused.2.1 0#u32 4294967295#u32 true) ∧
      (membershipMap 1#u32 ⟨(BoundsObservation.complete refused.2.1
        0#u32 4294967295#u32 true).2.1⟩).index.val = 1 := by
  intro refused
  refine ⟨?_, by unfold BoundsObservation.Valid; decide, ?_, ?_⟩
  · rw [BoundsExpansion.caller_exact]
    rfl
  · simpa [BoundsObservation.complete, BoundsObservation.renewal, BoundsObservation.outcome,
      BoundsObservation.next, BoundsObservation.snapshot] using full_range_return refused.2.1
  · exact (membershipWorld_one_iff _ _).mpr (full_range_member refused.2.1 1#u32)

theorem stale_and_wrong_bits_rejected :
    Bounds.contains_index absent.resource 1#u32 ≠ .ok true ∧
      Bounds.contains_index present.resource 1#u32 ≠ .ok false ∧
      Bounds.contains_index (BoundsObservation.complete absent 0#u32 4294967295#u32 true).2.1.resource
        1#u32 ≠ .ok false := by
  constructor
  · rw [contains_index_exact]
    intro equal
    cases equal
  constructor <;> rw [contains_index_exact] <;> intro equal <;> cases equal

/-- A monotone map with singleton image does not cover the observer's true future. -/
theorem singleton_image_fails_back :
    ¬ MinervaOrder.ResidualReindexing.UpLift
      (OrderHom.const World (⟨⟨0, by decide⟩⟩ :
        MinervaOrder.Intuitionistic.Finite.World finiteFrame)) := by
  intro lifts
  have edge : (⟨⟨0, by decide⟩⟩ : MinervaOrder.Intuitionistic.Finite.World finiteFrame) ≤
      ⟨⟨1, by decide⟩⟩ := (finite_le_iff _ _).mpr (Or.inl rfl)
  obtain ⟨target, _, equal⟩ := lifts (p := (⟨absent⟩ : World)) edge
  have impossible : (0 : Nat) = 1 := congrArg (fun world => world.index.val) equal
  contradiction

theorem scratch_refusal_is_not_an_answer :
    ∃ error, intuit.evaluate.Query.evaluate (queryFor atomNodes false 2#usize)
      (⟨[true], by scalar_tac⟩ : Slice Bool) limits = .ok (.Err error, ⟨[true], by scalar_tac⟩) := by
  apply Intuit.Evaluation.preflight_refuse
  intro capacity
  have impossible : (2 : Nat) ≤ 1 := capacity.storage
  omega

theorem work_refusal_is_not_an_answer :
    let short : intuit.error.Limits := ⟨2#usize, 1#usize, 3#usize, 8#usize, 4#usize⟩
    (∃ error updated, intuit.evaluate.Query.evaluate (queryFor atomNodes false 2#usize)
      scratch short = .ok (.Err error, updated)) ∧
      ¬∃ judgement updated, intuit.evaluate.Query.evaluate (queryFor atomNodes false 2#usize)
        scratch short = .ok (.Ok judgement, updated) := by
  intro short
  have not_ready : ¬Intuit.Evaluation.Ready (queryFor atomNodes false 2#usize)
      observerModel_valid (atom_checked false) scratch short := by
    intro ready
    have sufficient := ready.2
    rw [atom_work] at sufficient
    change (5 : Nat) ≤ 4 at sufficient
    omega
  constructor
  · obtain ⟨⟨result, updated⟩, actual, outcome⟩ := Intuit.Evaluation.evaluate
      (queryFor atomNodes false 2#usize) observerModel_valid (atom_checked false) scratch short
    cases result with
    | Err error => exact ⟨error, updated, actual⟩
    | Ok judgement => exact False.elim (not_ready outcome.2.1)
  · exact fun accepted => not_ready ((Intuit.Evaluation.accepts_iff _ observerModel_valid
      (atom_checked false) scratch short).mp accepted)

theorem cell_boundary_refusal_is_not_an_answer :
    let short : intuit.error.Limits := ⟨2#usize, 1#usize, 3#usize, 3#usize, 32#usize⟩
    intuit.evaluate.Query.evaluate (queryFor atomNodes false 2#usize) scratch short =
      .ok (.Err (.Budget .Cells), scratch) ∧
      ¬∃ judgement updated, intuit.evaluate.Query.evaluate (queryFor atomNodes false 2#usize)
        scratch short = .ok (.Ok judgement, updated) := by
  intro short
  have actual : intuit.evaluate.Query.evaluate (queryFor atomNodes false 2#usize) scratch short =
      .ok (.Err (.Budget .Cells), scratch) := rfl
  refine ⟨actual, ?_⟩
  rw [actual]
  rintro ⟨judgement, updated, impossible⟩
  cases impossible

theorem pointwise_absence_and_double_negation :
    ¬ BoundsExpansion.Member absent.resource 1#u32 ∧
      ¬ (selectedModel 1#u32).Forces ⟨absent⟩ (Formula.atom (⟨0, by decide⟩ : Fin 1)).neg ∧
      (selectedModel 1#u32).Forces ⟨absent⟩ (Formula.atom (⟨0, by decide⟩ : Fin 1)).neg.neg := by
  refine ⟨by unfold BoundsExpansion.Member; decide, negation_absent absent 1#u32, ?_⟩
  intro future _ negation
  exact negation_absent future.state 1#u32 negation

private def disconnectedFrame : intuit.frame.Frame :=
  ⟨2#usize, ⟨[true, false, false, true], by scalar_tac⟩⟩

private theorem disconnected_valid : Intuit.Frame.Valid disconnectedFrame := by
  refine ⟨rfl, ?_⟩
  intro source hs
  have sc : source = 0 ∨ source = 1 := by change source < 2 at hs; omega
  constructor
  · rcases sc with rfl | rfl <;> rfl
  · intro via hv target ht
    have vc : via = 0 ∨ via = 1 := by change via < 2 at hv; omega
    have tc : target = 0 ∨ target = 1 := by change target < 2 at ht; omega
    rcases sc with rfl | rfl <;> rcases vc with rfl | rfl <;> rcases tc with rfl | rfl <;>
      simp [Intuit.Frame.TransitiveAt, Intuit.Frame.access, disconnectedFrame]

private abbrev disconnectedSemantic := Intuit.Frame.semantic disconnectedFrame disconnected_valid

theorem missing_future_edge_fails_forth :
    Intuit.Frame.Valid disconnectedFrame ∧
      ¬ Monotone (fun world : World =>
        (⟨(membershipMap 1#u32 world).index⟩ :
          MinervaOrder.Intuitionistic.Finite.World disconnectedSemantic)) := by
  refine ⟨disconnected_valid, ?_⟩
  intro monotone
  let returned := BoundsObservation.complete absent 0#u32 4294967295#u32 true
  have actual : expand_observe absent 0#u32 4294967295#u32 true = .ok returned := by
    simpa [returned, BoundsObservation.complete, BoundsObservation.renewal,
      BoundsObservation.outcome, BoundsObservation.next, BoundsObservation.snapshot]
      using full_range_return absent
  have future := MinervaOrder.Spine.LTS.Reach.single
    (BoundsExpansionIntuit.step_of_return absent _ _ _ returned actual)
  have edge := monotone (a := (⟨absent⟩ : World)) (b := ⟨returned.2.1⟩) future
  change Intuit.Frame.access disconnectedFrame (membershipMap 1#u32 ⟨absent⟩).index.val
    (membershipMap 1#u32 ⟨returned.2.1⟩).index.val = true at edge
  have zero := (membershipWorld_zero_iff 1#u32 ⟨absent⟩).mpr
    (by unfold BoundsExpansion.Member; decide)
  have one := (membershipWorld_one_iff 1#u32 ⟨returned.2.1⟩).mpr (full_range_member absent 1#u32)
  have equal : Intuit.Frame.access disconnectedFrame (membershipMap 1#u32 ⟨absent⟩).index.val
      (membershipMap 1#u32 ⟨returned.2.1⟩).index.val = Intuit.Frame.access disconnectedFrame 0 1 :=
    congrArg₂ (Intuit.Frame.access disconnectedFrame) zero one
  have impossible := equal.symm.trans edge
  cases impossible

private def three : Borrowed Bounds Unit := ⟨⟨⟨3#u32, 3#u32⟩⟩, ()⟩

/-- Two selected membership bits omit interval constraints needed by implication. -/
theorem two_atom_bitmap_does_not_determine_implication :
    Bounds.contains_index absent.resource 1#u32 = .ok false ∧
      Bounds.contains_index absent.resource 2#u32 = .ok false ∧
      Bounds.contains_index three.resource 1#u32 = .ok false ∧
      Bounds.contains_index three.resource 2#u32 = .ok false ∧
      BoundsExpansionIntuit.model.Forces ⟨three⟩ (.imp (.atom 1#u32) (.atom 2#u32)) ∧
      ¬ BoundsExpansionIntuit.model.Forces ⟨absent⟩ (.imp (.atom 1#u32) (.atom 2#u32)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro future path antecedent
    have one := (BoundsExpansionIntuit.atom_iff future.state 1#u32).mp antecedent
    have retained := BoundsExpansionIntuit.member_persistent 3#u32 path
      (show BoundsExpansion.Member three.resource 3#u32 from by unfold BoundsExpansion.Member; decide)
    apply (BoundsExpansionIntuit.atom_iff future.state 2#u32).mpr
    unfold BoundsExpansion.Member at one retained ⊢
    constructor <;> scalar_tac
  · intro implication
    let returned := BoundsObservation.complete absent 0#u32 1#u32 true
    have actual : expand_observe absent 0#u32 1#u32 true = .ok returned := by
      simpa [returned, BoundsExpansion.expansionPolicy, absent] using
        BoundsExpansion.caller_exact absent 0#u32 1#u32 true
    have future := MinervaOrder.Spine.LTS.Reach.single
      (BoundsExpansionIntuit.step_of_return absent _ _ _ returned actual)
    have one := (BoundsExpansionIntuit.atom_iff returned.2.1 1#u32).mpr
      (show BoundsExpansion.Member returned.2.1.resource 1#u32 from by
        unfold BoundsExpansion.Member; decide)
    have two := (BoundsExpansionIntuit.atom_iff returned.2.1 2#u32).mp
      (implication ⟨returned.2.1⟩ future one)
    have absent_two : ¬BoundsExpansion.Member returned.2.1.resource 2#u32 := by
      unfold BoundsExpansion.Member
      decide
    exact absent_two two

private def negNodes : Slice intuit.formula.Node :=
  ⟨[.Atom 0#usize, .Bottom, .Imp 0#usize 1#usize], by scalar_tac⟩

private def negScratch : Slice Bool := ⟨[false, false, false, false, false, false], by scalar_tac⟩

private theorem neg_valid : Intuit.Formula.Valid 1 negNodes := by
  intro ⟨i, hi⟩
  change i < 3 at hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · change (0 : Nat) < 1
    decide
  · trivial
  · change (0 : Nat) < 2 ∧ 1 < 2
    decide

private theorem neg_query : intuit.query.Model.query observerModel ⟨1#usize, negNodes⟩ 0#usize =
    .ok (.Ok (queryFor negNodes false 6#usize)) := by
  apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by change (6 : Nat) ≤ core.num.Usize.MAX.val; scalar_tac⟩

private abbrev neg_checked :=
  query_checked negNodes false 6#usize neg_valid (by decide) neg_query

private theorem neg_root : Intuit.Evaluation.rootFormula neg_checked.subject =
    (Formula.atom (⟨0, by decide⟩ : Fin 1)).neg := rfl

private theorem neg_ready : Intuit.Evaluation.Ready (queryFor negNodes false 6#usize)
    observerModel_valid neg_checked negScratch limits := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  change (15 : Nat) ≤ 32
  decide

theorem negated_atom_evaluates_negation_forced :
    ∃ judgement updated,
      intuit.evaluate.Query.evaluate (queryFor negNodes false 6#usize) negScratch limits =
        .ok (.Ok judgement, updated) ∧
      judgement.query = queryFor negNodes false 6#usize ∧ judgement.work.val = 15 ∧
      Intuit.Preserves negScratch updated 0 6 ∧ judgement.truth = .NegationForced := by
  have read : Bounds.contains_index absent.resource 1#u32 = .ok false := rfl
  obtain ⟨⟨result, updated⟩, actual, outcome, classified⟩ := evaluate_selected absent absent
    absent.resource (BoundsObservation.restore absent) 1#u32 false
    (BoundsObservation.observe_exact absent) read negNodes 6#usize neg_valid (by decide)
    neg_query negScratch limits
  cases result with
  | Err error => exact False.elim (outcome.2 neg_ready)
  | Ok judgement =>
    have typed := classified judgement rfl
    rw [neg_root] at typed
    have success := outcome.2.2.2
    refine ⟨judgement, updated, actual, success.1, success.2.1, outcome.1, ?_⟩
    cases truth : judgement.truth with
    | Forced => exact False.elim (negation_absent absent 1#u32 (by
        simpa only [truth, Intuit.ForcesTruth] using typed))
    | Neither =>
      have neither : Intuit.ForcesTruth (selectedModel 1#u32) ⟨absent⟩
          (Formula.atom (⟨0, by decide⟩ : Fin 1)).neg .Neither := by
        simpa only [truth] using typed
      exact False.elim (neither.2 pointwise_absence_and_double_negation.2.2)
    | NegationForced => rfl

end Minerva.Verification.Issy.BoundsFiniteObserverExamples

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.absent_evaluates_neither' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.absent_evaluates_neither

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.present_evaluates_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.present_evaluates_forced

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.actual_full_range_changes_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.actual_full_range_changes_world

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.policy_and_shrink_refusal_keep_complete_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.policy_and_shrink_refusal_keep_complete_return

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.invalid_refusal_then_full_range_repair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.invalid_refusal_then_full_range_repair

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.stale_and_wrong_bits_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.stale_and_wrong_bits_rejected

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.singleton_image_fails_back' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.singleton_image_fails_back

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.scratch_refusal_is_not_an_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.scratch_refusal_is_not_an_answer

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.work_refusal_is_not_an_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.work_refusal_is_not_an_answer

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.cell_boundary_refusal_is_not_an_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.cell_boundary_refusal_is_not_an_answer

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.pointwise_absence_and_double_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.pointwise_absence_and_double_negation

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.missing_future_edge_fails_forth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.missing_future_edge_fails_forth

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.two_atom_bitmap_does_not_determine_implication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.two_atom_bitmap_does_not_determine_implication

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserverExamples.negated_atom_evaluates_negation_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserverExamples.negated_atom_evaluates_negation_forced
