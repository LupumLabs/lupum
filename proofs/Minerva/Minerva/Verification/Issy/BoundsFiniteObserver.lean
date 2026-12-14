import Minerva.Verification.Issy.BoundsExpansionIntuit
import Intuit.Evaluation
import MinervaOrder.IntuitionisticTransport

/-! One selected membership atom, with exact actual-call future coverage. -/

namespace Minerva.Verification.Issy.BoundsFiniteObserver

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed
open MinervaOrder.Intuitionistic

abbrev World := SpineFrame.World BoundsExpansionIntuit.calls

def selectedModel (index : U32) : Model World (Fin 1) where
  valuation _ := BoundsExpansionIntuit.model.valuation index

def observerFrame : intuit.frame.Frame :=
  ⟨2#usize, ⟨[true, true, false, true], by scalar_tac⟩⟩

theorem observerFrame_valid : Intuit.Frame.Valid observerFrame := by
  refine ⟨rfl, ?_⟩
  intro source hs
  have source_cases : source = 0 ∨ source = 1 := by
    change source < 2 at hs
    omega
  constructor
  · rcases source_cases with rfl | rfl <;> rfl
  · intro via hv target ht
    have via_cases : via = 0 ∨ via = 1 := by
      change via < 2 at hv
      omega
    have target_cases : target = 0 ∨ target = 1 := by
      change target < 2 at ht
      omega
    rcases source_cases with rfl | rfl <;>
      rcases via_cases with rfl | rfl <;>
      rcases target_cases with rfl | rfl <;>
      simp [Intuit.Frame.TransitiveAt, Intuit.Frame.access, observerFrame]

def observerModel : intuit.model.Model :=
  ⟨observerFrame, 1#usize, ⟨[false, true], by scalar_tac⟩⟩

theorem observerModel_valid : Intuit.Model.Valid observerModel := by
  refine ⟨observerFrame_valid, rfl, ?_⟩
  intro source hs target ht atom ha
  have source_cases : source = 0 ∨ source = 1 := by
    change source < 2 at hs
    omega
  have target_cases : target = 0 ∨ target = 1 := by
    change target < 2 at ht
    omega
  have atom_zero : atom = 0 := by
    change atom < 1 at ha
    omega
  subst atom
  rcases source_cases with rfl | rfl <;>
    rcases target_cases with rfl | rfl <;>
    simp [Intuit.Model.PersistentAt, Intuit.Frame.access, Intuit.Model.value,
      observerModel, observerFrame]

abbrev finiteFrame := Intuit.Frame.semantic observerFrame observerFrame_valid

abbrev finiteModel := (Intuit.Model.semantic observerModel observerModel_valid).semantic

theorem finite_le_iff (source target : MinervaOrder.Intuitionistic.Finite.World finiteFrame) :
    source ≤ target ↔ source.index.val = 0 ∨ target.index.val = 1 := by
  obtain ⟨⟨s, hs⟩⟩ := source
  obtain ⟨⟨t, ht⟩⟩ := target
  change s < 2 at hs
  change t < 2 at ht
  have sc : s = 0 ∨ s = 1 := by omega
  have tc : t = 0 ∨ t = 1 := by omega
  change Intuit.Frame.access observerFrame s t = true ↔ s = 0 ∨ t = 1
  rcases sc with rfl | rfl <;> rcases tc with rfl | rfl <;> decide

private instance (resource : Bounds) (index : U32) :
    Decidable (BoundsExpansion.Member resource index) :=
  inferInstanceAs (Decidable (resource.pair.left ≤ index ∧ index ≤ resource.pair.right))

def membershipWorld (index : U32) (world : World) :
    MinervaOrder.Intuitionistic.Finite.World finiteFrame := by
  exact ⟨if BoundsExpansion.Member world.state.resource index then ⟨1, by decide⟩
    else ⟨0, by decide⟩⟩

theorem membershipWorld_one_iff (index : U32) (world : World) :
    (membershipWorld index world).index.val = 1 ↔
      BoundsExpansion.Member world.state.resource index := by
  classical
  by_cases member : BoundsExpansion.Member world.state.resource index <;>
    simp [membershipWorld, member]

theorem membershipWorld_zero_iff (index : U32) (world : World) :
    (membershipWorld index world).index.val = 0 ↔
      ¬ BoundsExpansion.Member world.state.resource index := by
  classical
  by_cases member : BoundsExpansion.Member world.state.resource index <;>
    simp [membershipWorld, member]

private theorem finite_world_eq
    (source target : MinervaOrder.Intuitionistic.Finite.World finiteFrame)
    (equal : source.index.val = target.index.val) : source = target := by
  cases source
  cases target
  congr 1
  exact Fin.ext equal

def membershipMap (index : U32) :
    World →o MinervaOrder.Intuitionistic.Finite.World finiteFrame where
  toFun := membershipWorld index
  monotone' := by
    intro source target reachable
    rw [finite_le_iff]
    by_cases member : BoundsExpansion.Member source.state.resource index
    · exact Or.inr ((membershipWorld_one_iff index target).mpr
        (BoundsExpansionIntuit.member_persistent index reachable member))
    · exact Or.inl ((membershipWorld_zero_iff index source).mpr member)

/-- The complete full-range return exists even for an invalid raw entry. -/
theorem full_range_return (owner : Borrowed Bounds Unit) :
    expand_observe owner 0#u32 4294967295#u32 true = .ok
      (⟨BoundsObservation.snapshot owner.resource, .Ok owner.resource.pair.left,
        ⟨0#u32, 4294967295#u32⟩⟩,
        ⟨⟨⟨0#u32, 4294967295#u32⟩⟩, owner.capability⟩,
        BoundsObservation.restore owner) := by
  have lo : 0#u32 ≤ owner.resource.pair.left := by scalar_tac
  have hi : owner.resource.pair.right ≤ 4294967295#u32 := by scalar_tac
  rw [BoundsExpansion.caller_exact]
  simp [BoundsExpansion.expansionPolicy, lo, hi, BoundsObservation.complete,
    BoundsObservation.renewal, BoundsObservation.outcome, BoundsObservation.next,
    BoundsObservation.snapshot]

theorem full_range_member (owner : Borrowed Bounds Unit) (index : U32) :
    BoundsExpansion.Member
      (BoundsObservation.complete owner 0#u32 4294967295#u32 true).2.1.resource index := by
  change 0#u32 ≤ index ∧ index ≤ 4294967295#u32
  constructor <;> scalar_tac

theorem membershipMap_upLift (index : U32) :
    MinervaOrder.ResidualReindexing.UpLift (membershipMap index) := by
  intro source target future
  by_cases same : membershipMap index source = target
  · exact ⟨source, le_refl _, same⟩
  · have target_one : target.index.val = 1 := by
      have cases : target.index.val = 0 ∨ target.index.val = 1 := by
        have := target.index.isLt
        change target.index.val < 2 at this
        omega
      rcases cases with zero | one
      · have source_zero : (membershipMap index source).index.val = 0 :=
          (finite_le_iff _ _).mp future |>.resolve_right (by omega)
        apply False.elim
        apply same
        exact finite_world_eq _ _ (source_zero.trans zero.symm)
      · exact one
    let returned := BoundsObservation.complete source.state 0#u32 4294967295#u32 true
    have actual : expand_observe source.state 0#u32 4294967295#u32 true = .ok returned := by
      simpa [returned, BoundsObservation.complete, BoundsObservation.renewal,
        BoundsObservation.outcome, BoundsObservation.next, BoundsObservation.snapshot]
        using full_range_return source.state
    refine ⟨⟨returned.2.1⟩,
      MinervaOrder.Spine.LTS.Reach.single
        (BoundsExpansionIntuit.step_of_return _ _ _ _ _ actual), ?_⟩
    have selected_one := (membershipWorld_one_iff index ⟨returned.2.1⟩).mpr
      (full_range_member source.state index)
    exact finite_world_eq _ _ (selected_one.trans target_one.symm)

theorem atomic_agreement (index : U32) (world : World) (atom : Fin 1) :
    finiteModel.Forces (membershipMap index world) (.atom atom) ↔
      (selectedModel index).Forces world (.atom atom) := by
  classical
  have atom_zero : atom.val = 0 := by omega
  change Intuit.Model.value observerModel (membershipMap index world).index.val atom.val = true ↔
    BoundsExpansion.Member world.state.resource index
  rw [atom_zero]
  by_cases member : BoundsExpansion.Member world.state.resource index <;>
    simp [Intuit.Model.value, observerModel, membershipMap, membershipWorld, member]

theorem selectedModel_eq_pullback (index : U32) :
    selectedModel index = finiteModel.pullback (membershipMap index) := by
  change Model.mk _ = Model.mk _
  congr 1
  funext atom
  apply LowerSet.ext
  apply Set.ext
  intro world
  exact (atomic_agreement index (OrderDual.ofDual world) atom).symm

theorem forcing_iff (index : U32) (world : World) (formula : Formula (Fin 1)) :
    (selectedModel index).Forces world formula ↔
      finiteModel.Forces (membershipMap index world) formula := by
  rw [selectedModel_eq_pullback]
  exact Model.forces_pullback_iff finiteModel (membershipMap index)
    (membershipMap_upLift index) formula world

theorem frame_constructed (limits : intuit.error.Limits)
    (worlds : 2 ≤ limits.worlds.val) (cells : 4 ≤ limits.cells.val)
    (work : 14 ≤ limits.work.val) :
    intuit.frame.Frame.new 2#usize observerFrame.access limits = .ok (.Ok observerFrame) := by
  apply (Intuit.Frame.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, worlds, cells, observerFrame_valid, work⟩

theorem model_constructed (limits : intuit.error.Limits)
    (worlds : 2 ≤ limits.worlds.val) (cells : 4 ≤ limits.cells.val)
    (atoms : 1 ≤ limits.atoms.val) (work : 10 ≤ limits.work.val) :
    intuit.model.Model.new observerFrame 1#usize observerModel.values limits =
      .ok (.Ok observerModel) := by
  apply (Intuit.Model.new_eq_ok_iff _ observerFrame_valid _ _ _ _).mpr
  refine ⟨rfl, worlds, cells, atoms, ?_, observerModel_valid, work⟩
  change 2 ≤ limits.cells.val
  omega

theorem contains_index_exact (resource : Bounds) (index : U32) :
    Bounds.contains_index resource index =
      .ok (decide (BoundsExpansion.Member resource index)) := by
  by_cases lower : resource.pair.left ≤ index <;>
    by_cases upper : index ≤ resource.pair.right
  all_goals
    simp only [UScalar.le_equiv] at lower upper
    simp [Bounds.contains_index, BoundsObservation.lower_exact,
      BoundsObservation.upper_exact, BoundsExpansion.Member, lower, upper]

theorem readback_selected (owner retained : Borrowed Bounds Unit) (observed : Bounds)
    (restoration : Borrowed Bounds Unit → Borrowed Bounds Unit) (index : U32) (bit : Bool)
    (observation : observe owner = .ok (observed, retained, restoration))
    (read : Bounds.contains_index observed index = .ok bit) :
    observed = owner.resource ∧ retained = owner ∧
      restoration = BoundsObservation.restore owner ∧
      bit = decide (BoundsExpansion.Member owner.resource index) ∧
      (membershipMap index ⟨owner⟩).index.val = if bit then 1 else 0 := by
  have equal := Result.ok.inj ((BoundsObservation.observe_exact owner).symm.trans observation)
  have observed_eq := congrArg (fun pair => pair.1) equal
  have retained_eq := congrArg (fun pair => pair.2.1) equal
  have restoration_eq := congrArg (fun pair => pair.2.2) equal
  dsimp at observed_eq retained_eq restoration_eq
  subst observed retained restoration
  have bit_eq := Result.ok.inj ((contains_index_exact owner.resource index).symm.trans read)
  refine ⟨rfl, rfl, rfl, bit_eq.symm, ?_⟩
  classical
  by_cases member : BoundsExpansion.Member owner.resource index <;>
    simp [← bit_eq, membershipMap, membershipWorld, member]

theorem truth_iff (index : U32) (world : World) (formula : Formula (Fin 1))
    (truth : intuit.evaluate.Truth) :
    Intuit.ForcesTruth finiteModel (membershipMap index world) formula truth ↔
      Intuit.ForcesTruth (selectedModel index) world formula truth := by
  cases truth with
  | Forced => exact (forcing_iff index world formula).symm
  | Neither =>
    exact and_congr (not_congr (forcing_iff index world formula).symm)
      (not_congr (forcing_iff index world formula.neg).symm)
  | NegationForced => exact (forcing_iff index world formula.neg).symm

def queryFor (nodes : Slice intuit.formula.Node) (bit : Bool) (cells : Usize) :
    intuit.query.Query :=
  ⟨observerModel, ⟨1#usize, nodes⟩, if bit then 1#usize else 0#usize, cells⟩

theorem query_constructed (nodes : Slice intuit.formula.Node) (bit : Bool)
    (representable : nodes.val.length * 2 ≤ core.num.Usize.MAX.val) :
    ∃ cells, intuit.query.Model.query observerModel ⟨1#usize, nodes⟩
      (if bit then 1#usize else 0#usize) = .ok (.Ok (queryFor nodes bit cells)) := by
  obtain ⟨result, actual, contract⟩ := Intuit.Query.construct observerModel
    ⟨1#usize, nodes⟩ (if bit then 1#usize else 0#usize)
  have ready : Intuit.Query.Ready observerModel ⟨1#usize, nodes⟩
      (if bit then 1#usize else 0#usize) := by
    refine ⟨rfl, ?_, representable⟩
    cases bit <;> decide
  cases result with
  | Err error => exact False.elim (contract ready)
  | Ok current =>
    rcases contract.1 with ⟨model, formula, world, _⟩
    refine ⟨current.cells, ?_⟩
    have equal : current = queryFor nodes bit current.cells := by
      cases current
      simp_all [queryFor]
    exact actual.trans (congrArg
      (fun Q => Result.ok (core.result.Result.Ok (E := intuit.error.Error) Q)) equal)

def query_checked (nodes : Slice intuit.formula.Node) (bit : Bool) (cells : Usize)
    (valid : Intuit.Formula.Valid 1 nodes) (nonempty : nodes.val.length ≠ 0)
    (constructed : intuit.query.Model.query observerModel ⟨1#usize, nodes⟩
      (if bit then 1#usize else 0#usize) = .ok (.Ok (queryFor nodes bit cells))) :
    Intuit.Query.Valid (queryFor nodes bit cells) :=
  Intuit.Query.valid_of_query observerModel ⟨1#usize, nodes⟩
    (if bit then 1#usize else 0#usize) valid nonempty _ constructed

/-- The full evaluator outcome stays attached to the actual read and query. -/
theorem evaluate_selected (owner retained : Borrowed Bounds Unit) (observed : Bounds)
    (restoration : Borrowed Bounds Unit → Borrowed Bounds Unit) (index : U32) (bit : Bool)
    (observation : observe owner = .ok (observed, retained, restoration))
    (read : Bounds.contains_index observed index = .ok bit)
    (nodes : Slice intuit.formula.Node) (cells : Usize)
    (valid : Intuit.Formula.Valid 1 nodes) (nonempty : nodes.val.length ≠ 0)
    (constructed : intuit.query.Model.query observerModel ⟨1#usize, nodes⟩
      (if bit then 1#usize else 0#usize) = .ok (.Ok (queryFor nodes bit cells)))
    (scratch : Slice Bool) (limits : intuit.error.Limits) :
    let checked := query_checked nodes bit cells valid nonempty constructed
    ∃ pair, intuit.evaluate.Query.evaluate (queryFor nodes bit cells) scratch limits = .ok pair ∧
      Intuit.Evaluation.PublicOutcome (queryFor nodes bit cells) observerModel_valid checked
        scratch limits pair ∧
      (∀ judgement, pair.1 = .Ok judgement →
        Intuit.ForcesTruth (selectedModel index) ⟨owner⟩
          (Intuit.Evaluation.rootFormula checked.subject) judgement.truth) := by
  let checked := query_checked nodes bit cells valid nonempty constructed
  obtain ⟨pair, actual, outcome⟩ := Intuit.Evaluation.evaluate (queryFor nodes bit cells)
    observerModel_valid checked scratch limits
  refine ⟨pair, actual, outcome, ?_⟩
  intro judgement accepted
  have classified := outcome.2
  rw [accepted] at classified
  have successful := classified.2.2
  simp only [accepted] at successful
  obtain ⟨_, _, _, forced⟩ := successful
  have point := (readback_selected owner retained observed restoration index bit observation read).2.2.2.2
  have world_eq :
      (⟨⟨(queryFor nodes bit cells).world.val, checked.subject.world⟩⟩ :
        MinervaOrder.Intuitionistic.Finite.World finiteFrame) = membershipMap index ⟨owner⟩ := by
    apply finite_world_eq
    cases bit <;> simpa [queryFor] using point.symm
  change Intuit.ForcesTruth finiteModel
    ⟨⟨(queryFor nodes bit cells).world.val, checked.subject.world⟩⟩
    (Intuit.Evaluation.rootFormula checked.subject) judgement.truth at forced
  exact (truth_iff index ⟨owner⟩ _ judgement.truth).mp (world_eq ▸ forced)

theorem evaluator_no_fail_or_div (nodes : Slice intuit.formula.Node) (bit : Bool) (cells : Usize)
    (valid : Intuit.Formula.Valid 1 nodes) (nonempty : nodes.val.length ≠ 0)
    (constructed : intuit.query.Model.query observerModel ⟨1#usize, nodes⟩
      (if bit then 1#usize else 0#usize) = .ok (.Ok (queryFor nodes bit cells)))
    (scratch : Slice Bool) (limits : intuit.error.Limits) :
    (∀ error, intuit.evaluate.Query.evaluate (queryFor nodes bit cells) scratch limits ≠ .fail error) ∧
      intuit.evaluate.Query.evaluate (queryFor nodes bit cells) scratch limits ≠ .div := by
  obtain ⟨pair, actual, _⟩ := Intuit.Evaluation.evaluate (queryFor nodes bit cells)
    observerModel_valid (query_checked nodes bit cells valid nonempty constructed) scratch limits
  rw [actual]
  exact ⟨fun _ => by simp, by simp⟩

end Minerva.Verification.Issy.BoundsFiniteObserver

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.World

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.selectedModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.selectedModel

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.observerFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.observerFrame

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.observerFrame_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.observerFrame_valid

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.observerModel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.observerModel

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.observerModel_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.observerModel_valid

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.finiteFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.finiteFrame

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.finiteModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.finiteModel

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.finite_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.finite_le_iff

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.membershipWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.membershipWorld

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.membershipWorld_one_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.membershipWorld_one_iff

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.membershipWorld_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.membershipWorld_zero_iff

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.membershipMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.membershipMap

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.full_range_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.full_range_return

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.full_range_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.full_range_member

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.membershipMap_upLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.membershipMap_upLift

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.atomic_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.atomic_agreement

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.selectedModel_eq_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.selectedModel_eq_pullback

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.forcing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.forcing_iff

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.frame_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.frame_constructed

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.model_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.model_constructed

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.contains_index_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.contains_index_exact

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.readback_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.readback_selected

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.truth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.truth_iff

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.queryFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.queryFor

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.query_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.query_constructed

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.query_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.query_checked

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.evaluate_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.evaluate_selected

/-- info: 'Minerva.Verification.Issy.BoundsFiniteObserver.evaluator_no_fail_or_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsFiniteObserver.evaluator_no_fail_or_div
