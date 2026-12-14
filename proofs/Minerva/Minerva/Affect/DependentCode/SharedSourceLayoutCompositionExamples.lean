import Minerva.Affect.DependentCode.SharedSourceLayoutComposition
import Minerva.Affect.DependentCode.SharedSourceFamilies

/-! Shared alternating stages have a nonidentity endpoint on actual captured sites.
Expansion counts below count formal head turns, not execution work. -/

namespace Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples

open Nested LayoutComposition
open Minerva.Affect.ScheduleBank

set_option backward.isDefEq.respectTransparency false

private abbrev stable : Interface := ⟨false, false⟩
private abbrev forward : Interface := ⟨false, true⟩
private abbrev backward : Interface := ⟨true, false⟩

private def older : Nat → List Interface
  | 0 => [backward, forward]
  | count + 1 => stable :: older count

private def doubled : (count : Nat) → Diagram (stable :: older count)
  | 0 => ((Diagram.nil.push (.head false)).push (.inverse 0)).push (.compose 1 0 rfl)
  | count + 1 => (doubled count).push (.compose 0 0 rfl)

private abbrev program (count : Nat) : Program :=
  ⟨_, ((doubled count).push (.head false)).push (.compose 1 0 rfl), 0⟩

private def nodeTurns {known : List Interface} {interface : Interface} :
    LayoutComposition.Node known interface → (Fin known.length → Nat) → Nat
  | .identity _, _ => 0
  | .head _, _ => 1
  | .inverse prior, values => values prior
  | .compose first second _, values => values first + values second

private def turns : {known : List Interface} → Diagram known → Fin known.length → Nat
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .push prior node, index =>
      Fin.cases (nodeTurns node (turns prior)) (turns prior) index

private theorem doubled_turns (count : Nat) : turns (doubled count) 0 = 2 ^ (count + 1) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change turns (doubled count) 0 + turns (doubled count) 0 = 2 ^ (count + 1 + 1)
      rw [ih, pow_succ]
      omega

private theorem older_length (count : Nat) : (older count).length = count + 2 := by
  induction count with
  | zero => rfl
  | succ count ih => simp [older, ih]

private theorem erase_length {known : List Interface} (diagram : Diagram known) :
    diagram.erase.length = known.length := by
  induction diagram with
  | nil => rfl
  | push prior node ih => simp [Diagram.erase, ih]

theorem exponentially_represented_nonidentity_endpoint (count : Nat) :
    (program count).diagram.erase.length = count + 5 ∧
      turns (program count).diagram 0 = 2 ^ (count + 1) + 1 ∧
      check (program count).diagram.erase 0 = some (program count) ∧
      (program count).interface = forward := by
  refine ⟨?_, ?_, (program count).check_erase, rfl⟩
  · rw [erase_length]
    change ((older count).length + 1 + 1 + 1) = count + 5
    rw [older_length]
  · change turns (doubled count) 0 + 1 = 2 ^ (count + 1) + 1
    rw [doubled_turns]

private abbrev context : Context := [⟨.ordinal, .root⟩]
private def initial (child : Fin 3) : LawfulPackets context :=
  (LawfulPackets.nil 1).snoc .root (⟨(1 : Fin 3), child⟩ : Packet .ordinal) rfl
private abbrev leaf : Scheduled.Code := .emit 0 (.field 0)
private abbrev headA : Scheduled.Code := .joinCaptured [(0, leaf), (0, leaf)]
private abbrev headB : Scheduled.Code := .joinCaptured [(0, leaf)]
private abbrev headC : Scheduled.Code := .joinCaptured [(7, leaf)]
private abbrev head : Scheduled.Code := .choice (.choice headA headB) headC

private def headAFormed : Scheduled.Formed context .ordinal .root headA := .joinCaptured (by
  intro child member
  have same : child = (0, leaf) := by simpa [headA] using member
  cases same
  exact .emit (.field rfl .root))
private def headBFormed : Scheduled.Formed context .ordinal .root headB := .joinCaptured (by
  intro child member
  have same : child = (0, leaf) := by simpa [headB] using member
  cases same
  exact .emit (.field rfl .root))
private def headCFormed : Scheduled.Formed context .ordinal .root headC := .joinCaptured (by
  intro child member
  have same : child = (7, leaf) := by simpa [headC] using member
  cases same
  exact .emit (.field rfl .root))
private def headFormed : Scheduled.Formed context .ordinal .root head :=
  .choice (.choice headAFormed headBFormed) headCFormed
private abbrev ending : Bool → Nested.Code
  | false => .done
  | true => .call .ordinal .root .empty .done
private def endingFormed {ctx : Context} : (dead : Bool) → Nested.Formed ctx (ending dead)
  | false => .done
  | true => .call .root .empty .done
private def formed (dead : Bool) : Nested.Formed context (.call .ordinal .root head (ending dead)) :=
  .call .root headFormed (endingFormed dead)

private def supplied (dead : Bool) (child : Fin 3) : Supplied (formed dead) (initial child) := by
  unfold formed
  exact .call (family := .ordinal) .root headFormed (endingFormed dead) (initial child)
    ⟨head, (initial child).formed, .root, headFormed⟩ (fun _ => rfl)
    (fun site => Supplied.canonical (endingFormed dead) (extendAt .root headFormed (initial child) site))

private def parentA (dead : Bool) (child : Fin 3) : CutToken (supplied dead child) false 1 := by
  cases dead <;> exact ⟨.left (.left (.captured 0 .emit)), ()⟩
private def parentASecond (dead : Bool) (child : Fin 3) : CutToken (supplied dead child) false 1 := by
  cases dead <;> exact ⟨.left (.left (.captured 1 .emit)), ()⟩
private def parentB (dead : Bool) (child : Fin 3) : CutToken (supplied dead child) false 1 := by
  cases dead <;> exact ⟨.left (.right (.captured 0 .emit)), ()⟩
private def parentC (dead : Bool) (child : Fin 3) : CutToken (supplied dead child) false 1 := by
  cases dead <;> exact ⟨.right (.captured 0 .emit), ()⟩

private def targetA : CutToken (supplied false 2) true 1 := ⟨.left (.captured 0 .emit), ()⟩
private def targetB : CutToken (supplied false 2) true 1 := ⟨.right (.left (.captured 0 .emit)), ()⟩
private def targetC : CutToken (supplied false 2) true 1 := ⟨.right (.right (.captured 0 .emit)), ()⟩

theorem all_three_actual_captured_branches (count : Nat) :
    (program count).meaning (supplied false 2) 1 (parentA false 2) = targetA ∧
      (program count).meaning (supplied false 2) 1 (parentB false 2) = targetB ∧
      (program count).meaning (supplied false 2) 1 (parentC false 2) = targetC := by
  rw [(program count).meaning_normalized]
  exact ⟨by rfl', by rfl', by rfl'⟩

theorem all_three_inverse_branches (count : Nat) :
    endpoint (supplied false 2) true false 1
        ((program count).meaning (supplied false 2) 1 (parentA false 2)) = parentA false 2 ∧
      endpoint (supplied false 2) true false 1
        ((program count).meaning (supplied false 2) 1 (parentB false 2)) = parentB false 2 ∧
      endpoint (supplied false 2) true false 1
        ((program count).meaning (supplied false 2) 1 (parentC false 2)) = parentC false 2 := by
  have inverse (token : CutToken (supplied false 2) false 1) :
      endpoint (supplied false 2) true false 1
        ((program count).meaning (supplied false 2) 1 token) = token := by
    rw [(program count).meaning_normalized]
    change endpoint (supplied false 2) true false 1 (endpoint (supplied false 2) false true 1 token) = token
    rw [← endpoint_inverse]
    exact Equiv.symm_apply_apply _ _
  exact ⟨inverse _, inverse _, inverse _⟩

theorem zero_cut_has_no_changed_head (count : Nat) :
    (program count).meaning (supplied true 2) 0 () = () := by
  rw [(program count).meaning_normalized]
  rfl

theorem original_capture_uses_remain_distinct (count : Nat) :
    (OwnerView.headSite (presentation (supplied false 2) true) 0
      ((program count).meaning (supplied false 2) 1 (parentA false 2))).captureIndices = [0] ∧
      (OwnerView.headSite (presentation (supplied false 2) true) 0
        ((program count).meaning (supplied false 2) 1 (parentASecond false 2))).captureIndices = [1] ∧
      (program count).meaning (supplied false 2) 1 (parentA false 2) ≠
        (program count).meaning (supplied false 2) 1 (parentASecond false 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(program count).meaning_normalized]; rfl'
  · rw [(program count).meaning_normalized]; rfl'
  · intro same
    have old := ((program count).meaning (supplied false 2) 1).injective same
    have indices := congrArg (fun token => token.1.captureIndices) old
    change [0] = [1] at indices
    cases indices

theorem dead_full_bank_has_live_delayed_prefixes (count : Nat) :
    (supplied true 2).bank = [] ∧
      (((presentation (supplied true 2) true).take 1).bank.query 0).length = 3 ∧
      (((presentation (supplied true 2) true).take 1).bank.query 7).length = 4 ∧
      ((presentation (supplied true 2) true).take 1).release
        ((program count).meaning (supplied true 2) 1 (parentC true 2)) = 7 := by
  refine ⟨by rfl', ?_, ?_, ?_⟩
  · have lengths := congrArg List.length (endpoint_query (supplied true 2) false true 1 0)
    rw [List.length_map] at lengths
    exact lengths.symm.trans (by rfl')
  · have lengths := congrArg List.length (endpoint_query (supplied true 2) false true 1 7)
    rw [List.length_map] at lengths
    exact lengths.symm.trans (by rfl')
  · rw [(program count).meaning_normalized]
    change ((presentation (supplied true 2) true).take 1).release
      (endpoint (supplied true 2) false true 1 (parentC true 2)) = 7
    exact (endpoint_release (supplied true 2) false true 1 _).trans (by rfl')

theorem saturated_cut_restriction_keeps_endpoint (count : Nat)
    (token : CutToken (supplied false 2) false 9) :
    (presentation (supplied false 2) true).restrictCut 1 9 (by decide)
        ((program count).meaning (supplied false 2) 9 token) =
      (program count).meaning (supplied false 2) 1
        ((supplied false 2).restrictCut 1 9 (by decide) token) ∧
      tokenWord ((presentation (supplied false 2) true).take 1)
          ((presentation (supplied false 2) true).restrictCut 1 9 (by decide)
            ((program count).meaning (supplied false 2) 9 token)) =
        tokenWord ((presentation (supplied false 2) true).take 9)
          ((program count).meaning (supplied false 2) 9 token) :=
  ⟨(program count).restrict (supplied false 2) (by decide) token,
    restrictCut_stable_word (presentation (supplied false 2) true) 1 9 (by decide) (by decide) _⟩

theorem actual_nonconstant_prefix_is_retained (count : Nat) :
    ((presentation (supplied false 2) true).take 1).final
        ((program count).meaning (supplied false 2) 1 (parentA false 2)) =
      ((supplied false 2).take 1).final (parentA false 2) ∧
      ((((supplied false 2).take 1).final (parentA false 2)).lookup .ordinal 1 .root rfl).2.val = 2 ∧
      ((((supplied false 0).take 1).final (parentA false 0)).lookup .ordinal 1 .root rfl).2.val = 0 :=
  ⟨(program count).final (supplied false 2) 1 _, by rfl', by rfl'⟩

theorem linear_stored_source_has_exponential_cut_tokens (depth : Nat) :
    (F depth).cells ≤ 28 * depth + 5 ∧
      Nat.card ((F depth).denote (F_valid depth)).Token = 2 ^ depth ∧
      ∀ cut, Nat.card (((F depth).denote (F_valid depth)).take cut).Token = 2 ^ min cut depth :=
  ⟨F_cells depth, F_token_count depth, F_cut_count depth⟩

theorem malformed_and_unused_stages_are_refused :
    check [.inverse 0] 0 = none ∧
      check [.head false, .head false, .compose 0 1] 0 = none ∧
      check [.head false, .inverse 99] 1 = none ∧
      check [.head false] 1 = none := by decide

theorem independent_source_and_stage_growth_keeps_actual_cuts (sourceDepth stageDepth : Nat) :
    let original := (F (sourceDepth + 2)).denote (F_valid (sourceDepth + 2))
    let changed := (F (sourceDepth + 2)).reassociated (F_valid (sourceDepth + 2))
    let action := (F (sourceDepth + 2)).headTransport (F_valid (sourceDepth + 2))
    (program stageDepth).diagram.erase.length = stageDepth + 5 ∧
      turns (program stageDepth).diagram 0 = 2 ^ (stageDepth + 1) + 1 ∧
      check (program stageDepth).diagram.erase 0 = some (program stageDepth) ∧
      (program stageDepth).interface = forward ∧
      (F (sourceDepth + 2)).cells ≤ 28 * (sourceDepth + 2) + 5 ∧
      Nat.card original.Token = 2 ^ (sourceDepth + 2) ∧
      ∀ cut,
        (program stageDepth).meaning original cut = action.cutEquiv cut ∧
        Bank.map ((program stageDepth).meaning original cut) (original.take cut).bank =
          (changed.take cut).bank ∧
        (∀ time, ((original.take cut).bank.query time).map ((program stageDepth).meaning original cut) =
          (changed.take cut).bank.query time) ∧
        ∀ choices : Fin (min cut (sourceDepth + 2)) → Bool,
          let token := (F_binaryCutEquiv (sourceDepth + 2) cut).symm choices
          F_binaryCutEquiv (sourceDepth + 2) cut
              ((action.cutEquiv cut).symm ((program stageDepth).meaning original cut token)) = choices ∧
          (changed.take cut).final ((program stageDepth).meaning original cut token) =
            (original.take cut).final token ∧
          (changed.take cut).release ((program stageDepth).meaning original cut token) =
            (original.take cut).release token ∧
          ∀ earlier, ∀ bound : earlier ≤ cut,
            changed.restrictCut earlier cut bound ((program stageDepth).meaning original cut token) =
              (program stageDepth).meaning original earlier (original.restrictCut earlier cut bound token) := by
  dsimp only
  let original := (F (sourceDepth + 2)).denote (F_valid (sourceDepth + 2))
  have stage := exponentially_represented_nonidentity_endpoint stageDepth
  have actual (cut : Nat) : (program stageDepth).meaning original cut =
      ((F (sourceDepth + 2)).headTransport (F_valid (sourceDepth + 2))).cutEquiv cut := by
    rw [(program stageDepth).meaning_normalized]
    exact endpoint_headTurn original false cut
  refine ⟨stage.1, stage.2.1, stage.2.2.1, stage.2.2.2, F_cells _, F_token_count _, ?_⟩
  intro cut
  refine ⟨actual cut, (program stageDepth).bank original cut,
    (program stageDepth).query original cut, ?_⟩
  intro choices
  refine ⟨?_, (program stageDepth).final original cut _,
    (program stageDepth).release original cut _, ?_⟩
  · let coordinate := F_binaryCutEquiv (sourceDepth + 2) cut
    let ownerAction := ((F (sourceDepth + 2)).headTransport (F_valid (sourceDepth + 2))).cutEquiv cut
    have translated := congrArg (fun map => map (coordinate.symm choices)) (actual cut)
    exact (congrArg (fun token => coordinate (ownerAction.symm token)) translated).trans
      ((congrArg coordinate (ownerAction.symm_apply_apply _)).trans (coordinate.apply_symm_apply choices))
  · intro earlier bound
    exact (program stageDepth).restrict original bound _

end Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.exponentially_represented_nonidentity_endpoint' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.exponentially_represented_nonidentity_endpoint

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.all_three_actual_captured_branches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.all_three_actual_captured_branches

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.all_three_inverse_branches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.all_three_inverse_branches

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.zero_cut_has_no_changed_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.zero_cut_has_no_changed_head

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.original_capture_uses_remain_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.original_capture_uses_remain_distinct

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.dead_full_bank_has_live_delayed_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.dead_full_bank_has_live_delayed_prefixes

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.saturated_cut_restriction_keeps_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.saturated_cut_restriction_keeps_endpoint

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.actual_nonconstant_prefix_is_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.actual_nonconstant_prefix_is_retained

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.linear_stored_source_has_exponential_cut_tokens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.linear_stored_source_has_exponential_cut_tokens

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.malformed_and_unused_stages_are_refused' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.malformed_and_unused_stages_are_refused

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.independent_source_and_stage_growth_keeps_actual_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutCompositionExamples.independent_source_and_stage_growth_keeps_actual_cuts
