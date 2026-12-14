import Minerva.Affect.DependentCode.NestedSuppliedTransportSubstitution

/-! A noninjective field image retains the common source snapshot, exact
occurrences and live lexical cuts beneath an empty complete bank. -/

namespace Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples

open Minerva.Affect.ScheduleBank
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private abbrev context : Context := [⟨.ordinal, .root⟩]
private def contextFormed : CtxOK context := .append .nil .root
private abbrev zero : Expr := .ordinalZero .root
private def packet (child : Fin 3) : Packet .ordinal := ⟨(1 : Fin 3), child⟩
private def initial (child : Fin 3) : LawfulPackets context :=
  (LawfulPackets.nil 1).snoc .root (packet child) rfl
private abbrev gammaTwo := initial 2
private abbrev gammaOne := initial 1

private def forgettingData : ScopedSubst context.length context.length where
  root := ⟨.root, rfl⟩
  images := [⟨zero, rfl⟩]
  length := rfl
private def forgetting : TypedSubst context context where
  data := forgettingData
  sourceFormed := contextFormed
  targetFormed := contextFormed
  rootTyping := .root
  fieldTyping level family origin found := by
    cases level with
    | zero =>
        change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at found
        cases Option.some.inj found
        exact .ordinalZero .root
    | succ level => simp [context] at found

private abbrev leftHead : Scheduled.Code :=
  .choice (.choice (.emit 3 (.field 0)) (.emit 1 zero)) (.emit 3 zero)
private abbrev rightHead : Scheduled.Code :=
  .choice (.emit 3 (.field 0)) (.choice (.emit 1 zero) (.emit 3 zero))
private def leftHeadFormed : Scheduled.Formed context .ordinal .root leftHead :=
  .choice (.choice (.emit (.field rfl .root)) (.emit (.ordinalZero .root)))
    (.emit (.ordinalZero .root))
private def rightHeadFormed : Scheduled.Formed context .ordinal .root rightHead :=
  .choice (.emit (.field rfl .root))
    (.choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root)))
private abbrev childSource : Scheduled.Code := .choice (.emit 0 zero) (.emit 0 zero)
private def childFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root childSource :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root))
private def endCode : Bool → Code
  | false => .done
  | true => .call .ordinal .root .empty .done
private def endFormed {ctx : Context} : (dead : Bool) → Formed ctx (endCode dead)
  | false => .done
  | true => .call .root .empty .done
private abbrev tailCode (dead : Bool) : Code := .call .ordinal .root childSource (endCode dead)
private def tailFormed {ctx : Context} (dead : Bool) : Formed ctx (tailCode dead) :=
  .call .root childFormed (endFormed dead)
private abbrev wholeCode (dead : Bool) : Code := .call .ordinal .root leftHead (tailCode dead)
private def wholeFormed (dead : Bool) : Formed context (wholeCode dead) :=
  .call .root leftHeadFormed (tailFormed dead)

private def headEquiv : Scheduled.Site leftHead ≃ Scheduled.Site rightHead where
  toFun
    | .left (.left site) => .left site
    | .left (.right site) => .right (.left site)
    | .right site => .right (.right site)
  invFun
    | .left site => .left (.left site)
    | .right (.left site) => .left (.right site)
    | .right (.right site) => .right site
  left_inv site := by cases site <;> rename_i inner <;> cases inner <;> rfl
  right_inv site := by cases site <;> rename_i inner <;> cases inner <;> rfl
private theorem head_bank : Bank.map headEquiv (siteBank leftHead) = siteBank rightHead := by rfl'
private theorem extension_eq {ctx : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode)
    (second : Scheduled.Formed ctx family origin secondCode) (snapshot : LawfulPackets ctx)
    (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first snapshot.env () left = Scheduled.evalSite second snapshot.env () right) :
    extendAt annotation first snapshot left = extendAt annotation second snapshot right := by
  have complete := (whole_childAt annotation first snapshot left).trans
    (same.trans (whole_childAt annotation second snapshot right).symm)
  exact congrArg (extend annotation snapshot) (eq_of_heq (Sigma.mk.inj complete).2)
private theorem head_prefix (snapshot : LawfulPackets context) (site : Scheduled.Site leftHead) :
    extendAt .root rightHeadFormed snapshot (headEquiv site) =
      extendAt .root leftHeadFormed snapshot site := by
  apply extension_eq .root rightHeadFormed leftHeadFormed snapshot (headEquiv site) site
  cases site with
  | left inner => cases inner with
    | left emitted => cases emitted; rfl
    | right emitted => cases emitted; rfl
  | right emitted => cases emitted; rfl
private theorem right_compatible (snapshot : LawfulPackets context) :
    HeadCompatible .root leftHeadFormed snapshot
      ⟨rightHead, snapshot.formed, .root, rightHeadFormed⟩ := by
  have sameBank : Bank.map (extendAt .root rightHeadFormed snapshot) (siteBank rightHead) =
      Bank.map (extendAt .root leftHeadFormed snapshot) (siteBank leftHead) := by
    rw [← head_bank, Bank.map_map]
    exact congrArg (fun function => Bank.map function (siteBank leftHead)) (funext (head_prefix snapshot))
  intro endpoint
  rw [← query_one_call, ← query_one_call, ← Bank.query_map, ← Bank.query_map, sameBank]

private def left (dead : Bool) (snapshot : LawfulPackets context) : Supplied (wholeFormed dead) snapshot :=
  Supplied.canonical (wholeFormed dead) snapshot
private def right (dead : Bool) (snapshot : LawfulPackets context) : Supplied (wholeFormed dead) snapshot := by
  unfold wholeFormed
  exact .call (family := .ordinal) .root leftHeadFormed (tailFormed dead) snapshot
    ⟨rightHead, snapshot.formed, .root, rightHeadFormed⟩ (right_compatible snapshot)
    (fun site => Supplied.canonical (tailFormed dead) (extendAt .root rightHeadFormed snapshot site))
private def originalTransport (dead : Bool) (snapshot : LawfulPackets context) :
    (left dead snapshot).Transport (right dead snapshot) :=
  Supplied.Transport.callCongr (left dead snapshot) (right dead snapshot) headEquiv head_bank
    (head_prefix snapshot) (fun site => by
      cases site with
      | left inner => cases inner with
        | left emitted => cases emitted; exact Supplied.Transport.refl _
        | right emitted => cases emitted; exact Supplied.Transport.refl _
      | right emitted => cases emitted; exact Supplied.Transport.refl _)

private theorem original_token_image (snapshot : LawfulPackets context)
    (head : Scheduled.Site leftHead) (child : Scheduled.Site childSource) :
    (originalTransport false snapshot).tokenEquiv ⟨head, child, ()⟩ = ⟨headEquiv head, child, ()⟩ := by
  unfold originalTransport
  rw [Supplied.Transport.callCongr_tokenEquiv]
  cases head with
  | left inner => cases inner with
    | left emitted => cases emitted; rfl'
    | right emitted => cases emitted; rfl'
  | right emitted => cases emitted; rfl'

private abbrev originalLeft (dead : Bool) (snapshot : LawfulPackets context) :=
  left dead (pullSnapshot forgetting snapshot)
private abbrev originalRight (dead : Bool) (snapshot : LawfulPackets context) :=
  right dead (pullSnapshot forgetting snapshot)
private abbrev changedLeft (dead : Bool) (snapshot : LawfulPackets context) :=
  (originalLeft dead snapshot).subst forgetting snapshot
private abbrev changedRight (dead : Bool) (snapshot : LawfulPackets context) :=
  (originalRight dead snapshot).subst forgetting snapshot
private abbrev liftedTransport (dead : Bool) (snapshot : LawfulPackets context) :=
  (originalTransport dead (pullSnapshot forgetting snapshot)).subst forgetting snapshot
private def liveEquiv : (changedLeft false gammaTwo).Token ≃ (changedRight false gammaTwo).Token :=
  (liftedTransport false gammaTwo).tokenEquiv
private def leftPull : (changedLeft false gammaTwo).Token ≃ (originalLeft false gammaTwo).Token :=
  (originalLeft false gammaTwo).tokenPullEquiv forgetting gammaTwo
private def rightPull : (changedRight false gammaTwo).Token ≃ (originalRight false gammaTwo).Token :=
  (originalRight false gammaTwo).tokenPullEquiv forgetting gammaTwo
private theorem live_equiv_eq : liveEquiv = leftPull.trans
    ((originalTransport false (pullSnapshot forgetting gammaTwo)).tokenEquiv.trans rightPull.symm) :=
  Supplied.Transport.subst_tokenEquiv forgetting gammaTwo
    (originalTransport false (pullSnapshot forgetting gammaTwo))
private def leftToken (snapshot : LawfulPackets context) (head : Scheduled.Site leftHead)
    (child : Scheduled.Site childSource) : (changedLeft false snapshot).Token :=
  ((originalLeft false snapshot).tokenPullEquiv forgetting snapshot).symm ⟨head, child, ()⟩
private def sourceToken (head : Scheduled.Site leftHead) (child : Scheduled.Site childSource) :
    (changedLeft false gammaTwo).Token := leftPull.symm ⟨head, child, ()⟩
private def targetToken (head : Scheduled.Site rightHead) (child : Scheduled.Site childSource) :
    (changedRight false gammaTwo).Token := rightPull.symm ⟨head, child, ()⟩
private def s00 := sourceToken (.left (.left .emit)) (.left .emit)
private def s01 := sourceToken (.left (.left .emit)) (.right .emit)
private def s10 := sourceToken (.left (.right .emit)) (.left .emit)
private def s11 := sourceToken (.left (.right .emit)) (.right .emit)
private def s20 := sourceToken (.right .emit) (.left .emit)
private def s21 := sourceToken (.right .emit) (.right .emit)
private def r00 := targetToken (.left .emit) (.left .emit)
private def r01 := targetToken (.left .emit) (.right .emit)
private def r10 := targetToken (.right (.left .emit)) (.left .emit)
private def r11 := targetToken (.right (.left .emit)) (.right .emit)
private def r20 := targetToken (.right (.right .emit)) (.left .emit)
private def r21 := targetToken (.right (.right .emit)) (.right .emit)

/-- The real typed table forgets one stored field and merges two distinct expressions. -/
theorem field_forgetting_is_not_identity :
    forgetting.data ≠ (TypedSubst.id contextFormed).data ∧
      (Expr.field 0).subst forgetting.data.root.raw forgetting.data.image =
        zero.subst forgetting.data.root.raw forgetting.data.image ∧
      Scheduled.evalSite leftHeadFormed gammaTwo.env () (.left (.left .emit)) ≠
        Scheduled.evalSite leftHeadFormed gammaTwo.env () (.left (.right .emit)) := by
  refine ⟨?_, rfl, ?_⟩
  · intro same
    have image := congrArg (fun table => (table.lookup (⟨0, by decide⟩ : Fin context.length)).raw) same
    change zero = Expr.field 0 at image
    cases image
  · intro same
    have values := congrArg (fun value : Packet .ordinal => value.2.val) same
    change 2 = 0 at values
    cases values

/-- Source data omitted by the field image remains present at every actual prefix. -/
theorem fixed_source_keeps_forgotten_field :
    ((changedLeft false gammaTwo).prefixSnapshot s00 0).lookup .ordinal 0 .root rfl = packet 2 ∧
      ((changedLeft false gammaTwo).prefixSnapshot s00 1).lookup .ordinal 0 .root rfl = packet 2 ∧
      ((changedLeft false gammaTwo).prefixSnapshot s00 2).lookup .ordinal 0 .root rfl = packet 2 ∧
      (changedRight false gammaTwo).prefixSnapshot ((liftedTransport false gammaTwo).tokenEquiv s00) 2 =
        (changedLeft false gammaTwo).prefixSnapshot s00 2 := by
  exact ⟨by rfl', by rfl', by rfl', (liftedTransport false gammaTwo).prefix s00 2⟩

private theorem token_image (head : Scheduled.Site leftHead) (child : Scheduled.Site childSource) :
    liveEquiv (sourceToken head child) = targetToken (headEquiv head) child := by
  rw [live_equiv_eq]
  simp only [sourceToken, targetToken, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact congrArg rightPull.symm (original_token_image (pullSnapshot forgetting gammaTwo) head child)

private theorem image00 : liveEquiv s00 = r00 := token_image (.left (.left .emit)) (.left .emit)
private theorem image01 : liveEquiv s01 = r01 := token_image (.left (.left .emit)) (.right .emit)
private theorem image10 : liveEquiv s10 = r10 := token_image (.left (.right .emit)) (.left .emit)
private theorem image11 : liveEquiv s11 = r11 := token_image (.left (.right .emit)) (.right .emit)
private theorem image20 : liveEquiv s20 = r20 := token_image (.right .emit) (.left .emit)
private theorem image21 : liveEquiv s21 = r21 := token_image (.right .emit) (.right .emit)
private theorem inverse_image {source : (changedLeft false gammaTwo).Token}
    {target : (changedRight false gammaTwo).Token} (image : liveEquiv source = target) :
    liveEquiv.symm target = source := by
  rw [← image]
  exact liveEquiv.symm_apply_apply source

/-- Every forward and inverse image names an exact occurrence, although all outputs coincide. -/
theorem six_forward_and_inverse_occurrence_images :
    liveEquiv s00 = r00 ∧ liveEquiv s01 = r01 ∧ liveEquiv s10 = r10 ∧
      liveEquiv s11 = r11 ∧ liveEquiv s20 = r20 ∧ liveEquiv s21 = r21 ∧
      liveEquiv.symm r00 = s00 ∧ liveEquiv.symm r01 = s01 ∧ liveEquiv.symm r10 = s10 ∧
      liveEquiv.symm r11 = s11 ∧ liveEquiv.symm r20 = s20 ∧ liveEquiv.symm r21 = s21 := by
  exact ⟨image00, image01, image10, image11, image20, image21,
    inverse_image image00, inverse_image image01, inverse_image image10,
    inverse_image image11, inverse_image image20, inverse_image image21⟩

private theorem tokens_nodup : [s00, s01, s10, s11, s20, s21].Nodup := by
  apply List.Nodup.of_map leftPull
  simp only [List.map_cons, List.map_nil, s00, s01, s10, s11, s20, s21,
    sourceToken, Equiv.apply_symm_apply]
  simp
  repeat' constructor
  all_goals intro same; cases same

/-- Exact queries retain all six equal-valued positions in source order and at their own release. -/
theorem ordered_queries_and_releases :
    (changedLeft false gammaTwo).bank.query 1 = [s10, s11] ∧
      (changedLeft false gammaTwo).bank.query 3 = [s00, s01, s10, s11, s20, s21] ∧
      (changedRight false gammaTwo).bank.query 1 = [r10, r11] ∧
      (changedRight false gammaTwo).bank.query 3 = [r00, r01, r10, r11, r20, r21] ∧
      [s00, s01, s10, s11, s20, s21].map (changedLeft false gammaTwo).release = [3, 3, 1, 1, 3, 3] ∧
      [s00, s01, s10, s11, s20, s21].Nodup ∧
      ((changedLeft false gammaTwo).final s00).lookup .ordinal 1 .root rfl = packet 0 ∧
      [s00, s01, s10, s11, s20, s21].map
        (fun token => ((changedLeft false gammaTwo).final token).lookup .ordinal 2 .root rfl) =
        [packet 0, packet 0, packet 0, packet 0, packet 0, packet 0] := by
  exact ⟨by rfl', by rfl', by rfl', by rfl', by rfl', tokens_nodup, by rfl', by rfl'⟩

/-- Equal pullbacks cannot cancel the different omitted fields of two source snapshots. -/
theorem equal_pullbacks_do_not_cancel_whole_snapshots :
    pullSnapshot forgetting gammaTwo = pullSnapshot forgetting gammaOne ∧
      (changedLeft false gammaTwo).final s00 ≠
        (changedLeft false gammaOne).final (leftToken gammaOne (.left (.left .emit)) (.left .emit)) := by
  refine ⟨rfl, ?_⟩
  intro same
  have values := congrArg (fun snapshot => (snapshot.lookup .ordinal 0 .root rfl).2.val) same
  change 2 = 1 at values
  cases values

private def deadLeftToken (head : Scheduled.Site leftHead) (child : Scheduled.Site childSource) :
    ((changedLeft true gammaTwo).take 2).Token :=
  ((originalLeft true gammaTwo).cutPullEquivAt forgetting gammaTwo rfl 2).symm ⟨head, child, ()⟩
private abbrev d00 := deadLeftToken (.left (.left .emit)) (.left .emit)
private abbrev d01 := deadLeftToken (.left (.left .emit)) (.right .emit)
private abbrev d10 := deadLeftToken (.left (.right .emit)) (.left .emit)
private abbrev d11 := deadLeftToken (.left (.right .emit)) (.right .emit)
private abbrev d20 := deadLeftToken (.right .emit) (.left .emit)
private abbrev d21 := deadLeftToken (.right .emit) (.right .emit)
private def rightParent (head : Scheduled.Site rightHead) : ((changedRight true gammaTwo).take 1).Token :=
  ((originalRight true gammaTwo).cutPullEquivAt forgetting gammaTwo rfl 1).symm ⟨head, ()⟩

/-- An empty final producer leaves six live cut positions, including delayed parents. -/
theorem empty_completion_keeps_live_cut_bank :
    (changedLeft true gammaTwo).bank = [] ∧ (changedRight true gammaTwo).bank = [] ∧
      ((changedLeft true gammaTwo).take 2).bank.query 1 = [d10, d11] ∧
      ((changedLeft true gammaTwo).take 2).bank.query 3 = [d00, d01, d10, d11, d20, d21] ∧
      List.map Event.release ((changedLeft true gammaTwo).take 2).bank = [3, 3, 1, 1, 3, 3] ∧
      ((changedLeft true gammaTwo).take 2).release d10 = 1 ∧
      ((changedLeft true gammaTwo).take 2).release d21 = 3 ∧
      Bank.map ((liftedTransport true gammaTwo).cutEquiv 2)
        ((changedLeft true gammaTwo).take 2).bank = ((changedRight true gammaTwo).take 2).bank := by
  exact ⟨by rfl', by rfl', by rfl', by rfl', by rfl', by rfl', by rfl',
    (liftedTransport true gammaTwo).cut_bank 2⟩

/-- Arbitrary cut naturality is nonvacuous at both an early and a delayed dead-prefix token. -/
theorem live_cut_restrictions_are_natural {m n : Nat} (bounded : m ≤ n)
    (token : ((changedLeft true gammaTwo).take n).Token) :
    (changedRight true gammaTwo).restrictCut m n bounded ((liftedTransport true gammaTwo).cutEquiv n token) =
        (liftedTransport true gammaTwo).cutEquiv m ((changedLeft true gammaTwo).restrictCut m n bounded token) ∧
      ((changedRight true gammaTwo).take n).final ((liftedTransport true gammaTwo).cutEquiv n token) =
        ((changedLeft true gammaTwo).take n).final token ∧
      (((changedLeft true gammaTwo).take 2).final d10).lookup .ordinal 0 .root rfl = packet 2 ∧
      (((changedRight true gammaTwo).take 2).final ((liftedTransport true gammaTwo).cutEquiv 2 d10)).lookup
        .ordinal 0 .root rfl = packet 2 ∧
      (changedRight true gammaTwo).restrictCut 1 2 (by decide)
        ((liftedTransport true gammaTwo).cutEquiv 2 d10) = rightParent (.right (.left .emit)) ∧
      (changedRight true gammaTwo).restrictCut 1 2 (by decide)
        ((liftedTransport true gammaTwo).cutEquiv 2 d21) = rightParent (.right (.right .emit)) ∧
      rightParent (.right (.left .emit)) ≠ rightParent (.right (.right .emit)) := by
  refine ⟨(liftedTransport true gammaTwo).naturality bounded token,
    (liftedTransport true gammaTwo).cut_final n token, by rfl', ?_, ?_, ?_, ?_⟩
  · rw [(liftedTransport true gammaTwo).cut_final]
    rfl'
  · rw [Supplied.Transport.subst_cutEquiv]
    rfl'
  · rw [Supplied.Transport.subst_cutEquiv]
    rfl'
  · intro same
    have original := ((originalRight true gammaTwo).cutPullEquivAt forgetting gammaTwo rfl 1).symm.injective same
    cases original

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.field_forgetting_is_not_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.field_forgetting_is_not_identity
/-- info: 'Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.fixed_source_keeps_forgotten_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.fixed_source_keeps_forgotten_field
/-- info: 'Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.six_forward_and_inverse_occurrence_images' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.six_forward_and_inverse_occurrence_images
/-- info: 'Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.ordered_queries_and_releases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.ordered_queries_and_releases
/-- info: 'Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.equal_pullbacks_do_not_cancel_whole_snapshots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.equal_pullbacks_do_not_cancel_whole_snapshots
/-- info: 'Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.empty_completion_keeps_live_cut_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.empty_completion_keeps_live_cut_bank
/-- info: 'Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.live_cut_restrictions_are_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples.live_cut_restrictions_are_natural

end Minerva.Affect.DependentCode.Nested.TransportSubstitutionExamples
