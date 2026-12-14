import Minerva.Affect.DependentCode.NestedSuppliedOwnerViews

/-! Actual parent aliases, dependent vector lengths and retained opposite captures. -/

namespace Minerva.Affect.DependentCode.Nested.OwnerViewExamples

open Minerva.Affect.ScheduleBank OwnerView
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private abbrev context : Context := [⟨.ordinal, .root⟩]
private def contextFormed : CtxOK context := .append .nil .root
private abbrev zero : Expr := .ordinalZero .root
private abbrev last : Expr := .ordinalLast .root
private def packet (child : Fin 3) : Packet .ordinal := ⟨(1 : Fin 3), child⟩
private def initial (child : Fin 3) : LawfulPackets context :=
  (LawfulPackets.nil 1).snoc .root (packet child) rfl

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

private abbrev head : Scheduled.Code := .choice (.emit 0 (.field 0)) (.emit 7 zero)
private def headFormed : Scheduled.Formed context .ordinal .root head :=
  .choice (.emit (.field rfl .root)) (.emit (.ordinalZero .root))
private abbrev extended : Context := context ++ [⟨.ordinal, .root⟩]
private abbrev firstCode : Scheduled.Code := .emit 0 (.field 1)
private abbrev lastCode : Scheduled.Code := .emit 0 last
private def firstFormed : Scheduled.Formed extended .ordinal .root firstCode := .emit (.field rfl .root)
private def lastFormed : Scheduled.Formed extended .ordinal .root lastCode := .emit (.ordinalLast .root)
private abbrev children : Bool → List (Nat × Scheduled.Code)
  | false => [(0, firstCode), (0, lastCode)]
  | true => [(0, lastCode), (0, firstCode)]
private abbrev row (reverse : Bool) : Scheduled.Code := .joinCaptured (children reverse)
private def rowFormed (reverse : Bool) : Scheduled.Formed extended .ordinal .root (row reverse) := by
  cases reverse <;> refine .joinCaptured ?_ <;> intro child member
  · simp only [children, List.mem_cons, List.not_mem_nil, or_false] at member
    by_cases same : child = (0, firstCode)
    · cases same; exact firstFormed
    · cases member.resolve_left same; exact lastFormed
  · simp only [children, List.mem_cons, List.not_mem_nil, or_false] at member
    by_cases same : child = (0, lastCode)
    · cases same; exact lastFormed
    · cases member.resolve_left same; exact firstFormed

private def rowProgram (snapshot : LawfulPackets extended) (reverse : Bool) :
    Scheduled.Program extended .ordinal .root :=
  ⟨row reverse, snapshot.formed, .root, rowFormed reverse⟩

private theorem extension_eq {ctx : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode) (second : Scheduled.Formed ctx family origin secondCode)
    (snapshot : LawfulPackets ctx) (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first snapshot.env () left = Scheduled.evalSite second snapshot.env () right) :
    extendAt annotation first snapshot left = extendAt annotation second snapshot right := by
  have complete := (whole_childAt annotation first snapshot left).trans
    (same.trans (whole_childAt annotation second snapshot right).symm)
  exact congrArg (extend annotation snapshot) (eq_of_heq (Sigma.mk.inj complete).2)

private theorem row_compatible (snapshot : LawfulPackets extended) (reverse : Bool) :
    HeadCompatible .root (rowFormed false) snapshot (rowProgram snapshot reverse) := by
  cases reverse with
  | false => intro endpoint; rfl
  | true =>
      intro endpoint
      rw [← query_one_call, ← query_one_call, ← Bank.query_map, ← Bank.query_map]
      have range : List.finRange 2 = [0, 1] := by decide
      have forwardValues : Bank.map (extendAt .root (rowFormed false) snapshot) (siteBank (row false)) =
          [⟨0, extendAt .root firstFormed snapshot .emit⟩,
            ⟨0, extendAt .root lastFormed snapshot .emit⟩] := by
        simp [row, children, siteBank, Scheduled.sites, Bank.map, range, firstCode, lastCode,
          Scheduled.Site.release]
        erw [extension_eq .root (rowFormed false) firstFormed snapshot (.captured 0 .emit) .emit (by rfl'),
          extension_eq .root (rowFormed false) lastFormed snapshot (.captured 1 .emit) .emit (by rfl')]
        exact ⟨rfl, rfl⟩
      have reverseValues : Bank.map (extendAt .root (rowProgram snapshot true).formed snapshot)
          (siteBank (rowProgram snapshot true).raw) =
          [⟨0, extendAt .root lastFormed snapshot .emit⟩,
            ⟨0, extendAt .root firstFormed snapshot .emit⟩] := by
        change Bank.map (extendAt .root (rowFormed true) snapshot) (siteBank (row true)) = _
        simp [row, children, siteBank, Scheduled.sites, Bank.map, range, firstCode, lastCode,
          Scheduled.Site.release]
        erw [extension_eq .root (rowFormed true) lastFormed snapshot (.captured 0 .emit) .emit (by rfl'),
          extension_eq .root (rowFormed true) firstFormed snapshot (.captured 1 .emit) .emit (by rfl')]
        exact ⟨rfl, rfl⟩
      rw [reverseValues, forwardValues]
      simp only [Bank.query_cons, Nat.zero_le, ite_true, Bank.query_nil,
        List.toFinset_cons, List.toFinset_nil]
      exact Finset.pair_comm _ _

private abbrev ending : Bool → Code
  | false => .done
  | true => .call .ordinal .root .empty .done
private abbrev endingFormed {ctx : Context} : (dead : Bool) → Formed ctx (ending dead)
  | false => .done
  | true => .call .root .empty .done
private abbrev body (dead : Bool) : Code := .call .ordinal .root (row false) (ending dead)
private def bodyFormed (dead : Bool) : Formed extended (body dead) :=
  .call .root (rowFormed false) (endingFormed dead)
private abbrev code (dead : Bool) : Code := .call .ordinal .root head (body dead)
private def formed (dead : Bool) : Formed context (code dead) :=
  .call .root headFormed (bodyFormed dead)
private abbrev reversed : Scheduled.Site head → Bool
  | .left _ => false
  | .right _ => true

private def witness (dead : Bool) (snapshot : LawfulPackets context) : Supplied (formed dead) snapshot := by
  unfold formed bodyFormed
  exact .call (family := .ordinal) .root headFormed (.call .root (rowFormed false) (endingFormed dead)) snapshot
    ⟨head, snapshot.formed, .root, headFormed⟩ (fun _ => rfl)
    (fun site =>
      let current := extendAt .root headFormed snapshot site
      .call (family := .ordinal) .root (rowFormed false) (endingFormed dead) current
        (rowProgram current (reversed site)) (row_compatible current (reversed site))
        (fun child => Supplied.canonical (endingFormed dead)
          (extendAt .root (rowFormed (reversed site)) current child)))

private def frame (dead : Bool) (child : Fin 3) : InstantiationFrame (source := context) (formed dead) :=
  ⟨forgetting, initial child, witness dead (pullSnapshot forgetting (initial child))⟩

private def p0 (dead : Bool) : Ref (frame dead 2) 1 := by cases dead <;> exact ⟨⟨.left .emit, ()⟩⟩
private def p1 (dead : Bool) : Ref (frame dead 2) 1 := by cases dead <;> exact ⟨⟨.right .emit, ()⟩⟩
private def q00 (dead : Bool) : Ref (frame dead 2) 2 := by
  cases dead <;> exact ⟨⟨.left .emit, .captured ⟨0, by decide⟩ .emit, by change Unit; exact ()⟩⟩
private def q01 (dead : Bool) : Ref (frame dead 2) 2 := by
  cases dead <;> exact ⟨⟨.left .emit, .captured ⟨1, by decide⟩ .emit, by change Unit; exact ()⟩⟩
private def q10 (dead : Bool) : Ref (frame dead 2) 2 := by
  cases dead <;> exact ⟨⟨.right .emit, .captured ⟨0, by decide⟩ .emit, by change Unit; exact ()⟩⟩
private def readSecond (dead : Bool) : Has ((code dead).prefixContext context 2)
    (.field 2) (.value .ordinal .root) := by cases dead <;> exact .field rfl .root

theorem distinct_equal_payload_parents :
    (p0 false).originalSnapshot = (p1 false).originalSnapshot ∧
      (p0 false).current ≠ (p1 false).current ∧
      (Expr.field 0).subst forgetting.data.root.raw forgetting.data.image =
        zero.subst forgetting.data.root.raw forgetting.data.image := by
  refine ⟨by rfl', ?_, rfl⟩
  intro same
  have equal := (Ref.current_eq_iff (p0 false) (p1 false)).mp same
  cases equal

theorem actual_second_field_is_nonconstant :
    ((q00 false).currentPacket (readSecond false)).2.val = 0 ∧
      ((q01 false).currentPacket (readSecond false)).2.val = 2 ∧
      ((q10 false).currentPacket (readSecond false)).2.val = 2 := by
  rw [(q00 false).packet, (q01 false).packet, (q10 false).packet]
  exact ⟨by rfl', by rfl', by rfl'⟩

theorem repeated_parent_alias :
    (ParentVector.ownParents (by decide : 1 ≤ 2) (q01 false) 3).currentAt 0 = (p0 false).current ∧
      (ParentVector.ownParents (by decide : 1 ≤ 2) (q01 false) 3).currentAt 1 = (p0 false).current ∧
      (ParentVector.ownParents (by decide : 1 ≤ 2) (q01 false) 3).currentAt 2 = (p0 false).current := by
  exact ⟨rfl, rfl, rfl⟩

theorem empty_parent_vector :
    IsEmpty (Fin ((q00 false).currentPacket (readSecond false)).2.val) ∧
      (ParentVector.ownParents (by decide : 1 ≤ 2) (q00 false) 0).point = q00 false := by
  refine ⟨?_, rfl⟩
  rw [actual_second_field_is_nonconstant.1]
  infer_instance

private def childVector : ChildParentVector (frame false 2) 1 2 (readSecond false) :=
  ⟨q01 false, fun _ => p0 false⟩

theorem dependent_vector_reads_actual_child
    (index : Fin ((q01 false).originalPacket (readSecond false)).2.val) :
    childVector.currentAt (Fin.cast ((q01 false).child_index (readSecond false)).symm index) =
      (p0 false).current := childVector.currentAt_original index

theorem formation_is_retained (dead : Bool) :
    (q01 dead).originalFormation = (q01 dead).originalSnapshot.formed ∧
      (Supplied.prefixTable (formed dead) forgetting 2).targetFormed = (q01 dead).originalFormation :=
  ⟨rfl, (q01 dead).formation_pull⟩

/-- No snapshot differs from a formation certificate of its context (`formation_unique`). -/
theorem formation_identity_unaligned_vacuous {ctx : Context} :
    ¬ ∃ (selected : CtxOK ctx) (snapshot : LawfulPackets ctx), snapshot.formed ≠ selected := by
  rintro ⟨selected, snapshot, different⟩
  exact different (formation_unique _ _)

private def root (dead : Bool) (child : Fin 3) : Ref (frame dead child) 0 := by
  cases dead <;> exact ⟨()⟩

theorem noninjective_pullback_does_not_cancel :
    pullSnapshot forgetting (initial 2) = pullSnapshot forgetting (initial 1) ∧
      initial 2 ≠ initial 1 ∧
      (root false 2).currentSnapshot.lookup .ordinal 0 .root rfl = packet 2 ∧
      (root false 1).currentSnapshot.lookup .ordinal 0 .root rfl = packet 1 := by
  refine ⟨by rfl', ?_, by rfl', by rfl'⟩
  intro same
  have children := congrArg (fun snapshot : LawfulPackets context =>
    (snapshot.lookup .ordinal 0 .root rfl).2.val) same
  change 2 = 1 at children
  cases children

theorem dead_tail_parent_vector :
    (frame true 2).current.bank = [] ∧
      (((frame true 2).current.take 2).bank.query 7).length = 4 ∧
      ((q01 true).currentPacket (readSecond true)).2.val = 2 ∧
      (q01 true).currentSnapshot.root = 1 ∧
      ((q01 true).parent (by decide : 1 ≤ 2)).current = (p0 true).current := by
  refine ⟨by rfl', by rfl', ?_, by rfl', rfl⟩
  rw [(q01 true).packet]
  rfl'

theorem opposite_captures_under_equal_parents :
    (p0 false).originalSnapshot = (p1 false).originalSnapshot ∧
      (headProgram (tailPlan (frame false 2).original (.left .emit))).raw = row false ∧
      (headProgram (tailPlan (frame false 2).original (.right .emit))).raw = row true ∧
      ((q00 false).currentPacket (readSecond false)).2.val ≠
        ((q10 false).currentPacket (readSecond false)).2.val := by
  refine ⟨by rfl', rfl, rfl, ?_⟩
  rw [actual_second_field_is_nonconstant.1, actual_second_field_is_nonconstant.2.2]
  decide

theorem actual_tail_program_is_substituted (site : Scheduled.Site
    (headProgram ((frame false 2).original.subst forgetting (initial 2))).raw) :
    ∃ related, HEq (tailPlan ((frame false 2).original.subst forgetting (initial 2)) site)
      ((tailPlan (frame false 2).original
        ((headSiteCoordinate (frame false 2).original forgetting (initial 2) rfl).symm site)).substAt
        (forgetting.lift .ordinal .root .root)
        (extendAt (forgetting.applyHas (.root : Has context .root (.read .tri)))
          (headProgram ((frame false 2).original.subst forgetting (initial 2))).formed (initial 2) site)
        related) :=
  tailPlan_substitution (frame false 2).original forgetting (initial 2) rfl site

theorem selected_parent_programs_are_actual :
    headProgram (p0 false).currentPlan =
        (headProgram (p0 false).originalPlan).subst (Supplied.prefixTable (formed false) forgetting 1) ∧
      headProgram (p1 false).currentPlan =
        (headProgram (p1 false).originalPlan).subst (Supplied.prefixTable (formed false) forgetting 1) := by
  exact ⟨by rfl', by rfl'⟩

theorem dead_cut_selects_actual_empty_plan :
    (headProgram (q01 true).originalPlan).raw = .empty ∧
      (headProgram (q01 true).currentPlan).raw = .empty ∧
      HEq (q01 true).currentPlan
        ((q01 true).originalPlan.substAt (Supplied.prefixTable (formed true) forgetting 2)
          (q01 true).currentSnapshot (q01 true).snapshot_pull) :=
  ⟨by rfl', by rfl', (q01 true).plan_substitution⟩

private def twiceOriginal : Supplied (formed false)
    (pullSnapshot forgetting (pullSnapshot forgetting (initial 2))) :=
  witness false (pullSnapshot forgetting (pullSnapshot forgetting (initial 2)))
private def twiceReference : CutRef twiceOriginal 2 :=
  ⟨.left .emit, .captured ⟨1, by decide⟩ .emit, by change Unit; exact ()⟩

theorem two_nonidentity_stages_keep_coordinates :
    forgetting.data ≠ (TypedSubst.id contextFormed).data ∧
      twiceOriginal.substCutComparison forgetting forgetting (initial 2) 2
        ((twiceOriginal.cutPullEquivAt (forgetting.comp forgetting) (initial 2)
          (pullSnapshot_composition_eq forgetting forgetting (initial 2)) 2).symm twiceReference) =
        ((twiceOriginal.subst forgetting (pullSnapshot forgetting (initial 2))).cutPullEquivAt
          forgetting (initial 2) rfl 2).symm
          ((twiceOriginal.cutPullEquivAt forgetting (pullSnapshot forgetting (initial 2)) rfl 2).symm twiceReference) := by
  refine ⟨?_, composition_coordinate forgetting forgetting (initial 2) twiceOriginal 2 twiceReference⟩
  intro same
  have image := congrArg (fun table => (table.lookup (⟨0, by decide⟩ : Fin context.length)).raw) same
  change zero = Expr.field 0 at image
  cases image

private abbrev compositionCode : Code := .call .ordinal .root head (.call .ordinal .root firstCode .done)
private def compositionFormed : Formed context compositionCode :=
  .call .root headFormed (.call .root firstFormed .done)
private def compositionRead : Has (compositionCode.prefixContext context 2)
    (.field 2) (.value .ordinal .root) := .field rfl .root
private def compositeFrame : InstantiationFrame (source := context) compositionFormed :=
  ⟨forgetting.comp forgetting, initial 2,
    Supplied.canonical compositionFormed (pullSnapshot (forgetting.comp forgetting) (initial 2))⟩
private def compositePoint : Ref compositeFrame 2 := ⟨⟨.left .emit, .emit, ()⟩⟩

theorem composite_action_reads_actual_fresh_field :
    (compositePoint.currentPacket compositionRead).2.val = 0 := by
  rw [compositePoint.packet]
  rfl'

theorem selected_capture_indices_survive (site : Scheduled.Site (row false)) :
    (Scheduled.Site.substEquiv (row false)
      (forgetting.lift .ordinal .root .root).data.root.raw
      (forgetting.lift .ordinal .root .root).data.image site).captureIndices = site.captureIndices :=
  site.captureIndices_substitution _ _

private abbrev sharedChild : Scheduled.Code := .emit 0 zero
private abbrev sharedCaptures : Scheduled.Code := .joinCaptured [(0, sharedChild), (0, sharedChild)]
private def sharedFirst : Scheduled.Site sharedCaptures := .captured 0 .emit
private def sharedSecond : Scheduled.Site sharedCaptures := .captured 1 .emit

theorem shared_syntax_keeps_distinct_uses :
    (Scheduled.Site.substEquiv sharedCaptures forgetting.data.root.raw forgetting.data.image sharedFirst) ≠
      (Scheduled.Site.substEquiv sharedCaptures forgetting.data.root.raw forgetting.data.image sharedSecond) ∧
      (Scheduled.Site.substEquiv sharedCaptures forgetting.data.root.raw forgetting.data.image sharedFirst).captureIndices = [0] ∧
      (Scheduled.Site.substEquiv sharedCaptures forgetting.data.root.raw forgetting.data.image sharedSecond).captureIndices = [1] := by
  refine ⟨?_, sharedFirst.captureIndices_substitution _ _, sharedSecond.captureIndices_substitution _ _⟩
  intro same
  have old := (Scheduled.Site.substEquiv sharedCaptures forgetting.data.root.raw forgetting.data.image).injective same
  have indices := congrArg Scheduled.Site.captureIndices old
  change [0] = [1] at indices
  cases indices

private def identityFrame : InstantiationFrame (source := context) (formed true) :=
  ⟨TypedSubst.id contextFormed, initial 2,
    witness true (pullSnapshot (TypedSubst.id contextFormed) (initial 2))⟩
private def identityPoint : Ref identityFrame 2 :=
  ⟨⟨.left .emit, .captured ⟨1, by decide⟩ .emit, by change Unit; exact ()⟩⟩

private theorem identityHeadRaw : (headProgram identityFrame.current).raw = head := by
  change head.subst (TypedSubst.id contextFormed).data.root.raw
    (TypedSubst.id contextFormed).data.image = head
  exact headFormed.subst_id_scoped

theorem identity_keeps_actual_dead_cut :
    (initial 2).formed = contextFormed ∧
      identityFrame.current.bank = [] ∧
      (Equiv.cast (congrArg Scheduled.Site identityHeadRaw))
        (headSite identityFrame.current 1 identityPoint.current) = .left .emit ∧
      (identityPoint.currentPacket (readSecond true)).2.val = 2 ∧
      (identityFrame.current.take 2).release identityPoint.current = 0 := by
  refine ⟨rfl, by rfl', ?_, ?_, ?_⟩
  · have selected := headSite_pull identityFrame.original identityFrame.table identityFrame.snapshot rfl 1 identityPoint.current
    change headSite identityFrame.original 1
      ((identityFrame.coordinate 2).symm (identityFrame.coordinate 2 identityPoint.original)) = _ at selected
    rw [identityFrame.coordinate_inverse] at selected
    change (.left .emit : Scheduled.Site head) =
      (Scheduled.Site.substEquiv head (TypedSubst.id contextFormed).data.root.raw
        (TypedSubst.id contextFormed).data.image).symm
        (headSite identityFrame.current 1 identityPoint.current) at selected
    have forward := congrArg
      (Scheduled.Site.substEquiv head (TypedSubst.id contextFormed).data.root.raw
        (TypedSubst.id contextFormed).data.image) selected
    rw [Equiv.apply_symm_apply] at forward
    rw [← forward]
    exact Scheduled.Site.substEquiv_id headFormed contextFormed (.left .emit)
  · rw [identityPoint.packet]
    rfl'
  · rfl'


end Minerva.Affect.DependentCode.Nested.OwnerViewExamples

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.distinct_equal_payload_parents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.distinct_equal_payload_parents

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.actual_second_field_is_nonconstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.actual_second_field_is_nonconstant

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.repeated_parent_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.repeated_parent_alias

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.empty_parent_vector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.empty_parent_vector

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.dependent_vector_reads_actual_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.dependent_vector_reads_actual_child

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.formation_is_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.formation_is_retained

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.formation_identity_unaligned_vacuous' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.formation_identity_unaligned_vacuous

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.noninjective_pullback_does_not_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.noninjective_pullback_does_not_cancel

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.dead_tail_parent_vector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.dead_tail_parent_vector

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.opposite_captures_under_equal_parents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.opposite_captures_under_equal_parents

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.actual_tail_program_is_substituted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.actual_tail_program_is_substituted

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.selected_parent_programs_are_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.selected_parent_programs_are_actual

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.dead_cut_selects_actual_empty_plan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.dead_cut_selects_actual_empty_plan

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.two_nonidentity_stages_keep_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.two_nonidentity_stages_keep_coordinates

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.composite_action_reads_actual_fresh_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.composite_action_reads_actual_fresh_field

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.selected_capture_indices_survive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.selected_capture_indices_survive

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.shared_syntax_keeps_distinct_uses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.shared_syntax_keeps_distinct_uses

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerViewExamples.identity_keeps_actual_dead_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerViewExamples.identity_keeps_actual_dead_cut
