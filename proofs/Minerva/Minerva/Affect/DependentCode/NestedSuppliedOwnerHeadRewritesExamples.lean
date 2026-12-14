import Minerva.Affect.DependentCode.NestedSuppliedOwnerHeadRewrites

/-! Nonidentity head rotation keeps captured uses, actual tails and live dead-tail cuts. -/

namespace Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples

open Minerva.Affect.ScheduleBank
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

private abbrev headLeaf : Scheduled.Code := .emit 0 (.field 0)
private abbrev headA : Scheduled.Code := .joinCaptured [(0, headLeaf), (0, headLeaf)]
private abbrev headB : Scheduled.Code := .joinCaptured [(0, .emit 0 zero)]
private abbrev headC : Scheduled.Code := .joinCaptured [(7, .emit 0 zero)]
private abbrev head : Scheduled.Code := .choice (.choice headA headB) headC
private def headAFormed : Scheduled.Formed context .ordinal .root headA := .joinCaptured (by
  intro child member
  have same : child = (0, headLeaf) := by simpa [headA] using member
  cases same
  exact .emit (.field rfl .root))
private def headBFormed : Scheduled.Formed context .ordinal .root headB := .joinCaptured (by
  intro child member
  have same : child = (0, Scheduled.Code.emit 0 zero) := by simpa [headB] using member
  cases same
  exact .emit (.ordinalZero .root))
private def headCFormed : Scheduled.Formed context .ordinal .root headC := .joinCaptured (by
  intro child member
  have same : child = (7, Scheduled.Code.emit 0 zero) := by simpa [headC] using member
  cases same
  exact .emit (.ordinalZero .root))
private def headFormed : Scheduled.Formed context .ordinal .root head :=
  .choice (.choice headAFormed headBFormed) headCFormed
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
  | .left (.left _) => false
  | .left (.right _) => true
  | .right _ => false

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

private def pA (dead : Bool) : Ref (frame dead 2) 1 := by
  cases dead <;> exact ⟨⟨.left (.left (.captured 0 .emit)), ()⟩⟩
private def pASecond (dead : Bool) : Ref (frame dead 2) 1 := by
  cases dead <;> exact ⟨⟨.left (.left (.captured 1 .emit)), ()⟩⟩
private def pB (dead : Bool) : Ref (frame dead 2) 1 := by
  cases dead <;> exact ⟨⟨.left (.right (.captured 0 .emit)), ()⟩⟩
private def pC (dead : Bool) : Ref (frame dead 2) 1 := by
  cases dead <;> exact ⟨⟨.right (.captured 0 .emit), ()⟩⟩

private def qA0 (dead : Bool) : Ref (frame dead 2) 2 := by
  cases dead <;> exact ⟨⟨.left (.left (.captured 0 .emit)), .captured ⟨0, by decide⟩ .emit, by change Unit; exact ()⟩⟩
private def qA1 (dead : Bool) : Ref (frame dead 2) 2 := by
  cases dead <;> exact ⟨⟨.left (.left (.captured 0 .emit)), .captured ⟨1, by decide⟩ .emit, by change Unit; exact ()⟩⟩
private def qB0 (dead : Bool) : Ref (frame dead 2) 2 := by
  cases dead <;> exact ⟨⟨.left (.right (.captured 0 .emit)), .captured ⟨0, by decide⟩ .emit, by change Unit; exact ()⟩⟩
private def qB1 (dead : Bool) : Ref (frame dead 2) 2 := by
  cases dead <;> exact ⟨⟨.left (.right (.captured 0 .emit)), .captured ⟨1, by decide⟩ .emit, by change Unit; exact ()⟩⟩
private def qC1 (dead : Bool) : Ref (frame dead 2) 2 := by
  cases dead <;> exact ⟨⟨.right (.captured 0 .emit), .captured ⟨1, by decide⟩ .emit, by change Unit; exact ()⟩⟩

private def pARotated : Ref (frame false 2).reassociateHead 1 :=
  ⟨⟨.left (.captured 0 .emit), ()⟩⟩
private def pBRotated : Ref (frame false 2).reassociateHead 1 :=
  ⟨⟨.right (.left (.captured 0 .emit)), ()⟩⟩
private def pCRotated : Ref (frame false 2).reassociateHead 1 :=
  ⟨⟨.right (.right (.captured 0 .emit)), ()⟩⟩

private def readSecond (dead : Bool) : Has ((code dead).prefixContext context 2)
    (.field 2) (.value .ordinal .root) := by cases dead <;> exact .field rfl .root

private theorem twoSize : ((qA1 false).originalPacket (readSecond false)).2.val = 2 := by rfl'
private theorem zeroSize : ((qA0 false).originalPacket (readSecond false)).2.val = 0 := by rfl'

private def aliases : ParentVector (frame false 2) 1 2 3 :=
  ⟨qA1 false, ![pA false, pB false, pA false]⟩
private def childrenTwo : ChildParentVector (frame false 2) 1 2 (readSecond false) :=
  ⟨qA1 false, fun index => ![pA false, pB false] (Fin.cast twoSize index)⟩
private def childrenZero : ChildParentVector (frame false 2) 1 2 (readSecond false) :=
  ⟨qA0 false, fun index => Fin.elim0 (Fin.cast zeroSize index)⟩

private abbrev currentHead : Scheduled.Code :=
  .choice (.joinCaptured [(0, .emit 0 zero), (0, .emit 0 zero)])
    (.choice (.joinCaptured [(0, .emit 0 zero)]) (.joinCaptured [(7, .emit 0 zero)]))
private theorem currentHead_raw :
    (headProgram (frame false 2).reassociateHead.current).raw = currentHead := by rfl'
private def currentARotated : Scheduled.Site (headProgram (frame false 2).reassociateHead.current).raw :=
  (Equiv.cast (congrArg Scheduled.Site currentHead_raw)).symm
    (.left (.captured 0 .emit) : Scheduled.Site currentHead)
private def currentBRotated : Scheduled.Site (headProgram (frame false 2).reassociateHead.current).raw :=
  (Equiv.cast (congrArg Scheduled.Site currentHead_raw)).symm
    (.right (.left (.captured 0 .emit)) : Scheduled.Site currentHead)
private def currentCRotated : Scheduled.Site (headProgram (frame false 2).reassociateHead.current).raw :=
  (Equiv.cast (congrArg Scheduled.Site currentHead_raw)).symm
    (.right (.right (.captured 0 .emit)) : Scheduled.Site currentHead)

private theorem zeroToken_eq {ctx : Context} {raw : Code} {formed : Formed ctx raw}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (first second : CutRef supplied 0) : first = second := by
  cases supplied <;> cases first <;> cases second <;> rfl

private theorem cutOne_eq {ctx : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed ctx (.call family origin producer continuation)} {snapshot : LawfulPackets ctx}
    (supplied : Supplied formed snapshot) (first second : CutRef supplied 1)
    (same : headSite supplied 0 first = headSite supplied 0 second) : first = second := by
  cases supplied with
  | call annotation prescribed body snapshot actual compatible next =>
      rcases first with ⟨firstSite, firstTail⟩
      rcases second with ⟨secondSite, secondTail⟩
      change firstSite = secondSite at same
      cases same
      exact congrArg (Sigma.mk firstSite) (zeroToken_eq (next firstSite) firstTail secondTail)

private theorem ref_eq {source target : Context} {raw : Code} {formed : Formed target raw}
    {frame : InstantiationFrame (source := source) formed} {depth : Nat}
    (first second : Ref frame depth) (same : first.original = second.original) : first = second := by
  cases first
  cases second
  cases same
  rfl

private theorem rotationA : (frame false 2).reassociateHeadRefs 1 (pA false) = pARotated := by
  apply ref_eq
  rw [Ref.reassociateHead_original]
  apply cutOne_eq (frame false 2).reassociateHead.original
  rfl'

private theorem rotationB : (frame false 2).reassociateHeadRefs 1 (pB false) = pBRotated := by
  apply ref_eq
  rw [Ref.reassociateHead_original]
  apply cutOne_eq (frame false 2).reassociateHead.original
  rfl'

private theorem rotationC : (frame false 2).reassociateHeadRefs 1 (pC false) = pCRotated := by
  apply ref_eq
  rw [Ref.reassociateHead_original]
  apply cutOne_eq (frame false 2).reassociateHead.original
  rfl'

private theorem currentHead_coordinate (reference : Ref (frame false 2).reassociateHead 1) :
    headSite (frame false 2).reassociateHead.current 0 reference.current =
      headSiteCoordinate (frame false 2).reassociateHead.original
        (frame false 2).reassociateHead.table (frame false 2).reassociateHead.snapshot rfl
          (headSite (frame false 2).reassociateHead.original 0 reference.original) := by
  let changed := (frame false 2).reassociateHead
  have pulled := headSite_pull changed.original changed.table changed.snapshot rfl 0 reference.current
  change headSite changed.original 0
      ((changed.coordinate 1).symm (changed.coordinate 1 reference.original)) = _ at pulled
  rw [changed.coordinate_inverse] at pulled
  have forward := congrArg (headSiteCoordinate changed.original changed.table changed.snapshot rfl) pulled
  rw [Equiv.apply_symm_apply] at forward
  exact forward.symm

private theorem sites_cast {first second : Scheduled.Code} (same : first = second) :
    (Scheduled.sites first).map (Equiv.cast (congrArg Scheduled.Site same)) = Scheduled.sites second := by
  cases same
  exact List.map_id _

private theorem headCoordinate_sites {source target : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    {formed : Formed target (.call family origin producer continuation)}
    {original : LawfulPackets target} (supplied : Supplied formed original)
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (same : pullSnapshot table snapshot = original) :
    (Scheduled.sites (headProgram supplied).raw).map (headSiteCoordinate supplied table snapshot same) =
      Scheduled.sites (headProgram (supplied.substAt table snapshot same)).raw := by
  let rawSame := congrArg Scheduled.Program.raw (headProgram_substitution supplied table snapshot same)
  let castSites := (Equiv.cast (congrArg Scheduled.Site rawSame)).symm
  have mapped := congrArg (List.map castSites)
    (Scheduled.sites_substitution (headProgram supplied).raw table.data.root.raw table.data.image)
  calc
    _ = List.map castSites (List.map (Scheduled.Site.substEquiv (headProgram supplied).raw
          table.data.root.raw table.data.image) (Scheduled.sites (headProgram supplied).raw)) :=
        List.map_map.symm
    _ = _ := mapped
    _ = _ := sites_cast rawSame.symm

private theorem currentCoordinate_sites :
    (Scheduled.sites (headProgram (frame false 2).reassociateHead.original).raw).map
      (fun site => (Equiv.cast (congrArg Scheduled.Site currentHead_raw))
        (headSiteCoordinate (frame false 2).reassociateHead.original
          (frame false 2).reassociateHead.table (frame false 2).reassociateHead.snapshot rfl site)) =
      Scheduled.sites currentHead := by
  calc
    _ = List.map (Equiv.cast (congrArg Scheduled.Site currentHead_raw))
          (List.map (headSiteCoordinate (frame false 2).reassociateHead.original
            (frame false 2).reassociateHead.table (frame false 2).reassociateHead.snapshot rfl)
              (Scheduled.sites (headProgram (frame false 2).reassociateHead.original).raw)) :=
        List.map_map.symm
    _ = _ := congrArg (List.map (Equiv.cast (congrArg Scheduled.Site currentHead_raw)))
      (headCoordinate_sites (frame false 2).reassociateHead.original
        (frame false 2).reassociateHead.table (frame false 2).reassociateHead.snapshot rfl)
    _ = _ := sites_cast currentHead_raw

private theorem currentRotationA :
    headSite (frame false 2).reassociateHead.current 0
      ((frame false 2).reassociateHeadRefs 1 (pA false)).current = currentARotated := by
  rw [rotationA, currentHead_coordinate]
  apply (Equiv.cast (congrArg Scheduled.Site currentHead_raw)).injective
  have ordered := congrArg (fun sites => sites[0]?) currentCoordinate_sites
  have range2 : List.finRange 2 = [0, 1] := by decide
  have range1 : List.finRange 1 = [0] := by decide
  change (List.map _ (Scheduled.sites (.choice headA (.choice headB headC))))[0]? =
    (Scheduled.sites currentHead)[0]? at ordered
  simp [Scheduled.sites, headA, headB, headC, headLeaf, currentHead, range2, range1] at ordered
  exact ordered.trans
    ((Equiv.cast (congrArg Scheduled.Site currentHead_raw)).apply_symm_apply
      (.left (.captured 0 .emit) : Scheduled.Site currentHead)).symm

private theorem currentRotationB :
    headSite (frame false 2).reassociateHead.current 0
      ((frame false 2).reassociateHeadRefs 1 (pB false)).current = currentBRotated := by
  rw [rotationB, currentHead_coordinate]
  apply (Equiv.cast (congrArg Scheduled.Site currentHead_raw)).injective
  have ordered := congrArg (fun sites => sites[2]?) currentCoordinate_sites
  have range2 : List.finRange 2 = [0, 1] := by decide
  have range1 : List.finRange 1 = [0] := by decide
  change (List.map _ (Scheduled.sites (.choice headA (.choice headB headC))))[2]? =
    (Scheduled.sites currentHead)[2]? at ordered
  simp [Scheduled.sites, headA, headB, headC, headLeaf, currentHead, range2, range1] at ordered
  exact ordered.trans
    ((Equiv.cast (congrArg Scheduled.Site currentHead_raw)).apply_symm_apply
      (.right (.left (.captured 0 .emit)) : Scheduled.Site currentHead)).symm

private theorem currentRotationC :
    headSite (frame false 2).reassociateHead.current 0
      ((frame false 2).reassociateHeadRefs 1 (pC false)).current = currentCRotated := by
  rw [rotationC, currentHead_coordinate]
  apply (Equiv.cast (congrArg Scheduled.Site currentHead_raw)).injective
  have ordered := congrArg (fun sites => sites[3]?) currentCoordinate_sites
  have range2 : List.finRange 2 = [0, 1] := by decide
  have range1 : List.finRange 1 = [0] := by decide
  change (List.map _ (Scheduled.sites (.choice headA (.choice headB headC))))[3]? =
    (Scheduled.sites currentHead)[3]? at ordered
  simp [Scheduled.sites, headA, headB, headC, headLeaf, currentHead, range2, range1] at ordered
  exact ordered.trans
    ((Equiv.cast (congrArg Scheduled.Site currentHead_raw)).apply_symm_apply
      (.right (.right (.captured 0 .emit)) : Scheduled.Site currentHead)).symm

private theorem old_current_captures (reference : Ref (frame false 2) 1) :
    (headSite (frame false 2).current 0 reference.current).captureIndices =
      (headSite (frame false 2).original 0 reference.original).captureIndices := by
  let currentFrame := frame false 2
  have same := headSite_capture_indices currentFrame.original currentFrame.table currentFrame.snapshot rfl
    0 reference.current
  change _ = (headSite currentFrame.original 0
    ((currentFrame.coordinate 1).symm (currentFrame.coordinate 1 reference.original))).captureIndices at same
  rw [currentFrame.coordinate_inverse] at same
  exact same

private theorem old_current_bank_empty : (frame true 2).current.bank = [] := by
  have bank := (frame true 2).original.bank_substitution forgetting (initial 2)
  change Bank.map _ (frame true 2).current.bank = (frame true 2).original.bank at bank
  have empty : (frame true 2).original.bank = [] := by rfl'
  rw [empty] at bank
  exact List.map_eq_nil_iff.mp bank

private theorem cut_early_length : (((frame true 2).current.take 2).bank.query 0).length = 6 := by
  rw [← (frame true 2).coordinate_query, List.length_map]
  rfl'

private theorem cut_late_length : (((frame true 2).current.take 2).bank.query 7).length = 8 := by
  rw [← (frame true 2).coordinate_query, List.length_map]
  rfl'

private theorem old_release_early : ((frame true 2).current.take 2).release (qA1 true).current = 0 := by
  rw [show (qA1 true).current = (frame true 2).coordinate 2 (qA1 true).original from rfl,
    (frame true 2).coordinate_release]
  rfl'

private theorem old_release_late : ((frame true 2).current.take 2).release (qC1 true).current = 7 := by
  rw [show (qC1 true).current = (frame true 2).coordinate 2 (qC1 true).original from rfl,
    (frame true 2).coordinate_release]
  rfl'
theorem actual_head_rotation :
    (frame false 2).reassociateHeadRefs 1 (pA false) = pARotated ∧
      (frame false 2).reassociateHeadRefs 1 (pB false) = pBRotated ∧
      (frame false 2).reassociateHeadRefs 1 (pC false) = pCRotated ∧
      ((frame false 2).reassociateHeadRefs 1).symm pARotated = pA false ∧
      ((frame false 2).reassociateHeadRefs 1).symm pBRotated = pB false ∧
      ((frame false 2).reassociateHeadRefs 1).symm pCRotated = pC false ∧
      headSite (frame false 2).reassociateHead.current 0
        ((frame false 2).reassociateHeadRefs 1 (pA false)).current = currentARotated ∧
      headSite (frame false 2).reassociateHead.current 0
        ((frame false 2).reassociateHeadRefs 1 (pB false)).current = currentBRotated ∧
      headSite (frame false 2).reassociateHead.current 0
        ((frame false 2).reassociateHeadRefs 1 (pC false)).current = currentCRotated := by
  refine ⟨rotationA, rotationB, rotationC, ?_, ?_, ?_, currentRotationA, currentRotationB, currentRotationC⟩
  · rw [← rotationA]; exact Ref.reassociateHead_inverse _
  · rw [← rotationB]; exact Ref.reassociateHead_inverse _
  · rw [← rotationC]; exact Ref.reassociateHead_inverse _

private theorem collided_parents_stay_distinct :
    ((frame false 2).reassociateHeadRefs 1 (pA false)).current ≠
      ((frame false 2).reassociateHeadRefs 1 (pB false)).current := by
  intro same
  have old := (Ref.reassociateHead_eq_iff (pA false) (pB false)).mp ((Ref.current_eq_iff _ _).mp same)
  have branches := congrArg (fun reference : Ref (frame false 2) 1 => reversed reference.original.1) old
  change false = true at branches
  cases branches

theorem current_rotation_commutes_with_forgetting :
    (frame true 2).reassociateHead.coordinate 2
        ((frame true 2).original.reassociateHeadCutEquiv 2 (qB0 true).original) =
      (frame true 2).original.reassociateHeadSubstCutEquiv forgetting (initial 2) 2
        ((frame true 2).current.reassociateHeadCutEquiv 2 (qB0 true).current) ∧
      (Expr.field 0).subst forgetting.data.root.raw forgetting.data.image =
        zero.subst forgetting.data.root.raw forgetting.data.image ∧
      (pA false).originalSnapshot = (pB false).originalSnapshot ∧
      ((frame false 2).reassociateHeadRefs 1 (pA false)).current ≠
        ((frame false 2).reassociateHeadRefs 1 (pB false)).current :=
  ⟨Ref.reassociateHead_square (qB0 true), rfl, by rfl', collided_parents_stay_distinct⟩

theorem equal_parents_keep_opposite_actual_tails :
    (pA false).originalSnapshot = (pB false).originalSnapshot ∧
      HEq ((frame false 2).reassociateHeadRefs 1 (pA false)).originalPlan (pA false).originalPlan ∧
      HEq ((frame false 2).reassociateHeadRefs 1 (pB false)).originalPlan (pB false).originalPlan ∧
      (headProgram (pA false).originalPlan).raw = row false ∧
      (headProgram (pB false).originalPlan).raw = row true ∧
      (((frame false 2).reassociateHeadRefs 2 (qA0 false)).currentPacket (readSecond false)).2.val = 0 ∧
      (((frame false 2).reassociateHeadRefs 2 (qA1 false)).currentPacket (readSecond false)).2.val = 2 ∧
      (((frame false 2).reassociateHeadRefs 2 (qB0 false)).currentPacket (readSecond false)).2.val = 2 ∧
      (((frame false 2).reassociateHeadRefs 2 (qB1 false)).currentPacket (readSecond false)).2.val = 0 := by
  refine ⟨by rfl', Ref.reassociateHead_originalPlan _, Ref.reassociateHead_originalPlan _,
    rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [Ref.reassociateHead_currentPacket, (qA0 false).packet]; rfl'
  · rw [Ref.reassociateHead_currentPacket, (qA1 false).packet]; rfl'
  · rw [Ref.reassociateHead_currentPacket, (qB0 false).packet]; rfl'
  · rw [Ref.reassociateHead_currentPacket, (qB1 false).packet]; rfl'

theorem arbitrary_alias_vector_keeps_incidence :
    aliases.reassociateHead.currentAt 0 = ((frame false 2).reassociateHeadRefs 1 (pA false)).current ∧
      aliases.reassociateHead.currentAt 1 = ((frame false 2).reassociateHeadRefs 1 (pB false)).current ∧
      aliases.reassociateHead.currentAt 2 = aliases.reassociateHead.currentAt 0 ∧
      aliases.reassociateHead.currentAt 0 ≠ aliases.reassociateHead.currentAt 1 ∧
      aliases.reassociateHead.point = (frame false 2).reassociateHeadRefs 2 (qA1 false) :=
  ⟨rfl, rfl, rfl, collided_parents_stay_distinct, rfl⟩

theorem explicit_zero_vector_keeps_its_point :
    (ParentVector.ownParents (by decide : 1 ≤ 2) (qA1 false) 0).reassociateHead.point =
        (frame false 2).reassociateHeadRefs 2 (qA1 false) ∧
      (((frame false 2).reassociateHeadRefs 2 (qA1 false)).currentPacket (readSecond false)).2.val = 2 := by
  refine ⟨rfl, ?_⟩
  rw [Ref.reassociateHead_currentPacket, (qA1 false).packet]
  rfl'

theorem dependent_vector_keeps_actual_child :
    (childrenTwo.point.originalPacket (readSecond false)).2.val = 2 ∧
      (childrenTwo.reassociateHead.point.currentPacket (readSecond false)).2.val = 2 ∧
      ∀ index : Fin (childrenTwo.point.originalPacket (readSecond false)).2.val,
      childrenTwo.reassociateHead.currentAt
        (Fin.cast (childrenTwo.reassociateHead.point.child_index (readSecond false)).symm
          (Fin.cast (congrArg (fun packet : Packet .ordinal => packet.2.val)
            (Ref.reassociateHead_originalPacket childrenTwo.point (readSecond false))).symm index)) =
        ((frame false 2).reassociateHeadRefs 1 (childrenTwo.parents index)).current := by
  refine ⟨twoSize, ?_, ?_⟩
  · change (((frame false 2).reassociateHeadRefs 2 (qA1 false)).currentPacket (readSecond false)).2.val = 2
    rw [Ref.reassociateHead_currentPacket, (qA1 false).packet]
    rfl'
  · intro index
    rw [ChildParentVector.currentAt_original, ChildParentVector.reassociateHead_parents]

theorem dependent_zero_vector_is_empty :
    (childrenZero.reassociateHead.point.originalPacket (readSecond false)).2.val = 0 ∧
      (childrenZero.reassociateHead.point.currentPacket (readSecond false)).2.val = 0 ∧
      IsEmpty (Fin (childrenZero.reassociateHead.point.currentPacket (readSecond false)).2.val) := by
  have original : (childrenZero.reassociateHead.point.originalPacket (readSecond false)).2.val = 0 := by
    change (((frame false 2).reassociateHeadRefs 2 (qA0 false)).originalPacket (readSecond false)).2.val = 0
    rw [Ref.reassociateHead_originalPacket]
    rfl'
  have current : (childrenZero.reassociateHead.point.currentPacket (readSecond false)).2.val = 0 := by
    change (((frame false 2).reassociateHeadRefs 2 (qA0 false)).currentPacket (readSecond false)).2.val = 0
    rw [Ref.reassociateHead_currentPacket, (qA0 false).packet]
    rfl'
  refine ⟨original, current, ?_⟩
  rw [current]
  infer_instance

theorem dead_tail_rotation_keeps_live_cuts :
    (frame true 2).reassociateHead.current.bank = [] ∧
      (((frame true 2).reassociateHead.current.take 2).bank.query 0).length = 6 ∧
      (((frame true 2).reassociateHead.current.take 2).bank.query 7).length = 8 ∧
      ((frame true 2).reassociateHead.current.take 2).release
        ((frame true 2).reassociateHeadRefs 2 (qA1 true)).current = 0 ∧
      ((frame true 2).reassociateHead.current.take 2).release
        ((frame true 2).reassociateHeadRefs 2 (qC1 true)).current = 7 ∧
      ((frame true 2).reassociateHeadRefs 2 (qC1 true)).parent (by decide : 1 ≤ 2) =
        (frame true 2).reassociateHeadRefs 1 (pC true) ∧
      ((frame true 2).reassociateHeadRefs 2).symm
        ((frame true 2).reassociateHeadRefs 2 (qC1 true)) = qC1 true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Ref.reassociateHead_parent _ _, Ref.reassociateHead_inverse _⟩
  · rw [← (frame true 2).reassociateHeadCurrentTransport.bank]
    rw [old_current_bank_empty]
    rfl
  · rw [← (frame true 2).reassociateHead_currentQuery]
    rw [List.length_map]
    exact cut_early_length
  · rw [← (frame true 2).reassociateHead_currentQuery]
    rw [List.length_map]
    exact cut_late_length
  · rw [Ref.reassociateHead_currentRelease]
    exact old_release_early
  · rw [Ref.reassociateHead_currentRelease]
    exact old_release_late

theorem shared_capture_uses_keep_indices :
    (headSite (frame false 2).reassociateHead.original 0
        ((frame false 2).reassociateHeadRefs 1 (pA false)).original).captureIndices = [0] ∧
      (headSite (frame false 2).reassociateHead.original 0
        ((frame false 2).reassociateHeadRefs 1 (pASecond false)).original).captureIndices = [1] ∧
      (headSite (frame false 2).reassociateHead.current 0
        ((frame false 2).reassociateHeadRefs 1 (pA false)).current).captureIndices = [0] ∧
      (headSite (frame false 2).reassociateHead.current 0
        ((frame false 2).reassociateHeadRefs 1 (pASecond false)).current).captureIndices = [1] ∧
      (frame false 2).reassociateHeadRefs 1 (pA false) ≠
        (frame false 2).reassociateHeadRefs 1 (pASecond false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Ref.reassociateHead_originalCaptures]; rfl'
  · rw [Ref.reassociateHead_originalCaptures]; rfl'
  · rw [Ref.reassociateHead_currentCaptures, old_current_captures]; rfl'
  · rw [Ref.reassociateHead_currentCaptures, old_current_captures]; rfl'
  · intro same
    have old := (Ref.reassociateHead_eq_iff _ _).mp same
    have indices := congrArg (fun reference : Ref (frame false 2) 1 => reference.original.1.captureIndices) old
    change [0] = [1] at indices
    cases indices

theorem current_source_and_formation_are_retained :
    ((frame false 2).reassociateHeadRefs 2 (qA1 false)).currentSnapshot = (qA1 false).currentSnapshot ∧
      ((frame false 2).reassociateHeadRefs 2 (qA1 false)).originalSnapshot = (qA1 false).originalSnapshot ∧
      (((frame false 2).reassociateHeadRefs 2 (qA1 false)).currentSnapshot.lookup .ordinal 0 .root rfl).2.val = 2 ∧
      (((frame false 2).reassociateHeadRefs 2 (qA1 false)).originalSnapshot.lookup .ordinal 0 .root rfl).2.val = 0 ∧
      ((frame false 2).reassociateHeadRefs 2 (qA1 false)).originalFormation = (qA1 false).originalFormation ∧
      ((frame false 2).reassociateHeadRefs 2 (qA1 false)).currentSnapshot.formed =
        (qA1 false).currentSnapshot.formed := by
  refine ⟨Ref.reassociateHead_currentSnapshot _, Ref.reassociateHead_originalSnapshot _, ?_, ?_,
    (Ref.reassociateHead_formation _).1, (Ref.reassociateHead_formation _).2⟩
  · rw [Ref.reassociateHead_currentSnapshot]; rfl'
  · rw [Ref.reassociateHead_originalSnapshot]; rfl'

private theorem suffixOriginal :
    (headProgram (qA1 true).originalPlan).raw = .empty := by rfl'

private def substitutedSuffix := (qA1 true).originalPlan.substAt
  (Supplied.prefixTable (formed true) forgetting 2) (qA1 true).currentSnapshot (qA1 true).snapshot_pull

private theorem suffixCurrent_substitution : HEq (qA1 true).currentPlan substitutedSuffix :=
  (qA1 true).plan_substitution

private theorem substitutedSuffix_empty : (headProgram substitutedSuffix).raw = .empty := by
  have same := congrArg Scheduled.Program.raw
    (headProgram_substitution (qA1 true).originalPlan
      (Supplied.prefixTable (formed true) forgetting 2) (qA1 true).currentSnapshot (qA1 true).snapshot_pull)
  apply same.trans
  change (headProgram (qA1 true).originalPlan).raw.subst _ _ = .empty
  rw [suffixOriginal]
  exact Scheduled.Code.subst_empty _ _

theorem live_cut_keeps_actual_empty_suffix :
    HEq ((frame true 2).reassociateHeadRefs 2 (qA1 true)).originalPlan (qA1 true).originalPlan ∧
      HEq ((frame true 2).reassociateHeadRefs 2 (qA1 true)).currentPlan (qA1 true).currentPlan ∧
      (headProgram (qA1 true).originalPlan).raw = .empty ∧
      HEq (qA1 true).currentPlan substitutedSuffix ∧
      (headProgram substitutedSuffix).raw = .empty :=
  ⟨Ref.reassociateHead_originalPlan _, Ref.reassociateHead_currentPlan _, suffixOriginal,
    suffixCurrent_substitution, substitutedSuffix_empty⟩

end Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.actual_head_rotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.actual_head_rotation

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.current_rotation_commutes_with_forgetting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.current_rotation_commutes_with_forgetting

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.equal_parents_keep_opposite_actual_tails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.equal_parents_keep_opposite_actual_tails

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.arbitrary_alias_vector_keeps_incidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.arbitrary_alias_vector_keeps_incidence

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.explicit_zero_vector_keeps_its_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.explicit_zero_vector_keeps_its_point

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.dependent_vector_keeps_actual_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.dependent_vector_keeps_actual_child

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.dependent_zero_vector_is_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.dependent_zero_vector_is_empty

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.dead_tail_rotation_keeps_live_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.dead_tail_rotation_keeps_live_cuts

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.shared_capture_uses_keep_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.shared_capture_uses_keep_indices

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.current_source_and_formation_are_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.current_source_and_formation_are_retained

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.live_cut_keeps_actual_empty_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.HeadRewritesExamples.live_cut_keeps_actual_empty_suffix
