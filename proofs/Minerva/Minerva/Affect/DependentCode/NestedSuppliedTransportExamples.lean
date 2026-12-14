import Minerva.Affect.DependentCode.NestedSuppliedHeadRewriteSubstitution

/-! Dead prefixes expose incidence and release information hidden by complete
answers. Concrete head adapters preserve these stronger cut observations. -/

namespace Minerva.Affect.DependentCode.Nested.TransportExamples

open Minerva.Affect.ScheduleBank
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private abbrev initial := LawfulPackets.nil 1
private abbrev zero : Expr := .ordinalZero .root
private abbrev one : Scheduled.Code := .emit 0 zero
private abbrev two : Scheduled.Code := .choice one one
private def oneFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root one :=
  .emit (.ordinalZero .root)
private def twoFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root two :=
  .choice oneFormed oneFormed
private def oneProgram {ctx : Context} (snapshot : LawfulPackets ctx) : Scheduled.Program ctx .ordinal .root :=
  ⟨one, snapshot.formed, .root, oneFormed⟩
private def twoProgram {ctx : Context} (snapshot : LawfulPackets ctx) : Scheduled.Program ctx .ordinal .root :=
  ⟨two, snapshot.formed, .root, twoFormed⟩

private theorem two_compatible {ctx : Context} (snapshot : LawfulPackets ctx) :
    HeadCompatible .root oneFormed snapshot (twoProgram snapshot) := by
  intro endpoint
  rw [← query_one_call, ← query_one_call, ← Bank.query_map, ← Bank.query_map]
  have duplicated : Bank.map (extendAt .root (twoProgram snapshot).formed snapshot) (siteBank two) =
      [⟨0, extendAt .root oneFormed snapshot .emit⟩, ⟨0, extendAt .root oneFormed snapshot .emit⟩] := by rfl'
  have singleton : Bank.map (extendAt .root oneFormed snapshot) (siteBank one) =
      [⟨0, extendAt .root oneFormed snapshot .emit⟩] := by rfl'
  erw [duplicated, singleton]
  simp [Bank.query]

private abbrev emptyCode : Code := .call .ordinal .root .empty .done
private def emptyFormed {ctx : Context} : Formed ctx emptyCode := .call .root .empty .done
private def emptyWitness {ctx : Context} (snapshot : LawfulPackets ctx) : Supplied emptyFormed snapshot := by
  unfold emptyFormed
  exact .call (family := .ordinal) .root .empty .done snapshot ⟨.empty, snapshot.formed, .root, .empty⟩ (fun _ => rfl)
    (fun site => nomatch site)
private abbrev middleCode : Code := .call .ordinal .root one emptyCode
private def middleFormed {ctx : Context} : Formed ctx middleCode := .call .root oneFormed emptyFormed
private def middleWitness {ctx : Context} (snapshot : LawfulPackets ctx) (many : Bool) :
    Supplied middleFormed snapshot := by
  unfold middleFormed
  exact if many then .call (family := .ordinal) .root oneFormed emptyFormed snapshot (twoProgram snapshot) (two_compatible snapshot)
      (fun site => emptyWitness (extendAt .root twoFormed snapshot site))
  else .call (family := .ordinal) .root oneFormed emptyFormed snapshot (oneProgram snapshot) (fun _ => rfl)
      (fun site => emptyWitness (extendAt .root oneFormed snapshot site))
private abbrev deadCode : Code := .call .ordinal .root two middleCode
private def deadFormed : Formed [] deadCode := .call .root twoFormed middleFormed
private def manyAt (swapped : Bool) : Scheduled.Site two → Bool
  | .left _ => !swapped
  | .right _ => swapped
private def deadWitness (swapped : Bool) : Supplied deadFormed initial := by
  unfold deadFormed
  exact .call (family := .ordinal) .root twoFormed middleFormed initial (twoProgram initial) (fun _ => rfl)
    (fun site => middleWitness (extendAt .root twoFormed initial site) (manyAt swapped site))
private abbrev deadLeft := deadWitness false
private abbrev deadRight := deadWitness true

private def rankOne : (deadLeft.take 1).Token ≃ (deadRight.take 1).Token where
  toFun
    | ⟨.left .emit, _⟩ => ⟨.left .emit, ()⟩
    | ⟨.right .emit, _⟩ => ⟨.right .emit, ()⟩
  invFun
    | ⟨.left .emit, _⟩ => ⟨.left .emit, ()⟩
    | ⟨.right .emit, _⟩ => ⟨.right .emit, ()⟩
  left_inv token := by
    rcases token with ⟨site, tail⟩
    cases site with
    | left site => cases site; cases tail; rfl
    | right site => cases site; cases tail; rfl
  right_inv token := by
    rcases token with ⟨site, tail⟩
    cases site with
    | left site => cases site; cases tail; rfl
    | right site => cases site; cases tail; rfl

private def rankTwo : (deadLeft.take 2).Token ≃ (deadRight.take 2).Token where
  toFun
    | ⟨.left .emit, .left .emit, _⟩ => ⟨.left .emit, .emit, ()⟩
    | ⟨.left .emit, .right .emit, _⟩ => ⟨.right .emit, .left .emit, ()⟩
    | ⟨.right .emit, .emit, _⟩ => ⟨.right .emit, .right .emit, ()⟩
  invFun
    | ⟨.left .emit, .emit, _⟩ => ⟨.left .emit, .left .emit, ()⟩
    | ⟨.right .emit, .left .emit, _⟩ => ⟨.left .emit, .right .emit, ()⟩
    | ⟨.right .emit, .right .emit, _⟩ => ⟨.right .emit, .emit, ()⟩
  left_inv token := by
    rcases token with ⟨site, tail⟩
    cases site with
    | left site =>
        cases site
        rcases tail with ⟨child, tail⟩
        cases tail
        cases child with
        | left child => cases child; rfl
        | right child => cases child; rfl
    | right site =>
        cases site
        rcases tail with ⟨child, tail⟩
        cases tail
        cases child
        rfl
  right_inv token := by
    rcases token with ⟨site, tail⟩
    cases site with
    | left site =>
        cases site
        rcases tail with ⟨child, tail⟩
        cases tail
        cases child
        rfl
    | right site =>
        cases site
        rcases tail with ⟨child, tail⟩
        cases tail
        cases child with
        | left child => cases child; rfl
        | right child => cases child; rfl

private theorem deadLeft_impossible (depth : Nat) (token : (deadLeft.take (depth + 3)).Token) : False := by
  rcases token with ⟨site, tail⟩
  cases site with
  | left site =>
      cases site
      rcases tail with ⟨child, rest⟩
      cases child with
      | left child => cases child; nomatch rest.1
      | right child => cases child; nomatch rest.1
  | right site =>
      cases site
      rcases tail with ⟨child, rest⟩
      cases child
      nomatch rest.1

private theorem deadRight_impossible (depth : Nat) (token : (deadRight.take (depth + 3)).Token) : False := by
  rcases token with ⟨site, tail⟩
  cases site with
  | left site =>
      cases site
      rcases tail with ⟨child, rest⟩
      cases child
      nomatch rest.1
  | right site =>
      cases site
      rcases tail with ⟨child, rest⟩
      cases child with
      | left child => cases child; nomatch rest.1
      | right child => cases child; nomatch rest.1

private def rankCuts : ∀ depth, (deadLeft.take depth).Token ≃ (deadRight.take depth).Token
  | 0 => Equiv.refl _
  | 1 => rankOne
  | 2 => rankTwo
  | depth + 3 =>
      { toFun token := False.elim (deadLeft_impossible depth token)
        invFun token := False.elim (deadRight_impossible depth token)
        left_inv token := False.elim (deadLeft_impossible depth token)
        right_inv token := False.elim (deadRight_impossible depth token) }

private theorem rank_bank (depth : Nat) :
    Bank.map (rankCuts depth) (deadLeft.take depth).bank = (deadRight.take depth).bank := by
  rcases depth with _ | _ | _ | depth <;> rfl'

private theorem rank_final (depth : Nat) (token : (deadLeft.take depth).Token) :
    (deadRight.take depth).final (rankCuts depth token) = (deadLeft.take depth).final token := by
  rcases depth with _ | _ | _ | depth
  · rfl
  · rcases token with ⟨site, tail⟩
    cases site with
    | left site => cases site; cases tail; rfl
    | right site => cases site; cases tail; rfl
  · rcases token with ⟨site, tail⟩
    cases site with
    | left site =>
        cases site
        rcases tail with ⟨child, tail⟩
        cases tail
        cases child with
        | left child => cases child; rfl
        | right child => cases child; rfl
    | right site =>
        cases site
        rcases tail with ⟨child, tail⟩
        cases tail
        cases child
        rfl
  · exact False.elim (deadLeft_impossible depth token)

private def movedChild : (deadLeft.take 2).Token := ⟨.left .emit, .right .emit, ()⟩

/-- Rank preserves each cut's list and whole values while moving a dead child to another parent. -/
theorem dead_parent_rank_transport_not_natural :
    deadLeft.bank = [] ∧ deadRight.bank = [] ∧
      (∀ depth, Bank.map (rankCuts depth) (deadLeft.take depth).bank = (deadRight.take depth).bank) ∧
      (∀ depth token, (deadRight.take depth).final (rankCuts depth token) = (deadLeft.take depth).final token) ∧
      deadRight.restrictCut 1 2 (by decide) (rankCuts 2 movedChild) ≠
        rankCuts 1 (deadLeft.restrictCut 1 2 (by decide) movedChild) := by
  refine ⟨by rfl', by rfl', rank_bank, rank_final, ?_⟩
  intro same
  have parents := congrArg Sigma.fst same
  cases parents

private abbrev delayedSource (delay : Nat) : Scheduled.Code := .choice one (.emit delay zero)
private def delayedFormed {ctx : Context} (delay : Nat) :
    Scheduled.Formed ctx .ordinal .root (delayedSource delay) :=
  .choice oneFormed (.emit (.ordinalZero .root))
private def delayedProgram {ctx : Context} (snapshot : LawfulPackets ctx) (delay : Nat) :
    Scheduled.Program ctx .ordinal .root :=
  ⟨delayedSource delay, snapshot.formed, .root, delayedFormed delay⟩
private theorem extension_eq {ctx : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode) (second : Scheduled.Formed ctx family origin secondCode)
    (snapshot : LawfulPackets ctx) (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first snapshot.env () left = Scheduled.evalSite second snapshot.env () right) :
    extendAt annotation first snapshot left = extendAt annotation second snapshot right := by
  have complete := (whole_childAt annotation first snapshot left).trans
    (same.trans (whole_childAt annotation second snapshot right).symm)
  exact congrArg (extend annotation snapshot) (eq_of_heq (Sigma.mk.inj complete).2)
private theorem delayed_compatible {ctx : Context} (snapshot : LawfulPackets ctx) (delay : Nat) :
    HeadCompatible .root oneFormed snapshot (delayedProgram snapshot delay) := by
  intro endpoint
  rw [← query_one_call, ← query_one_call, ← Bank.query_map, ← Bank.query_map]
  have duplicated : Bank.map (extendAt .root (delayedProgram snapshot delay).formed snapshot)
      (siteBank (delayedSource delay)) =
      [⟨0, extendAt .root oneFormed snapshot .emit⟩,
        ⟨delay, extendAt .root oneFormed snapshot .emit⟩] := by
    change Bank.map (extendAt .root (delayedFormed delay) snapshot) (siteBank (delayedSource delay)) = _
    simp only [siteBank, delayedSource, Scheduled.sites, Bank.map, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, Scheduled.Site.release]
    rw [extension_eq .root (delayedFormed delay) oneFormed snapshot (.left .emit) .emit rfl,
      extension_eq .root (delayedFormed delay) oneFormed snapshot (.right .emit) .emit rfl]
  have singleton : Bank.map (extendAt .root oneFormed snapshot) (siteBank one) =
      [⟨0, extendAt .root oneFormed snapshot .emit⟩] := by rfl'
  erw [duplicated, singleton]
  by_cases released : delay ≤ endpoint <;> simp [Bank.query, released]

private abbrev lateTail : Code := .call .ordinal .root (.emit 3 zero) .done
private def lateTailFormed {ctx : Context} : Formed ctx lateTail :=
  .call .root (.emit (.ordinalZero .root)) .done
private abbrev maskedCode : Code := .call .ordinal .root one lateTail
private def maskedFormed : Formed [] maskedCode := .call .root oneFormed lateTailFormed
private def maskedWitness (delay : Nat) : Supplied maskedFormed initial := by
  unfold maskedFormed
  exact .call (family := .ordinal) .root oneFormed lateTailFormed initial (delayedProgram initial delay)
    (delayed_compatible initial delay)
    (fun site => Supplied.canonical lateTailFormed (extendAt .root (delayedFormed delay) initial site))
private abbrev maskedLeft := maskedWitness 2
private abbrev maskedRight := maskedWitness 1
private def maskedHeadEquiv : Scheduled.Site (delayedSource 2) ≃ Scheduled.Site (delayedSource 1) where
  toFun
    | .left .emit => .left .emit
    | .right .emit => .right .emit
  invFun
    | .left .emit => .left .emit
    | .right .emit => .right .emit
  left_inv site := by cases site <;> rename_i inner <;> cases inner <;> rfl
  right_inv site := by cases site <;> rename_i inner <;> cases inner <;> rfl
private def maskedEquiv : maskedLeft.Token ≃ maskedRight.Token :=
  Equiv.sigmaCongr maskedHeadEquiv (fun _ => Equiv.refl _)
private def maskedCutEquiv : (maskedLeft.take 1).Token ≃ (maskedRight.take 1).Token :=
  Equiv.sigmaCongr maskedHeadEquiv (fun _ => Equiv.refl _)
private def maskedLateCut : (maskedLeft.take 1).Token := ⟨.right .emit, ()⟩
private theorem masked_bank : Bank.map maskedEquiv maskedLeft.bank = maskedRight.bank := by rfl'
private theorem masked_final (token : maskedLeft.Token) :
    maskedRight.final (maskedEquiv token) = maskedLeft.final token := by
  rcases token with ⟨site, inner, tail⟩
  cases site <;> rename_i emitted <;> cases emitted <;> cases inner <;> cases tail <;> rfl
private theorem masked_prefix (token : maskedLeft.Token) (depth : Nat) :
    maskedRight.prefixSnapshot (maskedEquiv token) depth = maskedLeft.prefixSnapshot token depth := by
  rcases depth with _ | _ | depth
  all_goals
    rcases token with ⟨site, inner, tail⟩
    cases site <;> rename_i emitted <;> cases emitted <;> cases inner <;> cases tail <;> rfl
private theorem masked_release (token : maskedLeft.Token) :
    maskedRight.release (maskedEquiv token) = maskedLeft.release token := by
  rcases token with ⟨site, inner, tail⟩
  cases site <;> rename_i emitted <;> cases emitted <;> cases inner <;> cases tail <;> rfl

/-- A later maximum hides an earlier release mismatch despite all complete observations agreeing. -/
theorem full_release_max_masks_cut_release :
    Bank.map maskedEquiv maskedLeft.bank = maskedRight.bank ∧
      (∀ endpoint, (maskedLeft.bank.query endpoint).map maskedEquiv = maskedRight.bank.query endpoint) ∧
      (∀ token, maskedRight.release (maskedEquiv token) = maskedLeft.release token) ∧
      (∀ token, maskedRight.final (maskedEquiv token) = maskedLeft.final token) ∧
      (∀ token depth, maskedRight.prefixSnapshot (maskedEquiv token) depth = maskedLeft.prefixSnapshot token depth) ∧
      (∀ token, maskedCutEquiv (maskedLeft.cut 1 token) = maskedRight.cut 1 (maskedEquiv token)) ∧
      (maskedLeft.take 1).release maskedLateCut = 2 ∧
      (maskedRight.take 1).release (maskedCutEquiv maskedLateCut) = 1 ∧
      (maskedRight.take 1).release (maskedCutEquiv maskedLateCut) ≠ (maskedLeft.take 1).release maskedLateCut := by
  refine ⟨masked_bank, ?_, masked_release, masked_final, masked_prefix, ?_, by rfl', by rfl', by decide⟩
  · intro endpoint
    rw [← Bank.query_map, masked_bank]
  · intro token
    rcases token with ⟨site, inner, tail⟩
    cases site <;> rename_i emitted <;> cases emitted <;> cases inner <;> cases tail <;> rfl

private abbrev triHead : Scheduled.Code :=
  .choice (.choice (.emit 3 zero) (.emit 1 zero)) (.emit 3 zero)
private def triHeadFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root triHead :=
  .choice (.choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root))) (.emit (.ordinalZero .root))
private def triProgram {ctx : Context} (snapshot : LawfulPackets ctx) : Scheduled.Program ctx .ordinal .root :=
  ⟨triHead, snapshot.formed, .root, triHeadFormed⟩
private abbrev triCode : Code := .call .ordinal .root triHead middleCode
private def triFormed : Formed [] triCode := .call .root triHeadFormed middleFormed
private def triMany : Scheduled.Site triHead → Bool
  | .left (.right .emit) => false
  | _ => true
private def triWitness : Supplied triFormed initial := by
  unfold triFormed
  exact .call (family := .ordinal) .root triHeadFormed middleFormed initial (triProgram initial)
    (fun _ => rfl) (fun site => middleWitness (extendAt .root triHeadFormed initial site) (triMany site))
private abbrev triChanged := triWitness.reassociateHead
private abbrev triTransport := triWitness.reassociateHeadTransport
private def earlyDeadCut : (triWitness.take 2).Token := ⟨.left (.right .emit), .emit, ()⟩
private def lateDeadCut : (triWitness.take 2).Token := ⟨.right .emit, .right .emit, ()⟩

/-- Concrete reassociation retains live cuts even when every complete descendant is absent. -/
theorem dead_tail_reassociation_preserves_all_cuts (depth : Nat) {first last : Nat}
    (bounded : first ≤ last) (token : (triWitness.take last).Token) :
    triWitness.bank = [] ∧ triChanged.bank = [] ∧
      Bank.map (triTransport.cutEquiv depth) (triWitness.take depth).bank = (triChanged.take depth).bank ∧
      (triChanged.take last).final (triTransport.cutEquiv last token) = (triWitness.take last).final token ∧
      (triChanged.take last).release (triTransport.cutEquiv last token) = (triWitness.take last).release token ∧
      triChanged.restrictCut first last bounded (triTransport.cutEquiv last token) =
        triTransport.cutEquiv first (triWitness.restrictCut first last bounded token) := by
  have empty : triWitness.bank = [] := by rfl'
  have changedEmpty : triChanged.bank = [] := by rw [← triTransport.bank, empty]; rfl
  exact ⟨empty, changedEmpty, triTransport.cut_bank depth, triTransport.cut_final last token,
    triTransport.cut_release last token, triTransport.naturality bounded token⟩

/-- Done contributes its unique answer; an empty call retains only the depth-zero cut. -/
theorem done_and_empty_have_different_complete_banks :
    (Supplied.done initial).bank = [⟨0, ()⟩] ∧
      (Supplied.done initial).final () = initial ∧
      (Supplied.done initial).prefixSnapshot () 7 = initial ∧
      (emptyWitness initial).bank = [] ∧
      ((emptyWitness initial).take 0).bank = [⟨0, ()⟩] ∧
      ((emptyWitness initial).take 0).final () = initial ∧
      ((emptyWitness initial).take 1).bank = [] := by
  exact ⟨by rfl', rfl, rfl, by rfl', by rfl', rfl, by rfl'⟩

/-- Delayed duplicate parents retain their separate descendants and earliest live parent. -/
theorem delayed_dead_cuts_keep_parent_incidence :
    List.map Event.release (triWitness.take 1).bank = [3, 1, 3] ∧
      List.map Event.release (triWitness.take 2).bank = [3, 3, 1, 3, 3] ∧
      (triWitness.take 2).bank.query 1 = [earlyDeadCut] ∧
      (triTransport.cutEquiv 2).symm (triTransport.cutEquiv 2 lateDeadCut) = lateDeadCut ∧
      earlyDeadCut.1 ≠ lateDeadCut.1 ∧
      triChanged.restrictCut 1 2 (by decide) (triTransport.cutEquiv 2 lateDeadCut) =
        triTransport.cutEquiv 1 (triWitness.restrictCut 1 2 (by decide) lateDeadCut) ∧
      (triChanged.take 2).release (triTransport.cutEquiv 2 earlyDeadCut) = 1 ∧
      (triChanged.take 2).release (triTransport.cutEquiv 2 lateDeadCut) = 3 := by
  refine ⟨by rfl', by rfl', by rfl', (triTransport.cutEquiv 2).symm_apply_apply lateDeadCut,
    ?_, triTransport.naturality (by decide) lateDeadCut, ?_, ?_⟩
  · intro same
    cases same
  · exact triTransport.cut_release 2 earlyDeadCut
  · exact triTransport.cut_release 2 lateDeadCut

-- Descriptor one gives a three-element ordinal domain, with endpoints zero and two.
private abbrev branchInitial := LawfulPackets.nil 1
private abbrev branchLast : Expr := .ordinalLast .root
private abbrev branchA : Scheduled.Code :=
  .choice (.choice (.emit 2 zero) (.emit 2 branchLast)) (.emit 2 zero)
private abbrev branchB : Scheduled.Code :=
  .choice (.choice (.emit 2 branchLast) (.emit 2 zero)) (.emit 2 branchLast)
private def branchAFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root branchA :=
  .choice (.choice (.emit (.ordinalZero .root)) (.emit (.ordinalLast .root))) (.emit (.ordinalZero .root))
private def branchBFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root branchB :=
  .choice (.choice (.emit (.ordinalLast .root)) (.emit (.ordinalZero .root))) (.emit (.ordinalLast .root))
private def branchBProgram {ctx : Context} (snapshot : LawfulPackets ctx) : Scheduled.Program ctx .ordinal .root :=
  ⟨branchB, snapshot.formed, .root, branchBFormed⟩

private theorem branchB_compatible {ctx : Context} (snapshot : LawfulPackets ctx) :
    HeadCompatible .root branchAFormed snapshot (branchBProgram snapshot) := by
  intro endpoint
  rw [← query_one_call, ← query_one_call, ← Bank.query_map, ← Bank.query_map]
  have actual : Bank.map (extendAt .root (branchBProgram snapshot).formed snapshot) (siteBank branchB) =
      [⟨2, extendAt .root branchAFormed snapshot (.left (.right .emit))⟩,
        ⟨2, extendAt .root branchAFormed snapshot (.left (.left .emit))⟩,
        ⟨2, extendAt .root branchAFormed snapshot (.left (.right .emit))⟩] := by
    change Bank.map (extendAt .root branchBFormed snapshot) (siteBank branchB) = _
    simp only [siteBank, branchB, Scheduled.sites, Bank.map, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, Scheduled.Site.release]
    rw [extension_eq .root branchBFormed branchAFormed snapshot (.left (.left .emit)) (.left (.right .emit)) rfl,
      extension_eq .root branchBFormed branchAFormed snapshot (.left (.right .emit)) (.left (.left .emit)) rfl,
      extension_eq .root branchBFormed branchAFormed snapshot (.right .emit) (.left (.right .emit)) rfl]
  have prescribed : Bank.map (extendAt .root branchAFormed snapshot) (siteBank branchA) =
      [⟨2, extendAt .root branchAFormed snapshot (.left (.left .emit))⟩,
        ⟨2, extendAt .root branchAFormed snapshot (.left (.right .emit))⟩,
        ⟨2, extendAt .root branchAFormed snapshot (.left (.left .emit))⟩] := by rfl'
  erw [actual, prescribed]
  by_cases released : 2 ≤ endpoint
  · simp [Bank.query, released]
    exact Finset.pair_comm _ _
  · simp [Bank.query, released]

private abbrev branchTail : Code := .call .ordinal .root branchA .done
private def branchTailFormed {ctx : Context} : Formed ctx branchTail := .call .root branchAFormed .done
private def branchAPlan {ctx : Context} (snapshot : LawfulPackets ctx) : Supplied branchTailFormed snapshot :=
  Supplied.canonical branchTailFormed snapshot
private def branchBPlan {ctx : Context} (snapshot : LawfulPackets ctx) : Supplied branchTailFormed snapshot := by
  unfold branchTailFormed
  exact .call (family := .ordinal) .root branchAFormed .done snapshot (branchBProgram snapshot)
    (branchB_compatible snapshot) (fun site => .done (extendAt .root branchBFormed snapshot site))
private abbrev branchCode : Code := .call .ordinal .root two branchTail
private def branchFormed : Formed [] branchCode := .call .root twoFormed branchTailFormed
private abbrev branchFirstPrefix := extendAt .root twoFormed branchInitial (.left .emit)
private abbrev branchSecondPrefix := extendAt .root twoFormed branchInitial (.right .emit)
private def branchNext : (site : Scheduled.Site two) →
    Supplied branchTailFormed (extendAt .root twoFormed branchInitial site)
  | .left .emit => branchAPlan branchFirstPrefix
  | .right .emit => branchBPlan branchSecondPrefix
private def branchChangedNext : (site : Scheduled.Site two) →
    Supplied branchTailFormed (extendAt .root twoFormed branchInitial site)
  | .left .emit => (branchAPlan branchFirstPrefix).reassociateHead
  | .right .emit => branchBPlan branchSecondPrefix
private def branchLeft : Supplied branchFormed branchInitial := by
  unfold branchFormed
  exact .call (family := .ordinal) .root twoFormed branchTailFormed branchInitial (twoProgram branchInitial)
    (fun _ => rfl) branchNext
private def branchRight : Supplied branchFormed branchInitial := by
  unfold branchFormed
  exact .call (family := .ordinal) .root twoFormed branchTailFormed branchInitial (twoProgram branchInitial)
    (fun _ => rfl) branchChangedNext

/-- Equal whole parents keep their own stored children; only the first child is reassociated. -/
theorem call_congruence_stored_child_provenance :
    branchFirstPrefix = branchSecondPrefix ∧
      branchLeft.next (.left .emit) = branchAPlan branchFirstPrefix ∧
      branchRight.next (.left .emit) = (branchAPlan branchFirstPrefix).reassociateHead ∧
      branchRight.next (.right .emit) = branchLeft.next (.right .emit) ∧
      (branchLeft.next (.left .emit)).source.raw ≠ (branchRight.next (.left .emit)).source.raw ∧
      (branchRight.next (.right .emit)).source.raw = branchB := by
  refine ⟨extension_eq .root twoFormed twoFormed branchInitial (.left .emit) (.right .emit) rfl,
    rfl, rfl, rfl, ?_, rfl⟩
  intro same
  cases same

private def branchL00 : branchLeft.Token := ⟨.left .emit, .left (.left .emit), ()⟩
private def branchL02 : branchLeft.Token := ⟨.left .emit, .left (.right .emit), ()⟩
private def branchL01 : branchLeft.Token := ⟨.left .emit, .right .emit, ()⟩
private def branchL20 : branchLeft.Token := ⟨.right .emit, .left (.left .emit), ()⟩
private def branchL00b : branchLeft.Token := ⟨.right .emit, .left (.right .emit), ()⟩
private def branchL21 : branchLeft.Token := ⟨.right .emit, .right .emit, ()⟩
private def branchR00 : branchRight.Token := ⟨.left .emit, .left .emit, ()⟩
private def branchR02 : branchRight.Token := ⟨.left .emit, .right (.left .emit), ()⟩
private def branchR01 : branchRight.Token := ⟨.left .emit, .right (.right .emit), ()⟩
private def branchR20 : branchRight.Token := ⟨.right .emit, .left (.left .emit), ()⟩
private def branchR00b : branchRight.Token := ⟨.right .emit, .left (.right .emit), ()⟩
private def branchR21 : branchRight.Token := ⟨.right .emit, .right .emit, ()⟩
private def branchParent : Scheduled.Site two → Bool
  | .left .emit => false
  | .right .emit => true
private def branchLeftObservation (token : branchLeft.Token) : Bool × Nat :=
  (branchParent token.1, ((branchLeft.final token).lookup .ordinal 1 .root rfl).2.val)
private def branchRightObservation (token : branchRight.Token) : Bool × Nat :=
  (branchParent token.1, ((branchRight.final token).lookup .ordinal 1 .root rfl).2.val)

/-- The two equal parents retain distinct ordered child results over six actual complete tokens. -/
theorem call_congruence_parent_tagged_orders :
    branchLeft.bank.query 2 = [branchL00, branchL02, branchL01, branchL20, branchL00b, branchL21] ∧
      branchRight.bank.query 2 = [branchR00, branchR02, branchR01, branchR20, branchR00b, branchR21] ∧
      (branchLeft.bank.query 2).map branchLeftObservation =
        [(false, 0), (false, 2), (false, 0), (true, 2), (true, 0), (true, 2)] ∧
      (branchRight.bank.query 2).map branchRightObservation =
        [(false, 0), (false, 2), (false, 0), (true, 2), (true, 0), (true, 2)] := by
  exact ⟨by rfl', by rfl', by rfl', by rfl'⟩

private def branchHeadEquiv : Scheduled.Site branchLeft.source.raw ≃ Scheduled.Site branchRight.source.raw :=
  Equiv.refl _
private theorem branchHeadBank : Bank.map branchHeadEquiv (siteBank branchLeft.source.raw) =
    siteBank branchRight.source.raw := Bank.map_id _
private theorem branchPrefixEq (site : Scheduled.Site branchLeft.source.raw) :
    extendAt .root branchRight.source.formed branchInitial (branchHeadEquiv site) =
      extendAt .root branchLeft.source.formed branchInitial site := rfl
private def branchChildren (site : Scheduled.Site branchLeft.source.raw) :
    (branchLeft.next site).Transport
      (cast (congrArg (Supplied branchTailFormed) (branchPrefixEq site))
        (branchRight.next (branchHeadEquiv site))) := by
  cases site with
  | left site => cases site; exact (branchAPlan branchFirstPrefix).reassociateHeadTransport
  | right site => cases site; exact Supplied.Transport.refl (branchBPlan branchSecondPrefix)
private def branchTransport : branchLeft.Transport branchRight :=
  Supplied.Transport.callCongr branchLeft branchRight branchHeadEquiv branchHeadBank branchPrefixEq branchChildren
private def branchChildEquiv (site : Scheduled.Site branchLeft.source.raw) :
    (branchLeft.next site).Token ≃ (branchRight.next (branchHeadEquiv site)).Token := by
  cases site with
  | left site => cases site; exact (branchAPlan branchFirstPrefix).reassociateHeadEquiv
  | right site => cases site; exact Equiv.refl _
private def branchFullMap : branchLeft.Token ≃ branchRight.Token :=
  branchLeft.headEquiv.trans ((Equiv.sigmaCongr branchHeadEquiv branchChildEquiv).trans branchRight.headEquiv.symm)

private theorem branch_child_map (site : Scheduled.Site branchLeft.source.raw) :
    (branchChildren site).tokenEquiv.trans
        (Supplied.castToken (branchPrefixEq site) (branchRight.next (branchHeadEquiv site))).symm =
      branchChildEquiv site := by
  cases site with
  | left site =>
      cases site
      apply Equiv.ext
      intro token
      change (branchAPlan branchFirstPrefix).reassociateHeadTransport.tokenEquiv token =
        (branchAPlan branchFirstPrefix).reassociateHeadEquiv token
      rw [Supplied.reassociateHeadTransport_tokenEquiv]
  | right site =>
      cases site
      apply Equiv.ext
      intro token
      change (branchBPlan branchSecondPrefix).finishEquiv
        ((branchBPlan branchSecondPrefix).finishEquiv.symm token) = token
      exact (branchBPlan branchSecondPrefix).finishEquiv.apply_symm_apply token

/-- Congruence uses the specified sigma map, changing only the first site's actual child. -/
theorem call_congruence_full_sigma_map : branchTransport.tokenEquiv = branchFullMap := by
  have each : (fun site => (branchChildren site).tokenEquiv.trans
      (Supplied.castToken (branchPrefixEq site) (branchRight.next (branchHeadEquiv site))).symm) =
        branchChildEquiv := funext branch_child_map
  simpa only [branchTransport, branchFullMap, each] using
    Supplied.Transport.callCongr_tokenEquiv branchLeft branchRight branchHeadEquiv branchHeadBank
      branchPrefixEq branchChildren

/-- All six named complete tokens retain their head parent and prescribed child image. -/
theorem call_congruence_named_token_images :
    branchTransport.tokenEquiv branchL00 = branchR00 ∧
      branchTransport.tokenEquiv branchL02 = branchR02 ∧
      branchTransport.tokenEquiv branchL01 = branchR01 ∧
      branchTransport.tokenEquiv branchL20 = branchR20 ∧
      branchTransport.tokenEquiv branchL00b = branchR00b ∧
      branchTransport.tokenEquiv branchL21 = branchR21 := by
  have applied (token : branchLeft.Token) : branchTransport.tokenEquiv token = branchFullMap token :=
    congrArg (fun equivalence : branchLeft.Token ≃ branchRight.Token => equivalence token)
      call_congruence_full_sigma_map
  exact ⟨(applied _).trans (by rfl'), (applied _).trans (by rfl'), (applied _).trans (by rfl'),
    (applied _).trans (by rfl'), (applied _).trans (by rfl'), (applied _).trans (by rfl')⟩

/-- The successor cut equation exposes the exact changed child under its original parent. -/
theorem call_congruence_successor_cut_map :
    branchRight.headCutView 1 (branchTransport.cutEquiv 2 (branchLeft.cut 2 branchL02)) =
      ⟨.left .emit, .right (.left .emit), ()⟩ := by
  change branchRight.headCutView 1
    ((Supplied.Transport.callCongr branchLeft branchRight branchHeadEquiv branchHeadBank branchPrefixEq
      branchChildren).cutEquiv (1 + 1) (branchLeft.cut 2 branchL02)) = _
  rw [Supplied.Transport.callCongr_cutEquiv_succ]
  rfl'

private def earlyDeadImage : (triChanged.take 2).Token := ⟨.right (.left .emit), .emit, ()⟩
private def lateDeadImage : (triChanged.take 2).Token := ⟨.right (.right .emit), .right .emit, ()⟩

/-- Live early and delayed cuts make the all-cut restriction law nonvacuous despite empty full banks. -/
theorem call_congruence_live_dead_prefix :
    triWitness.bank = [] ∧ triChanged.bank = [] ∧
      (triWitness.take 2).bank.query 1 = [earlyDeadCut] ∧
      (triChanged.take 2).bank.query 1 = [earlyDeadImage] ∧
      triTransport.cutEquiv 2 earlyDeadCut = earlyDeadImage ∧
      triTransport.cutEquiv 2 lateDeadCut = lateDeadImage ∧
      earlyDeadImage.1 ≠ lateDeadImage.1 ∧
      (triChanged.take 2).release earlyDeadImage = 1 ∧
      (triChanged.take 2).release lateDeadImage = 3 ∧
      (triTransport.cutEquiv 2).symm lateDeadImage = lateDeadCut ∧
      triChanged.restrictCut 1 2 (by decide) (triTransport.cutEquiv 2 earlyDeadCut) =
        triTransport.cutEquiv 1 (triWitness.restrictCut 1 2 (by decide) earlyDeadCut) ∧
      (∀ {m n} (bounded : m ≤ n) (token : (triWitness.take n).Token),
        triChanged.restrictCut m n bounded (triTransport.cutEquiv n token) =
          triTransport.cutEquiv m (triWitness.restrictCut m n bounded token)) := by
  have empty : triWitness.bank = [] := by rfl'
  have changedEmpty : triChanged.bank = [] := by rw [← triTransport.bank, empty]; rfl
  have early : triTransport.cutEquiv 2 earlyDeadCut = earlyDeadImage := by rfl'
  have late : triTransport.cutEquiv 2 lateDeadCut = lateDeadImage := by rfl'
  refine ⟨empty, changedEmpty, by rfl', by rfl', early, late, ?_, ?_, ?_, ?_,
    triTransport.naturality (by decide) earlyDeadCut, fun bounded token => triTransport.naturality bounded token⟩
  · intro same
    cases same
  · rw [← early]
    exact triTransport.cut_release 2 earlyDeadCut
  · rw [← late]
    exact triTransport.cut_release 2 lateDeadCut
  · rw [← late]
    exact (triTransport.cutEquiv 2).symm_apply_apply lateDeadCut

private def branchBothNext (site : Scheduled.Site two) :
    Supplied branchTailFormed (extendAt .root twoFormed branchInitial site) := by
  cases site with
  | left site => cases site; exact branchRight.next (.left .emit)
  | right site => cases site; exact (branchRight.next (.right .emit)).reassociateHead
private def branchBoth : Supplied branchFormed branchInitial := by
  unfold branchFormed
  exact .call (family := .ordinal) .root twoFormed branchTailFormed branchInitial (twoProgram branchInitial)
    (fun _ => rfl) branchBothNext
private def branchSecondHead : Scheduled.Site branchRight.source.raw ≃ Scheduled.Site branchBoth.source.raw :=
  Equiv.refl _
private theorem branchSecondBank : Bank.map branchSecondHead (siteBank branchRight.source.raw) =
    siteBank branchBoth.source.raw := Bank.map_id _
private theorem branchSecondPrefixEq (site : Scheduled.Site branchRight.source.raw) :
    extendAt .root branchBoth.source.formed branchInitial (branchSecondHead site) =
      extendAt .root branchRight.source.formed branchInitial site := rfl
private def branchSecondChildren (site : Scheduled.Site branchRight.source.raw) :
    (branchRight.next site).Transport
      (cast (congrArg (Supplied branchTailFormed) (branchSecondPrefixEq site))
        (branchBoth.next (branchSecondHead site))) := by
  cases site with
  | left site => cases site; exact Supplied.Transport.refl (branchRight.next (.left .emit))
  | right site => cases site; exact (branchRight.next (.right .emit)).reassociateHeadTransport
private def branchSecond : branchRight.Transport branchBoth :=
  Supplied.Transport.callCongr branchRight branchBoth branchSecondHead branchSecondBank
    branchSecondPrefixEq branchSecondChildren

/-- Each stage changes one actual stored child, and the second starts at the exact first target. -/
theorem composition_retains_exact_middle_children :
    branchFirstPrefix = branchSecondPrefix ∧
      branchBoth.next (.left .emit) = branchRight.next (.left .emit) ∧
      branchBoth.next (.right .emit) = (branchRight.next (.right .emit)).reassociateHead ∧
      (branchLeft.next (.left .emit)).source.raw ≠ (branchRight.next (.left .emit)).source.raw ∧
      (branchRight.next (.right .emit)).source.raw ≠ (branchBoth.next (.right .emit)).source.raw := by
  refine ⟨call_congruence_stored_child_provenance.1, rfl, rfl, ?_, ?_⟩
  · intro same
    cases same
  · intro same
    cases same

private def branchS00 : branchBoth.Token := ⟨.left .emit, .left .emit, ()⟩
private def branchS02 : branchBoth.Token := ⟨.left .emit, .right (.left .emit), ()⟩
private def branchS01 : branchBoth.Token := ⟨.left .emit, .right (.right .emit), ()⟩
private def branchS20 : branchBoth.Token := ⟨.right .emit, .left .emit, ()⟩
private def branchS00b : branchBoth.Token := ⟨.right .emit, .right (.left .emit), ()⟩
private def branchS21 : branchBoth.Token := ⟨.right .emit, .right (.right .emit), ()⟩
private def branchBothObservation (token : branchBoth.Token) : Bool × Nat :=
  (branchParent token.1, ((branchBoth.final token).lookup .ordinal 1 .root rfl).2.val)

/-- The composed target retains the separate ordered A and B children beneath equal whole parents. -/
theorem composition_parent_tagged_orders :
    branchBoth.bank.query 2 = [branchS00, branchS02, branchS01, branchS20, branchS00b, branchS21] ∧
      (branchBoth.bank.query 2).map branchBothObservation =
        [(false, 0), (false, 2), (false, 0), (true, 2), (true, 0), (true, 2)] := by
  exact ⟨by rfl', by rfl'⟩

private def branchSecondChildEquiv (site : Scheduled.Site branchRight.source.raw) :
    (branchRight.next site).Token ≃ (branchBoth.next (branchSecondHead site)).Token := by
  cases site with
  | left site => cases site; exact Equiv.refl _
  | right site => cases site; exact (branchRight.next (.right .emit)).reassociateHeadEquiv
private def branchSecondFullMap : branchRight.Token ≃ branchBoth.Token :=
  branchRight.headEquiv.trans
    ((Equiv.sigmaCongr branchSecondHead branchSecondChildEquiv).trans branchBoth.headEquiv.symm)
private theorem branch_second_child_map (site : Scheduled.Site branchRight.source.raw) :
    (branchSecondChildren site).tokenEquiv.trans
        (Supplied.castToken (branchSecondPrefixEq site) (branchBoth.next (branchSecondHead site))).symm =
      branchSecondChildEquiv site := by
  cases site with
  | left site =>
      cases site
      apply Equiv.ext
      intro token
      change (branchRight.next (.left .emit)).finishEquiv
        ((branchRight.next (.left .emit)).finishEquiv.symm token) = token
      exact (branchRight.next (.left .emit)).finishEquiv.apply_symm_apply token
  | right site =>
      cases site
      apply Equiv.ext
      intro token
      change (branchRight.next (.right .emit)).reassociateHeadTransport.tokenEquiv token =
        (branchRight.next (.right .emit)).reassociateHeadEquiv token
      rw [Supplied.reassociateHeadTransport_tokenEquiv]
private theorem branch_second_token_map : branchSecond.tokenEquiv = branchSecondFullMap := by
  have each : (fun site => (branchSecondChildren site).tokenEquiv.trans
      (Supplied.castToken (branchSecondPrefixEq site) (branchBoth.next (branchSecondHead site))).symm) =
        branchSecondChildEquiv := funext branch_second_child_map
  simpa only [branchSecond, branchSecondFullMap, each] using
    Supplied.Transport.callCongr_tokenEquiv branchRight branchBoth branchSecondHead branchSecondBank
      branchSecondPrefixEq branchSecondChildren
private def branchComposite : branchLeft.Transport branchBoth := branchTransport.trans branchSecond
private def branchBothChildEquiv (site : Scheduled.Site branchLeft.source.raw) :
    (branchLeft.next site).Token ≃ (branchBoth.next (branchHeadEquiv site)).Token := by
  cases site with
  | left site => cases site; exact (branchLeft.next (.left .emit)).reassociateHeadEquiv
  | right site => cases site; exact (branchLeft.next (.right .emit)).reassociateHeadEquiv
private def branchBothFullMap : branchLeft.Token ≃ branchBoth.Token :=
  branchLeft.headEquiv.trans
    ((Equiv.sigmaCongr branchHeadEquiv branchBothChildEquiv).trans branchBoth.headEquiv.symm)
private theorem branch_composite_map : branchFullMap.trans branchSecondFullMap = branchBothFullMap := by
  apply Equiv.ext
  rintro ⟨site, rest⟩
  cases site with
  | left site =>
      cases site
      rcases rest with ⟨child, tail⟩
      cases child with
      | left child => cases child <;> cases tail <;> rfl'
      | right child => cases child; cases tail; rfl'
  | right site =>
      cases site
      rcases rest with ⟨child, tail⟩
      cases child with
      | left child => cases child <;> cases tail <;> rfl'
      | right child => cases child; cases tail; rfl'

/-- Composition retains the specified sigma map and exposes exact maps at every cut. -/
theorem composition_exact_full_and_cut_maps :
    branchComposite.tokenEquiv = branchBothFullMap ∧
      branchComposite.tokenEquiv = branchTransport.tokenEquiv.trans branchSecond.tokenEquiv ∧
      (∀ depth, branchComposite.cutEquiv depth =
        (branchTransport.cutEquiv depth).trans (branchSecond.cutEquiv depth)) := by
  refine ⟨?_, Supplied.Transport.trans_tokenEquiv branchTransport branchSecond,
    fun depth => Supplied.Transport.trans_cutEquiv branchTransport branchSecond depth⟩
  rw [branchComposite, Supplied.Transport.trans_tokenEquiv,
    call_congruence_full_sigma_map, branch_second_token_map]
  exact branch_composite_map

/-- The second stage changes B's three named tokens; the composite gives all six prescribed images. -/
theorem composition_named_token_images :
    branchSecond.tokenEquiv branchR20 = branchS20 ∧
      branchSecond.tokenEquiv branchR00b = branchS00b ∧
      branchSecond.tokenEquiv branchR21 = branchS21 ∧
      branchComposite.tokenEquiv branchL00 = branchS00 ∧
      branchComposite.tokenEquiv branchL02 = branchS02 ∧
      branchComposite.tokenEquiv branchL01 = branchS01 ∧
      branchComposite.tokenEquiv branchL20 = branchS20 ∧
      branchComposite.tokenEquiv branchL00b = branchS00b ∧
      branchComposite.tokenEquiv branchL21 = branchS21 := by
  have second (token : branchRight.Token) : branchSecond.tokenEquiv token = branchSecondFullMap token :=
    congrArg (fun equivalence : branchRight.Token ≃ branchBoth.Token => equivalence token) branch_second_token_map
  have composed (token : branchLeft.Token) : branchComposite.tokenEquiv token = branchBothFullMap token :=
    congrArg (fun equivalence : branchLeft.Token ≃ branchBoth.Token => equivalence token)
      composition_exact_full_and_cut_maps.1
  exact ⟨(second _).trans (by rfl'), (second _).trans (by rfl'), (second _).trans (by rfl'),
    (composed _).trans (by rfl'), (composed _).trans (by rfl'), (composed _).trans (by rfl'),
    (composed _).trans (by rfl'), (composed _).trans (by rfl'), (composed _).trans (by rfl')⟩

private abbrev quadHead : Scheduled.Code := .choice triHead (.emit 3 zero)
private def quadHeadFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root quadHead :=
  .choice triHeadFormed (.emit (.ordinalZero .root))
private def quadProgram {ctx : Context} (snapshot : LawfulPackets ctx) : Scheduled.Program ctx .ordinal .root :=
  ⟨quadHead, snapshot.formed, .root, quadHeadFormed⟩
private abbrev quadCode : Code := .call .ordinal .root quadHead middleCode
private def quadFormed : Formed [] quadCode := .call .root quadHeadFormed middleFormed
private def quadMany : Scheduled.Site quadHead → Bool
  | .left (.left (.right .emit)) => false
  | _ => true
private def quadWitness : Supplied quadFormed initial := by
  unfold quadFormed
  exact .call (family := .ordinal) .root quadHeadFormed middleFormed initial (quadProgram initial)
    (fun _ => rfl) (fun site => middleWitness (extendAt .root quadHeadFormed initial site) (quadMany site))
private abbrev quadMiddle := quadWitness.reassociateHead
private abbrev quadLast := quadMiddle.reassociateHead
private abbrev quadFirst := quadWitness.reassociateHeadTransport
private abbrev quadSecond := quadMiddle.reassociateHeadTransport
private def quadComposite : quadWitness.Transport quadLast := quadFirst.trans quadSecond
private def quadEarly : (quadWitness.take 2).Token := ⟨.left (.left (.right .emit)), .emit, ()⟩
private def quadEarlyMiddle : (quadMiddle.take 2).Token := ⟨.left (.right .emit), .emit, ()⟩
private def quadEarlyLast : (quadLast.take 2).Token := ⟨.right (.left .emit), .emit, ()⟩
private def quadLate : (quadWitness.take 2).Token := ⟨.right .emit, .right .emit, ()⟩
private def quadLateMiddle : (quadMiddle.take 2).Token := ⟨.right (.right .emit), .right .emit, ()⟩
private def quadLateLast : (quadLast.take 2).Token := ⟨.right (.right (.right .emit)), .right .emit, ()⟩

/-- Both rotations move live early and delayed cuts, even though all three complete banks are empty. -/
theorem composition_live_dead_cuts :
    quadWitness.source.raw ≠ quadMiddle.source.raw ∧
      quadMiddle.source.raw ≠ quadLast.source.raw ∧
      quadWitness.bank = [] ∧ quadMiddle.bank = [] ∧ quadLast.bank = [] ∧
      List.map Event.release (quadWitness.take 1).bank = [3, 1, 3, 3] ∧
      List.map Event.release (quadWitness.take 2).bank = [3, 3, 1, 3, 3, 3, 3] ∧
      (quadWitness.take 2).bank.query 1 = [quadEarly] ∧
      (quadMiddle.take 2).bank.query 1 = [quadEarlyMiddle] ∧
      (quadLast.take 2).bank.query 1 = [quadEarlyLast] ∧
      quadFirst.cutEquiv 2 quadEarly = quadEarlyMiddle ∧
      quadFirst.cutEquiv 2 quadLate = quadLateMiddle ∧
      quadSecond.cutEquiv 2 quadEarlyMiddle = quadEarlyLast ∧
      quadSecond.cutEquiv 2 quadLateMiddle = quadLateLast ∧
      quadComposite.cutEquiv 2 quadEarly = quadEarlyLast ∧
      quadComposite.cutEquiv 2 quadLate = quadLateLast ∧
      quadEarlyLast.1 ≠ quadLateLast.1 ∧
      (quadLast.take 2).release quadEarlyLast = 1 ∧
      (quadLast.take 2).release quadLateLast = 3 ∧
      (quadComposite.cutEquiv 2).symm quadLateLast = quadLate ∧
      quadLast.restrictCut 1 2 (by decide) (quadComposite.cutEquiv 2 quadEarly) =
        quadComposite.cutEquiv 1 (quadWitness.restrictCut 1 2 (by decide) quadEarly) ∧
      quadLast.restrictCut 1 2 (by decide) (quadComposite.cutEquiv 2 quadLate) =
        quadComposite.cutEquiv 1 (quadWitness.restrictCut 1 2 (by decide) quadLate) ∧
      (∀ {m n} (bounded : m ≤ n) (token : (quadWitness.take n).Token),
        quadLast.restrictCut m n bounded (quadComposite.cutEquiv n token) =
          quadComposite.cutEquiv m (quadWitness.restrictCut m n bounded token)) := by
  have empty : quadWitness.bank = [] := by rfl'
  have middleEmpty : quadMiddle.bank = [] := by rw [← quadFirst.bank, empty]; rfl
  have lastEmpty : quadLast.bank = [] := by rw [← quadSecond.bank, middleEmpty]; rfl
  have earlyFirst : quadFirst.cutEquiv 2 quadEarly = quadEarlyMiddle := by rfl'
  have lateFirst : quadFirst.cutEquiv 2 quadLate = quadLateMiddle := by rfl'
  have earlySecond : quadSecond.cutEquiv 2 quadEarlyMiddle = quadEarlyLast := by rfl'
  have lateSecond : quadSecond.cutEquiv 2 quadLateMiddle = quadLateLast := by rfl'
  have early : quadComposite.cutEquiv 2 quadEarly = quadEarlyLast := by
    rw [quadComposite, Supplied.Transport.trans_cutEquiv, Equiv.trans_apply, earlyFirst, earlySecond]
  have late : quadComposite.cutEquiv 2 quadLate = quadLateLast := by
    rw [quadComposite, Supplied.Transport.trans_cutEquiv, Equiv.trans_apply, lateFirst, lateSecond]
  refine ⟨?_, ?_, empty, middleEmpty, lastEmpty, by rfl', by rfl', by rfl', by rfl', by rfl',
    earlyFirst, lateFirst, earlySecond, lateSecond, early, late, ?_, ?_, ?_, ?_,
    quadComposite.naturality (by decide) quadEarly, quadComposite.naturality (by decide) quadLate,
    fun bounded token => quadComposite.naturality bounded token⟩
  · intro same
    cases same
  · intro same
    cases same
  · intro same
    cases same
  · rw [← early]
    exact quadComposite.cut_release 2 quadEarly
  · rw [← late]
    exact quadComposite.cut_release 2 quadLate
  · rw [← late]
    exact (quadComposite.cutEquiv 2).symm_apply_apply quadLate

end Minerva.Affect.DependentCode.Nested.TransportExamples

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.dead_parent_rank_transport_not_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.dead_parent_rank_transport_not_natural

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.full_release_max_masks_cut_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.full_release_max_masks_cut_release

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.dead_tail_reassociation_preserves_all_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.dead_tail_reassociation_preserves_all_cuts

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.done_and_empty_have_different_complete_banks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.done_and_empty_have_different_complete_banks

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.delayed_dead_cuts_keep_parent_incidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.delayed_dead_cuts_keep_parent_incidence

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_stored_child_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_stored_child_provenance

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_parent_tagged_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_parent_tagged_orders

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_full_sigma_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_full_sigma_map

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_named_token_images' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_named_token_images

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_successor_cut_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_successor_cut_map

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_live_dead_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.call_congruence_live_dead_prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.composition_retains_exact_middle_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.composition_retains_exact_middle_children

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.composition_parent_tagged_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.composition_parent_tagged_orders

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.composition_exact_full_and_cut_maps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.composition_exact_full_and_cut_maps

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.composition_named_token_images' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.composition_named_token_images

/-- info: 'Minerva.Affect.DependentCode.Nested.TransportExamples.composition_live_dead_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.TransportExamples.composition_live_dead_cuts
