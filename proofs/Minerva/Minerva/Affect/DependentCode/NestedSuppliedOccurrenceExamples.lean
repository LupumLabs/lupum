import Minerva.Affect.DependentCode.NestedSuppliedOccurrenceSubstitution
import Minerva.Affect.DependentCode.NestedSuppliedOccurrenceComposition

/-! Three independently supplied lexical calls retain both earlier parents,
actual whole prefixes, static releases and genuine typed substitution. These
positions are relative to their supplied sources, not native invocation names. -/

namespace Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples

open Minerva.Affect.ScheduleBank Nested
open scoped Classical

private def initial : LawfulPackets [] := .nil 1
private abbrev zero : Expr := .ordinalZero .root
private abbrev last : Expr := .ordinalLast .root
private abbrev one : Scheduled.Code := .emit 0 zero
private def oneFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root one := .emit (.ordinalZero .root)
private def lastFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root (.emit 0 last) := .emit (.ordinalLast .root)
private abbrev duplicates (delay : Nat) : Scheduled.Code := .choice (.emit 0 zero) (.emit delay zero)
private def duplicateFormed {ctx : Context} (delay : Nat) : Scheduled.Formed ctx .ordinal .root (duplicates delay) :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root))
private def duplicateProgram {ctx : Context} (snapshot : LawfulPackets ctx) (delay : Nat) :
    Scheduled.Program ctx .ordinal .root := ⟨duplicates delay, snapshot.formed, .root, duplicateFormed delay⟩

private theorem extension_eval_eq {ctx : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode) (second : Scheduled.Formed ctx family origin secondCode)
    (snapshot : LawfulPackets ctx) (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first snapshot.env () left = Scheduled.evalSite second snapshot.env () right) :
    extendAt annotation first snapshot left = extendAt annotation second snapshot right := by
  have complete := (whole_childAt annotation first snapshot left).trans
    (same.trans (whole_childAt annotation second snapshot right).symm)
  have children := eq_of_heq (Sigma.mk.inj complete).2
  exact congrArg (extend annotation snapshot) children

private theorem duplicate_compatible {ctx : Context} (snapshot : LawfulPackets ctx) (delay : Nat) :
    HeadCompatible (family := .ordinal) .root oneFormed snapshot (duplicateProgram snapshot delay) := by
  intro endpoint
  rw [← query_one_call, ← query_one_call, ← Bank.query_map, ← Bank.query_map]
  have values : Bank.map (extendAt .root (duplicateProgram snapshot delay).formed snapshot)
      (siteBank (duplicateProgram snapshot delay).raw) =
      [⟨0, extendAt .root oneFormed snapshot .emit⟩, ⟨delay, extendAt .root oneFormed snapshot .emit⟩] := by
    simp only [duplicateProgram, siteBank, duplicates, Scheduled.sites, Bank.map,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, Scheduled.Site.release]
    rw [extension_eval_eq .root (duplicateFormed delay) oneFormed snapshot (.left .emit) .emit rfl,
      extension_eval_eq .root (duplicateFormed delay) oneFormed snapshot (.right .emit) .emit rfl]
  have oneValue : Bank.map (extendAt .root (oneFormed (ctx := ctx)) snapshot) (siteBank one) =
      [⟨0, extendAt .root oneFormed snapshot .emit⟩] := by
    simp only [siteBank, one, Scheduled.sites, Bank.map, List.map_cons, List.map_nil, Scheduled.Site.release]
  rw [values, oneValue]
  change (Bank.query [⟨0, extendAt .root oneFormed snapshot .emit⟩,
      ⟨delay, extendAt .root oneFormed snapshot .emit⟩] endpoint).toFinset =
    (Bank.query [⟨0, extendAt .root oneFormed snapshot .emit⟩] endpoint).toFinset
  by_cases released : delay ≤ endpoint <;> simp [released]

private abbrev forward : Scheduled.Code :=
  .gate 2 (.choice (.emit 3 zero) (.choice (.emit 1 last) (.emit 3 zero)))
private abbrev reverse : Scheduled.Code :=
  .gate 2 (.choice (.emit 1 last) (.choice (.emit 3 zero) (.emit 3 zero)))
private def forwardFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root forward :=
  .gate (.choice (.emit (.ordinalZero .root))
    (.choice (.emit (.ordinalLast .root)) (.emit (.ordinalZero .root))))
private def reverseFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root reverse :=
  .gate (.choice (.emit (.ordinalLast .root))
    (.choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root))))
private def thirdProgram {ctx : Context} (snapshot : LawfulPackets ctx) (reversed : Bool) :
    Scheduled.Program ctx .ordinal .root :=
  if reversed then ⟨reverse, snapshot.formed, .root, reverseFormed⟩
  else ⟨forward, snapshot.formed, .root, forwardFormed⟩

private theorem third_compatible {ctx : Context} (snapshot : LawfulPackets ctx) (reversed : Bool) :
    HeadCompatible (family := .ordinal) .root forwardFormed snapshot (thirdProgram snapshot reversed) := by
  cases reversed with
  | false => intro endpoint; rfl
  | true =>
      intro endpoint
      rw [← query_one_call, ← query_one_call, ← Bank.query_map, ← Bank.query_map]
      have reverseValues : Bank.map (extendAt .root (thirdProgram snapshot true).formed snapshot)
          (siteBank (thirdProgram snapshot true).raw) =
          [⟨2, extendAt .root lastFormed snapshot .emit⟩,
            ⟨3, extendAt .root oneFormed snapshot .emit⟩, ⟨3, extendAt .root oneFormed snapshot .emit⟩] := by
        change Bank.map (extendAt .root (reverseFormed (ctx := ctx)) snapshot) (siteBank reverse) = _
        simp only [siteBank, reverse, Scheduled.sites, Bank.map,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, Scheduled.Site.release]
        rw [extension_eval_eq .root reverseFormed lastFormed snapshot (.gate (.left .emit)) .emit rfl,
          extension_eval_eq .root reverseFormed oneFormed snapshot (.gate (.right (.left .emit))) .emit rfl,
          extension_eval_eq .root reverseFormed oneFormed snapshot (.gate (.right (.right .emit))) .emit rfl]
        rfl
      have forwardValues : Bank.map (extendAt .root (forwardFormed (ctx := ctx)) snapshot) (siteBank forward) =
          [⟨3, extendAt .root oneFormed snapshot .emit⟩,
            ⟨2, extendAt .root lastFormed snapshot .emit⟩, ⟨3, extendAt .root oneFormed snapshot .emit⟩] := by
        simp only [siteBank, forward, Scheduled.sites, Bank.map,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, Scheduled.Site.release]
        rw [extension_eval_eq .root forwardFormed oneFormed snapshot (.gate (.left .emit)) .emit rfl,
          extension_eval_eq .root forwardFormed lastFormed snapshot (.gate (.right (.left .emit))) .emit rfl,
          extension_eval_eq .root forwardFormed oneFormed snapshot (.gate (.right (.right .emit))) .emit rfl]
        rfl
      rw [reverseValues, forwardValues]
      change (Bank.query [⟨2, extendAt .root lastFormed snapshot .emit⟩,
          ⟨3, extendAt .root oneFormed snapshot .emit⟩, ⟨3, extendAt .root oneFormed snapshot .emit⟩] endpoint).toFinset =
        (Bank.query [⟨3, extendAt .root oneFormed snapshot .emit⟩,
          ⟨2, extendAt .root lastFormed snapshot .emit⟩, ⟨3, extendAt .root oneFormed snapshot .emit⟩] endpoint).toFinset
      by_cases gate : 2 ≤ endpoint <;> by_cases late : 3 ≤ endpoint <;> simp [gate, late]

private def parentFlag {first second : Scheduled.Code} : Scheduled.Site (.choice first second) → Bool
  | .left _ => false
  | .right _ => true

private abbrev thirdCode : Code := .call .ordinal .root forward .done
private def thirdFormed {ctx : Context} : Formed ctx thirdCode := .call .root forwardFormed .done
private abbrev middleCode : Code := .call .ordinal .root one thirdCode
private def middleFormed {ctx : Context} : Formed ctx middleCode := .call .root oneFormed thirdFormed
private abbrev threeCode : Code := .call .ordinal .root one middleCode
private def threeFormed {ctx : Context} : Formed ctx threeCode := .call .root oneFormed middleFormed

private def thirdWitness {ctx : Context} (snapshot : LawfulPackets ctx) (reversed : Bool) :
    Supplied (thirdFormed (ctx := ctx)) snapshot := by
  unfold thirdFormed
  exact .call (family := .ordinal) .root forwardFormed .done snapshot (thirdProgram snapshot reversed)
    (third_compatible snapshot reversed)
    (fun site => .done (extendAt .root (thirdProgram snapshot reversed).formed snapshot site))

private def middleWitness {ctx : Context} (snapshot : LawfulPackets ctx) (parent : Bool) :
    Supplied (middleFormed (ctx := ctx)) snapshot := by
  unfold middleFormed
  exact .call (family := .ordinal) .root oneFormed thirdFormed snapshot (duplicateProgram snapshot 2)
    (duplicate_compatible snapshot 2) (fun site =>
      thirdWitness (extendAt .root (duplicateProgram snapshot 2).formed snapshot site)
        (Bool.xor parent (parentFlag site)))

private def suppliedThree : Supplied threeFormed initial := by
  unfold threeFormed
  exact .call (family := .ordinal) .root oneFormed middleFormed initial (duplicateProgram initial 1)
    (duplicate_compatible initial 1) (fun site =>
      middleWitness (extendAt .root (duplicateProgram initial 1).formed initial site) (parentFlag site))

private def firstPath : suppliedThree.Token :=
  ⟨.left .emit, .left .emit, .gate (.left .emit), ()⟩
private def secondPath : suppliedThree.Token :=
  ⟨.left .emit, .right .emit, .gate (.left .emit), ()⟩

/-- Equal whole outer and middle packets support different supplied third orders. -/
theorem three_independent_sources_and_orders :
    (suppliedThree.prefixSnapshot firstPath 1) = (suppliedThree.prefixSnapshot secondPath 1) ∧
    (suppliedThree.prefixSnapshot firstPath 2) = (suppliedThree.prefixSnapshot secondPath 2) ∧
    ((suppliedThree.final firstPath).lookup .ordinal 2 .root rfl).2.val = 0 ∧
    ((suppliedThree.final secondPath).lookup .ordinal 2 .root rfl).2.val = 2 ∧
    ((suppliedThree.bank.query 3).map (fun token =>
      ((suppliedThree.final token).lookup .ordinal 2 .root rfl).2.val)) =
        [0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0] := by
  exact ⟨by rfl', by rfl', by rfl', by rfl', by rfl'⟩

/-- Parent-dependent order and multiplicity preserve the full original future profile. -/
theorem three_complete_profiles (endpoint : Nat) :
    ((suppliedThree.bank.query endpoint).map suppliedThree.final).toFinset =
      (queryDen threeFormed initial endpoint).toFinset := suppliedThree.compatible_support endpoint

/-- Delayed duplicates and a static gate preserve source order at each endpoint. -/
theorem staggered_releases :
    suppliedThree.bank.query 1 = [] ∧
    ((suppliedThree.bank.query 2).map (fun token =>
      ((suppliedThree.final token).lookup .ordinal 2 .root rfl).2.val)) = [2, 2, 2, 2] ∧
    (suppliedThree.bank.query 3).length = 12 ∧
    suppliedThree.release firstPath = 3 ∧ suppliedThree.release secondPath = 2 := by
  exact ⟨by rfl', by rfl', by rfl', by rfl', by rfl'⟩

/-- The actual two three-stage traversals retain both earlier parent references. -/
theorem reassociation_retains_both_parents :
    Bank.map (Three.associate suppliedThree) (Three.leftBank suppliedThree) = Three.rightBank suppliedThree ∧
    ((Three.leftBank suppliedThree).query 3).map (fun trace =>
      (parentFlag trace.1.1, parentFlag trace.1.2)) =
      ((Three.rightBank suppliedThree).query 3).map (fun trace =>
        (parentFlag trace.1, parentFlag trace.2.1)) ∧
    ((Three.rightBank suppliedThree).query 3).map (fun trace =>
      (parentFlag trace.1, parentFlag trace.2.1)) =
      [(false, false), (false, false), (false, false),
        (false, true), (false, true), (false, true),
        (true, false), (true, false), (true, false),
        (true, true), (true, true), (true, true)] := by
  exact ⟨Three.associate_bank suppliedThree, by rfl', by rfl'⟩

private abbrev afterParent : Context := [⟨.ordinal, .root⟩]
private def afterParentFormed : CtxOK afterParent := .append .nil .root
private def collapseData : ScopedSubst 0 1 where
  root := ⟨.root, rfl⟩
  images := [⟨zero, rfl⟩]
  length := rfl
private def collapse : TypedSubst [] afterParent where
  data := collapseData
  sourceFormed := .nil
  targetFormed := afterParentFormed
  rootTyping := .root
  fieldTyping j family origin lookup := by
    cases j with
    | zero =>
        change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at lookup
        cases Option.some.inj lookup
        exact .ordinalZero .root
    | succ j => simp [afterParent] at lookup

private abbrev collision : Scheduled.Code := .choice (.emit 0 (.field 0)) (.emit 0 zero)
private def collisionFormed : Scheduled.Formed afterParent .ordinal .root collision :=
  .choice (.emit (.field rfl .root)) (.emit (.ordinalZero .root))
private def beforeCollapse : LawfulPackets afterParent :=
  initial.snoc .root (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) rfl
private abbrev collisionCode : Code := .call .ordinal .root collision middleCode
private def collisionWholeFormed : Formed afterParent collisionCode := .call .root collisionFormed middleFormed
private def collisionWitness (snapshot : LawfulPackets afterParent) : Supplied collisionWholeFormed snapshot := by
  unfold collisionWholeFormed
  exact .call (family := .ordinal) .root collisionFormed middleFormed snapshot
    ⟨collision, snapshot.formed, .root, collisionFormed⟩ (fun _ => rfl)
    (fun site => middleWitness (extendAt .root collisionFormed snapshot site) (parentFlag site))
private abbrev collisionOriginal : Supplied collisionWholeFormed (pullSnapshot collapse initial) :=
  collisionWitness (pullSnapshot collapse initial)
private abbrev collisionChanged : Supplied (collisionWholeFormed.subst collapse) initial :=
  collisionOriginal.subst collapse initial
private def collisionLeft : collisionOriginal.Token :=
  ⟨.left .emit, .left .emit, .gate (.left .emit), ()⟩
private def collisionRight : collisionOriginal.Token :=
  ⟨.right .emit, .left .emit, .gate (.left .emit), ()⟩

/-- A licensed table merges expressions and reevaluated values, without merging
the recursive source paths or their delayed duplicate occurrences. -/
theorem typed_collision_keeps_recursive_occurrences :
    Expr.field 0 ≠ zero ∧
    (Expr.field 0).subst collapse.data.root.raw collapse.data.image =
      zero.subst collapse.data.root.raw collapse.data.image ∧
    Scheduled.evalSite collisionFormed beforeCollapse.env () (.left .emit) ≠
      Scheduled.evalSite collisionFormed beforeCollapse.env () (.right .emit) ∧
    Scheduled.evalSite (collisionFormed.subst collapse) initial.env ()
        (Scheduled.Site.substEquiv collision collapse.data.root.raw collapse.data.image (.left .emit)) =
      Scheduled.evalSite (collisionFormed.subst collapse) initial.env ()
        (Scheduled.Site.substEquiv collision collapse.data.root.raw collapse.data.image (.right .emit)) ∧
    (collisionOriginal.tokenPullEquiv collapse initial).symm collisionLeft ≠
      (collisionOriginal.tokenPullEquiv collapse initial).symm collisionRight ∧
    (collisionChanged.bank.query 3).length = 12 := by
  refine ⟨?_, rfl, ?_, by rfl', ?_, ?_⟩
  · intro same
    cases same
  · intro same
    have values := congrArg (fun packet : Packet .ordinal => packet.2.val) same
    change 2 = 0 at values
    cases values
  · intro same
    have original := (collisionOriginal.tokenPullEquiv collapse initial).symm.injective same
    cases original
  · have same := congrArg List.length (collisionOriginal.query_substitution collapse initial 3)
    change ((collisionOriginal.subst collapse initial).bank.query 3).length = 12
    simpa only [List.length_map] using same.trans (by rfl' : (collisionOriginal.bank.query 3).length = 12)

/-- Every actual whole prefix, including all earlier parents, transports through
the real typed table even when its value map is not injective. -/
theorem typed_collision_all_prefixes (token : collisionChanged.Token) (depth : Nat) :
    pullSnapshot (Supplied.prefixTable collisionWholeFormed collapse depth)
        (collisionChanged.prefixSnapshot token depth) =
      collisionOriginal.prefixSnapshot (collisionOriginal.tokenPullEquiv collapse initial token) depth :=
  collisionOriginal.prefix_substitution collapse initial token depth

private def compositionOriginal :=
  collisionWitness (pullSnapshot (TypedSubst.id afterParentFormed) (pullSnapshot collapse initial))

/-- Direct and successive transport compare actual source-side roots and all
packet data at every cut, before applying any potentially noninjective pullback. -/
theorem typed_collision_composition_all_prefixes
    (token : (compositionOriginal.substComposite collapse (TypedSubst.id afterParentFormed) initial).Token)
    (depth : Nat) :
    ((compositionOriginal.substTwice collapse (TypedSubst.id afterParentFormed) initial).prefixSnapshot
        (compositionOriginal.substComparison collapse (TypedSubst.id afterParentFormed) initial token) depth).root =
      ((compositionOriginal.substComposite collapse (TypedSubst.id afterParentFormed) initial).prefixSnapshot token depth).root ∧
    HEq ((compositionOriginal.substTwice collapse (TypedSubst.id afterParentFormed) initial).prefixSnapshot
        (compositionOriginal.substComparison collapse (TypedSubst.id afterParentFormed) initial token) depth).packets
      ((compositionOriginal.substComposite collapse (TypedSubst.id afterParentFormed) initial).prefixSnapshot token depth).packets :=
  compositionOriginal.substComparison_prefix_data collapse (TypedSubst.id afterParentFormed) initial token depth

/-- Identity coherence also retains all actual prefix data; no equality of
arbitrary formation certificates is asserted. -/
theorem identity_all_prefixes
    (token : (suppliedThree.substIdentity initial.formed initial rfl).Token) (depth : Nat) :
    ((suppliedThree.substIdentity initial.formed initial rfl).prefixSnapshot token depth).root =
      (suppliedThree.prefixSnapshot (suppliedThree.identityComparison initial.formed initial rfl token) depth).root ∧
    HEq ((suppliedThree.substIdentity initial.formed initial rfl).prefixSnapshot token depth).packets
      (suppliedThree.prefixSnapshot (suppliedThree.identityComparison initial.formed initial rfl token) depth).packets :=
  suppliedThree.identity_prefix_data initial.formed initial rfl token depth

private def actualTwoCallPrefix := suppliedThree.prefixSnapshot firstPath 2
private def atOne : Scheduled.Formed (threeCode.prefixContext [] 2) .ordinal .root (.emit 1 zero) :=
  .emit (.ordinalZero .root)
private def atTwo : Scheduled.Formed (threeCode.prefixContext [] 2) .ordinal .root (.emit 2 zero) :=
  .emit (.ordinalZero .root)
private def atTwoProgram : Scheduled.Program (threeCode.prefixContext [] 2) .ordinal .root :=
  ⟨.emit 2 zero, actualTwoCallPrefix.formed, .root, atTwo⟩

private theorem later_support_differs :
    (queryDen (.call (family := .ordinal) .root atTwo .done) actualTwoCallPrefix 1).toFinset ≠
      (queryDen (.call (family := .ordinal) .root atOne .done) actualTwoCallPrefix 1).toFinset := by
  rw [← query_one_call, ← query_one_call]
  simp [siteBank, Scheduled.sites, Scheduled.Site.release, Bank.query_cons]
  intro same
  have member := List.toFinset.ext_iff.mp same (extendAt .root atOne actualTwoCallPrefix .emit)
  exact List.not_mem_nil (member.mpr (List.mem_singleton_self _))

/-- Matching the present endpoint cannot admit a third source that disagrees at
a later endpoint of the same whole two-call prefix. -/
theorem present_only_third_supply_is_rejected :
    (queryDen (.call (family := .ordinal) .root atTwo .done) actualTwoCallPrefix 0).toFinset =
      (queryDen (.call (family := .ordinal) .root atOne .done) actualTwoCallPrefix 0).toFinset ∧
    ¬ HeadCompatible (family := .ordinal) .root atOne actualTwoCallPrefix atTwoProgram := by
  refine ⟨by rfl', ?_⟩
  intro compatible
  exact later_support_differs (compatible 1)

/-- Finishing introduces one administrative token, without adding a lexical call. -/
theorem done_has_only_administrative_token :
    (Supplied.done initial).bank = [⟨0, ()⟩] ∧
    (Supplied.done initial).final () = initial ∧
    (Supplied.done initial).prefixSnapshot () 7 = initial := ⟨rfl, rfl, rfl⟩

private abbrev emptyCode : Code := .call .ordinal .root .empty middleCode
private def emptyFormed : Formed [] emptyCode := .call .root .empty middleFormed
private def emptyWitness : Supplied emptyFormed initial := by
  unfold emptyFormed
  exact .call (family := .ordinal) .root .empty middleFormed initial
    ⟨.empty, initial.formed, .root, .empty⟩ (fun _ => rfl) (fun site => nomatch site)

/-- An empty source has no complete trace, while the zero-call prefix is still
the retained input witness rather than an invented completed occurrence. -/
theorem empty_supply_retains_its_initial_prefix :
    emptyWitness.bank = [] ∧ (¬ Nonempty emptyWitness.Token) ∧
    (emptyWitness.take 0).bank = [⟨0, ()⟩] ∧
    (emptyWitness.take 0).final () = initial := by
  refine ⟨by rfl', ?_, rfl, rfl⟩
  rintro ⟨token⟩
  nomatch token.1

end Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.three_independent_sources_and_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.three_independent_sources_and_orders

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.three_complete_profiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.three_complete_profiles

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.staggered_releases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.staggered_releases

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.reassociation_retains_both_parents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.reassociation_retains_both_parents

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.typed_collision_keeps_recursive_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.typed_collision_keeps_recursive_occurrences

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.typed_collision_all_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.typed_collision_all_prefixes

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.typed_collision_composition_all_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.typed_collision_composition_all_prefixes

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.identity_all_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.identity_all_prefixes

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.present_only_third_supply_is_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.present_only_third_supply_is_rejected

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.done_has_only_administrative_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.done_has_only_administrative_token

/-- info: 'Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.empty_supply_retains_its_initial_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples.empty_supply_retains_its_initial_prefix
