import Minerva.Affect.DependentCode.NestedOccurrenceSubstitution

/-! Source-order, parent-association, complete-profile and genuine typed-table
controls. These are logical source occurrences, not native invocation identities. -/

namespace Minerva.Affect.DependentCode.OccurrenceExamples

open Minerva.Affect.ScheduleBank Nested
open scoped Classical

private def initial : LawfulPackets [] := .nil 1
private abbrev zero : Expr := .ordinalZero .root
private abbrev last : Expr := .ordinalLast .root
private abbrev releases : Scheduled.Code :=
  .choice (.emit 3 zero) (.choice (.emit 1 last) (.emit 3 zero))
private def releasesFormed : Scheduled.Formed [] .ordinal .root releases :=
  .choice (.emit (.ordinalZero .root))
    (.choice (.emit (.ordinalLast .root)) (.emit (.ordinalZero .root)))

/-- Endpoint filtering retains source order and both equal-valued occurrences. -/
theorem release_313_order :
    ((Scheduled.occurrences releasesFormed initial.env ()).query 1).map (fun row => row.2.2.val) = [2] ∧
    ((Scheduled.occurrences releasesFormed initial.env ()).query 3).map (fun row => row.2.2.val) = [0, 2, 0] ∧
    ((Scheduled.occurrences releasesFormed initial.env ()).query 3).map (fun row => row.1.release) = [3, 1, 3] :=
  ⟨by rfl', by rfl', by rfl'⟩

/-- An enclosing release is a maximum clamp, preserving the original positions. -/
theorem parent_release_clamp :
    ((Scheduled.occurrences (Scheduled.Formed.gate (release := 2) releasesFormed) initial.env ()).query 1) = [] ∧
    ((Scheduled.occurrences (Scheduled.Formed.gate (release := 2) releasesFormed) initial.env ()).query 2).map
      (fun row => row.2.2.val) = [2] ∧
    ((Scheduled.occurrences (Scheduled.Formed.gate (release := 2) releasesFormed) initial.env ()).query 3).map
      (fun row => row.1.release) = [3, 2, 3] := ⟨by rfl', by rfl', by rfl'⟩

private abbrev parents : Scheduled.Code := .choice (.emit 0 zero) (.emit 0 zero)
private def parentsFormed : Scheduled.Formed [] .ordinal .root parents :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root))
private abbrev afterParent : Context := [⟨.ordinal, .root⟩]
private def afterParentFormed : CtxOK afterParent := .append .nil .root
private def innerAnnotation : Has afterParent .root (.read .tri) := .root
private abbrev forward : Scheduled.Code := .choice (.emit 0 zero) (.emit 0 last)
private abbrev reverse : Scheduled.Code := .choice (.emit 0 last) (.emit 0 zero)
private def forwardFormed : Scheduled.Formed afterParent .ordinal .root forward :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalLast .root))
private def reverseFormed : Scheduled.Formed afterParent .ordinal .root reverse :=
  .choice (.emit (.ordinalLast .root)) (.emit (.ordinalZero .root))
private def forwardProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨forward, afterParentFormed, innerAnnotation, forwardFormed⟩
private def reverseProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨reverse, afterParentFormed, innerAnnotation, reverseFormed⟩
private def outerAnnotation : Has [] .root (.read .tri) := .root

/-- The table is supplied before querying and selects on the retained source
position, even though the two parent packets are equal. -/
private def reordered : InnerTable (innerFamily := .ordinal)
    outerAnnotation parentsFormed innerAnnotation forwardFormed initial where
  source site := match site with
    | .left _ => forwardProgram
    | .right _ => reverseProgram
  compatible site endpoint := by
    cases site with
    | left inner => cases inner; rfl
    | right inner =>
        cases inner
        change (queryDen (.call (family := .ordinal) innerAnnotation reverseFormed .done)
          (extendAt outerAnnotation parentsFormed initial (.right .emit)) endpoint).toFinset = _
        rw [← query_one_call, ← query_one_call]
        simp [siteBank, reverse, forward, Scheduled.sites, Scheduled.Site.release, Bank.query_cons]
        exact List.toFinset_eq_of_perm _ _ (List.Perm.swap _ _ [])

private def prescribedTable := InnerTable.canonical (innerFamily := .ordinal)
  outerAnnotation parentsFormed innerAnnotation forwardFormed initial

/-- Equal parent values do not force equal inner order, while every complete
continuation profile at the actual inserted prefix remains compatible. -/
theorem equal_parents_different_inner_order :
    Scheduled.evalSite parentsFormed initial.env () (.left .emit) =
      Scheduled.evalSite parentsFormed initial.env () (.right .emit) ∧
    ((reordered.bank.query 0).map (fun trace =>
      ((reordered.final trace).lookup .ordinal 1 .root rfl).2.val)) = [0, 2, 2, 0] ∧
    ((prescribedTable.bank.query 0).map (fun trace =>
      ((prescribedTable.final trace).lookup .ordinal 1 .root rfl).2.val)) = [0, 2, 0, 2] ∧
    ((reordered.bank.query 0).map reordered.parent) =
      [.left .emit, .left .emit, .right .emit, .right .emit] := ⟨rfl, by rfl', by rfl', by rfl'⟩

theorem supplied_complete_profiles (endpoint : Nat) :
    ((reordered.bank.query endpoint).map reordered.final).toFinset =
      (queryDen (.call outerAnnotation parentsFormed
        (.call (family := .ordinal) innerAnnotation forwardFormed .done)) initial endpoint).toFinset :=
  reordered.compatible_support endpoint

/-- The whole selected prefix is retained, independently of final projection. -/
theorem two_call_prefix_association :
    let formed := Formed.call outerAnnotation parentsFormed
      (.call (family := .ordinal) innerAnnotation forwardFormed .done)
    let trace : Trace (.call .ordinal .root parents (.call .ordinal .root forward .done)) :=
      ⟨.right .emit, ⟨.left .emit, ()⟩⟩
    (Trace.prefixSnapshot formed initial trace 1).lookup .ordinal 0 .root rfl =
      Scheduled.evalSite parentsFormed initial.env () (.right .emit) ∧
    ((Trace.final formed initial trace).lookup .ordinal 1 .root rfl).2.val = 0 := by
  exact ⟨rfl, rfl⟩

private abbrev captured : Scheduled.Code := .joinCaptured [(0, .emit 0 zero), (0, .emit 0 zero)]
private def capturedFormed : Scheduled.Formed [] .ordinal .root captured :=
  .joinCaptured (by
    intro child member
    have same : child = (0, Scheduled.Code.emit 0 zero) := by simpa [captured] using member
    cases same
    exact .emit (.ordinalZero .root))
private def capturedFirst : Scheduled.Site captured := .captured (0 : Fin 2) .emit
private def capturedSecond : Scheduled.Site captured := .captured (1 : Fin 2) .emit

/-- Equal captured syntax and values retain the two original finite child indices. -/
theorem equal_captured_children_keep_indices :
    capturedFirst ≠ capturedSecond ∧
      Scheduled.sites captured = [capturedFirst, capturedSecond] ∧
      ((Scheduled.occurrences capturedFormed initial.env ()).query 0).length = 2 ∧
      Scheduled.evalSite capturedFormed initial.env () capturedFirst =
        Scheduled.evalSite capturedFormed initial.env () capturedSecond := by
  refine ⟨?_, by rfl', by rfl', rfl⟩
  intro same
  cases same

private abbrev single : Scheduled.Code := .emit 0 zero
private abbrev triple : Scheduled.Code := .choice (.emit 0 zero) (.choice (.emit 0 zero) (.emit 0 zero))
private def singleFormed : Scheduled.Formed afterParent .ordinal .root single := .emit (.ordinalZero .root)
private def tripleFormed : Scheduled.Formed afterParent .ordinal .root triple :=
  .choice (.emit (.ordinalZero .root)) (.choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root)))
private def singleProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨single, afterParentFormed, innerAnnotation, singleFormed⟩
private def tripleProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨triple, afterParentFormed, innerAnnotation, tripleFormed⟩
private theorem triple_support (prefixSnapshot : LawfulPackets afterParent) (endpoint : Nat) :
    (queryDen (.call (family := .ordinal) innerAnnotation tripleFormed .done) prefixSnapshot endpoint).toFinset =
      (queryDen (.call (family := .ordinal) innerAnnotation singleFormed .done) prefixSnapshot endpoint).toFinset := by
  rw [← query_one_call, ← query_one_call]
  simp only [siteBank, triple, single, Scheduled.sites, Scheduled.Site.release,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    Bank.query_cons, Nat.zero_le, if_pos, Bank.query_nil]
  let value := extendAt innerAnnotation singleFormed prefixSnapshot .emit
  change [value, value, value].toFinset = [value].toFinset
  apply List.toFinset.ext
  intro answer
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self]

private def lateParent : InnerTable (innerFamily := .ordinal)
    outerAnnotation parentsFormed innerAnnotation singleFormed initial where
  source site := match site with | .left _ => singleProgram | .right _ => tripleProgram
  compatible site endpoint := by
    cases site with
    | left inner => cases inner; rfl
    | right inner => cases inner; exact triple_support _ endpoint
private def earlyParent : InnerTable (innerFamily := .ordinal)
    outerAnnotation parentsFormed innerAnnotation singleFormed initial where
  source site := match site with | .left _ => tripleProgram | .right _ => singleProgram
  compatible site endpoint := by
    cases site with
    | left inner => cases inner; exact triple_support _ endpoint
    | right inner => cases inner; rfl

/-- The same four whole final values do not identify the third occurrence's actual parent. -/
theorem equal_flattened_values_different_parents :
    (lateParent.bank.query 0).map lateParent.final = (earlyParent.bank.query 0).map earlyParent.final ∧
      (lateParent.bank.query 0).map lateParent.parent =
        [.left .emit, .right .emit, .right .emit, .right .emit] ∧
      (earlyParent.bank.query 0).map earlyParent.parent =
        [.left .emit, .left .emit, .left .emit, .right .emit] ∧
      ((lateParent.bank.query 0).map lateParent.parent)[2]? ≠
        ((earlyParent.bank.query 0).map earlyParent.parent)[2]? := by
  refine ⟨by rfl', by rfl', by rfl', ?_⟩
  intro same
  have late : (lateParent.bank.query 0).map lateParent.parent =
      [.left .emit, .right .emit, .right .emit, .right .emit] := by rfl'
  have early : (earlyParent.bank.query 0).map earlyParent.parent =
      [.left .emit, .left .emit, .left .emit, .right .emit] := by rfl'
  rw [late, early] at same
  cases same

private def atOne : Scheduled.Formed afterParent .ordinal .root (.emit 1 zero) := .emit (.ordinalZero .root)
private def atTwo : Scheduled.Formed afterParent .ordinal .root (.emit 2 zero) := .emit (.ordinalZero .root)
private def atTwoProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨.emit 2 zero, afterParentFormed, innerAnnotation, atTwo⟩
private def actualPrefix := extendAt outerAnnotation parentsFormed initial (.left .emit)
private theorem later_support_differs :
    (queryDen (.call (family := .ordinal) innerAnnotation atTwo .done) actualPrefix 1).toFinset ≠
      (queryDen (.call (family := .ordinal) innerAnnotation atOne .done) actualPrefix 1).toFinset := by
  rw [← query_one_call, ← query_one_call]
  simp [siteBank, Scheduled.sites, Scheduled.Site.release, Bank.query_cons]
  intro same
  have member := List.toFinset.ext_iff.mp same (extendAt innerAnnotation atOne actualPrefix .emit)
  exact List.not_mem_nil (member.mpr (List.mem_singleton_self _))

/-- Current empty support is compatible with a later mismatch, which the all-Nat table rejects. -/
theorem present_only_compatibility_is_insufficient :
    (queryDen (.call (family := .ordinal) innerAnnotation atTwo .done) actualPrefix 0).toFinset =
      (queryDen (.call (family := .ordinal) innerAnnotation atOne .done) actualPrefix 0).toFinset ∧
      (queryDen (.call (family := .ordinal) innerAnnotation atTwo .done) actualPrefix 1).toFinset ≠
        (queryDen (.call (family := .ordinal) innerAnnotation atOne .done) actualPrefix 1).toFinset ∧
      ¬ ∃ table : InnerTable (innerFamily := .ordinal)
          outerAnnotation parentsFormed innerAnnotation atOne initial,
        table.source (.left .emit) = atTwoProgram := by
  refine ⟨by rfl', later_support_differs, ?_⟩
  rintro ⟨table, chosen⟩
  have allEndpoints := table.compatible (.left .emit) 1
  rw [chosen] at allEndpoints
  exact later_support_differs allEndpoints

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
private abbrev collisionTail : Code := .call .ordinal .root (.emit 0 (.field 1)) .done
private def collisionBody : Formed (afterParent ++ [⟨.ordinal, .root⟩]) collisionTail :=
  .call .root (.emit (.field rfl .root)) .done
private abbrev collisionCode : Code := .call .ordinal .root collision collisionTail
private def collisionProgram : Formed afterParent collisionCode := .call .root collisionFormed collisionBody
private def collisionLeft : Trace collisionCode := (.left .emit, (.emit, ()))
private def collisionRight : Trace collisionCode := (.right .emit, (.emit, ()))

/-- A real typed table merges stored expressions and their reevaluated values, retaining source positions. -/
theorem typed_substitution_collision_keeps_sites :
    Expr.field 0 ≠ zero ∧
      (Expr.field 0).subst collapse.data.root.raw collapse.data.image =
        zero.subst collapse.data.root.raw collapse.data.image ∧
      Scheduled.evalSite collisionFormed beforeCollapse.env () (.left .emit) ≠
        Scheduled.evalSite collisionFormed beforeCollapse.env () (.right .emit) ∧
      Scheduled.evalSite (collisionFormed.subst collapse) initial.env ()
          (Scheduled.Site.substEquiv collision collapse.data.root.raw collapse.data.image (.left .emit)) =
        Scheduled.evalSite (collisionFormed.subst collapse) initial.env ()
          (Scheduled.Site.substEquiv collision collapse.data.root.raw collapse.data.image (.right .emit)) ∧
      Trace.substEquiv collisionCode collapse.data collisionLeft ≠
        Trace.substEquiv collisionCode collapse.data collisionRight ∧
      ((traceBank (collisionCode.subst collapse.data)).query 0).length = 2 := by
  refine ⟨?_, rfl, ?_, by rfl', ?_, ?_⟩
  · intro same
    cases same
  · intro same
    have values := congrArg (fun packet : Packet .ordinal => packet.2.val) same
    change 2 = 0 at values
    cases values
  · intro same
    have original := (Trace.substEquiv collisionCode collapse.data).injective same
    cases original
  · rw [← traceBank_substitution collisionCode collapse.data, Bank.query_map, List.length_map]
    rfl'

/-- Every whole selected prefix transports through the genuine table, not a post-hoc value erasure. -/
theorem typed_collision_whole_prefix_transport (trace : Trace collisionCode) (depth : Nat) :
    cast (congrArg LawfulPackets (collisionCode.prefix_finalContext afterParent depth))
      (pullSnapshot (finalTable (collisionProgram.prefix depth) collapse)
        (Trace.final ((collisionProgram.prefix depth).subst collapse) initial
          (Trace.substEquiv (collisionCode.prefix depth) collapse.data (trace.prefix depth)))) =
      Trace.prefixSnapshot collisionProgram (pullSnapshot collapse initial) trace depth :=
  Trace.prefix_substitution collisionProgram collapse initial trace depth

/-- Equal reevaluated whole prefixes keep their two actual parents in source order. -/
theorem typed_collision_parent_incidence :
    ((traceBank (collisionCode.subst collapse.data)).query 0).map Prod.fst =
      [Scheduled.Site.substEquiv collision collapse.data.root.raw collapse.data.image (.left .emit),
       Scheduled.Site.substEquiv collision collapse.data.root.raw collapse.data.image (.right .emit)] ∧
      Trace.prefixSnapshot (collisionProgram.subst collapse) initial
          (Trace.substEquiv collisionCode collapse.data collisionLeft) 1 =
        Trace.prefixSnapshot (collisionProgram.subst collapse) initial
          (Trace.substEquiv collisionCode collapse.data collisionRight) 1 := by
  constructor
  · rw [← traceBank_substitution collisionCode collapse.data, Bank.query_map]
    rfl'
  · rfl'

end Minerva.Affect.DependentCode.OccurrenceExamples

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.release_313_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.release_313_order

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.parent_release_clamp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.parent_release_clamp

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.equal_parents_different_inner_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.equal_parents_different_inner_order

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.supplied_complete_profiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.supplied_complete_profiles

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.two_call_prefix_association' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.two_call_prefix_association

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.equal_captured_children_keep_indices' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.equal_captured_children_keep_indices

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.equal_flattened_values_different_parents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.equal_flattened_values_different_parents

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.present_only_compatibility_is_insufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.present_only_compatibility_is_insufficient

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.typed_substitution_collision_keeps_sites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.typed_substitution_collision_keeps_sites

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.typed_collision_whole_prefix_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.typed_collision_whole_prefix_transport

/-- info: 'Minerva.Affect.DependentCode.OccurrenceExamples.typed_collision_parent_incidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OccurrenceExamples.typed_collision_parent_incidence
