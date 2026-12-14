import Minerva.Affect.DependentCode.NestedCompatibility

/-! Finite checks construct actual existing tables while retaining source sites,
duplicate children, and every dependent packet coordinate at the fixed prefix. -/

namespace Minerva.Affect.DependentCode.NestedCompatibilityExamples

open Minerva.Affect.ScheduleBank Nested Nested.Compatibility

private def initial : LawfulPackets [] := .nil 1
private abbrev zero : Expr := .ordinalZero .root
private abbrev parents : Scheduled.Code := .choice (.emit 0 zero) (.emit 0 zero)
private def outerAnnotation : Has [] .root (.read .tri) := .root
private def parentsFormed : Scheduled.Formed [] .ordinal .root parents :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root))
private abbrev afterParent : Context := [⟨.ordinal, .root⟩]
private def afterParentFormed : CtxOK afterParent := .append .nil .root
private def innerAnnotation : Has afterParent .root (.read .tri) := .root
private abbrev single : Scheduled.Code := .emit 0 zero
private abbrev double : Scheduled.Code := .choice (.emit 0 zero) (.emit 0 zero)
private def singleFormed : Scheduled.Formed afterParent .ordinal .root single := .emit (.ordinalZero .root)
private def doubleFormed : Scheduled.Formed afterParent .ordinal .root double :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root))
private def singleProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨single, afterParentFormed, innerAnnotation, singleFormed⟩
private def doubleProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨double, afterParentFormed, innerAnnotation, doubleFormed⟩
private def sources (site : Scheduled.Site parents) : Scheduled.Program afterParent .ordinal .root :=
  match site with | .left _ => singleProgram | .right _ => doubleProgram

private theorem sources_checked :
    checkSources (innerFamily := .ordinal)
      outerAnnotation parentsFormed innerAnnotation singleFormed initial sources = true := by
  simp only [checkSources, parents, Scheduled.sites, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  change (checkHead innerAnnotation singleFormed
      (extendAt outerAnnotation parentsFormed initial (.left .emit)) singleProgram &&
    (checkHead innerAnnotation singleFormed
      (extendAt outerAnnotation parentsFormed initial (.right .emit)) doubleProgram && true)) = true
  simp only [checkHead, singleProgram, doubleProgram, singleFormed, doubleFormed, Scheduled.compile]
  rfl

private def checkedTable : InnerTable (innerFamily := .ordinal)
    outerAnnotation parentsFormed innerAnnotation singleFormed initial where
  source := sources
  compatible := (checkSources_iff _ _ _ _ _ _).mp sources_checked

/-- Equal parent values admit [y] at the first site and [y,y] at the second.
The existing table is obtained from the finite check, without a supplied compatibility proof. -/
theorem checked_duplicate_table :
    Scheduled.evalSite parentsFormed initial.env () (.left .emit) =
      Scheduled.evalSite parentsFormed initial.env () (.right .emit) ∧
    certify (innerFamily := .ordinal)
      outerAnnotation parentsFormed innerAnnotation singleFormed initial sources = some checkedTable ∧
    (checkedTable.bank.query 0).map checkedTable.parent =
      [.left .emit, .right .emit, .right .emit] ∧
    ((checkedTable.bank.query 0).map fun trace =>
      ((checkedTable.final trace).lookup .ordinal 1 .root rfl).2.val) = [0, 0, 0] :=
  ⟨rfl, certify_existing _ _ _ _ _ checkedTable, by rfl', by rfl'⟩

theorem certified_sources_are_original :
    checkedTable.source (.left .emit) = singleProgram ∧
      checkedTable.source (.right .emit) = doubleProgram := ⟨rfl, rfl⟩

open scoped Classical in
/-- The boolean check earns compatibility at every Nat endpoint of the actual
prescribed nested source, including endpoints not observed by the caller. -/
theorem checked_table_complete_profile (endpoint : Nat) :
    ((checkedTable.bank.query endpoint).map checkedTable.final).toFinset =
      (queryDen (.call outerAnnotation parentsFormed
        (.call (family := .ordinal) innerAnnotation singleFormed .done)) initial endpoint).toFinset :=
  checkedTable.compatible_support endpoint

private def actualPrefix := extendAt outerAnnotation parentsFormed initial (.left .emit)
private def lateFormed : Scheduled.Formed afterParent .ordinal .root (.emit 4 zero) :=
  .emit (.ordinalZero .root)
private def lateProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨.emit 4 zero, afterParentFormed, innerAnnotation, lateFormed⟩
private def atOneFormed : Scheduled.Formed afterParent .ordinal .root (.emit 1 zero) :=
  .emit (.ordinalZero .root)

theorem current_agreement_does_not_pass :
    Scheduled.queryDen lateFormed actualPrefix.env () 0 =
      Scheduled.queryDen atOneFormed actualPrefix.env () 0 ∧
      checkHead innerAnnotation atOneFormed actualPrefix lateProgram = false := by
  constructor
  · simp [lateFormed, atOneFormed]
  · simp only [checkHead, lateProgram, Scheduled.compile, lateFormed, atOneFormed]
    rfl

private abbrev bitOrigin : Expr := .pack .ordinal .root (.field 0)
private def bitAnnotation : Has afterParent bitOrigin (.read (.packet .ordinal)) :=
  .pack .root (.field rfl .root)
private def bitPrefix : LawfulPackets afterParent :=
  (LawfulPackets.nil 1).snoc (.root : Has [] .root (.read .tri))
    (⟨(1 : Fin 3), (1 : Fin 3)⟩ : Packet .ordinal) rfl
private abbrev falseBits : Expr := .bitsFill bitOrigin (.bit false)
private abbrev changedBits : Expr := .bitsPattern bitOrigin (.bit false) (.bit true)
private def falseFormed : Scheduled.Formed afterParent .bits bitOrigin (.emit 0 falseBits) :=
  .emit (.bitsFill bitAnnotation (.bit false))
private def changedFormed : Scheduled.Formed afterParent .bits bitOrigin (.emit 0 changedBits) :=
  .emit (.bitsPattern bitAnnotation (.bit false) (.bit true))
private def changedProgram : Scheduled.Program afterParent .bits bitOrigin :=
  ⟨.emit 0 changedBits, afterParentFormed, bitAnnotation, changedFormed⟩

/-- Same dependent origin and first bit do not hide the changed final coordinate. -/
theorem whole_dependent_packet_is_checked :
    (Scheduled.evalSite falseFormed bitPrefix.env () .emit).1 =
      (Scheduled.evalSite changedFormed bitPrefix.env () .emit).1 ∧
    (Scheduled.evalSite falseFormed bitPrefix.env () .emit).2 (0 : Fin 2) =
      (Scheduled.evalSite changedFormed bitPrefix.env () .emit).2 (0 : Fin 2) ∧
    (Scheduled.evalSite falseFormed bitPrefix.env () .emit).2 (1 : Fin 2) ≠
      (Scheduled.evalSite changedFormed bitPrefix.env () .emit).2 (1 : Fin 2) ∧
    checkHead bitAnnotation falseFormed bitPrefix changedProgram = false := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  simp only [checkHead, changedProgram, Scheduled.compile, changedFormed, falseFormed]
  rfl

end Minerva.Affect.DependentCode.NestedCompatibilityExamples

/-- info: 'Minerva.Affect.DependentCode.NestedCompatibilityExamples.checked_duplicate_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCompatibilityExamples.checked_duplicate_table

/-- info: 'Minerva.Affect.DependentCode.NestedCompatibilityExamples.certified_sources_are_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCompatibilityExamples.certified_sources_are_original

/-- info: 'Minerva.Affect.DependentCode.NestedCompatibilityExamples.checked_table_complete_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCompatibilityExamples.checked_table_complete_profile

/-- info: 'Minerva.Affect.DependentCode.NestedCompatibilityExamples.current_agreement_does_not_pass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCompatibilityExamples.current_agreement_does_not_pass

/-- info: 'Minerva.Affect.DependentCode.NestedCompatibilityExamples.whole_dependent_packet_is_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCompatibilityExamples.whole_dependent_packet_is_checked
