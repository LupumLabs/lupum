import Minerva.Affect.DependentCode.ScheduledAdmission
import Minerva.Affect.DependentCode.ScheduledCertificate
import Minerva.Affect.DependentCode.ScheduledSubstitution

/-! Executable raw admission controls, followed by certification and typed readmission. -/

namespace Minerva.Affect.DependentCode.ScheduledAdmissionExamples

open Scheduled
open Minerva.Affect.ScheduleBank

private abbrev ctx : Context := [⟨.ordinal, .root⟩]
private abbrev origin : Expr := .pack .ordinal .root (.field 0)
private abbrev pattern : Expr := .bitsPattern origin (.bit true) (.bit false)
private abbrev filled : Expr := .bitsFill origin (.bit false)
private abbrev converted : Expr :=
  .convert .bits origin origin (.symm (.refl (.packet .ordinal) origin)) pattern

private def contextFormed : CtxOK ctx := .append .nil .root
private def originTyping : Has ctx origin (.read (.packet .ordinal)) :=
  .pack .root (.field rfl .root)
private def patternTyping : Has ctx pattern (.value .bits origin) :=
  .bitsPattern originTyping (.bit true) (.bit false)
private def filledTyping : Has ctx filled (.value .bits origin) :=
  .bitsFill originTyping (.bit false)
private def convertedTyping : Has ctx converted (.value .bits origin) :=
  .convert patternTyping (.symm (.refl originTyping))

private abbrev children : List (Nat × Code) :=
  [(0, .emit 2 filled), (5, .emit 2 filled), (1, .emit 7 pattern), (5, .emit 2 filled)]
private abbrev raw : Code := .gate 3 (.choice (.emit 8 converted) (.joinCaptured children))

private def childFormation (child : Nat × Code) (member : child ∈ children) :
    Formed ctx .bits origin child.2 := by
  simp only [children, List.mem_cons, List.not_mem_nil, or_false] at member
  if patternChild : child.1 = 1 then
    have same : child = (1, .emit 7 pattern) := by
      rcases member with same | same | same | same
      · subst child
        cases patternChild
      · subst child
        cases patternChild
      · exact same
      · subst child
        cases patternChild
    cases same
    exact .emit patternTyping
  else
    have same : child.2 = .emit 2 filled := by
      rcases member with same | same | same | same
      · subst child
        rfl
      · subst child
        rfl
      · subst child
        exact False.elim (patternChild rfl)
      · subst child
        rfl
    rw [same]
    exact .emit filledTyping

private def reference : Program ctx .bits origin :=
  ⟨raw, contextFormed, originTyping, .gate (.choice (.emit convertedTyping) (.joinCaptured childFormation))⟩

private def captureEnv : BareEnv ctx Unit where
  root _ := 1
  packet family level annotation lookup _ := by
    cases level with
    | zero =>
        change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, annotation⟩ at lookup
        cases Option.some.inj lookup
        exact ⟨(1 : Fin 3), (1 : Fin 3)⟩
    | succ level => simp [ctx] at lookup

private theorem raw_success : (Scheduled.Admission.admit ctx .bits origin raw).isOk = true := by
  rfl'

/-- This fixture extracts only the actual successful result of the executable checker. -/
private def checked : {program : Program ctx .bits origin // program.raw = raw} :=
  match result : Scheduled.Admission.admit ctx .bits origin raw with
  | .ok program => program
  | .error _ => False.elim (by
      have accepted := raw_success
      simp [result, Except.isOk, Except.toBool] at accepted)

private theorem checked_result : Scheduled.Admission.admit ctx .bits origin raw = .ok checked := by
  rfl'

private theorem query_of_raw {context : Context} {family : Family} {annotation : Expr}
    {source : Code} (program : Program context family annotation) (same : program.raw = source)
    (formed : Formed context family annotation source) {carrier : Type}
    (env : BareEnv context carrier) (state : carrier) (endpoint : Nat) :
    queryDen program.formed env state endpoint = queryDen formed env state endpoint := by
  rcases program with ⟨code, contextFormed, originTyping, programFormed⟩
  dsimp only at same ⊢
  cases same
  exact queryDen_coherent programFormed formed env state endpoint

/-- Admission retains the complete tree and produces a summary accepted for that tree. -/
theorem raw_admission_certifies_exact_tree :
    Scheduled.Admission.admit ctx .bits origin raw = .ok checked ∧
      checked.val.raw = raw ∧
      Replay.verify checked.val.formed captureEnv ()
        (checked.val.certified captureEnv ()).bank
        (checked.val.certified captureEnv ()).certificate = true :=
  ⟨checked_result, checked.property, (checked.val.certified captureEnv ()).accepted⟩

/-- Generated formation evidence agrees with the reference at every natural endpoint. -/
theorem admitted_queries_match_every_endpoint (endpoint : Nat) :
    Bank.query (checked.val.certified captureEnv ()).bank endpoint =
      queryDen reference.formed captureEnv () endpoint :=
  (query_sound _ endpoint).trans (query_of_raw checked.val checked.property reference.formed _ _ _)

/-- Empty source still checks every prefix declaration and the declared dependent origin. -/
theorem empty_source_checks_context_and_origin :
    (Scheduled.Admission.admit ctx .bits origin .empty).isOk = true ∧
      Scheduled.Admission.admit
        [⟨.bits, .pack .ordinal .root (.field 1)⟩, ⟨.ordinal, .root⟩] .bits origin .empty =
        .error (.context ⟨[.contextOrigin 0, .packValue], .missingField 1 0⟩) ∧
      Scheduled.Admission.admit
        [⟨.ordinal, .root⟩, ⟨.bits, .pack .ordinal .root (.field 1)⟩] .bits origin .empty =
        .error (.context ⟨[.contextOrigin 1, .packValue], .missingField 1 1⟩) ∧
      Scheduled.Admission.admit ctx .bits .root .empty =
        .error (.origin ⟨[], .hasMismatch (.read (.packet .ordinal)) (.read .tri)⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl'

private abbrev alteredOrigin : Expr := .pack .ordinal .root (.ordinalLast .root)

/-- Both family and exact raw origin must agree with the declaration on each emission. -/
theorem wrong_emission_indices_rejected :
    Scheduled.Admission.admit ctx .bits origin (.emit 1 (.ordinalZero .root)) =
      .error (.source [] ⟨[], .hasMismatch (.value .bits origin) (.value .ordinal .root)⟩) ∧
      Scheduled.Admission.admit ctx .bits origin (.emit 1 (.bitsFill alteredOrigin (.bit false))) =
        .error (.source [] ⟨[], .hasMismatch (.value .bits origin) (.value .bits alteredOrigin)⟩) := by
  constructor <;> rfl'

/-- Admission inspects both choices and all gated or captured source, independently of release time. -/
theorem masked_source_branches_checked :
    Scheduled.Admission.admit ctx .bits origin (.choice (.emit 1000 (.bit true)) .empty) =
      .error (.source [.choiceLeft] ⟨[], .hasMismatch (.value .bits origin) (.read .bool)⟩) ∧
      Scheduled.Admission.admit ctx .bits origin (.choice .empty (.emit 1000 (.bit true))) =
        .error (.source [.choiceRight] ⟨[], .hasMismatch (.value .bits origin) (.read .bool)⟩) ∧
      Scheduled.Admission.admit ctx .bits origin (.gate 1000 (.emit 1000 (.bit true))) =
        .error (.source [.gateChild] ⟨[], .hasMismatch (.value .bits origin) (.read .bool)⟩) ∧
      Scheduled.Admission.admit ctx .bits origin
        (.joinCaptured [(1000, .empty), (1000, .emit 1000 (.bit true))]) =
        .error (.source [.capturedChild 1] ⟨[], .hasMismatch (.value .bits origin) (.read .bool)⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl'

/-- Repeated release/source entries count as separate positions in a later diagnostic. -/
theorem captured_occurrence_positions_retained :
    Scheduled.Admission.admit ctx .bits origin
      (.joinCaptured [(5, .emit 2 filled), (5, .emit 2 (.bit true))]) =
      .error (.source [.capturedChild 1] ⟨[], .hasMismatch (.value .bits origin) (.read .bool)⟩) ∧
      Scheduled.Admission.admit ctx .bits origin
        (.choice .empty (.gate 1000 (.joinCaptured
          [(5, .emit 2 filled), (5, .emit 2 filled), (5, .emit 2 (.bit true))]))) =
        .error (.source [.choiceRight, .gateChild, .capturedChild 2]
          ⟨[], .hasMismatch (.value .bits origin) (.read .bool)⟩) := by
  constructor <;> rfl'

private abbrev answers (endpoint : Nat) :=
  (Bank.query (checked.val.certified captureEnv ()).bank endpoint).map (Replay.packetEncoding .bits)

/-- Gate, capture and inner release each determine an exact threshold; answers retain source order. -/
theorem admitted_order_and_maximum_timing :
    answers 2 = [] ∧
      answers 3 = [(1, 1, [false, false])] ∧
      answers 5 = [(1, 1, [false, false]), (1, 1, [false, false]), (1, 1, [false, false])] ∧
      answers 7 = [(1, 1, [false, false]), (1, 1, [false, false]),
        (1, 1, [true, false]), (1, 1, [false, false])] ∧
      answers 8 = [(1, 1, [true, false]), (1, 1, [false, false]),
        (1, 1, [false, false]), (1, 1, [true, false]), (1, 1, [false, false])] := by
  unfold answers
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [admitted_queries_match_every_endpoint]
  all_goals rfl'

private def computedData : ScopedSubst 0 ctx.length where
  root := ⟨.root, rfl⟩
  images := [⟨.ordinalLast .root, rfl⟩]
  length := rfl

private def computed : TypedSubst [] ctx where
  data := computedData
  sourceFormed := .nil
  targetFormed := contextFormed
  rootTyping := .root
  fieldTyping level family annotation lookup := by
    cases level with
    | zero =>
        change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, annotation⟩ at lookup
        cases Option.some.inj lookup
        exact .ordinalLast .root
    | succ level => simp [ctx] at lookup

private def emptyEnv : BareEnv [] Unit where
  root _ := 1
  packet _ _ _ lookup _ := by simp at lookup

private abbrev mappedPattern : Expr := .bitsPattern alteredOrigin (.bit true) (.bit false)
private abbrev mappedFilled : Expr := .bitsFill alteredOrigin (.bit false)
private abbrev mappedConverted : Expr :=
  .convert .bits alteredOrigin alteredOrigin
    (.symm (.refl (.packet .ordinal) alteredOrigin)) mappedPattern
private abbrev mappedRaw : Code :=
  .gate 3 (.choice (.emit 8 mappedConverted) (.joinCaptured
    [(0, .emit 2 mappedFilled), (5, .emit 2 mappedFilled),
      (1, .emit 7 mappedPattern), (5, .emit 2 mappedFilled)]))

private def substituted : Program [] .bits alteredOrigin := checked.val.subst computed

private theorem substituted_raw : substituted.raw = mappedRaw := by
  change checked.val.raw.subst computed.data.root.raw computed.data.image = mappedRaw
  rw [checked.property]
  simp only [raw, children, Code.subst_gate, Code.subst_choice, Code.subst_emit,
    Code.subst_joinCaptured, List.map_cons, List.map_nil]
  rfl

private def substitutedReference : Program [] .bits alteredOrigin :=
  ⟨mappedRaw, substituted.context, substituted.originTyping, substituted_raw ▸ substituted.formed⟩

/-- A finite computed image traverses all raw annotations and remains executable for admission. -/
theorem nonidentity_substitution_changes_raw :
    origin ≠ alteredOrigin ∧ substituted.raw = mappedRaw ∧
      (Scheduled.Admission.admit [] .bits alteredOrigin mappedRaw).isOk = true := by
  refine ⟨?_, substituted_raw, ?_⟩
  · intro same
    cases same
  · rfl'

/-- The substituted raw source is readmitted, and its certified queries commute at every endpoint. -/
theorem nonidentity_substitution_readmits_queries (endpoint : Nat) :
    ∃ readmitted, Scheduled.Admission.admit [] .bits alteredOrigin mappedRaw = .ok readmitted ∧
      readmitted.val.raw = mappedRaw ∧
      Bank.query (readmitted.val.certified emptyEnv ()).bank endpoint =
        queryDen checked.val.formed (computed.pullEnv emptyEnv) () endpoint := by
  obtain ⟨readmitted, accepted⟩ := Scheduled.Admission.admit_complete substitutedReference
  refine ⟨readmitted, accepted, readmitted.property, ?_⟩
  calc
    Bank.query (readmitted.val.certified emptyEnv ()).bank endpoint =
        queryDen readmitted.val.formed emptyEnv () endpoint := query_sound _ endpoint
    _ = queryDen substitutedReference.formed emptyEnv () endpoint :=
      query_of_raw readmitted.val readmitted.property substitutedReference.formed _ _ _
    _ = queryDen substituted.formed emptyEnv () endpoint :=
      (query_of_raw substituted substituted_raw substitutedReference.formed _ _ _).symm
    _ = queryDen checked.val.formed (computed.pullEnv emptyEnv) () endpoint :=
      queryDen_substitution computed checked.val.formed emptyEnv () endpoint

end Minerva.Affect.DependentCode.ScheduledAdmissionExamples

/-! Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.ScheduledAdmissionExamples.raw_admission_certifies_exact_tree' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledAdmissionExamples.raw_admission_certifies_exact_tree

/-- info: 'Minerva.Affect.DependentCode.ScheduledAdmissionExamples.admitted_queries_match_every_endpoint' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledAdmissionExamples.admitted_queries_match_every_endpoint

/-- info: 'Minerva.Affect.DependentCode.ScheduledAdmissionExamples.empty_source_checks_context_and_origin' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledAdmissionExamples.empty_source_checks_context_and_origin

/-- info: 'Minerva.Affect.DependentCode.ScheduledAdmissionExamples.wrong_emission_indices_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledAdmissionExamples.wrong_emission_indices_rejected

/-- info: 'Minerva.Affect.DependentCode.ScheduledAdmissionExamples.masked_source_branches_checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledAdmissionExamples.masked_source_branches_checked

/-- info: 'Minerva.Affect.DependentCode.ScheduledAdmissionExamples.captured_occurrence_positions_retained' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledAdmissionExamples.captured_occurrence_positions_retained

/-- info: 'Minerva.Affect.DependentCode.ScheduledAdmissionExamples.admitted_order_and_maximum_timing' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledAdmissionExamples.admitted_order_and_maximum_timing

/-- info: 'Minerva.Affect.DependentCode.ScheduledAdmissionExamples.nonidentity_substitution_changes_raw' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledAdmissionExamples.nonidentity_substitution_changes_raw

/-- info: 'Minerva.Affect.DependentCode.ScheduledAdmissionExamples.nonidentity_substitution_readmits_queries' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledAdmissionExamples.nonidentity_substitution_readmits_queries
