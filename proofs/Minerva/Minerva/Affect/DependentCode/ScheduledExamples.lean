import Minerva.Affect.DependentCode.ScheduledCertificate
import Minerva.Affect.DependentCode.ScheduledSubstitution

/-! Pure dependent packet controls for scheduled source and substitution. -/

namespace Minerva.Affect.DependentCode.ScheduledExamples

open Scheduled
open Minerva.Affect.ScheduleBank

private abbrev ctx : Context := [⟨.ordinal, .root⟩]
private abbrev origin : Expr := .pack .ordinal .root (.field 0)
private def contextFormed : CtxOK ctx := .append .nil .root
private def originTyping : Has ctx origin (.read (.packet .ordinal)) :=
  .pack .root (.field rfl .root)
private abbrev pattern : Expr := .bitsPattern origin (.bit true) (.bit false)
private def patternTyping : Has ctx pattern (.value .bits origin) :=
  .bitsPattern originTyping (.bit true) (.bit false)
private abbrev filled : Expr := .bitsFill origin (.bit false)
private def filledTyping : Has ctx filled (.value .bits origin) :=
  .bitsFill originTyping (.bit false)

private def captureEnv (ordinal : Packet .ordinal) : BareEnv ctx Unit where
  root _ := ordinal.1
  packet f j r lookup _ := by
    cases j with
    | zero =>
      change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
      cases Option.some.inj lookup
      exact ordinal
    | succ j => simp [ctx] at lookup

private theorem captureEnv_laws (ordinal : Packet .ordinal) : EnvLaws (captureEnv ordinal) := by
  constructor
  intro f j r lookup read state
  cases j with
  | zero =>
    change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
    cases Option.some.inj lookup
    cases read
    rfl
  | succ j => simp [ctx] at lookup

private def first : Packet .ordinal := ⟨(1 : Fin 3), (1 : Fin 3)⟩
private def second : Packet .ordinal := ⟨(1 : Fin 3), (2 : Fin 3)⟩

/-- Scope alone cannot admit a Boolean emission as a dependent bit packet. -/
theorem wrong_family_emission_rejected :
    (.bit true : Expr).Scoped ctx.length ∧
      ¬ Nonempty (Formed ctx .bits origin (.emit 4 (.bit true))) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨formed⟩
  cases formed with
  | emit value => cases value

/-- Equal descriptors retain distinct whole origins and therefore different vector widths. -/
theorem captured_child_determines_vector_width :
    EnvLaws (captureEnv first) ∧ EnvLaws (captureEnv second) ∧
      (evalOperation patternTyping (captureEnv first) ()).1 = first ∧
      (evalOperation patternTyping (captureEnv second) ()).1 = second ∧
      (evalOperation patternTyping (captureEnv first) ()).1.2.val + 1 = 2 ∧
      (evalOperation patternTyping (captureEnv second) ()).1.2.val + 1 = 3 ∧
      (evalOperation patternTyping (captureEnv first) ()).2 (0 : Fin 2) = true ∧
      (evalOperation patternTyping (captureEnv first) ()).2 (1 : Fin 2) = false :=
  ⟨captureEnv_laws first, captureEnv_laws second, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def emitted : Program ctx .bits origin :=
  ⟨.emit 4 pattern, contextFormed, originTyping, .emit patternTyping⟩

private def falseOnly : Program ctx .bits origin :=
  ⟨.emit 4 filled, contextFormed, originTyping, .emit filledTyping⟩

private abbrev wide : Context := ctx ++ [⟨.bits, origin⟩]
private def wideFormed : CtxOK wide := .append contextFormed originTyping
private def computedData : ScopedSubst wide.length ctx.length where
  root := ⟨.root, rfl⟩
  images := [⟨.ordinalLast .root, rfl⟩]
  length := rfl

private def computed : TypedSubst wide ctx where
  data := computedData
  sourceFormed := wideFormed
  targetFormed := contextFormed
  rootTyping := .root
  fieldTyping j f r lookup := by
    cases j with
    | zero =>
      change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
      cases Option.some.inj lookup
      exact .ordinalLast .root
    | succ j => simp [ctx] at lookup

private def wideEnv : BareEnv wide Unit where
  root _ := 1
  packet f j r lookup _ := by
    cases j with
    | zero =>
      cases f with
      | ordinal => exact first
      | bits => simp [wide, ctx] at lookup
    | succ j =>
      cases j with
      | zero =>
        cases f with
        | ordinal => simp [wide, ctx] at lookup
        | bits => exact ⟨first, fun _ => false⟩
      | succ j => simp [wide, ctx] at lookup

private theorem wideEnv_laws : EnvLaws wideEnv := by
  constructor
  intro f j r lookup read state
  cases j with
  | zero =>
    change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
    cases Option.some.inj lookup
    cases read
    rfl
  | succ j =>
    cases j with
    | zero =>
      change some (⟨.bits, origin⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
      cases Option.some.inj lookup
      cases read with
      | pack descriptorRead field =>
        cases descriptorRead
        cases field with
        | field lookup descriptorRead => rfl
    | succ j => simp [wide, ctx] at lookup

/-- A computed field image changes the complete origin and its dependent vector width. -/
theorem nonidentity_substitution_changes_capture (endpoint : Nat) :
    EnvLaws wideEnv ∧
      (emitted.subst computed).raw =
        .emit 4 (.bitsPattern (.pack .ordinal .root (.ordinalLast .root))
          (.bit true) (.bit false)) ∧
      Bank.query (compile (Formed.subst computed emitted.formed) wideEnv ()) endpoint =
        queryDen emitted.formed (computed.pullEnv wideEnv) () endpoint ∧
      (evalOperation patternTyping (computed.pullEnv wideEnv) ()).1 = second ∧
      (evalOperation patternTyping (computed.pullEnv wideEnv) ()).1.2.val + 1 = 3 := by
  refine ⟨wideEnv_laws, ?_, ?_, rfl, rfl⟩
  · simp only [Program.subst, emitted, Code.subst_emit]
    rfl
  · rw [compile_substitution, compile_correct]

private abbrev collisionNodes : List (Nat × Code) :=
  [(5, .emit 2 (.field 0)), (5, .emit 2 (.ordinalLast .root))]

private def isFieldEmission : Code → Bool
  | .emit _ (.field _) => true
  | _ => false

private def collisionFormation (child : Nat × Code) (member : child ∈ collisionNodes) :
    Formed ctx .ordinal .root child.2 := by
  simp only [collisionNodes, List.mem_cons, List.not_mem_nil, or_false] at member
  if fieldChild : isFieldEmission child.2 = true then
    have same : child = (5, .emit 2 (.field 0)) := by
      rcases member with same | same
      · exact same
      · subst child
        cases fieldChild
    cases same
    exact .emit (.field rfl .root)
  else
    have same : child = (5, .emit 2 (.ordinalLast .root)) := by
      rcases member with same | same
      · subst child
        exact False.elim (fieldChild rfl)
      · exact same
    cases same
    exact .emit (.ordinalLast .root)

private def collision : Program ctx .ordinal .root :=
  ⟨.joinCaptured collisionNodes, contextFormed, .root, .joinCaptured collisionFormation⟩

/-- Substitution may merge child syntax while retaining both ordered occurrences. -/
theorem substitution_collision_retains_occurrences :
    (.emit 2 (.field 0) : Code) ≠ .emit 2 (.ordinalLast .root) ∧
      (collision.subst computed).raw =
        .joinCaptured [(5, .emit 2 (.ordinalLast .root)), (5, .emit 2 (.ordinalLast .root))] ∧
      Bank.query (compile (Formed.subst computed collision.formed) wideEnv ()) 5 =
        [second, second] ∧
      Replay.verify (Formed.subst computed collision.formed) wideEnv ()
        (compile (Formed.subst computed collision.formed) wideEnv ())
        (certificate (Formed.subst computed collision.formed) wideEnv ()) = true := by
  refine ⟨?_, ?_, ?_, verify_certificate _ _ _⟩
  · intro same
    cases same
  · simp only [Program.subst, collision, Code.subst_joinCaptured, collisionNodes,
      List.map_cons, List.map_nil, Code.subst_emit]
    rfl
  · rw [compile_substitution, compile_correct]
    have fieldQuery (member : (5, Code.emit 2 (.field 0)) ∈ collisionNodes) :
        queryDen (collisionFormation (5, .emit 2 (.field 0)) member)
          (computed.pullEnv wideEnv) () 5 = [second] :=
      (queryDen_coherent _ (.emit (.field rfl .root)) _ _ _).trans (by
        rw [queryDen_emit]
        rfl)
    have lastQuery (member : (5, Code.emit 2 (.ordinalLast .root)) ∈ collisionNodes) :
        queryDen (collisionFormation (5, .emit 2 (.ordinalLast .root)) member)
          (computed.pullEnv wideEnv) () 5 = [second] :=
      (queryDen_coherent _ (.emit (.ordinalLast .root)) _ _ _).trans (by
        rw [queryDen_emit]
        rfl)
    change queryDen (.joinCaptured collisionFormation) (computed.pullEnv wideEnv) () 5 = _
    rw [queryDen_joinCaptured, queryCaptured_cons, queryCaptured_cons, queryCaptured_nil]
    simp only [if_pos (Nat.le_refl 5), List.append_nil]
    rw [fieldQuery, lastQuery]
    rfl

private abbrev converted : Expr :=
  .convert .bits origin origin (.refl (.packet .ordinal) origin) pattern
private def convertedTyping : Has ctx converted (.value .bits origin) :=
  .convert patternTyping (.refl originTyping)
private abbrev alternative : Expr :=
  .convert .bits origin origin (.symm (.refl (.packet .ordinal) origin)) pattern
private def alternativeTyping : Has ctx alternative (.value .bits origin) :=
  .convert patternTyping (.symm (.refl originTyping))
private def convertedProgram : Program ctx .bits origin :=
  ⟨.emit 4 converted, contextFormed, originTyping, .emit convertedTyping⟩
private def alternativeProgram : Program ctx .bits origin :=
  ⟨.emit 4 alternative, contextFormed, originTyping, .emit alternativeTyping⟩

private def duplicated : Program ctx .bits origin :=
  ⟨.choice emitted.raw emitted.raw, contextFormed, originTyping,
    .choice emitted.formed emitted.formed⟩

private def ordered : Program ctx .bits origin :=
  ⟨.choice (.emit 8 pattern) (.emit 4 filled), contextFormed, originTyping,
    .choice (.emit patternTyping) (.emit filledTyping)⟩

private abbrev childNodes : List (Nat × Code) :=
  [(5, .emit 2 pattern), (1, .emit 7 filled)]

private def childFormation (child : Nat × Code) (member : child ∈ childNodes) :
    Formed ctx .bits origin child.2 := by
  simp only [childNodes, List.mem_cons, List.not_mem_nil, or_false] at member
  if firstChild : child.1 = 5 then
    have same : child = (5, .emit 2 pattern) := by
      rcases member with same | same
      · exact same
      · subst child
        cases firstChild
    cases same
    exact .emit patternTyping
  else
    have same : child = (1, .emit 7 filled) := by
      rcases member with same | same
      · subst child
        exact False.elim (firstChild rfl)
      · exact same
    cases same
    exact .emit filledTyping

private def captured : Program ctx .bits origin :=
  ⟨.gate 3 (.joinCaptured childNodes), contextFormed, originTyping,
    .gate (.joinCaptured childFormation)⟩

/-- Gate and capture bounds use the maximum with each actual inner release. -/
theorem captured_children_use_current_endpoint :
    queryDen captured.formed (captureEnv first) () 4 = [] ∧
      queryDen captured.formed (captureEnv first) () 5 =
        [evalOperation patternTyping (captureEnv first) ()] ∧
      queryDen captured.formed (captureEnv first) () 7 =
        [evalOperation patternTyping (captureEnv first) (),
          evalOperation filledTyping (captureEnv first) ()] := by
  have firstQuery (member : (5, Code.emit 2 pattern) ∈ childNodes) (endpoint : Nat) :
      queryDen (childFormation (5, .emit 2 pattern) member) (captureEnv first) () endpoint =
        if 2 ≤ endpoint then [evalOperation patternTyping (captureEnv first) ()] else [] :=
    (queryDen_coherent _ (.emit patternTyping) _ _ _).trans
      (queryDen_emit patternTyping _ _ _)
  have secondQuery (member : (1, Code.emit 7 filled) ∈ childNodes) (endpoint : Nat) :
      queryDen (childFormation (1, .emit 7 filled) member) (captureEnv first) () endpoint =
        if 7 ≤ endpoint then [evalOperation filledTyping (captureEnv first) ()] else [] :=
    (queryDen_coherent _ (.emit filledTyping) _ _ _).trans
      (queryDen_emit filledTyping _ _ _)
  constructor
  · (simp [captured, queryCaptured, childNodes, List.attach_cons, secondQuery]; rfl)
  constructor <;> (simp [captured, queryCaptured, childNodes, List.attach_cons,
    firstQuery, secondQuery]; rfl)

/-- Alternative equality-plan syntax denotes the same complete captured packet. -/
theorem conversion_retains_whole_packet :
    converted ≠ alternative ∧
      evalOperation convertedTyping (captureEnv first) () =
        evalOperation alternativeTyping (captureEnv first) () ∧
      evalOperation convertedTyping (captureEnv first) () =
        evalOperation patternTyping (captureEnv first) () := by
  refine ⟨?_, rfl, rfl⟩
  intro same
  cases same

/-- Canonical certificates cover ordered answers at every endpoint. -/
theorem independent_replay_covers_every_endpoint (endpoint : Nat) :
    Replay.verify captured.formed (captureEnv first) ()
      (compile captured.formed (captureEnv first) ())
      (certificate captured.formed (captureEnv first) ()) = true ∧
      Bank.query (compile captured.formed (captureEnv first) ()) endpoint =
        queryDen captured.formed (captureEnv first) () endpoint :=
  ⟨verify_certificate _ _ _, Replay.verify_sound _ _ _ _ _ (verify_certificate _ _ _) endpoint⟩

private theorem reject_at {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (formed : Formed ctx family origin code) (env : BareEnv ctx carrier)
    (state : carrier) (bank : Bank (Packet family)) (cert : Replay.Certificate family)
    (endpoint : Nat) (different : Bank.query bank endpoint ≠ queryDen formed env state endpoint) :
    Replay.verify formed env state bank cert = false :=
  Bool.eq_false_of_not_eq_true fun accepted =>
    different (Replay.verify_sound formed env state bank cert accepted endpoint)

/-- Changing a captured child changes the whole packet, even at the same descriptor. -/
theorem changed_capture_certificate_rejected :
    Replay.verify emitted.formed (captureEnv second) ()
      (compile emitted.formed (captureEnv first) ())
      (certificate emitted.formed (captureEnv first) ()) = false := by
  apply reject_at _ _ _ _ _ 4
  intro same
  rw [compile_correct] at same
  simp only [emitted, queryDen_emit, Nat.le_refl, if_true] at same
  have origins := congrArg (List.map fun value : Packet .bits => value.1.2.val) same
  change [1] = [2] at origins
  cases origins

/-- Whole-vector equality checks coordinates as well as origin and width. -/
theorem changed_coordinate_certificate_rejected :
    Replay.verify emitted.formed (captureEnv first) ()
      (compile falseOnly.formed (captureEnv first) ())
      (certificate emitted.formed (captureEnv first) ()) = false := by
  apply reject_at _ _ _ _ _ 4
  intro same
  rw [compile_correct] at same
  simp only [falseOnly, emitted, queryDen_emit, Nat.le_refl, if_true] at same
  have heads := congrArg (List.map fun value : Packet .bits => value.2 ⟨0, by omega⟩) same
  change [false] = [true] at heads
  cases heads

/-- Equality-plan metadata is source-bound even when both programs denote the same packets. -/
theorem alternative_plan_certificate_rejected :
    compile convertedProgram.formed (captureEnv first) () =
      compile alternativeProgram.formed (captureEnv first) () ∧
      Replay.verify alternativeProgram.formed (captureEnv first) ()
        (compile convertedProgram.formed (captureEnv first) ())
        (certificate convertedProgram.formed (captureEnv first) ()) = false := by
  constructor
  · simp only [convertedProgram, alternativeProgram, compile_emit]
    rfl
  · simp [alternativeProgram, convertedProgram, Replay.verify, certificate, Replay.replay,
      alternative, converted]

/-- Ordered query equality retains repeated occurrences. -/
theorem duplicated_occurrence_retained :
    Bank.query (compile duplicated.formed (captureEnv first) ()) 4 =
      [evalOperation patternTyping (captureEnv first) (),
        evalOperation patternTyping (captureEnv first) ()] := by
  rw [compile_correct]
  simp [duplicated, emitted]
  rfl

/-- A later release may insert before an earlier answer in retained source order. -/
theorem release_order_does_not_sort_answers :
    Bank.query (compile ordered.formed (captureEnv first) ()) 4 =
      [evalOperation filledTyping (captureEnv first) ()] ∧
      Bank.query (compile ordered.formed (captureEnv first) ()) 8 =
        [evalOperation patternTyping (captureEnv first) (),
          evalOperation filledTyping (captureEnv first) ()] := by
  constructor <;> rw [compile_correct] <;> (simp [ordered]; rfl)

private def masked : Program ctx .bits origin :=
  ⟨.gate 10 (.emit 2 pattern), contextFormed, originTyping, .gate (.emit patternTyping)⟩
private def retimed : Program ctx .bits origin :=
  ⟨.gate 10 (.emit 3 pattern), contextFormed, originTyping, .gate (.emit patternTyping)⟩

/-- Masked inner timing still belongs to the original source certificate. -/
theorem masked_inner_timestamp_rejected :
    compile masked.formed (captureEnv first) () = compile retimed.formed (captureEnv first) () ∧
      Replay.verify retimed.formed (captureEnv first) ()
        (compile masked.formed (captureEnv first) ())
        (certificate masked.formed (captureEnv first) ()) = false := by
  constructor
  · simp only [masked, retimed, compile_gate, compile_emit, Bank.raiseTime, List.map_cons,
      List.map_nil]
    rfl
  · simp [retimed, masked, Replay.verify, certificate, Replay.replay]

private def emptyProgram : Program ctx .bits origin :=
  ⟨.empty, contextFormed, originTyping, .empty⟩

/-- All-false vector evidence is inhabited; empty evidence has no packet. -/
theorem false_vector_is_distinct_from_empty_evidence :
    Bank.observe (fun _ => true) (compile falseOnly.formed (captureEnv first) ()) = true ∧
      Bank.observe (fun value => value.2 ⟨0, by omega⟩)
        (compile falseOnly.formed (captureEnv first) ()) = false ∧
      Bank.observe (fun _ => true) (compile emptyProgram.formed (captureEnv first) ()) = false := by
  simp only [falseOnly, emptyProgram, compile_emit, compile_empty, Bank.observe]
  exact ⟨rfl, rfl, rfl⟩

/-- Every finite horizon admits a later certified dependent packet. -/
theorem no_finite_future_horizon (horizon : Nat) :
    let late : Formed ctx .bits origin (.emit (horizon + 1) pattern) := .emit patternTyping
    Replay.verify late (captureEnv first) () (compile late (captureEnv first) ())
        (certificate late (captureEnv first) ()) = true ∧
      Bank.query (compile late (captureEnv first) ()) horizon = [] ∧
      Bank.query (compile late (captureEnv first) ()) (horizon + 1) =
        [evalOperation patternTyping (captureEnv first) ()] := by
  dsimp only
  refine ⟨verify_certificate _ _ _, ?_, ?_⟩
  · rw [compile_correct, queryDen_emit, if_neg (by omega)]
    rfl
  · rw [compile_correct, queryDen_emit, if_pos (Nat.le_refl _)]

end Minerva.Affect.DependentCode.ScheduledExamples

/-! Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.wrong_family_emission_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.wrong_family_emission_rejected

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.captured_child_determines_vector_width' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.captured_child_determines_vector_width

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.nonidentity_substitution_changes_capture' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.nonidentity_substitution_changes_capture

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.substitution_collision_retains_occurrences' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.substitution_collision_retains_occurrences

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.captured_children_use_current_endpoint' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.captured_children_use_current_endpoint

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.conversion_retains_whole_packet' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.conversion_retains_whole_packet

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.independent_replay_covers_every_endpoint' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.independent_replay_covers_every_endpoint

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.changed_capture_certificate_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.changed_capture_certificate_rejected

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.changed_coordinate_certificate_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.changed_coordinate_certificate_rejected

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.alternative_plan_certificate_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.alternative_plan_certificate_rejected

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.duplicated_occurrence_retained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.duplicated_occurrence_retained

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.release_order_does_not_sort_answers' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.release_order_does_not_sort_answers

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.masked_inner_timestamp_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.masked_inner_timestamp_rejected

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.false_vector_is_distinct_from_empty_evidence' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.false_vector_is_distinct_from_empty_evidence

/-- info: 'Minerva.Affect.DependentCode.ScheduledExamples.no_finite_future_horizon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScheduledExamples.no_finite_future_horizon
