import Minerva.Process.Scoped.CompletionFlowDiagnosticEvidence

set_option autoImplicit false

/-!
# Deterministic validation of finite flow envelopes

The validator checks the incoming table, message table, profile, and complete
syntax in that order. Table checks select duplicate keys in row order, then
missing keys in expected-list order, extra keys in row order, and foreign values
in row order with ascending origin indices. Profile checks select origin,
producer, then consumer collisions in lexicographic ascending slot order, then
missing origins, producers, and consumers in ascending slot order.

Syntax checks the left branch before the right branch. At each communication it
checks subjects, payload inclusion, then the body. Subject candidates and slots
are ascending; unauthorized protected use precedes designated-origin mismatch
at a candidate/slot pair. Payload pairs are ascending by subject then payload.
Every rejection carries evidence for the exact supplied source and envelope;
it makes no claim about reachable unsafe behavior.
-/

namespace Minerva.Process.Scoped.Completion.Flow.Diagnostics

/-- A finite inspection retains the proof obtained on the branch it computes. -/
private inductive Inspection (Error : Type) (accepted : Prop) (refutes : Error → Prop)
  | passed (proof : accepted)
  | failed (error : Error) (proof : refutes error)

private def Inspection.result {Error : Type} {accepted : Prop} {refutes : Error → Prop} :
    Inspection Error accepted refutes → Except Error Unit
  | .passed _ => Except.ok ()
  | .failed error _ => Except.error error

/-- Search the concrete list, retaining its first failed decidable obligation. -/
private def inspectList {Value : Type} (property : Value → Prop)
    [∀ value, Decidable (property value)] :
    (values : List Value) →
      Inspection Value (∀ value ∈ values, property value)
        (fun value => value ∈ values ∧ ¬ property value)
  | [] => .passed (by simp)
  | value :: rest =>
      if checked : property value then
        match inspectList property rest with
        | .passed proof => .passed (by
            intro other member
            rcases List.mem_cons.mp member with equal | inRest
            · exact equal ▸ checked
            · exact proof other inRest)
        | .failed other proof => .failed other ⟨List.mem_cons_of_mem _ proof.1, proof.2⟩
      else .failed value ⟨List.mem_cons_self, checked⟩

private def tableCandidates {Key : Type} (rows : List (Key × Finset Origin)) :
    List (Key × Origin) :=
  rows.flatMap fun row => (orderedOrigins row.2).map fun value => (row.1, value)

private theorem mem_tableCandidates {Key : Type} {rows : List (Key × Finset Origin)}
    {key : Key} {value : Origin} :
    (key, value) ∈ tableCandidates rows ↔
      ∃ bound, (key, bound) ∈ rows ∧ value ∈ bound := by
  constructor
  · intro member
    obtain ⟨⟨other, bound⟩, row, valueMember⟩ := List.mem_flatMap.mp member
    obtain ⟨candidate, candidateMember, equal⟩ := List.mem_map.mp valueMember
    cases equal
    exact ⟨bound, row, (mem_orderedOrigins value bound).mp candidateMember⟩
  · rintro ⟨bound, row, member⟩
    apply List.mem_flatMap.mpr
    refine ⟨(key, bound), row, ?_⟩
    exact List.mem_map.mpr ⟨value, (mem_orderedOrigins value bound).mpr member, rfl⟩

private def inspectTable {Key : Type} [DecidableEq Key] (expected : List Key)
    (origins : Finset Origin) (rows : List (Key × Finset Origin)) :
    Inspection (TableError Key) (TableValid expected origins rows)
      (TableError.Refutes expected origins rows) :=
  let keys := rows.map Prod.fst
  match inspectList (fun key => keys.count key ≤ 1) keys with
  | .failed key proof => .failed (.duplicate key) (Nat.succ_le_of_lt (Nat.lt_of_not_ge proof.2))
  | .passed unique =>
    match inspectList (fun key => key ∈ keys) expected with
    | .failed key proof => .failed (.missing key) proof
    | .passed present =>
      match inspectList (fun key => key ∈ expected) keys with
      | .failed key proof => .failed (.extra key) proof
      | .passed exactDomain =>
        match inspectList (fun pair : Key × Origin => pair.2 ∈ origins) (tableCandidates rows) with
        | .failed pair proof => .failed (.foreignValue pair.1 pair.2) (by
            obtain ⟨bound, row, member⟩ := mem_tableCandidates.mp proof.1
            exact ⟨bound, row, member, proof.2⟩)
        | .passed owned => .passed (by
            refine ⟨List.nodup_iff_count_le_one.mpr ?_, ?_, ?_⟩
            · intro key
              by_cases member : key ∈ keys
              · exact unique key member
              · change keys.count key ≤ 1
                rw [List.count_eq_zero_of_not_mem member]
                exact Nat.zero_le _
            · apply Finset.ext
              intro key
              simp only [List.mem_toFinset]
              exact ⟨exactDomain key, present key⟩
            · rintro ⟨key, bound⟩ row value member
              exact owned (key, value) (mem_tableCandidates.mpr ⟨bound, row, member⟩))

/-- Validate exact domains and source ownership without changing table contents. -/
def validateTable {Key : Type} [DecidableEq Key] (expected : List Key)
    (origins : Finset Origin) (rows : List (Key × Finset Origin)) : Except (TableError Key) Unit :=
  (inspectTable expected origins rows).result

theorem validateTable_spec {Key : Type} [DecidableEq Key] (expected : List Key)
    (origins : Finset Origin) (rows : List (Key × Finset Origin)) :
    match validateTable expected origins rows with
    | Except.ok _ => TableValid expected origins rows
    | Except.error error => TableError.Refutes expected origins rows error := by
  unfold validateTable
  cases inspectTable expected origins rows with
  | passed proof => exact proof
  | failed error proof => exact proof

theorem validateTable_ok_iff {Key : Type} [DecidableEq Key] (expected : List Key)
    (origins : Finset Origin) (rows : List (Key × Finset Origin)) :
    validateTable expected origins rows = Except.ok () ↔ TableValid expected origins rows := by
  have spec := validateTable_spec expected origins rows
  cases result : validateTable expected origins rows with
  | ok value =>
      rw [result] at spec
      cases value
      exact ⟨fun _ => spec, fun _ => rfl⟩
  | error error =>
      rw [result] at spec
      constructor
      · intro equal
        cases equal
      · intro valid
        exact False.elim (TableError.Refutes.not_valid spec valid)

theorem validateTable_error_sound {Key : Type} [DecidableEq Key] (expected : List Key)
    (origins : Finset Origin) (rows : List (Key × Finset Origin)) (error : TableError Key)
    (rejected : validateTable expected origins rows = Except.error error) :
    TableError.Refutes expected origins rows error := by
  have spec := validateTable_spec expected origins rows
  rw [rejected] at spec
  exact spec

private def slotPairs (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun first => (List.finRange k).map fun second => (first, second)

private theorem mem_slotPairs {k : ℕ} (first second : Fin k) :
    (first, second) ∈ slotPairs k := by
  apply List.mem_flatMap.mpr
  refine ⟨first, List.mem_finRange first, ?_⟩
  exact List.mem_map.mpr ⟨second, List.mem_finRange second, rfl⟩

private def inspectInjection {Key : Type} [DecidableEq Key] {k : ℕ} (values : Fin k → Key) :
    Inspection (Fin k × Fin k) (Function.Injective values)
      (fun pair => pair.1 ≠ pair.2 ∧ values pair.1 = values pair.2) :=
  match inspectList (fun pair : Fin k × Fin k =>
      values pair.1 ≠ values pair.2 ∨ pair.1 = pair.2) (slotPairs k) with
  | .failed pair proof => .failed pair (by
      have failed := not_or.mp proof.2
      exact ⟨failed.2, Decidable.not_not.mp failed.1⟩)
  | .passed proof => .passed (by
      intro first second same
      rcases proof (first, second) (mem_slotPairs first second) with distinct | equal
      · exact False.elim (distinct same)
      · exact equal)

private def inspectSlots {k : ℕ} (property : Fin k → Prop)
    [∀ slot, Decidable (property slot)] :
    Inspection (Fin k) (∀ slot, property slot) (fun slot => ¬ property slot) :=
  match inspectList property (List.finRange k) with
  | .failed slot proof => .failed slot proof.2
  | .passed proof => .passed (fun slot => proof slot (List.mem_finRange slot))

private def inspectProfile {k : ℕ} (ports : Ports k) (source : Source) :
    Inspection (ProfileError k) (ProfileValid ports source) (ProfileError.Refutes ports source) :=
  match inspectInjection (fun slot => (ports slot).origin) with
  | .failed pair proof => .failed (.originCollision pair.1 pair.2 (ports pair.1).origin)
      ⟨proof.1, rfl, proof.2.symm⟩
  | .passed originsUnique =>
    match inspectInjection (fun slot => (ports slot).producer) with
    | .failed pair proof => .failed (.producerCollision pair.1 pair.2 (ports pair.1).producer)
        ⟨proof.1, rfl, proof.2.symm⟩
    | .passed producersUnique =>
      match inspectInjection (fun slot => (ports slot).consumer) with
      | .failed pair proof => .failed (.consumerCollision pair.1 pair.2 (ports pair.1).consumer)
          ⟨proof.1, rfl, proof.2.symm⟩
      | .passed consumersUnique =>
        match inspectSlots (fun slot => (ports slot).origin ∈ source.process.origins.toFinset) with
        | .failed slot proof => .failed (.missingOrigin slot (ports slot).origin) ⟨rfl, proof⟩
        | .passed originsPresent =>
          match inspectSlots (fun slot => Prefix.output (ports slot).producer ∈ source.process.prefixes) with
          | .failed slot proof => .failed (.missingProducer slot (ports slot).producer) ⟨rfl, proof⟩
          | .passed producersPresent =>
            match inspectSlots (fun slot => Prefix.input (ports slot).consumer ∈ source.process.prefixes) with
            | .failed slot proof => .failed (.missingConsumer slot (ports slot).consumer) ⟨rfl, proof⟩
            | .passed consumersPresent => .passed ⟨originsUnique, producersUnique, consumersUnique,
                (fun slot => ⟨producersPresent slot, consumersPresent slot⟩), originsPresent⟩

/-- Validate the unchanged finite protected-role profile against the source. -/
def validateProfile {k : ℕ} (ports : Ports k) (source : Source) : Except (ProfileError k) Unit :=
  (inspectProfile ports source).result

theorem validateProfile_spec {k : ℕ} (ports : Ports k) (source : Source) :
    match validateProfile ports source with
    | Except.ok _ => ProfileValid ports source
    | Except.error error => ProfileError.Refutes ports source error := by
  unfold validateProfile
  cases inspectProfile ports source with
  | passed proof => exact proof
  | failed error proof => exact proof

theorem validateProfile_ok_iff {k : ℕ} (ports : Ports k) (source : Source) :
    validateProfile ports source = Except.ok () ↔ ProfileValid ports source := by
  have spec := validateProfile_spec ports source
  cases result : validateProfile ports source with
  | ok value =>
      rw [result] at spec
      cases value
      exact ⟨fun _ => spec, fun _ => rfl⟩
  | error error =>
      rw [result] at spec
      constructor
      · intro equal
        cases equal
      · intro valid
        exact False.elim (ProfileError.Refutes.not_valid spec valid)

theorem validateProfile_error_sound {k : ℕ} (ports : Ports k) (source : Source)
    (error : ProfileError k) (rejected : validateProfile ports source = Except.error error) :
    ProfileError.Refutes ports source error := by
  have spec := validateProfile_spec ports source
  rw [rejected] at spec
  exact spec

private def subjectPairs (values : Finset Origin) (k : ℕ) : List (Origin × Fin k) :=
  (orderedOrigins values).flatMap fun candidate =>
    (List.finRange k).map fun slot => (candidate, slot)

private theorem mem_subjectPairs {k : ℕ} {values : Finset Origin}
    {candidate : Origin} {slot : Fin k} :
    (candidate, slot) ∈ subjectPairs values k ↔ candidate ∈ values := by
  constructor
  · intro member
    obtain ⟨other, otherMember, slotMember⟩ := List.mem_flatMap.mp member
    obtain ⟨otherSlot, _, equal⟩ := List.mem_map.mp slotMember
    cases equal
    exact (mem_orderedOrigins candidate values).mp otherMember
  · intro member
    apply List.mem_flatMap.mpr
    refine ⟨candidate, (mem_orderedOrigins candidate values).mpr member, ?_⟩
    exact List.mem_map.mpr ⟨slot, List.mem_finRange slot, rfl⟩

private def inspectSubjects {k : ℕ} (ports : Ports k) (occurrence : Prefix)
    (values : Finset Origin) :
    Inspection (Origin × Fin k × SubjectConflict)
      (∀ candidate ∈ values, AllowedSubject ports occurrence (some candidate))
      (fun failed => failed.1 ∈ values ∧
        SubjectConflict.Refutes (ports failed.2.1) occurrence failed.1 failed.2.2) :=
  match inspectList (fun pair : Origin × Fin k =>
      pair.1 = (ports pair.2).origin ↔
        occurrence = .output (ports pair.2).producer ∨
          occurrence = .input (ports pair.2).consumer) (subjectPairs values k) with
  | .passed proof => .passed (by
      intro candidate member slot
      have atSlot := proof (candidate, slot) (mem_subjectPairs.mpr member)
      refine ⟨?_, ?_⟩
      · intro possible
        rcases possible with absent | equal
        · cases absent
        · exact atSlot.mp (Option.some.inj equal)
      · intro designated
        exact congrArg some (atSlot.mpr designated))
  | .failed pair proof =>
      if same : pair.1 = (ports pair.2).origin then
        if designated : occurrence = .output (ports pair.2).producer ∨
            occurrence = .input (ports pair.2).consumer then
          False.elim (proof.2 ⟨fun _ => designated, fun _ => same⟩)
        else .failed (pair.1, pair.2, .unauthorizedProtectedUse)
          ⟨mem_subjectPairs.mp proof.1, same,
            (fun equal => designated (Or.inl equal)), (fun equal => designated (Or.inr equal))⟩
      else
        if designated : occurrence = .output (ports pair.2).producer ∨
            occurrence = .input (ports pair.2).consumer then
          .failed (pair.1, pair.2, .designatedOriginMismatch)
            ⟨mem_subjectPairs.mp proof.1, designated, same⟩
        else False.elim (proof.2
          ⟨fun equal => False.elim (same equal), fun role => False.elim (designated role)⟩)

private def payloadPairs (subjects : Finset Origin) (payloads : Origin → Finset Origin) :
    List (Origin × Origin) :=
  (orderedOrigins subjects).flatMap fun subject =>
    (orderedOrigins (payloads subject)).map fun payload => (subject, payload)

private theorem mem_payloadPairs {subjects : Finset Origin} {payloads : Origin → Finset Origin}
    {subject payload : Origin} :
    (subject, payload) ∈ payloadPairs subjects payloads ↔
      subject ∈ subjects ∧ payload ∈ payloads subject := by
  constructor
  · intro member
    obtain ⟨other, otherMember, payloadMember⟩ := List.mem_flatMap.mp member
    obtain ⟨otherPayload, candidateMember, equal⟩ := List.mem_map.mp payloadMember
    cases equal
    exact ⟨(mem_orderedOrigins subject subjects).mp otherMember,
      (mem_orderedOrigins payload (payloads subject)).mp candidateMember⟩
  · rintro ⟨subjectMember, payloadMember⟩
    apply List.mem_flatMap.mpr
    refine ⟨subject, (mem_orderedOrigins subject subjects).mpr subjectMember, ?_⟩
    exact List.mem_map.mpr
      ⟨payload, (mem_orderedOrigins payload (payloads subject)).mpr payloadMember, rfl⟩

private def inspectInclusions (subjects : Finset Origin)
    (payloads permitted : Origin → Finset Origin) :
    Inspection (Origin × Origin) (∀ subject ∈ subjects, payloads subject ⊆ permitted subject)
      (fun failed => failed.1 ∈ subjects ∧ failed.2 ∈ payloads failed.1 ∧
        failed.2 ∉ permitted failed.1) :=
  match inspectList (fun pair : Origin × Origin => pair.2 ∈ permitted pair.1)
      (payloadPairs subjects payloads) with
  | .passed proof => .passed (by
      intro subject subjectMember payload payloadMember
      exact proof (subject, payload) (mem_payloadPairs.mpr ⟨subjectMember, payloadMember⟩))
  | .failed pair proof => .failed pair
      ⟨(mem_payloadPairs.mp proof.1).1, (mem_payloadPairs.mp proof.1).2, proof.2⟩

private def inspectProcess {k : ℕ} (ports : Ports k) (envelope : Envelope) :
    {n : ℕ} → (process : Process n) → (bound : BoundEnvironment n) →
      Inspection (ProcessError k) (ProcessSafe ports envelope process bound)
        (ProcessFailure ports envelope process bound)
  | _, .zero, _ => .passed trivial
  | _, .parallel left right, bound =>
      match inspectProcess ports envelope left bound with
      | .failed error proof => .failed error (.parallel_left proof)
      | .passed leftSafe =>
        match inspectProcess ports envelope right bound with
        | .failed error proof => .failed error (.parallel_right proof)
        | .passed rightSafe => .passed ⟨leftSafe, rightSafe⟩
  | _, .restrict origin body, bound =>
      match inspectProcess ports envelope body (bound.extend {origin}) with
      | .failed error proof => .failed error (.restrict proof)
      | .passed safe => .passed safe
  | _, .silent _ body, bound =>
      match inspectProcess ports envelope body bound with
      | .failed error proof => .failed error (.silent proof)
      | .passed safe => .passed safe
  | _, .output id subject payload body, bound =>
      match inspectSubjects ports (.output id) (bound subject) with
      | .failed failed proof => .failed (.subject (.output id) failed.1 failed.2.1 failed.2.2)
          (.output_subject proof.1 proof.2)
      | .passed subjectsSafe =>
        match inspectInclusions (bound subject) (fun _ => bound payload) envelope.messageBound with
        | .failed failed proof => .failed (.outputPayload id failed.1 failed.2)
            (.output_payload proof.1 proof.2.1 proof.2.2)
        | .passed payloadsSafe =>
          match inspectProcess ports envelope body bound with
          | .failed error proof => .failed error (.output_body proof)
          | .passed bodySafe => .passed ⟨subjectsSafe, payloadsSafe, bodySafe⟩
  | _, .input id subject body, bound =>
      match inspectSubjects ports (.input id) (bound subject) with
      | .failed failed proof => .failed (.subject (.input id) failed.1 failed.2.1 failed.2.2)
          (.input_subject proof.1 proof.2)
      | .passed subjectsSafe =>
        match inspectInclusions (bound subject) envelope.messageBound
            (fun _ => envelope.inputBound id) with
        | .failed failed proof => .failed (.inputPayload id failed.1 failed.2)
            (.input_payload proof.1 proof.2.1 proof.2.2)
        | .passed payloadsSafe =>
          match inspectProcess ports envelope body (bound.extend (envelope.inputBound id)) with
          | .failed error proof => .failed error (.input_body proof)
          | .passed bodySafe => .passed ⟨subjectsSafe, payloadsSafe, bodySafe⟩

/-- Validate all dormant syntax with the canonical restriction and input bounds. -/
def validateProcess {k n : ℕ} (ports : Ports k) (envelope : Envelope)
    (process : Process n) (bound : BoundEnvironment n) : Except (ProcessError k) Unit :=
  (inspectProcess ports envelope process bound).result

theorem validateProcess_spec {k n : ℕ} (ports : Ports k) (envelope : Envelope)
    (process : Process n) (bound : BoundEnvironment n) :
    match validateProcess ports envelope process bound with
    | Except.ok _ => ProcessSafe ports envelope process bound
    | Except.error error => ProcessFailure ports envelope process bound error := by
  unfold validateProcess
  cases inspectProcess ports envelope process bound with
  | passed proof => exact proof
  | failed error proof => exact proof

theorem validateProcess_ok_iff {k n : ℕ} (ports : Ports k) (envelope : Envelope)
    (process : Process n) (bound : BoundEnvironment n) :
    validateProcess ports envelope process bound = Except.ok () ↔
      ProcessSafe ports envelope process bound := by
  have spec := validateProcess_spec ports envelope process bound
  cases result : validateProcess ports envelope process bound with
  | ok value =>
      rw [result] at spec
      cases value
      exact ⟨fun _ => spec, fun _ => rfl⟩
  | error error =>
      rw [result] at spec
      constructor
      · intro equal
        cases equal
      · intro safe
        exact False.elim (ProcessFailure.not_safe spec safe)

theorem validateProcess_error_sound {k n : ℕ} (ports : Ports k) (envelope : Envelope)
    (process : Process n) (bound : BoundEnvironment n) (error : ProcessError k)
    (rejected : validateProcess ports envelope process bound = Except.error error) :
    ProcessFailure ports envelope process bound error := by
  have spec := validateProcess_spec ports envelope process bound
  rw [rejected] at spec
  exact spec

private def inspectEnvelope {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    Inspection (AdmissionError k) (Valid ports source envelope) (Failure ports source envelope) :=
  match inspectTable (inputIds source.process) source.process.origins.toFinset envelope.incoming with
  | .failed error proof => .failed (.incoming error) proof
  | .passed incomingValid =>
    match inspectTable (orderedOrigins source.process.origins.toFinset)
        source.process.origins.toFinset envelope.messages with
    | .failed error proof => .failed (.messages error) proof
    | .passed messagesValid =>
      match inspectProfile ports source with
      | .failed error proof => .failed (.profile error) proof
      | .passed profileValid =>
        match inspectProcess ports envelope source.process Fin.elim0 with
        | .failed error proof => .failed (.process error) proof
        | .passed processSafe => .passed ((valid_iff ports source envelope).mpr
            ⟨incomingValid, messagesValid, profileValid, processSafe⟩)

/-- Full-domain typed validation has exactly the existing `Flow.Valid` domain. -/
def validate {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    Except (AdmissionError k) Unit :=
  (inspectEnvelope ports source envelope).result

theorem validate_spec {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    match validate ports source envelope with
    | Except.ok _ => Valid ports source envelope
    | Except.error error => Failure ports source envelope error := by
  unfold validate
  cases inspectEnvelope ports source envelope with
  | passed proof => exact proof
  | failed error proof => exact proof

theorem validate_ok_iff {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    validate ports source envelope = Except.ok () ↔ Valid ports source envelope := by
  have spec := validate_spec ports source envelope
  cases result : validate ports source envelope with
  | ok value =>
      rw [result] at spec
      cases value
      exact ⟨fun _ => spec, fun _ => rfl⟩
  | error error =>
      rw [result] at spec
      constructor
      · intro equal
        cases equal
      · intro valid
        exact False.elim (Failure.not_valid spec valid)

theorem validate_error_sound {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope)
    (error : AdmissionError k) (rejected : validate ports source envelope = Except.error error) :
    Failure ports source envelope error := by
  have spec := validate_spec ports source envelope
  rw [rejected] at spec
  exact spec

theorem validate_check_iff {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    validate ports source envelope = Except.ok () ↔ check ports source envelope = true :=
  (validate_ok_iff ports source envelope).trans (check_iff ports source envelope).symm

/-- Successful admission retains the exact envelope that was supplied. -/
def admit {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    Except (AdmissionError k)
      {verified : VerifiedEnvelope source ports // verified.envelope = envelope} :=
  match result : validate ports source envelope with
  | Except.error error => Except.error error
  | Except.ok _ => Except.ok ⟨{
      envelope := envelope
      checked := (check_iff ports source envelope).mpr (by
        have spec := validate_spec ports source envelope
        rw [result] at spec
        exact spec)
    }, rfl⟩

theorem admit_validation {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    (admit ports source envelope).map (fun _ => ()) = validate ports source envelope := by
  unfold admit
  split
  · rename_i error result
    exact result.symm
  · rename_i value result
    cases value
    exact result.symm

theorem admit_error_iff {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope)
    (error : AdmissionError k) :
    admit ports source envelope = Except.error error ↔
      validate ports source envelope = Except.error error := by
  unfold admit
  split
  · rename_i other result
    simp [result]
  · rename_i value result
    simp [result]

theorem admit_ok_iff {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    (∃ verified, admit ports source envelope = Except.ok verified) ↔
      Valid ports source envelope := by
  rw [← validate_ok_iff ports source envelope]
  unfold admit
  split
  · rename_i error result
    simp [result]
  · rename_i value result
    cases value
    simp [result]

theorem admit_error_sound {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope)
    (error : AdmissionError k) (rejected : admit ports source envelope = Except.error error) :
    Failure ports source envelope error :=
  validate_error_sound ports source envelope error
    ((admit_error_iff ports source envelope error).mp rejected)

theorem admit_spec {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    match admit ports source envelope with
    | Except.ok verified =>
        Valid ports source envelope ∧ verified.val.envelope = envelope
    | Except.error error => Failure ports source envelope error := by
  cases result : admit ports source envelope with
  | ok verified =>
      exact ⟨verified.property ▸ verified.val.valid, verified.property⟩
  | error error => exact admit_error_sound ports source envelope error result

/-- Expose the fixed stage order through the public component validators. -/
theorem validate_eq {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    validate ports source envelope =
      match validateTable (inputIds source.process) source.process.origins.toFinset envelope.incoming with
      | Except.error error => Except.error (.incoming error)
      | Except.ok _ =>
        match validateTable (orderedOrigins source.process.origins.toFinset)
            source.process.origins.toFinset envelope.messages with
        | Except.error error => Except.error (.messages error)
        | Except.ok _ =>
          match validateProfile ports source with
          | Except.error error => Except.error (.profile error)
          | Except.ok _ =>
            match validateProcess ports envelope source.process Fin.elim0 with
            | Except.error error => Except.error (.process error)
            | Except.ok _ => Except.ok () := by
  unfold validate validateTable validateProfile validateProcess inspectEnvelope
  cases inspectTable (inputIds source.process) source.process.origins.toFinset envelope.incoming with
  | failed error proof => rfl
  | passed incoming =>
    cases inspectTable (orderedOrigins source.process.origins.toFinset)
        source.process.origins.toFinset envelope.messages with
    | failed error proof => rfl
    | passed messages =>
      cases inspectProfile ports source with
      | failed error proof => rfl
      | passed profile =>
        cases inspectProcess ports envelope source.process Fin.elim0 with
        | failed error proof => rfl
        | passed safe => rfl

end Minerva.Process.Scoped.Completion.Flow.Diagnostics

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateTable_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateTable_spec

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateTable_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateTable_ok_iff

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateTable_error_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateTable_error_sound

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProfile_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProfile_spec

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProfile_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProfile_ok_iff

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProfile_error_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProfile_error_sound

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProcess_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProcess_spec

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProcess_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProcess_ok_iff

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProcess_error_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validateProcess_error_sound

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validate_spec

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validate_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validate_ok_iff

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validate_error_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validate_error_sound

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validate_check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validate_check_iff

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.admit_validation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.admit_validation

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.admit_error_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.admit_error_iff

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.admit_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.admit_ok_iff

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.admit_error_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.admit_error_sound

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.admit_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.admit_spec

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.validate_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.validate_eq
