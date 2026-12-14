import Minerva.Process.Scoped.CompletionFlowAdmission
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

/-!
# Source-bound evidence for finite flow rejection

Errors name failed static certificate obligations. They do not assert that a
candidate name occurs in a reachable raw execution.
-/

namespace Minerva.Process.Scoped.Completion.Flow.Diagnostics

inductive TableError (Key : Type)
  | duplicate (key : Key)
  | missing (key : Key)
  | extra (key : Key)
  | foreignValue (key : Key) (value : Origin)
  deriving DecidableEq

inductive ProfileError (k : ℕ)
  | originCollision (first second : Fin k) (origin : Origin)
  | producerCollision (first second : Fin k) (producer : OutputId)
  | consumerCollision (first second : Fin k) (consumer : InputId)
  | missingOrigin (port : Fin k) (origin : Origin)
  | missingProducer (port : Fin k) (producer : OutputId)
  | missingConsumer (port : Fin k) (consumer : InputId)
  deriving DecidableEq

inductive SubjectConflict
  | unauthorizedProtectedUse
  | designatedOriginMismatch
  deriving DecidableEq

inductive ProcessError (k : ℕ)
  | subject (occurrence : Prefix) (candidate : Origin) (port : Fin k)
      (conflict : SubjectConflict)
  | outputPayload (occurrence : OutputId) (subject payload : Origin)
  | inputPayload (occurrence : InputId) (subject payload : Origin)
  deriving DecidableEq

inductive AdmissionError (k : ℕ)
  | incoming (error : TableError InputId)
  | messages (error : TableError Origin)
  | profile (error : ProfileError k)
  | process (error : ProcessError k)
  deriving DecidableEq

/-- Enumerate only the actual finite carrier, in ascending origin-index order. -/
def orderedOrigins (values : Finset Origin) : List Origin :=
  ((values.image Origin.index).sort).map Origin.mk

theorem mem_orderedOrigins (origin : Origin) (values : Finset Origin) :
    origin ∈ orderedOrigins values ↔ origin ∈ values := by
  constructor
  · intro member
    obtain ⟨index, inSorted, equal⟩ := List.mem_map.mp member
    obtain ⟨other, inValues, sameIndex⟩ :=
      Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp inSorted)
    have same : other = origin := by
      cases other
      cases origin
      simp_all
    exact same ▸ inValues
  · intro member
    apply List.mem_map.mpr
    refine ⟨origin.index, (Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_image_of_mem Origin.index member), ?_⟩
    cases origin
    rfl

theorem orderedOrigins_nodup (values : Finset Origin) :
    (orderedOrigins values).Nodup := by
  have injective : Function.Injective Origin.mk := fun _ _ equal =>
    congrArg Origin.index equal
  exact (List.nodup_map_iff injective).mpr (Finset.sort_nodup _ (· ≤ ·))

theorem orderedOrigins_sorted (values : Finset Origin) :
    (orderedOrigins values).Pairwise (fun left right => left.index < right.index) := by
  simpa only [orderedOrigins, List.pairwise_map] using
    (Finset.sortedLT_sort (values.image Origin.index)).pairwise

theorem orderedOrigins_toFinset (values : Finset Origin) :
    (orderedOrigins values).toFinset = values := by
  ext origin
  simp only [List.mem_toFinset, mem_orderedOrigins]

theorem orderedOrigins_length (values : Finset Origin) :
    (orderedOrigins values).length = values.card := by
  rw [← List.toFinset_card_of_nodup (orderedOrigins_nodup values), orderedOrigins_toFinset]

/-- A table has its exact finite domain, unique keys, and source-owned values. -/
def TableValid {Key : Type} [DecidableEq Key] (expected : List Key)
    (origins : Finset Origin) (rows : List (Key × Finset Origin)) : Prop :=
  (rows.map Prod.fst).Nodup ∧
    (rows.map Prod.fst).toFinset = expected.toFinset ∧
    ∀ entry ∈ rows, entry.2 ⊆ origins

def TableError.Refutes {Key : Type} [DecidableEq Key] (expected : List Key)
    (origins : Finset Origin) (rows : List (Key × Finset Origin)) : TableError Key → Prop
  | .duplicate key => 2 ≤ (rows.map Prod.fst).count key
  | .missing key => key ∈ expected ∧ key ∉ rows.map Prod.fst
  | .extra key => key ∈ rows.map Prod.fst ∧ key ∉ expected
  | .foreignValue key value =>
      ∃ bound, (key, bound) ∈ rows ∧ value ∈ bound ∧ value ∉ origins

theorem TableError.Refutes.not_valid {Key : Type} [DecidableEq Key]
    {expected : List Key} {origins : Finset Origin} {rows : List (Key × Finset Origin)}
    {error : TableError Key} (refutes : TableError.Refutes expected origins rows error) :
    ¬ TableValid expected origins rows := by
  intro valid
  cases error with
  | duplicate key =>
      have atMostOne := List.nodup_iff_count_le_one.mp valid.1 key
      exact Nat.not_succ_le_self 1 (Nat.le_trans refutes atMostOne)
  | missing key =>
      apply refutes.2
      have inExpected : key ∈ expected.toFinset := List.mem_toFinset.mpr refutes.1
      rw [← valid.2.1] at inExpected
      exact List.mem_toFinset.mp inExpected
  | extra key =>
      apply refutes.2
      have inRows : key ∈ (rows.map Prod.fst).toFinset := List.mem_toFinset.mpr refutes.1
      rw [valid.2.1] at inRows
      exact List.mem_toFinset.mp inRows
  | foreignValue key value =>
      obtain ⟨bound, row, member, outside⟩ := refutes
      exact outside (valid.2.2 (key, bound) row member)

def SubjectConflict.Refutes (port : Port) (occurrence : Prefix) (candidate : Origin) :
    SubjectConflict → Prop
  | .unauthorizedProtectedUse =>
      candidate = port.origin ∧ occurrence ≠ .output port.producer ∧
        occurrence ≠ .input port.consumer
  | .designatedOriginMismatch =>
      (occurrence = .output port.producer ∨ occurrence = .input port.consumer) ∧
        candidate ≠ port.origin

theorem SubjectConflict.Refutes.not_allowed {k : ℕ} {ports : Ports k} {port : Fin k}
    {occurrence : Prefix} {candidate : Origin} {conflict : SubjectConflict}
    (refutes : SubjectConflict.Refutes (ports port) occurrence candidate conflict) :
    ¬ AllowedSubject ports occurrence (some candidate) := by
  intro allowed
  cases conflict with
  | unauthorizedProtectedUse =>
      have designated := (allowed port).1 (Or.inr (congrArg some refutes.1))
      exact designated.elim refutes.2.1 refutes.2.2
  | designatedOriginMismatch =>
      exact refutes.2 (Option.some.inj ((allowed port).2 refutes.1))

/-- The existing profile obligations, separated from table and syntax checks. -/
def ProfileValid {k : ℕ} (ports : Ports k) (source : Source) : Prop :=
  Function.Injective (fun i => (ports i).origin) ∧
    Function.Injective (fun i => (ports i).producer) ∧
    Function.Injective (fun i => (ports i).consumer) ∧
    (∀ i, Prefix.output (ports i).producer ∈ source.process.prefixes ∧
      Prefix.input (ports i).consumer ∈ source.process.prefixes) ∧
    ∀ i, (ports i).origin ∈ source.process.origins.toFinset

def ProfileError.Refutes {k : ℕ} (ports : Ports k) (source : Source) :
    ProfileError k → Prop
  | .originCollision first second origin =>
      first ≠ second ∧ (ports first).origin = origin ∧ (ports second).origin = origin
  | .producerCollision first second producer =>
      first ≠ second ∧ (ports first).producer = producer ∧ (ports second).producer = producer
  | .consumerCollision first second consumer =>
      first ≠ second ∧ (ports first).consumer = consumer ∧ (ports second).consumer = consumer
  | .missingOrigin port origin =>
      (ports port).origin = origin ∧ origin ∉ source.process.origins.toFinset
  | .missingProducer port producer =>
      (ports port).producer = producer ∧ Prefix.output producer ∉ source.process.prefixes
  | .missingConsumer port consumer =>
      (ports port).consumer = consumer ∧ Prefix.input consumer ∉ source.process.prefixes

theorem ProfileError.Refutes.not_valid {k : ℕ} {ports : Ports k} {source : Source}
    {error : ProfileError k} (refutes : ProfileError.Refutes ports source error) :
    ¬ ProfileValid ports source := by
  intro valid
  cases error with
  | originCollision first second origin =>
      exact refutes.1 (valid.1 (refutes.2.1.trans refutes.2.2.symm))
  | producerCollision first second producer =>
      exact refutes.1 (valid.2.1 (refutes.2.1.trans refutes.2.2.symm))
  | consumerCollision first second consumer =>
      exact refutes.1 (valid.2.2.1 (refutes.2.1.trans refutes.2.2.symm))
  | missingOrigin port origin =>
      exact refutes.2 (refutes.1 ▸ valid.2.2.2.2 port)
  | missingProducer port producer =>
      exact refutes.2 (refutes.1 ▸ (valid.2.2.2.1 port).1)
  | missingConsumer port consumer =>
      exact refutes.2 (refutes.1 ▸ (valid.2.2.2.1 port).2)

/-- A reported local failure is reached through the exact checked syntax and bounds. -/
inductive ProcessFailure {k : ℕ} (ports : Ports k) (envelope : Envelope) :
    {n : ℕ} → Process n → BoundEnvironment n → ProcessError k → Prop
  | parallel_left {n : ℕ} {left right : Process n} {bound : BoundEnvironment n}
      {error : ProcessError k} (failure : ProcessFailure ports envelope left bound error) :
      ProcessFailure ports envelope (.parallel left right) bound error
  | parallel_right {n : ℕ} {left right : Process n} {bound : BoundEnvironment n}
      {error : ProcessError k} (failure : ProcessFailure ports envelope right bound error) :
      ProcessFailure ports envelope (.parallel left right) bound error
  | restrict {n : ℕ} {origin : Origin} {body : Process (n + 1)} {bound : BoundEnvironment n}
      {error : ProcessError k}
      (failure : ProcessFailure ports envelope body (bound.extend {origin}) error) :
      ProcessFailure ports envelope (.restrict origin body) bound error
  | silent {n : ℕ} {id : SilentId} {body : Process n} {bound : BoundEnvironment n}
      {error : ProcessError k} (failure : ProcessFailure ports envelope body bound error) :
      ProcessFailure ports envelope (.silent id body) bound error
  | output_body {n : ℕ} {id : OutputId} {subject payload : Fin n} {body : Process n}
      {bound : BoundEnvironment n} {error : ProcessError k}
      (failure : ProcessFailure ports envelope body bound error) :
      ProcessFailure ports envelope (.output id subject payload body) bound error
  | input_body {n : ℕ} {id : InputId} {subject : Fin n} {body : Process (n + 1)}
      {bound : BoundEnvironment n} {error : ProcessError k}
      (failure : ProcessFailure ports envelope body (bound.extend (envelope.inputBound id)) error) :
      ProcessFailure ports envelope (.input id subject body) bound error
  | output_subject {n : ℕ} {id : OutputId} {subject payload : Fin n} {body : Process n}
      {bound : BoundEnvironment n} {candidate : Origin} {port : Fin k}
      {conflict : SubjectConflict} (member : candidate ∈ bound subject)
      (refutes : SubjectConflict.Refutes (ports port) (.output id) candidate conflict) :
      ProcessFailure ports envelope (.output id subject payload body) bound
        (.subject (.output id) candidate port conflict)
  | input_subject {n : ℕ} {id : InputId} {subject : Fin n} {body : Process (n + 1)}
      {bound : BoundEnvironment n} {candidate : Origin} {port : Fin k}
      {conflict : SubjectConflict} (member : candidate ∈ bound subject)
      (refutes : SubjectConflict.Refutes (ports port) (.input id) candidate conflict) :
      ProcessFailure ports envelope (.input id subject body) bound
        (.subject (.input id) candidate port conflict)
  | output_payload {n : ℕ} {id : OutputId} {subject payload : Fin n} {body : Process n}
      {bound : BoundEnvironment n} {subjectValue payloadValue : Origin}
      (subjectMember : subjectValue ∈ bound subject) (payloadMember : payloadValue ∈ bound payload)
      (outside : payloadValue ∉ envelope.messageBound subjectValue) :
      ProcessFailure ports envelope (.output id subject payload body) bound
        (.outputPayload id subjectValue payloadValue)
  | input_payload {n : ℕ} {id : InputId} {subject : Fin n} {body : Process (n + 1)}
      {bound : BoundEnvironment n} {subjectValue payloadValue : Origin}
      (subjectMember : subjectValue ∈ bound subject)
      (payloadMember : payloadValue ∈ envelope.messageBound subjectValue)
      (outside : payloadValue ∉ envelope.inputBound id) :
      ProcessFailure ports envelope (.input id subject body) bound
        (.inputPayload id subjectValue payloadValue)

theorem ProcessFailure.not_safe {k n : ℕ} {ports : Ports k} {envelope : Envelope}
    {process : Process n} {bound : BoundEnvironment n} {error : ProcessError k}
    (failure : ProcessFailure ports envelope process bound error) :
    ¬ ProcessSafe ports envelope process bound := by
  induction failure with
  | parallel_left failure ih => exact fun safe => ih safe.1
  | parallel_right failure ih => exact fun safe => ih safe.2
  | restrict failure ih => exact ih
  | silent failure ih => exact ih
  | output_body failure ih => exact fun safe => ih safe.2.2
  | input_body failure ih => exact fun safe => ih safe.2.2
  | output_subject member refutes =>
      exact fun safe => refutes.not_allowed (safe.1 _ member)
  | input_subject member refutes =>
      exact fun safe => refutes.not_allowed (safe.1 _ member)
  | output_payload subjectMember payloadMember outside =>
      exact fun safe => outside (safe.2.1 _ subjectMember payloadMember)
  | input_payload subjectMember payloadMember outside =>
      exact fun safe => outside (safe.2.1 _ subjectMember payloadMember)

/-- Evidence remains indexed by the exact frozen source, profile, and envelope. -/
def Failure {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    AdmissionError k → Prop
  | .incoming error => TableError.Refutes (inputIds source.process)
      source.process.origins.toFinset envelope.incoming error
  | .messages error => TableError.Refutes (orderedOrigins source.process.origins.toFinset)
      source.process.origins.toFinset envelope.messages error
  | .profile error => ProfileError.Refutes ports source error
  | .process error => ProcessFailure ports envelope source.process Fin.elim0 error

theorem valid_iff {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    Valid ports source envelope ↔
      TableValid (inputIds source.process) source.process.origins.toFinset envelope.incoming ∧
      TableValid (orderedOrigins source.process.origins.toFinset)
        source.process.origins.toFinset envelope.messages ∧
      ProfileValid ports source ∧ ProcessSafe ports envelope source.process Fin.elim0 := by
  constructor
  · rintro ⟨⟨incomingUnique, messagesUnique, incomingDomain, messagesDomain,
        incomingValues, messagesValues⟩,
      originsUnique, producersUnique, consumersUnique, occurrences, portOrigins, safe⟩
    refine ⟨⟨incomingUnique, incomingDomain, incomingValues⟩,
      ⟨messagesUnique, ?_, messagesValues⟩,
      ⟨originsUnique, producersUnique, consumersUnique, occurrences, portOrigins⟩, safe⟩
    simpa only [orderedOrigins_toFinset] using messagesDomain
  · rintro ⟨⟨incomingUnique, incomingDomain, incomingValues⟩,
      ⟨messagesUnique, messagesDomain, messagesValues⟩,
      ⟨originsUnique, producersUnique, consumersUnique, occurrences, portOrigins⟩, safe⟩
    refine ⟨⟨incomingUnique, messagesUnique, incomingDomain, ?_, incomingValues, messagesValues⟩,
      originsUnique, producersUnique, consumersUnique, occurrences, portOrigins, safe⟩
    simpa only [orderedOrigins_toFinset] using messagesDomain

theorem Failure.not_valid {k : ℕ} {ports : Ports k} {source : Source} {envelope : Envelope}
    {error : AdmissionError k} (failure : Failure ports source envelope error) :
    ¬ Valid ports source envelope := by
  intro valid
  have parts := (valid_iff ports source envelope).mp valid
  cases error with
  | incoming error => exact TableError.Refutes.not_valid failure parts.1
  | messages error => exact TableError.Refutes.not_valid failure parts.2.1
  | profile error => exact ProfileError.Refutes.not_valid failure parts.2.2.1
  | process error => exact ProcessFailure.not_safe failure parts.2.2.2

end Minerva.Process.Scoped.Completion.Flow.Diagnostics

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.mem_orderedOrigins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.mem_orderedOrigins

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.orderedOrigins_nodup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.orderedOrigins_nodup

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.orderedOrigins_sorted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.orderedOrigins_sorted

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.orderedOrigins_toFinset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.orderedOrigins_toFinset

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.orderedOrigins_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.orderedOrigins_length

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.TableError.Refutes.not_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.TableError.Refutes.not_valid

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.SubjectConflict.Refutes.not_allowed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.SubjectConflict.Refutes.not_allowed

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.ProfileError.Refutes.not_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.ProfileError.Refutes.not_valid

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.ProcessFailure.not_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.ProcessFailure.not_safe

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.valid_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.valid_iff

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Diagnostics.Failure.not_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Diagnostics.Failure.not_valid
