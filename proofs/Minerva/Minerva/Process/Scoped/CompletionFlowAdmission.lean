import Minerva.Process.Scoped.CompletionAdmission
import Mathlib.Data.Finset.Dedup

/-!
# Checked finite origin flow

Source-indexed bounds check every dormant subject and payload. Admission leaves
the scoped syntax, conservative completion checker, and raw reduction unchanged.
-/

namespace Minerva.Process.Scoped.Completion.Flow

structure Envelope where
  incoming : List (InputId × Finset Origin)
  messages : List (Origin × Finset Origin)

def Envelope.inputBound (envelope : Envelope) (id : InputId) : Finset Origin :=
  lookup envelope.incoming
where
  lookup : List (InputId × Finset Origin) → Finset Origin
    | [] => ∅
    | (key, bound) :: rest => if key = id then bound else lookup rest

def Envelope.messageBound (envelope : Envelope) (origin : Origin) : Finset Origin :=
  lookup envelope.messages
where
  lookup : List (Origin × Finset Origin) → Finset Origin
    | [] => ∅
    | (key, bound) :: rest => if key = origin then bound else lookup rest

abbrev BoundEnvironment (n : ℕ) := Fin n → Finset Origin

def BoundEnvironment.extend {n : ℕ} (bound : BoundEnvironment n) (value : Finset Origin) :
    BoundEnvironment (n + 1) := Fin.cases value bound

def Matches {n : ℕ} (actual : Environment n) (bound : BoundEnvironment n) : Prop :=
  ∀ i, actual i ∈ bound i

theorem matches_extend {n : ℕ} {actual : Environment n} {bound : BoundEnvironment n}
    {value : Origin} {values : Finset Origin} (matched : Matches actual bound)
    (member : value ∈ values) : Matches (actual.extend value) (bound.extend values) := by
  intro i
  refine Fin.cases member (fun j => matched j) i

def ProcessSafe {k n : ℕ} (ports : Ports k) (envelope : Envelope) :
    Process n → BoundEnvironment n → Prop
  | .zero, _ => True
  | .parallel left right, bound =>
      ProcessSafe ports envelope left bound ∧ ProcessSafe ports envelope right bound
  | .restrict origin body, bound => ProcessSafe ports envelope body (bound.extend {origin})
  | .silent _ body, bound => ProcessSafe ports envelope body bound
  | .output id subject payload body, bound =>
      (∀ origin ∈ bound subject, AllowedSubject ports (.output id) (some origin)) ∧
        (∀ origin ∈ bound subject, bound payload ⊆ envelope.messageBound origin) ∧
        ProcessSafe ports envelope body bound
  | .input id subject body, bound =>
      (∀ origin ∈ bound subject, AllowedSubject ports (.input id) (some origin)) ∧
        (∀ origin ∈ bound subject, envelope.messageBound origin ⊆ envelope.inputBound id) ∧
        ProcessSafe ports envelope body (bound.extend (envelope.inputBound id))

instance instDecidableProcessSafe {k n : ℕ} (ports : Ports k) (envelope : Envelope) :
    ∀ (process : Process n) (bound : BoundEnvironment n),
      Decidable (ProcessSafe ports envelope process bound)
  | .zero, _ => isTrue trivial
  | .parallel left right, bound =>
      haveI := instDecidableProcessSafe ports envelope left bound
      haveI := instDecidableProcessSafe ports envelope right bound
      inferInstanceAs (Decidable (_ ∧ _))
  | .restrict origin body, bound =>
      instDecidableProcessSafe ports envelope body (bound.extend {origin})
  | .silent _ body, bound => instDecidableProcessSafe ports envelope body bound
  | .output _ _ _ body, bound =>
      haveI := instDecidableProcessSafe ports envelope body bound
      inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .input id _ body, bound =>
      haveI := instDecidableProcessSafe ports envelope body (bound.extend (envelope.inputBound id))
      inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def checkProcess {k n : ℕ} (ports : Ports k) (envelope : Envelope)
    (process : Process n) (bound : BoundEnvironment n) : Bool :=
  decide (ProcessSafe ports envelope process bound)

theorem checkProcess_iff {k n : ℕ} (ports : Ports k) (envelope : Envelope)
    (process : Process n) (bound : BoundEnvironment n) :
    checkProcess ports envelope process bound = true ↔ ProcessSafe ports envelope process bound := by
  simp only [checkProcess, decide_eq_true_eq]

def inputIds {n : ℕ} : Process n → List InputId
  | .zero => []
  | .parallel left right => inputIds left ++ inputIds right
  | .restrict _ body => inputIds body
  | .silent _ body => inputIds body
  | .output _ _ _ body => inputIds body
  | .input id _ body => id :: inputIds body

theorem mem_inputIds_iff {n : ℕ} (id : InputId) (process : Process n) :
    id ∈ inputIds process ↔ Prefix.input id ∈ process.prefixes := by
  induction process with
  | zero => simp [inputIds, Process.prefixes]
  | parallel left right ihLeft ihRight =>
      simp [inputIds, Process.prefixes, ihLeft, ihRight]
  | restrict origin body ih => exact ih
  | silent silent body ih => simpa [inputIds, Process.prefixes] using ih
  | output output subject payload body ih => simpa [inputIds, Process.prefixes] using ih
  | input input subject body ih => simp [inputIds, Process.prefixes, ih]

/-- The tables have the exact finite source domains and no foreign values. -/
def Shape (source : Source) (envelope : Envelope) : Prop :=
  (envelope.incoming.map Prod.fst).Nodup ∧
    (envelope.messages.map Prod.fst).Nodup ∧
    (envelope.incoming.map Prod.fst).toFinset = (inputIds source.process).toFinset ∧
    (envelope.messages.map Prod.fst).toFinset = source.process.origins.toFinset ∧
    (∀ entry ∈ envelope.incoming, entry.2 ⊆ source.process.origins.toFinset) ∧
    (∀ entry ∈ envelope.messages, entry.2 ⊆ source.process.origins.toFinset)

instance (source : Source) (envelope : Envelope) : Decidable (Shape source envelope) := by
  unfold Shape
  infer_instance

def Valid {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) : Prop :=
  Shape source envelope ∧
    Function.Injective (fun i => (ports i).origin) ∧
    Function.Injective (fun i => (ports i).producer) ∧
    Function.Injective (fun i => (ports i).consumer) ∧
    (∀ i, Prefix.output (ports i).producer ∈ source.process.prefixes ∧
      Prefix.input (ports i).consumer ∈ source.process.prefixes) ∧
    (∀ i, (ports i).origin ∈ source.process.origins.toFinset) ∧
    ProcessSafe ports envelope source.process Fin.elim0

instance {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    Decidable (Valid ports source envelope) := by
  unfold Valid Function.Injective
  infer_instance

theorem Valid.process_safe {k : ℕ} {ports : Ports k} {source : Source} {envelope : Envelope}
    (valid : Valid ports source envelope) : ProcessSafe ports envelope source.process Fin.elim0 :=
  valid.2.2.2.2.2.2

theorem Valid.designated_present {k : ℕ} {ports : Ports k} {source : Source}
    {envelope : Envelope} (valid : Valid ports source envelope) :
    ∀ i, Prefix.output (ports i).producer ∈ source.process.prefixes ∧
      Prefix.input (ports i).consumer ∈ source.process.prefixes :=
  valid.2.2.2.2.1

def check {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) : Bool :=
  decide (Valid ports source envelope)

theorem check_iff {k : ℕ} (ports : Ports k) (source : Source) (envelope : Envelope) :
    check ports source envelope = true ↔ Valid ports source envelope := by
  simp only [check, decide_eq_true_eq]

structure VerifiedEnvelope (source : Source) {k : ℕ} (ports : Ports k) where
  envelope : Envelope
  checked : check ports source envelope = true

theorem VerifiedEnvelope.valid {source : Source} {k : ℕ} {ports : Ports k}
    (verified : VerifiedEnvelope source ports) : Valid ports source verified.envelope :=
  (check_iff ports source verified.envelope).mp verified.checked

end Minerva.Process.Scoped.Completion.Flow

/-- info: 'Minerva.Process.Scoped.Completion.Flow.matches_extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.matches_extend
/-- info: 'Minerva.Process.Scoped.Completion.Flow.checkProcess_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.checkProcess_iff
/-- info: 'Minerva.Process.Scoped.Completion.Flow.mem_inputIds_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.mem_inputIds_iff
/-- info: 'Minerva.Process.Scoped.Completion.Flow.Valid.process_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Valid.process_safe
/-- info: 'Minerva.Process.Scoped.Completion.Flow.Valid.designated_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Valid.designated_present
/-- info: 'Minerva.Process.Scoped.Completion.Flow.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.check_iff
/-- info: 'Minerva.Process.Scoped.Completion.Flow.VerifiedEnvelope.valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.VerifiedEnvelope.valid
