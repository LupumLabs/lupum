import Minerva.Process.Scoped.Basic

/-!
# Checked completion subjects

Each protected origin has one designated output and input occurrence. Received
names are arbitrary, not fresh or unprotected. All dormant syntax is checked;
payload identities may be copied without granting another protected occurrence.
This judgment does not change raw reduction or supply a native owner contract.
-/

namespace Minerva.Process.Scoped.Completion

structure Port where
  origin : Origin
  producer : OutputId
  consumer : InputId

abbrev Ports (k : ℕ) := Fin k → Port

/-- `none` denotes any received origin, including unprotected origins. -/
abbrev SubjectEnvironment (n : ℕ) := Fin n → Option Origin

def SubjectEnvironment.extend {n : ℕ} (env : SubjectEnvironment n) (value : Option Origin) :
    SubjectEnvironment (n + 1) := Fin.cases value env

def SubjectEnvironment.concrete {n : ℕ} (env : Environment n) : SubjectEnvironment n :=
  fun i => some (env i)

def SubjectRefines (actual abstract : Option Origin) : Prop :=
  ∀ origin, abstract = some origin → actual = some origin

def SubjectEnvironment.Refines {n : ℕ}
    (actual abstract : SubjectEnvironment n) : Prop :=
  ∀ i, SubjectRefines (actual i) (abstract i)

theorem SubjectEnvironment.refines_extend {n : ℕ}
    {actual abstract : SubjectEnvironment n} {value bound : Option Origin}
    (env : actual.Refines abstract) (name : SubjectRefines value bound) :
    (actual.extend value).Refines (abstract.extend bound) := by
  intro i
  refine Fin.cases name (fun j => env j) i

theorem SubjectEnvironment.received_refines {n : ℕ}
    (env : SubjectEnvironment n) (origin : Origin) :
    (env.extend (some origin)).Refines (env.extend none) :=
  refines_extend (fun _ _ h => h) (fun _ h => by cases h)

theorem SubjectEnvironment.concrete_extend {n : ℕ} (env : Environment n) (origin : Origin) :
    SubjectEnvironment.concrete (env.extend origin) =
      (SubjectEnvironment.concrete env).extend (some origin) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

def MayEqual (subject : Option Origin) (origin : Origin) : Prop :=
  subject = none ∨ subject = some origin

/-- Designated occurrences must also use their exact associated origin. -/
def AllowedSubject {k : ℕ} (ports : Ports k) (occurrence : Prefix) (subject : Option Origin) : Prop :=
  ∀ i,
    (MayEqual subject (ports i).origin →
      occurrence = .output (ports i).producer ∨ occurrence = .input (ports i).consumer) ∧
    ((occurrence = .output (ports i).producer ∨ occurrence = .input (ports i).consumer) →
      subject = some (ports i).origin)

instance {k : ℕ} (ports : Ports k) (occurrence : Prefix) (subject : Option Origin) :
    Decidable (AllowedSubject ports occurrence subject) := by
  unfold AllowedSubject MayEqual
  infer_instance

theorem AllowedSubject.refine {k : ℕ} {ports : Ports k} {occurrence : Prefix}
    {actual abstract : Option Origin} (allowed : AllowedSubject ports occurrence abstract)
    (refines : SubjectRefines actual abstract) : AllowedSubject ports occurrence actual := by
  intro i
  refine ⟨?_, fun designated => refines _ ((allowed i).2 designated)⟩
  intro possible
  apply (allowed i).1
  cases abstract with
  | none => exact Or.inl rfl
  | some origin =>
    have same : actual = some origin := refines origin rfl
    rcases possible with absent | equal
    · rw [same] at absent
      cases absent
    · exact Or.inr (same.symm.trans equal)

def SafeProcess {k n : ℕ} (ports : Ports k) : Process n → SubjectEnvironment n → Prop
  | .zero, _ => True
  | .parallel left right, env => SafeProcess ports left env ∧ SafeProcess ports right env
  | .restrict origin body, env => SafeProcess ports body (env.extend (some origin))
  | .silent _ body, env => SafeProcess ports body env
  | .output id subject _ body, env =>
      AllowedSubject ports (.output id) (env subject) ∧ SafeProcess ports body env
  | .input id subject body, env =>
      AllowedSubject ports (.input id) (env subject) ∧ SafeProcess ports body (env.extend none)

instance instDecidableSafeProcess {k n : ℕ} (ports : Ports k) :
    ∀ (process : Process n) (env : SubjectEnvironment n), Decidable (SafeProcess ports process env)
  | .zero, _ => isTrue trivial
  | .parallel left right, env =>
      haveI := instDecidableSafeProcess ports left env
      haveI := instDecidableSafeProcess ports right env
      inferInstanceAs (Decidable (_ ∧ _))
  | .restrict origin body, env => instDecidableSafeProcess ports body (env.extend (some origin))
  | .silent _ body, env => instDecidableSafeProcess ports body env
  | .output _ _ _ body, env =>
      haveI := instDecidableSafeProcess ports body env
      inferInstanceAs (Decidable (_ ∧ _))
  | .input _ _ body, env =>
      haveI := instDecidableSafeProcess ports body (env.extend none)
      inferInstanceAs (Decidable (_ ∧ _))

theorem SafeProcess.refine {k n : ℕ} {ports : Ports k} {process : Process n}
    {actual abstract : SubjectEnvironment n} (safe : SafeProcess ports process abstract)
    (refines : actual.Refines abstract) : SafeProcess ports process actual := by
  induction process with
  | zero => trivial
  | parallel left right ihLeft ihRight =>
      exact ⟨ihLeft safe.1 refines, ihRight safe.2 refines⟩
  | restrict origin body ih =>
      exact ih safe (SubjectEnvironment.refines_extend refines (fun _ h => h))
  | silent id body ih => exact ih safe refines
  | output id subject payload body ih =>
      exact ⟨safe.1.refine (refines subject), ih safe.2 refines⟩
  | input id subject body ih =>
      exact ⟨safe.1.refine (refines subject),
        ih safe.2 (SubjectEnvironment.refines_extend refines (fun _ h => h))⟩

def checkProcess {k n : ℕ} (ports : Ports k) (process : Process n)
    (env : SubjectEnvironment n) : Bool := decide (SafeProcess ports process env)

theorem checkProcess_iff {k n : ℕ} (ports : Ports k) (process : Process n)
    (env : SubjectEnvironment n) :
    checkProcess ports process env = true ↔ SafeProcess ports process env := by
  simp only [checkProcess, decide_eq_true_eq]

/-- The finite profile and source syntax jointly declare one occurrence budget. -/
def Valid {k : ℕ} (ports : Ports k) (source : Source) : Prop :=
  Function.Injective (fun i => (ports i).origin) ∧
    Function.Injective (fun i => (ports i).producer) ∧
    Function.Injective (fun i => (ports i).consumer) ∧
    (∀ i, Prefix.output (ports i).producer ∈ source.process.prefixes ∧
      Prefix.input (ports i).consumer ∈ source.process.prefixes) ∧
    SafeProcess ports source.process Fin.elim0

instance {k : ℕ} (ports : Ports k) (source : Source) : Decidable (Valid ports source) := by
  unfold Valid Function.Injective
  infer_instance

def check {k : ℕ} (ports : Ports k) (source : Source) : Bool := decide (Valid ports source)

theorem check_iff {k : ℕ} (ports : Ports k) (source : Source) :
    check ports source = true ↔ Valid ports source := by
  simp only [check, decide_eq_true_eq]

end Minerva.Process.Scoped.Completion

/-- info: 'Minerva.Process.Scoped.Completion.SubjectEnvironment.refines_extend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.SubjectEnvironment.refines_extend
/-- info: 'Minerva.Process.Scoped.Completion.SubjectEnvironment.received_refines' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.SubjectEnvironment.received_refines
/-- info: 'Minerva.Process.Scoped.Completion.SubjectEnvironment.concrete_extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.SubjectEnvironment.concrete_extend
/-- info: 'Minerva.Process.Scoped.Completion.AllowedSubject.refine' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.AllowedSubject.refine
/-- info: 'Minerva.Process.Scoped.Completion.SafeProcess.refine' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.SafeProcess.refine
/-- info: 'Minerva.Process.Scoped.Completion.checkProcess_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.checkProcess_iff
/-- info: 'Minerva.Process.Scoped.Completion.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.check_iff
