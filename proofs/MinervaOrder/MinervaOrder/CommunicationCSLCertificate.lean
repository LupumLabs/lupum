import MinervaOrder.CommunicationCSLOrder

/-!
# Checked certificates for separated communication fibers

Separation evidence and a complete legal representative belong to the same
configuration. Checking a claimed ledger compares the entire replayed record;
the extracted order then certifies every compatible complete execution.
-/

namespace MinervaOrder.CommunicationHistory.CSL

variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I] [Fintype B]

structure Certificate (C : Configuration O I B Name) where
  separated : C.CSL
  representative : CompleteRun C

namespace Certificate

variable {C : Configuration O I B Name} (certificate : Certificate C)

def ledger : Ledger C := certificate.representative.ledger

def order : B → B → Prop := C.ledgerOrder certificate.ledger

instance : DecidableRel certificate.order := inferInstanceAs (DecidableRel (C.ledgerOrder _))

theorem exact (word : List B) (support : ∀ b, b ∈ word) :
    C.replay word C.initial = some (word.toFinset, certificate.ledger) ↔
      word.Nodup ∧ HistoryFibers.Respects certificate.order word :=
  certificate.representative.exact_order certificate.separated word support

theorem antisymmetric : ∀ a b, Relation.ReflTransGen certificate.order a b →
    Relation.ReflTransGen certificate.order b a → a = b :=
  HistoryFibers.closure_antisymmetric certificate.order certificate.representative.word
    certificate.representative.support (certificate.representative.respects_ledgerOrder certificate.separated)

theorem common_order (a b : B) : Relation.ReflTransGen certificate.order a b ↔
    ∀ word : List B, (∀ e, e ∈ word) →
      C.replay word C.initial = some (word.toFinset, certificate.ledger) →
      word.idxOf a ≤ word.idxOf b := by
  rw [← HistoryFibers.commonOrder_iff_closure certificate.order certificate.antisymmetric]
  constructor
  · intro common word support replayed
    obtain ⟨unique, order⟩ := (certificate.exact word support).mp replayed
    exact common word ⟨unique, support, order⟩
  · intro common word member
    exact common word member.2.1 ((certificate.exact word member.2.1).mpr ⟨member.1, member.2.2⟩)

theorem connected (other : CompleteRun C) (equal : other.ledger = certificate.ledger) :
    ∃ n, FiberConnectivity.Path (CanonicalWords.linext certificate.order Finset.univ)
      n certificate.representative.word other.word ∧ n ≤ certificate.representative.word.length.choose 2 :=
  certificate.representative.ledger_order_connected certificate.separated other equal

theorem path_exact {word : List B} {n : ℕ}
    (path : FiberConnectivity.Path (CanonicalWords.linext certificate.order Finset.univ)
      n certificate.representative.word word) :
    C.replay word C.initial = some (word.toFinset, certificate.ledger) :=
  certificate.representative.ledger_of_order_path certificate.separated path

theorem path_physical {word : List B} {n : ℕ}
    (path : FiberConnectivity.Path (CanonicalWords.linext certificate.order Finset.univ)
      n certificate.representative.word word) :
    Relation.ReflTransGen C.PhysicalSwap certificate.representative.word word :=
  certificate.representative.order_path_physical certificate.separated path

end Certificate

variable (C : Configuration O I B Name)

def check (separated : C.CSL) (claimed : Ledger C) (word : List B) : Option (Certificate C) :=
  if valid : (∀ b, b ∈ word) ∧ (C.replay word C.initial).isSome then
    let representative : CompleteRun C := ⟨word, valid.1, valid.2⟩
    if representative.ledger = claimed then some ⟨separated, representative⟩ else none
  else none

theorem check_complete (certificate : Certificate C) :
    check C certificate.separated certificate.ledger certificate.representative.word = some certificate := by
  rcases certificate with ⟨separated, ⟨word, support, legal⟩⟩
  simp [check, support, legal, Certificate.ledger]

theorem check_accepts_iff (separated : C.CSL) (claimed : Ledger C) (word : List B) :
    (check C separated claimed word).isSome ↔
      (∀ b, b ∈ word) ∧ C.replay word C.initial = some (word.toFinset, claimed) := by
  unfold check
  split
  · next valid =>
      let representative : CompleteRun C := ⟨word, valid.1, valid.2⟩
      have replayed := representative.replay_ledger
      change C.replay word C.initial = some (word.toFinset, representative.ledger) at replayed
      simp [valid.1, replayed, representative]
  · next invalid =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro support replayed
      exact invalid ⟨support, by simp [replayed]⟩

theorem check_sound {separated : C.CSL} {claimed : Ledger C} {representative : List B}
    {certificate : Certificate C} (accepted : check C separated claimed representative = some certificate)
    (word : List B) (support : ∀ b, b ∈ word) :
    C.replay word C.initial = some (word.toFinset, claimed) ↔
      word.Nodup ∧ HistoryFibers.Respects certificate.order word := by
  have ledger_equal : certificate.ledger = claimed := by
    unfold check at accepted
    split at accepted
    · dsimp only at accepted
      split at accepted
      · next equal =>
          have same := congrArg Certificate.ledger (Option.some.inj accepted)
          exact same.symm.trans equal
      · simp at accepted
    · simp at accepted
  rw [← ledger_equal]
  exact certificate.exact word support

end MinervaOrder.CommunicationHistory.CSL

/--
error: Type mismatch
  certificate
has type
  CSL.Certificate C
but is expected to have type
  CSL.Certificate D
-/
#guard_msgs in
open MinervaOrder.CommunicationHistory in
example {O I B Name : Type*} [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
    [Fintype O] [Fintype I] [Fintype B] (C D : Configuration O I B Name)
    (certificate : CSL.Certificate C) : CSL.Certificate D := certificate

/-- info: 'MinervaOrder.CommunicationHistory.CSL.Certificate.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSL.Certificate.exact

/-- info: 'MinervaOrder.CommunicationHistory.CSL.Certificate.antisymmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSL.Certificate.antisymmetric

/-- info: 'MinervaOrder.CommunicationHistory.CSL.Certificate.common_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSL.Certificate.common_order

/-- info: 'MinervaOrder.CommunicationHistory.CSL.Certificate.connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSL.Certificate.connected

/-- info: 'MinervaOrder.CommunicationHistory.CSL.Certificate.path_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSL.Certificate.path_exact

/-- info: 'MinervaOrder.CommunicationHistory.CSL.check_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSL.check_complete

/-- info: 'MinervaOrder.CommunicationHistory.CSL.check_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSL.check_accepts_iff

/-- info: 'MinervaOrder.CommunicationHistory.CSL.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSL.check_sound

/-- info: 'MinervaOrder.CommunicationHistory.CSL.Certificate.path_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CSL.Certificate.path_physical
