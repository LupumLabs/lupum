import MinervaOrder.CommunicationHistory

/-!
# Output index transport

Changing finite output addresses preserves subjects, births, selected partners,
and every diagnostic fact. Event and input identities remain anchored.
-/

namespace MinervaOrder.CommunicationHistory

variable {O P I B Name : Type*}
variable (C : Configuration O I B Name) (D : Configuration P I B Name)

structure OutputIndexing where
  index : O ≃ P
  outputSubject : ∀ o, D.outputSubject (index o) = C.outputSubject o
  outputBirth : ∀ o, D.outputBirth (index o) = C.outputBirth o
  inputSubject : D.inputSubject = C.inputSubject
  inputBirth : D.inputBirth = C.inputBirth
  selected : ∀ b, D.selected b = (C.selected b).map fun p => (index p.1, p.2)
  prerequisites : D.prerequisites = C.prerequisites

namespace OutputIndexing

variable {C D} (indexing : OutputIndexing C D)

def opportunity : Opportunity C ≃ Opportunity D where
  toFun
    | .pair o i => .pair (indexing.index o) i
    | .site (.inl o) => .site (.inl (indexing.index o))
    | .site (.inr i) => .site (.inr i)
  invFun
    | .pair o i => .pair (indexing.index.symm o) i
    | .site (.inl o) => .site (.inl (indexing.index.symm o))
    | .site (.inr i) => .site (.inr i)
  left_inv u := by cases u with
    | pair o i => simp
    | site e => cases e <;> simp
  right_inv u := by cases u with
    | pair o i => simp
    | site e => cases e <;> simp

def fact : Fact C ≃ Fact D where
  toFun
    | .offer u b => .offer (indexing.opportunity u) b
    | .lost u b => .lost (indexing.opportunity u) b
  invFun
    | .offer u b => .offer (indexing.opportunity.symm u) b
    | .lost u b => .lost (indexing.opportunity.symm u) b
  left_inv f := by cases f <;> simp
  right_inv f := by cases f <;> simp

theorem pair_available (done : Finset B) (o : O) (i : I) :
    D.pairAvailable done (indexing.index o) i ↔ C.pairAvailable done o i := by
  have outputs (b : B) :
      ((C.selected b).map (fun p => (indexing.index p.1, p.2))).map Prod.fst ≠
          some (indexing.index o) ↔ (C.selected b).map Prod.fst ≠ some o := by
    cases C.selected b <;> simp [indexing.index.injective.eq_iff]
  have inputs (b : B) :
      ((C.selected b).map (fun p => (indexing.index p.1, p.2))).map Prod.snd ≠
          some i ↔ (C.selected b).map Prod.snd ≠ some i := by
    cases C.selected b <;> simp
  simp only [Configuration.pairAvailable, Configuration.activeOutput, Configuration.activeInput,
    indexing.outputSubject, indexing.outputBirth, indexing.inputSubject, indexing.inputBirth,
    indexing.selected, outputs, inputs]

theorem available (done : Finset B) (u : Opportunity C) :
    D.Available done (indexing.opportunity u) ↔ C.Available done u := by
  cases u with
  | pair o i => exact indexing.pair_available done o i
  | site endpoint =>
      cases endpoint with
      | inl o =>
          change (∃ i, D.pairAvailable done (indexing.index o) i) ↔ _
          simp only [indexing.pair_available, Configuration.Available]
      | inr i =>
          change (∃ p, D.pairAvailable done p i) ↔ ∃ o, C.pairAvailable done o i
          constructor
          · rintro ⟨p, hp⟩
            exact ⟨indexing.index.symm p, (indexing.pair_available done _ i).mp (by simpa using hp)⟩
          · rintro ⟨o, ho⟩
            exact ⟨indexing.index o, (indexing.pair_available done o i).mpr ho⟩

include indexing in
theorem enabled (done : Finset B) (b : B) : D.Enabled done b ↔ C.Enabled done b := by
  simp only [Configuration.Enabled, indexing.prerequisites, indexing.selected]
  cases C.selected b with
  | none => rfl
  | some pair => simp [indexing.pair_available]

variable [DecidableEq O] [DecidableEq P] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype P] [Fintype I]

def ledger (record : Ledger C) : Ledger D := record.image indexing.fact

omit [DecidableEq O] [Fintype O] [Fintype P] [Fintype I] in
theorem ledger_injective : Function.Injective indexing.ledger :=
  Finset.image_injective indexing.fact.injective

omit [DecidableEq O] [Fintype O] [Fintype P] [Fintype I] in
@[simp] theorem mem_ledger (record : Ledger C) (f : Fact C) :
    indexing.fact f ∈ indexing.ledger record ↔ f ∈ record := by
  simp [ledger, indexing.fact.injective.eq_iff]

theorem available_image (done : Finset B) :
    (C.available done).image indexing.opportunity = D.available done := by
  ext u
  obtain ⟨v, rfl⟩ := indexing.opportunity.surjective u
  simp [indexing.opportunity.injective.eq_iff, indexing.available]

omit [Fintype O] [Fintype P] [Fintype I] in
theorem consumed_image (b : B) :
    (C.consumed b).image indexing.opportunity = D.consumed b := by
  simp only [Configuration.consumed, indexing.selected]
  cases C.selected b with
  | none => simp
  | some pair => simp [opportunity]

theorem initial : indexing.ledger C.initialLedger = D.initialLedger := by
  rw [Configuration.initialLedger, Configuration.initialLedger, ← indexing.available_image ∅]
  simp [ledger, Finset.image_image, fact, Function.comp_def]

theorem delta (done : Finset B) (b : B) : indexing.ledger (C.delta done b) = D.delta done b := by
  unfold Configuration.delta ledger
  rw [Finset.image_union]
  have difference (a c : Finset (Opportunity C)) :
      (a \ c).image indexing.opportunity =
        a.image indexing.opportunity \ c.image indexing.opportunity :=
    Finset.image_sdiff a c indexing.opportunity.injective
  simp only [← indexing.available_image, ← indexing.consumed_image, ← difference,
    Finset.image_image]
  rfl

theorem update (done : Finset B) (record : Ledger C) (b : B) :
    indexing.ledger (C.update done record b) = D.update done (indexing.ledger record) b := by
  simp only [Configuration.update, ledger, Finset.image_union]
  rw [show Finset.image indexing.fact (C.delta done b) = D.delta done b from indexing.delta done b]

theorem replay (word : List B) (done : Finset B) (record : Ledger C) :
    D.replay word (done, indexing.ledger record) =
      (C.replay word (done, record)).map (fun q => (q.1, indexing.ledger q.2)) := by
  induction word generalizing done record with
  | nil => rfl
  | cons b rest ih =>
      simp only [Configuration.replay, indexing.enabled]
      split
      · rw [← indexing.update, ih]
      · rfl

theorem replay_initial (word : List B) :
    D.replay word D.initial =
      (C.replay word C.initial).map (fun q => (q.1, indexing.ledger q.2)) := by
  rw [Configuration.initial, ← indexing.initial]
  exact indexing.replay word ∅ C.initialLedger

end OutputIndexing
end MinervaOrder.CommunicationHistory

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.pair_available' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.pair_available

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.available' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.available

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.enabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.enabled

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.ledger_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.ledger_injective

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.mem_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.mem_ledger

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.available_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.available_image

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.consumed_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.consumed_image

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.initial

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.delta

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.update

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.replay

/-- info: 'MinervaOrder.CommunicationHistory.OutputIndexing.replay_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.OutputIndexing.replay_initial
