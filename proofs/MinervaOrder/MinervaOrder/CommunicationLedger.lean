import MinervaOrder.CommunicationLifetimes

/-!
# Complete ledgers of fixed communication runs

The record is the initial observation plus each boundary delta. Fresh event
identities make a fact's boundary identify its unique contribution, including
outside CSL where a Site may be offered repeatedly.
-/

namespace MinervaOrder.CommunicationHistory

variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I]

namespace Configuration

variable (C : Configuration O I B Name)

theorem mem_initial_offer (u : Opportunity C) (stamp : Option B) :
    .offer u stamp ∈ C.initialLedger ↔ stamp = none ∧ u ∈ C.available ∅ := by
  simp [initialLedger, eq_comm, and_comm]

theorem no_initial_loss (u : Opportunity C) (b : B) :
    .lost u b ∉ C.initialLedger := by simp [initialLedger]

theorem mem_delta_offer (done : Finset B) (b : B) (u : Opportunity C) (stamp : Option B) :
    .offer u stamp ∈ C.delta done b ↔ stamp = some b ∧
      u ∈ C.available (insert b done) ∧ u ∉ C.available done := by
  simp [delta, eq_comm, and_comm, and_assoc]

theorem mem_delta_loss (done : Finset B) (b : B) (u : Opportunity C) (stamp : B) :
    .lost u stamp ∈ C.delta done b ↔ stamp = b ∧
      u ∈ C.available done ∧ u ∉ C.available (insert b done) ∧ u ∉ C.consumed b := by
  simp [delta, eq_comm, and_comm, and_assoc]

end Configuration

namespace CompleteRun

variable {C : Configuration O I B Name} (run : CompleteRun C)

def boundaryDelta (t : ℕ) : Ledger C :=
  (run.word[t]?).elim ∅ (C.delta (run.done t))

def accumulated (t : ℕ) : Ledger C :=
  C.initialLedger ∪ (Finset.range t).biUnion run.boundaryDelta

def ledger : Ledger C := run.accumulated run.word.length

theorem done_succ {t : ℕ} {b : B} (event : run.word[t]? = some b) :
    run.done (t + 1) = insert b (run.done t) := by
  simp [done, List.take_add_one, event]

theorem event_position {t : ℕ} {b : B} (event : run.word[t]? = some b) :
    t = run.word.idxOf b := by
  have found := List.getElem?_idxOf (run.support b)
  have bound := List.idxOf_lt_length_iff.mpr (run.support b)
  exact ((List.getElem?_inj bound run.unique).mp (found.trans event.symm)).symm

theorem done_at_event (b : B) :
    run.done (run.word.idxOf b + 1) = insert b (run.done (run.word.idxOf b)) :=
  run.done_succ (List.getElem?_idxOf (run.support b))

theorem accumulated_succ (t : ℕ) :
    run.accumulated (t + 1) = run.accumulated t ∪ run.boundaryDelta t := by
  simp [accumulated, Finset.range_add_one, Finset.union_assoc, Finset.union_left_comm,
    Finset.union_comm]

theorem replay_accumulated (t : ℕ) :
    C.replay (run.word.take t) C.initial = some (run.done t, run.accumulated t) := by
  induction t with
  | zero => simp [done, accumulated, Configuration.replay, Configuration.initial]
  | succ t ih =>
    have legal := run.prefix_replay (t + 1)
    cases event : run.word[t]? with
    | none =>
      have take : run.word.take (t + 1) = run.word.take t := by
        simp [List.take_add_one, event]
      simpa [take, done, accumulated_succ, boundaryDelta, event] using ih
    | some b =>
      have take : run.word.take (t + 1) = run.word.take t ++ [b] := by
        simp [List.take_add_one, event]
      have enabled : C.Enabled (run.done t) b := by
        by_contra absent
        simp [take, C.replay_append, ih, Configuration.replay, absent] at legal
      rw [take, C.replay_append, ih]
      simp only [Option.bind_some, Configuration.replay, if_pos enabled]
      rw [run.done_succ event, run.accumulated_succ]
      simp [Configuration.update, boundaryDelta, event]

theorem replay_ledger : C.replay run.word C.initial = some (run.word.toFinset, run.ledger) := by
  simpa [done, ledger] using run.replay_accumulated run.word.length

theorem mem_ledger (fact : Fact C) : fact ∈ run.ledger ↔
    fact ∈ C.initialLedger ∨ ∃ b, fact ∈ C.delta (run.done (run.word.idxOf b)) b := by
  simp only [ledger, accumulated, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  apply or_congr_right
  constructor
  · rintro ⟨t, bound, member⟩
    cases event : run.word[t]? with
    | none => simp [boundaryDelta, event] at member
    | some b =>
      have position := run.event_position event
      refine ⟨b, ?_⟩
      simp only [boundaryDelta, event, Option.elim_some] at member
      simpa only [position] using member
  · rintro ⟨b, member⟩
    refine ⟨run.word.idxOf b, List.idxOf_lt_length_iff.mpr (run.support b), ?_⟩
    simpa [boundaryDelta, List.getElem?_idxOf (run.support b)] using member

theorem ledger_seed_offer (u : Opportunity C) :
    .offer u none ∈ run.ledger ↔ u ∈ C.available ∅ := by
  simp [run.mem_ledger, C.mem_initial_offer, C.mem_delta_offer]

theorem ledger_event_offer (u : Opportunity C) (b : B) :
    .offer u (some b) ∈ run.ledger ↔
      u ∈ C.available (run.done (run.word.idxOf b + 1)) ∧
      u ∉ C.available (run.done (run.word.idxOf b)) := by
  simp [run.mem_ledger, C.mem_initial_offer, C.mem_delta_offer, run.done_at_event]

theorem ledger_loss (u : Opportunity C) (b : B) :
    .lost u b ∈ run.ledger ↔
      u ∈ C.available (run.done (run.word.idxOf b)) ∧
      u ∉ C.available (run.done (run.word.idxOf b + 1)) ∧ u ∉ C.consumed b := by
  simp [run.mem_ledger, C.no_initial_loss, C.mem_delta_loss, run.done_at_event]

theorem site_offer_witness (e : O ⊕ I) (stamp : Option B)
    (offered : .offer (.site e) stamp ∈ run.ledger) :
    ∃ o i, (e = .inl o ∨ e = .inr i) ∧ .offer (.pair o i) stamp ∈ run.ledger := by
  cases stamp with
  | none =>
    rw [run.ledger_seed_offer, C.mem_available] at offered
    cases e with
    | inl o =>
      obtain ⟨i, available⟩ := offered
      exact ⟨o, i, Or.inl rfl, (run.ledger_seed_offer _).mpr ((C.mem_available _ _).mpr available)⟩
    | inr i =>
      obtain ⟨o, available⟩ := offered
      exact ⟨o, i, Or.inr rfl, (run.ledger_seed_offer _).mpr ((C.mem_available _ _).mpr available)⟩
  | some b =>
    rw [run.ledger_event_offer] at offered
    simp only [C.mem_available] at offered
    cases e with
    | inl o =>
      obtain ⟨⟨i, available⟩, absent⟩ := offered
      refine ⟨o, i, Or.inl rfl, (run.ledger_event_offer _ b).mpr ?_⟩
      exact ⟨(C.mem_available _ _).mpr available,
        fun earlier => absent ⟨i, (C.mem_available _ _).mp earlier⟩⟩
    | inr i =>
      obtain ⟨⟨o, available⟩, absent⟩ := offered
      refine ⟨o, i, Or.inr rfl, (run.ledger_event_offer _ b).mpr ?_⟩
      exact ⟨(C.mem_available _ _).mpr available,
        fun earlier => absent ⟨o, (C.mem_available _ _).mp earlier⟩⟩

end CompleteRun

end MinervaOrder.CommunicationHistory

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.mem_initial_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.mem_initial_offer

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.no_initial_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.no_initial_loss

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.mem_delta_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.mem_delta_offer

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.mem_delta_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.mem_delta_loss

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.done_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.done_succ

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.event_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.event_position

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.done_at_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.done_at_event

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.accumulated_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.accumulated_succ

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.replay_accumulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.replay_accumulated

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.replay_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.replay_ledger

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.mem_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.mem_ledger

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.ledger_seed_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.ledger_seed_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.ledger_event_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.ledger_event_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.ledger_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.ledger_loss

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.site_offer_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.site_offer_witness
