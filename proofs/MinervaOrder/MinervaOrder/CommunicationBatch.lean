import MinervaOrder.CommunicationOrder

/-!
# Independent batches of a selected communication configuration

A batch fixes coenabled boundaries before any ledger is inspected. Its cuts
retain every subset and surviving occurrence. Newly enabled boundaries need not
belong to the batch. Fixed subjects and one-use selected partners are essential.
-/

namespace MinervaOrder.CommunicationHistory

variable {O I B Name : Type*} (C : Configuration O I B Name)

structure Batch (done : Finset B) where
  events : Finset B
  enabled : ∀ b ∈ events, C.Enabled done b

namespace Batch

variable {C} {done : Finset B} (batch : Batch C done)

def Cut := {cut : Finset B // cut ⊆ batch.events}

instance : Fintype batch.Cut :=
  Fintype.ofFinset batch.events.powerset (fun _ => Finset.mem_powerset)

theorem card_cuts : Fintype.card batch.Cut = 2 ^ batch.events.card := by
  exact (Fintype.card_ofFinset batch.events.powerset (fun _ => Finset.mem_powerset)).trans
    (Finset.card_powerset _)

variable [DecidableEq B]

def state (cut : batch.Cut) : Finset B := done ∪ cut.1

def start : batch.Cut := ⟨∅, Finset.empty_subset _⟩

def finish : batch.Cut := ⟨batch.events, Finset.Subset.refl _⟩

def Pending (cut : batch.Cut) := {b : B // b ∈ batch.events ∧ b ∉ cut.1}

def advance (cut : batch.Cut) (b : batch.Pending cut) : batch.Cut :=
  ⟨insert b.1 cut.1, Finset.insert_subset b.2.1 cut.2⟩

theorem enabled_at (cut : batch.Cut) (b : batch.Pending cut) :
    C.Enabled (batch.state cut) b.1 := by
  apply C.enabled_mono Finset.subset_union_left (batch.enabled b.1 b.2.1)
  exact fun h => (Finset.mem_union.mp h).elim (batch.enabled b.1 b.2.1).1 b.2.2

theorem state_advance (cut : batch.Cut) (b : batch.Pending cut) :
    batch.state (batch.advance cut b) = insert b.1 (batch.state cut) := by
  simp [state, advance]

theorem state_injective : Function.Injective batch.state := by
  intro left right same
  apply Subtype.ext
  ext b
  have fresh (cut : batch.Cut) (member : b ∈ cut.1) : b ∉ done :=
    (batch.enabled b (cut.2 member)).1
  constructor
  · intro member
    have joined : b ∈ batch.state right := same ▸ Finset.mem_union_right done member
    exact (Finset.mem_union.mp joined).resolve_left (fresh left member)
  · intro member
    have joined : b ∈ batch.state left := same ▸ Finset.mem_union_right done member
    exact (Finset.mem_union.mp joined).resolve_left (fresh right member)

def after (cut : batch.Cut) (executed pending : batch.Pending cut)
    (distinct : pending.1 ≠ executed.1) : batch.Pending (batch.advance cut executed) :=
  ⟨pending.1, pending.2.1, by simpa [advance] using And.intro distinct pending.2.2⟩

theorem advance_square (cut : batch.Cut) (b c : batch.Pending cut) (distinct : c.1 ≠ b.1) :
    batch.advance (batch.advance cut b) (batch.after cut b c distinct) =
      batch.advance (batch.advance cut c) (batch.after cut c b (Ne.symm distinct)) := by
  apply Subtype.ext
  exact Finset.insert_comm _ _ _

def residual (cut : batch.Cut) (b : batch.Pending cut) : C.occurrences.Step (batch.state cut) :=
  ⟨b.1, batch.enabled_at cut b⟩

theorem residual_anchor (cut : batch.Cut) (b : batch.Pending cut) :
    (batch.residual cut b).1 = b.1 := rfl

theorem residual_unique (cut : batch.Cut) (b : batch.Pending cut)
    (other : C.occurrences.Step (batch.state cut)) (same : other.1 = b.1) :
    other = batch.residual cut b := Subtype.ext same

theorem residual_target (cut : batch.Cut) (b : batch.Pending cut) :
    C.occurrences.target (batch.residual cut b) = batch.state (batch.advance cut b) :=
  (batch.state_advance cut b).symm

theorem residual_range (cut : batch.Cut) (step : C.occurrences.Step (batch.state cut)) :
    (∃ b, batch.residual cut b = step) ↔ step.1 ∈ batch.events := by
  constructor
  · rintro ⟨b, rfl⟩
    exact b.2.1
  · intro member
    have fresh : step.1 ∉ cut.1 := fun h => step.2.1 (Finset.mem_union_right done h)
    exact ⟨⟨step.1, member, fresh⟩, Subtype.ext rfl⟩

def face (cut : batch.Cut) : Batch C (batch.state cut) where
  events := batch.events \ cut.1
  enabled b member := batch.enabled_at cut ⟨b, Finset.mem_sdiff.mp member⟩

def flatten (cut : batch.Cut) (tail : (batch.face cut).Cut) : batch.Cut :=
  ⟨cut.1 ∪ tail.1, Finset.union_subset cut.2 (tail.2.trans Finset.sdiff_subset)⟩

theorem state_face (cut : batch.Cut) (tail : (batch.face cut).Cut) :
    (batch.face cut).state tail = batch.state (batch.flatten cut tail) :=
  Finset.union_assoc _ _ _

theorem face_events (cut : batch.Cut) (tail : (batch.face cut).Cut) :
    ((batch.face cut).face tail).events = (batch.face (batch.flatten cut tail)).events := by
  ext b
  simp only [face, flatten, Finset.mem_sdiff, Finset.mem_union]
  tauto

variable [DecidableEq O] [DecidableEq I] [DecidableEq Name] [Fintype O] [Fintype I]

/-- Every nonrepeating order of any remaining subset is executable. -/
theorem replay_exists (cut : batch.Cut) (word : List B) (unique : word.Nodup)
    (remaining : ∀ b ∈ word, b ∈ batch.events ∧ b ∉ cut.1) (ledger : Ledger C) :
    ∃ result, C.replay word (batch.state cut, ledger) =
      some (batch.state cut ∪ word.toFinset, result) := by
  have legal : (C.replay word (batch.state cut, ledger)).isSome := by
    rw [C.replay_isSome_iff]
    refine ⟨unique, ?_, ?_⟩
    · intro b member
      exact (batch.enabled_at cut ⟨b, remaining b member⟩).1
    · intro b member a predecessor
      exact Or.inl (((C.enabled_iff_predecessors _ _).mp
        (batch.enabled_at cut ⟨b, remaining b member⟩)).2 predecessor)
  obtain ⟨result, replay⟩ := Option.isSome_iff_exists.mp legal
  have target := C.replay_done replay
  exact ⟨result.2, by rw [replay]; exact congrArg some (Prod.ext target rfl)⟩

theorem complete_replay (word : List B) (unique : word.Nodup)
    (support : word.toFinset = batch.events) (ledger : Ledger C) :
    ∃ result, C.replay word (done, ledger) = some (batch.state batch.finish, result) := by
  have remaining : ∀ b ∈ word, b ∈ batch.events ∧ b ∉ batch.start.1 := by
    intro b member
    exact ⟨support ▸ List.mem_toFinset.mpr member, Finset.notMem_empty b⟩
  simpa [state, start, finish, support] using batch.replay_exists batch.start word unique remaining ledger

end Batch
end MinervaOrder.CommunicationHistory

/-- info: 'MinervaOrder.CommunicationHistory.Batch.card_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.card_cuts

/-- info: 'MinervaOrder.CommunicationHistory.Batch.enabled_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.enabled_at

/-- info: 'MinervaOrder.CommunicationHistory.Batch.state_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.state_advance

/-- info: 'MinervaOrder.CommunicationHistory.Batch.state_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.state_injective

/-- info: 'MinervaOrder.CommunicationHistory.Batch.advance_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.advance_square

/-- info: 'MinervaOrder.CommunicationHistory.Batch.residual_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.residual_anchor

/-- info: 'MinervaOrder.CommunicationHistory.Batch.residual_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.residual_unique

/-- info: 'MinervaOrder.CommunicationHistory.Batch.residual_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.residual_target

/-- info: 'MinervaOrder.CommunicationHistory.Batch.residual_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.residual_range

/-- info: 'MinervaOrder.CommunicationHistory.Batch.state_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.state_face

/-- info: 'MinervaOrder.CommunicationHistory.Batch.face_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.face_events

/-- info: 'MinervaOrder.CommunicationHistory.Batch.replay_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.replay_exists

/-- info: 'MinervaOrder.CommunicationHistory.Batch.complete_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Batch.complete_replay
