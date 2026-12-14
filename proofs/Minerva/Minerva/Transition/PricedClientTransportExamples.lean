import Minerva.Transition.PricedClientTransport

set_option autoImplicit false

/-!
# Controls for exact priced client transport

The two slot interfaces use the same public program. Locking supplies the
witnessed permission to its child, and unlocking spends that permission and
stops. A second component serves as the carried frame.
-/

namespace Minerva.Transition.PricedClientTransportExamples

open Minerva.Transition.TypedExitTesting
open Minerva.Transition.PairedRowSpend
open Minerva.Transition.PairedRowBudget (Goal)
open Minerva.Transition.PricedClientTransport hiding Goal

private inductive Phase where
  | ready
  | held

private structure Permission (slot : Bool) where
  location : Bool
  onSlot : location = slot
  provenance : Nat

private inductive Store (slot : Bool) : Phase → Type where
  | ready (frame : Bool) (provenance : Nat) : Store slot .ready
  | held (frame : Bool) (permission : Permission slot) : Store slot .held

private inductive Cmd : Phase → Type where
  | lock : Cmd .ready
  | unlock : Cmd .held

private def Reply : {v : Phase} → Cmd v → Type
  | _, .lock => Unit
  | _, .unlock => Empty

private def next : {v : Phase} → {a : Cmd v} → Reply a → Phase
  | _, .lock, _ => .held
  | _, .unlock, reply => nomatch reply

private def result (slot : Bool) : {v : Phase} → Store slot v → (a : Cmd v) →
    (Σ r : Reply a, Store slot (next r)) ⊕ (Bool × Nat)
  | _, .ready frame provenance, .lock =>
      .inl ⟨(), .held frame ⟨slot, rfl, provenance⟩⟩
  | _, .held frame permission, .unlock =>
      .inr (frame, permission.provenance)

private def slots (slot : Bool) : Interface where
  View := Phase
  State := Store slot
  Command := Cmd
  Response := Reply
  next := next
  Terminal := Bool × Nat
  row s a o := o = result slot s a
  total s a := ⟨result slot s a, rfl⟩

private def tariff (slot : Bool) : {v : Phase} → Cmd v → Nat
  | _, .lock => if slot then 2 else 1
  | _, .unlock => if slot then 0 else 1

private def pricing (slot : Bool) : Pricing (slots slot) :=
  uniform (I := slots slot) (fun {v} a => tariff slot (v := v) a)

private def unlockBranch (slot : Bool) :
    (r : (slots slot).Response Cmd.unlock) → Client (slots slot) 0 ((slots slot).next r) :=
  fun r => nomatch r

private def unlock (slot : Bool) : Client (slots slot) 1 .held :=
  .act Cmd.unlock (unlockBranch slot)

private def full (slot : Bool) : Client (slots slot) 2 .ready :=
  .act Cmd.lock (fun _ => unlock slot)

private def cut (slot : Bool) : Client (slots slot) 1 .ready :=
  .act Cmd.lock (fun _ => .halt true)

private def start (slot : Bool) : (slots slot).State .ready := .ready true 17
private def startsAt (slot frame : Bool) (provenance : Nat) : History (slots slot) .ready :=
  initial (· = .ready frame provenance)

private def starts (slot : Bool) : History (slots slot) .ready := startsAt slot true 17

private def charge_lock (slot : Bool) : Nat := tariff slot Cmd.lock
private def charge_unlock (slot : Bool) : Nat := tariff slot Cmd.unlock
private def lockResult (slot frame : Bool) (provenance : Nat) : (slots slot).State .held :=
  .held frame ⟨slot, rfl, provenance⟩

private theorem lock_target (slot : Bool) {frame : Bool} {provenance : Nat} {r : Reply Cmd.lock}
    {t : Store slot (next r)} {fee : Nat}
    (paid : (pricing slot).priced (.ready frame provenance) Cmd.lock (.inl ⟨r, t⟩) fee) :
    t = lockResult slot frame provenance ∧ fee = charge_lock slot := by
  obtain ⟨row, fee⟩ := paid
  cases r
  change (Sum.inl ⟨(), t⟩ : (Σ _ : Unit, Store slot .held) ⊕ (Bool × Nat)) =
    .inl ⟨(), lockResult slot frame provenance⟩ at row
  exact ⟨congrArg (fun pair : Σ _ : Unit, Store slot .held => pair.2) (Sum.inl.inj row), fee⟩

private theorem cut_run (slot : Bool) (ending : Ending (slots slot).Terminal) (spend : Nat) :
    Runs (pricing slot) (cut slot) (start slot) ending spend ↔
      ending = .verdict true ∧ spend = charge_lock slot := by
  constructor
  · rintro (⟨reason, ⟨row, _⟩, _⟩ | ⟨r, t, inc, rest, paid, tail, rfl⟩)
    · change (Sum.inr reason : (Σ _ : Unit, Store slot .held) ⊕ (Bool × Nat)) =
        .inl ⟨(), lockResult slot true 17⟩ at row
      cases row
    · obtain ⟨_, rfl⟩ := lock_target slot paid
      obtain ⟨ending, rfl⟩ := tail
      exact ⟨ending, Nat.add_zero _⟩
  · rintro ⟨rfl, rfl⟩
    exact Or.inr ⟨(), lockResult slot true 17, charge_lock slot, 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      (Nat.add_zero _).symm⟩

private theorem unlock_run (slot frame : Bool) (provenance : Nat) (ending : Ending (slots slot).Terminal) (spend : Nat) :
    Runs (pricing slot) (unlock slot) (lockResult slot frame provenance) ending spend ↔
      ending = .source (frame, provenance) ∧ spend = charge_unlock slot := by
  constructor
  · rintro (⟨reason, ⟨row, fee⟩, rfl⟩ | ⟨r, _, _, _, _⟩)
    · change (Sum.inr reason : (Σ r : Empty, Store slot (next (a := Cmd.unlock) r)) ⊕
        (Bool × Nat)) = .inr (frame, provenance) at row
      exact ⟨congrArg Ending.source (Sum.inr.inj row), fee⟩
    · exact nomatch r
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨(frame, provenance), ⟨rfl, rfl⟩, rfl⟩

private theorem full_run (slot frame : Bool) (provenance : Nat) (ending : Ending (slots slot).Terminal) (spend : Nat) :
    Runs (pricing slot) (full slot) (.ready frame provenance) ending spend ↔
      ending = .source (frame, provenance) ∧ spend = 2 := by
  have total : charge_lock slot + charge_unlock slot = 2 := by cases slot <;> rfl
  constructor
  · rintro (⟨reason, ⟨row, _⟩, _⟩ | ⟨r, t, inc, rest, paid, tail, rfl⟩)
    · change (Sum.inr reason : (Σ _ : Unit, Store slot .held) ⊕ (Bool × Nat)) =
        .inl ⟨(), lockResult slot frame provenance⟩ at row
      cases row
    · obtain ⟨rfl, rfl⟩ := lock_target slot paid
      obtain ⟨ending, rfl⟩ := (unlock_run slot frame provenance _ _).1 tail
      exact ⟨ending, total⟩
  · rintro ⟨rfl, rfl⟩
    exact Or.inr ⟨(), lockResult slot frame provenance, charge_lock slot, charge_unlock slot, ⟨rfl, rfl⟩,
      (unlock_run slot frame provenance _ _).2 ⟨rfl, rfl⟩, total.symm⟩

private theorem safe_start_iff {d : Nat} (slot : Bool) (budget : Nat)
    (client : Client (slots slot) d .ready) :
    Safe (pricing slot) client (starts slot) budget ↔
      ∀ e k, Runs (pricing slot) client (start slot) e k → k ≤ budget := by
  rw [starts, startsAt, safe_initial_iff]
  constructor
  · exact fun safe => safe _ rfl
  · rintro safe _ rfl
    exact safe

private theorem full_threshold (slot frame : Bool) (provenance budget : Nat) :
    Safe (pricing slot) (full slot) (startsAt slot frame provenance) budget ↔ 2 ≤ budget := by
  rw [startsAt, safe_initial_iff]
  constructor
  · exact fun h => h _ rfl _ 2 ((full_run slot frame provenance _ _).2 ⟨rfl, rfl⟩)
  · rintro bound _ rfl ending spend run
    obtain ⟨_, rfl⟩ := (full_run slot frame provenance ending spend).1 run
    exact bound

/-- The complete execution costs two, on both sides and for every scalar cap. -/
theorem full_scalar_threshold (slot : Bool) (budget : Nat) :
    Safe (pricing slot) (full slot) (starts slot) budget ↔ 2 ≤ budget :=
  full_threshold slot true 17 budget

/-- At the first delivered cut a common scalar cap separates the programs. -/
theorem cut_scalar_separates :
    Safe (pricing false) (cut false) (starts false) 1 ∧
      ¬ Safe (pricing true) (cut true) (starts true) 1 := by
  constructor
  · apply (safe_start_iff false 1 _).2
    intro e k run
    obtain ⟨_, rfl⟩ := (cut_run false e k).1 run
    exact Nat.le_refl _
  · intro h
    have blocked := (safe_start_iff true 1 _).1 h (.verdict true) 2
      ((cut_run true _ _).2 ⟨rfl, rfl⟩)
    exact Nat.not_succ_le_self 1 blocked

private def ceilings (slot : Bool) (cap : Nat) : Ceiling (slots slot) where
  live := fun {_} {v} _ _ => if slot then
    match v with
    | .ready => cap
    | .held => cap + 1
  else cap
  stopped _ _ _ := cap

private def classify (reason : Bool × Nat) : Bool := reason.1 && reason.2 == 17

private def observation (slot : Bool) (cap : Nat) : Observation (slots slot) :=
  ⟨pricing slot, classify, ceilings slot cap⟩

private inductive SlotStates : {v w : Phase} → Store false v → Store true w → Prop where
  | ready (frame : Bool) (provenance : Nat) :
    SlotStates (.ready frame provenance) (.ready frame provenance)
  | held (frame : Bool) (left : Permission false) (right : Permission true)
      (renamed : (!left.location) = right.location) (provenance : left.provenance = right.provenance) :
      SlotStates (.held frame left) (.held frame right)

private inductive SlotCommands : {v w : Phase} → Cmd v → Cmd w → Prop where
  | lock : SlotCommands Cmd.lock Cmd.lock
  | unlock : SlotCommands Cmd.unlock Cmd.unlock

private theorem lock_rows (cap : Nat) {d : Nat}
    (left : Unit → Client (slots false) d .held) (right : Unit → Client (slots true) d .held)
    {s : Store false .ready} {t : Store true .ready} (related : SlotStates s t) :
    Alternatives (observation false cap) (observation true cap) (@SlotStates)
      (a := Cmd.lock) (b := Cmd.lock) left right (Equiv.refl Unit) s t := by
  cases related with
  | ready frame provenance =>
    have alignment : RowMatch (observation false cap) (observation true cap) (@SlotStates)
        (a := Cmd.lock) (b := Cmd.lock) (left := left) (right := right) (Equiv.refl Unit) (.ready frame provenance)
        (.ready frame provenance) (.inl ⟨(), .held frame ⟨false, rfl, provenance⟩⟩) 1
        (.inl ⟨(), .held frame ⟨true, rfl, provenance⟩⟩) 2 := by
      apply RowMatch.deliver
      · exact .held frame _ _ rfl rfl
      · change FeeBalance 1 2 cap cap cap (cap + 1)
        unfold FeeBalance
        omega
    constructor
    · rintro outcome fee ⟨row, charge⟩
      cases row
      cases charge
      exact ⟨_, _, ⟨rfl, rfl⟩, alignment⟩
    · rintro outcome fee ⟨row, charge⟩
      cases row
      cases charge
      exact ⟨_, _, ⟨rfl, rfl⟩, alignment⟩

private theorem lock_match (cap : Nat) {d : Nat}
    {left : Unit → Client (slots false) d .held} {right : Unit → Client (slots true) d .held}
    (branches : ∀ r, ClientMatch (observation false cap) (observation true cap)
      (@SlotStates) (@SlotCommands) (left r) (right r)) :
    ClientMatch (observation false cap) (observation true cap) (@SlotStates) (@SlotCommands)
      (.act Cmd.lock left) (.act Cmd.lock right) :=
  .act .lock (Equiv.refl Unit) (fun _ _ related => lock_rows cap left right related) branches

private theorem unlock_match (cap : Nat) :
    ClientMatch (observation false cap) (observation true cap) (@SlotStates) (@SlotCommands)
      (unlock false) (unlock true) := by
  apply ClientMatch.act SlotCommands.unlock (Equiv.refl Empty)
  · intro s t related
    cases related with
    | held frame left right _ provenance =>
      have alignment : RowMatch (observation false cap) (observation true cap) (@SlotStates)
          (a := Cmd.unlock) (b := Cmd.unlock)
          (left := unlockBranch false) (right := unlockBranch true)
          (Equiv.refl Empty) (.held frame left) (.held frame right)
          (.inr (frame, left.provenance)) 1 (.inr (frame, right.provenance)) 0 := by
        apply RowMatch.stop
        · exact congrArg (fun k => classify (frame, k)) provenance
        · change FeeBalance 1 0 cap (cap + 1) cap cap
          unfold FeeBalance
          omega
      constructor
      · rintro outcome fee ⟨row, charge⟩
        cases row
        cases charge
        exact ⟨_, _, ⟨rfl, rfl⟩, alignment⟩
      · rintro outcome fee ⟨row, charge⟩
        cases row
        cases charge
        exact ⟨_, _, ⟨rfl, rfl⟩, alignment⟩
  · exact fun r => nomatch r

private theorem full_match (cap : Nat) :
    ClientMatch (observation false cap) (observation true cap) (@SlotStates) (@SlotCommands)
      (full false) (full true) :=
  lock_match cap (fun _ => unlock_match cap)

private theorem cut_match (cap : Nat) :
    ClientMatch (observation false cap) (observation true cap) (@SlotStates) (@SlotCommands)
      (cut false) (cut true) :=
  lock_match cap (fun _ => .halt true)

private theorem starts_covered (cap : Nat) (frame : Bool) (provenance : Nat)
    {d : Nat} {left : Client (slots false) d .ready} {right : Client (slots true) d .ready} :
    HistoryCovers (fun s k t l => SlotStates s t ∧
      Balanced k ((observation false cap).ceiling.live left s)
        l ((observation true cap).ceiling.live right t)) (startsAt false frame provenance) (startsAt true frame provenance) := by
  constructor
  · rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    exact ⟨⟨.ready frame provenance, 0⟩, ⟨rfl, rfl⟩, .ready frame provenance, rfl⟩
  · rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    exact ⟨⟨.ready frame provenance, 0⟩, ⟨rfl, rfl⟩, .ready frame provenance, rfl⟩

/-- The target's held state admits the charged arrival. The shifted ceiling
also preserves the tested empty prefix at the ready state. -/
theorem indexed_cut_recovers :
    PrefixSafe (pricing false) (ceilings false 1) (cut false) (starts false) ∧
      PrefixSafe (pricing true) (ceilings true 1) (cut true) (starts true) := by
  have source : PrefixSafe (pricing false) (ceilings false 1) (cut false) (starts false) :=
    (prefixSafe_constant_iff ..).2 cut_scalar_separates.1
  exact ⟨source, ((cut_match 1).prefixSafe_iff (starts_covered 1 true 17)).1 source⟩

/-- The target's terminal sink uses the base cap. A safe delivered prefix at
cap one is insufficient to complete the full client under the indexed policy. -/
theorem indexed_full_threshold (cap : Nat) :
    PrefixSafe (pricing true) (ceilings true cap) (full true) (starts true) ↔ 2 ≤ cap :=
  ((full_match cap).prefixSafe_iff (starts_covered cap true 17)).symm.trans
    ((prefixSafe_constant_iff ..).trans (full_scalar_threshold false cap))

private def witnessedGoal (slot : Bool) : PricedClientTransport.Goal (slots slot) .ready :=
  ⟨(· = .ready true 17), (· = .ready false 23), startsAt slot true 37⟩

private theorem ready_coverage (frame : Bool) (provenance : Nat) :
    Covers (@SlotStates .ready .ready) (· = .ready frame provenance) (· = .ready frame provenance) := by
  constructor
  · rintro _ rfl
    exact ⟨_, rfl, .ready frame provenance⟩
  · rintro _ rfl
    exact ⟨_, rfl, .ready frame provenance⟩

private theorem source_fits_threshold (cap : Nat) :
    (witnessedGoal false).Fits (observation false cap) (full false) ↔ 2 ≤ cap := by
  have budget : PrefixSafe (pricing false) (ceilings false cap) (full false)
      (startsAt false true 37) ↔ 2 ≤ cap :=
    (prefixSafe_constant_iff ..).trans (full_threshold false true 37 cap)
  constructor
  · exact fun fit => budget.1 fit.2
  · intro bound
    refine ⟨⟨?_, ?_⟩, budget.2 bound⟩
    · rintro _ rfl ending ends
      obtain ⟨spend, run⟩ := (ends_iff_exists_runs (pricing false) (full false)
        (.ready true 17) ending).1 ends
      obtain ⟨rfl, _⟩ := (full_run false true 17 ending spend).1 run
      rfl
    · rintro _ rfl
      have run := (full_run false false 23 (.source (false, 23)) 2).2 ⟨rfl, rfl⟩
      exact ⟨.source (false, 23), (ends_iff_exists_runs ..).2 ⟨2, run⟩, Bool.noConfusion⟩

/-- Three different starts carry the positive, negative, and budget
obligations. The typed target client fits exactly at the transported threshold. -/
theorem witnessed_goal_threshold (cap : Nat) :
    (witnessedGoal true).Fits (observation true cap) (full true) ↔ 2 ≤ cap := by
  have covered : GoalCoverage (observation false cap) (observation true cap) (@SlotStates)
      (full false) (full true) (witnessedGoal false) (witnessedGoal true) :=
    ⟨ready_coverage true 17, ready_coverage false 23, starts_covered cap true 37⟩
  exact ((full_match cap).fits_iff covered).symm.trans (source_fits_threshold cap)

private abbrev signs : Interface where
  View := Unit
  State _ := Bool
  Command _ := Unit
  Response _ := Empty
  next e := nomatch e
  Terminal := Bool
  row s _ o := o = .inr s
  total s _ := ⟨.inr s, rfl⟩

private def signPricing : Pricing signs := uniform (I := signs) (fun _ => 0)
private def signClient : Client signs 1 () := .act () (fun r => nomatch r)

private def sourceGoal : Goal signs 0 () := Goal.initial 0 {true} ∅ ∅
private def targetGoal : Goal signs 0 () := Goal.initial 0 {true, false} ∅ ∅

/-- Both sides use identical zero-fee actual rows. Every positive source
is covered on the target, and the extra positive target breaks fitting. -/
theorem missing_reverse_goal_coverage :
    (∀ s ∈ sourceGoal.positive, ∃ t ∈ targetGoal.positive, s = t) ∧
      (¬ ∀ t ∈ targetGoal.positive, ∃ s ∈ sourceGoal.positive, s = t) ∧
      Goal.Fits signPricing id sourceGoal signClient ∧
      ¬ Goal.Fits signPricing id targetGoal signClient := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have eq : s = true := Finset.mem_singleton.1 hs
    subst s
    exact ⟨true, by decide, rfl⟩
  · intro reverse
    obtain ⟨s, hs, rfl⟩ := reverse false (by decide)
    exact Bool.noConfusion (Finset.mem_singleton.1 hs : false = true)
  · apply (Goal.fits_initial_iff signPricing id 0 {true} ∅ ∅ signClient).2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs e ends
      have eq : s = true := Finset.mem_singleton.1 hs
      subst s
      rcases ends with ⟨reason, row, rfl⟩ | ⟨r, _, _⟩
      · change Sum.inr reason = Sum.inr true at row
        cases row
        rfl
      · exact nomatch r
    · exact fun _ hs => False.elim (Finset.notMem_empty _ hs)
    · exact fun _ hs => False.elim (Finset.notMem_empty _ hs)
  · intro fit
    have hf : false ∈ targetGoal.positive := by decide
    have accepts := fit.1.1 false hf (.source false) (Or.inl ⟨false, rfl, rfl⟩)
    exact Bool.noConfusion accepts

end Minerva.Transition.PricedClientTransportExamples

/-- info: 'Minerva.Transition.PricedClientTransportExamples.full_scalar_threshold' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransportExamples.full_scalar_threshold

/-- info: 'Minerva.Transition.PricedClientTransportExamples.cut_scalar_separates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransportExamples.cut_scalar_separates

/-- info: 'Minerva.Transition.PricedClientTransportExamples.indexed_cut_recovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransportExamples.indexed_cut_recovers

/-- info: 'Minerva.Transition.PricedClientTransportExamples.indexed_full_threshold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransportExamples.indexed_full_threshold

/-- info: 'Minerva.Transition.PricedClientTransportExamples.witnessed_goal_threshold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransportExamples.witnessed_goal_threshold

/-- info: 'Minerva.Transition.PricedClientTransportExamples.missing_reverse_goal_coverage' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransportExamples.missing_reverse_goal_coverage
