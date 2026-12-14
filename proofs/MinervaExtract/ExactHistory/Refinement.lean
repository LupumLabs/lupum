import ExactHistory.Equality
import MinervaOrder.CommunicationCSLCertificate

/-!
Exact records use the canonical bounded indices of one fixed configuration.
Rust's generative brand is a separate compiler-checked façade boundary.
-/

namespace ExactHistory

open Aeneas Aeneas.Std Result
open exact_history
namespace Communication

open MinervaOrder

variable (space : IdentitySpace) {Name : Type*}
variable (C : CommunicationHistory.Configuration (Fin space.outputs.val) (Fin space.inputs.val) (Fin space.events.val) Name)

def index {n : Std.Usize} (i : Fin n.val) : Std.Usize :=
  Std.Usize.ofNatCore i.val (lt_trans i.isLt n.hBounds)

@[simp] theorem index_val {n : Std.Usize} (i : Fin n.val) : (index i).val = i.val :=
  Usize.ofNatCore_val_eq _

theorem index_injective {n : Std.Usize} : Function.Injective (@index n) := by
  intro a b equal
  apply Fin.ext
  simpa only [index_val] using congrArg UScalar.val equal

@[simp] theorem index_back {n : Std.Usize} (i : Std.Usize) (bound : i.val < n.val) :
    index (⟨i.val, bound⟩ : Fin n.val) = i := by
  apply UScalar.eq_of_val_eq
  simp

def encodeOpportunity : CommunicationHistory.Opportunity C → Opportunity
  | .pair o i => .Pair (index o) (index i)
  | .site (.inl o) => .OutputSite (index o)
  | .site (.inr i) => .InputSite (index i)

def encodeOrigin : Option (Fin space.events.val) → OfferOrigin
  | none => .Seed
  | some b => .Event (index b)

def encodeFact : CommunicationHistory.Fact C → exact_history.Fact
  | .offer u b => .Offer (encodeOpportunity space C u) (encodeOrigin space b)
  | .lost u b => .Lost (encodeOpportunity space C u) (index b)

theorem opportunity_injective : Function.Injective (encodeOpportunity space C) := by
  intro a b equal
  cases a with
  | pair o i =>
      cases b with
      | pair p j =>
          obtain ⟨ho, hi⟩ := Opportunity.Pair.inj equal
          exact congrArg₂ CommunicationHistory.Opportunity.pair (index_injective ho) (index_injective hi)
      | site e => cases e <;> cases equal
  | site e =>
      cases b with
      | pair o i => cases e <;> cases equal
      | site f =>
          cases e <;> cases f <;> simp only [encodeOpportunity] at equal
          · exact congrArg (fun o => CommunicationHistory.Opportunity.site (.inl o))
              (index_injective (Opportunity.OutputSite.inj equal))
          · cases equal
          · cases equal
          · exact congrArg (fun i => CommunicationHistory.Opportunity.site (.inr i))
              (index_injective (Opportunity.InputSite.inj equal))

theorem origin_injective : Function.Injective (encodeOrigin space) := by
  intro a b equal
  cases a <;> cases b <;> simp only [encodeOrigin] at equal
  · rfl
  · cases equal
  · cases equal
  · exact congrArg some (index_injective (OfferOrigin.Event.inj equal))

theorem fact_injective : Function.Injective (encodeFact space C) := by
  intro a b equal
  cases a <;> cases b <;> simp only [encodeFact] at equal
  · obtain ⟨hu, hb⟩ := exact_history.Fact.Offer.inj equal
    exact congrArg₂ CommunicationHistory.Fact.offer (opportunity_injective space C hu) (origin_injective space hb)
  · cases equal
  · cases equal
  · obtain ⟨hu, hb⟩ := exact_history.Fact.Lost.inj equal
    exact congrArg₂ CommunicationHistory.Fact.lost (opportunity_injective space C hu) (index_injective hb)

theorem opportunity_valid (u : CommunicationHistory.Opportunity C) :
    opportunityModel space (encodeOpportunity space C u) = .ok () := by
  cases u with
  | pair o i => simp [encodeOpportunity, opportunityModel, Nat.not_le_of_lt o.isLt, Nat.not_le_of_lt i.isLt]
  | site e => cases e with
      | inl o => simp [encodeOpportunity, opportunityModel, Nat.not_le_of_lt o.isLt]
      | inr i => simp [encodeOpportunity, opportunityModel, Nat.not_le_of_lt i.isLt]

theorem fact_valid (f : CommunicationHistory.Fact C) : factModel space (encodeFact space C f) = .ok () := by
  cases f with
  | offer u b =>
      cases b with
      | none => simp [encodeFact, encodeOrigin, factModel, opportunity_valid]
      | some b => simp [encodeFact, encodeOrigin, factModel, opportunity_valid, eventModel, Nat.not_le_of_lt b.isLt]
  | lost u b => simp [encodeFact, factModel, opportunity_valid, eventModel, Nat.not_le_of_lt b.isLt]

theorem opportunity_range (u : Opportunity) :
    opportunityModel space u = .ok () ↔ ∃ v, encodeOpportunity space C v = u := by
  constructor
  · intro valid
    cases u with
    | Pair o i =>
        have bounds : o.val < space.outputs.val ∧ i.val < space.inputs.val := by
          by_cases ho : space.outputs.val ≤ o.val
          · simp [opportunityModel, ho] at valid
          · by_cases hi : space.inputs.val ≤ i.val
            · simp [opportunityModel, ho, hi] at valid
            · exact ⟨by omega, by omega⟩
        exact ⟨.pair ⟨o.val, bounds.1⟩ ⟨i.val, bounds.2⟩, by simp [encodeOpportunity]⟩
    | OutputSite o =>
        have bound : o.val < space.outputs.val := by simpa [opportunityModel] using valid
        exact ⟨.site (.inl ⟨o.val, bound⟩), by simp [encodeOpportunity]⟩
    | InputSite i =>
        have bound : i.val < space.inputs.val := by simpa [opportunityModel] using valid
        exact ⟨.site (.inr ⟨i.val, bound⟩), by simp [encodeOpportunity]⟩
  · rintro ⟨v, rfl⟩
    exact opportunity_valid space C v

private theorem event_valid_iff (u : Opportunity) (b : Std.Usize) :
    factModel space (.Lost u b) = .ok () ↔
      opportunityModel space u = .ok () ∧ b.val < space.events.val := by
  cases h : opportunityModel space u with
  | error e => simp [factModel, h]
  | ok result => cases result; simp [factModel, h, eventModel]

theorem fact_range (f : exact_history.Fact) :
    factModel space f = .ok () ↔ ∃ v, encodeFact space C v = f := by
  constructor
  · intro valid
    cases f with
    | Offer u b =>
        cases b with
        | Seed =>
            obtain ⟨v, hv⟩ := (opportunity_range space C u).mp valid
            exact ⟨.offer v none, by simp [encodeFact, encodeOrigin, hv]⟩
        | Event b =>
            obtain ⟨hu, hb⟩ := (event_valid_iff space u b).mp valid
            obtain ⟨v, hv⟩ := (opportunity_range space C u).mp hu
            exact ⟨.offer v (some ⟨b.val, hb⟩), by simp [encodeFact, encodeOrigin, hv]⟩
    | Lost u b =>
        obtain ⟨hu, hb⟩ := (event_valid_iff space u b).mp valid
        obtain ⟨v, hv⟩ := (opportunity_range space C u).mp hu
        exact ⟨.lost v ⟨b.val, hb⟩, by simp [encodeFact, hv]⟩
  · rintro ⟨v, rfl⟩
    exact fact_valid space C v

def encodeLedger (ledger : CommunicationHistory.Ledger C) : Finset exact_history.Fact :=
  ledger.image (encodeFact space C)

theorem ledger_injective : Function.Injective (encodeLedger space C) :=
  Finset.image_injective (fact_injective space C)

def Represents (raw : Checked) (ledger : CommunicationHistory.Ledger C) : Prop :=
  raw.facts.val.toFinset = encodeLedger space C ledger

variable [DecidableEq Name]

theorem interpretation (raw : Checked)
    (valid : ∀ f ∈ raw.facts.val, factModel space f = .ok ()) :
    ∃! ledger, Represents space C raw ledger := by
  have preimage : ∀ facts : List exact_history.Fact,
      (∀ f ∈ facts, factModel space f = .ok ()) →
      ∃ word : List (CommunicationHistory.Fact C), word.map (encodeFact space C) = facts := by
    intro facts
    induction facts with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons f facts ih =>
        intro valid
        obtain ⟨v, hv⟩ := (fact_range space C f).mp (valid f (by simp))
        obtain ⟨word, hw⟩ := ih (fun g hg => valid g (by simp [hg]))
        exact ⟨v :: word, by simp [hv, hw]⟩
  obtain ⟨word, hw⟩ := preimage raw.facts.val valid
  have represented : Represents space C raw word.toFinset := by
    unfold Represents encodeLedger
    rw [← hw]
    ext f
    simp
  refine ⟨word.toFinset, represented, ?_⟩
  intro ledger h
  exact ledger_injective space C (h.symm.trans represented)

structure Record where
  raw : Checked
  ledger : CommunicationHistory.Ledger C
  faithful : Represents space C raw ledger

theorem check_interpretation (facts : Slice exact_history.Fact) (budget : Std.Usize)
    {raw : Checked} {remaining : Std.Usize}
    (accepted : IdentitySpace.check_facts space facts budget = ok (.Ok (raw, remaining))) :
    ∃! ledger, Represents space C raw ledger := by
  obtain ⟨r, hr, hp⟩ := check_facts space facts budget
  have equal := Result.ok.inj (hr.symm.trans accepted)
  subst r
  exact interpretation space C raw (by simpa [hp.1] using hp.2.1)

theorem record_equality (left right : Record space C) (budget : Std.Usize) :
    ∃ r, Checked.equal_facts left.raw right.raw budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.raw.facts.val right.raw.facts.val ≤ budget.val then
          .ok (decide (left.ledger = right.ledger),
            budget.val - comparisonWork left.raw.facts.val right.raw.facts.val)
        else .error .WorkBudget := by
  obtain ⟨r, hr, hp⟩ := equal_facts_exact left.raw right.raw budget
  refine ⟨r, hr, ?_⟩
  have equal : left.raw.facts.val.toFinset = right.raw.facts.val.toFinset ↔ left.ledger = right.ledger := by
    rw [left.faithful, right.faithful]
    exact (ledger_injective space C).eq_iff
  simpa only [equal] using hp

theorem initial (u : CommunicationHistory.Opportunity C) :
    exact_history.Fact.initial (encodeOpportunity space C u)
      (decide (u ∈ C.available ∅)) =
      ok (if .offer u none ∈ C.initialLedger then
        some (encodeFact space C (.offer u none)) else none) := by
  by_cases available : C.Available ∅ u <;>
    simp [exact_history.Fact.initial, CommunicationHistory.Configuration.initialLedger,
      encodeFact, encodeOrigin, available]

theorem between (done : Finset (Fin space.events.val)) (b : Fin space.events.val)
    (u : CommunicationHistory.Opportunity C) :
    exact_history.Fact.between (encodeOpportunity space C u) (index b)
      (decide (u ∈ C.available done)) (decide (u ∈ C.available (insert b done)))
      (decide (u ∈ C.consumed b)) =
      ok (if .offer u (some b) ∈ C.delta done b then
        some (encodeFact space C (.offer u (some b)))
      else if .lost u b ∈ C.delta done b then some (encodeFact space C (.lost u b)) else none) := by
  by_cases before : u ∈ C.available done <;>
    by_cases after : u ∈ C.available (insert b done) <;>
    by_cases consumed : u ∈ C.consumed b
  all_goals simp only [CommunicationHistory.Configuration.mem_available] at before after
  all_goals simp [exact_history.Fact.between, CommunicationHistory.Configuration.delta,
    encodeFact, encodeOrigin, before, after, consumed]

theorem csl_comparison (separated : C.CSL)
    (reference other : CommunicationHistory.CompleteRun C) (left right : Checked)
    (left_record : Represents space C left reference.ledger)
    (right_record : Represents space C right other.ledger) (budget : Std.Usize) :
    ∃ r, Checked.equal_facts left right budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.facts.val right.facts.val ≤ budget.val then
          .ok (decide (MinervaOrder.HistoryFibers.Respects (C.ledgerOrder reference.ledger) other.word),
            budget.val - comparisonWork left.facts.val right.facts.val)
        else .error .WorkBudget := by
  obtain ⟨r, hr, hp⟩ := record_equality space C
    ⟨left, reference.ledger, left_record⟩ ⟨right, other.ledger, right_record⟩ budget
  refine ⟨r, hr, ?_⟩
  have equal : reference.ledger = other.ledger ↔
      MinervaOrder.HistoryFibers.Respects (C.ledgerOrder reference.ledger) other.word :=
    eq_comm.trans (reference.ledger_eq_iff_order separated other)
  simpa only [equal] using hp

end Communication
end ExactHistory

/-- info: 'ExactHistory.Communication.index_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExactHistory.Communication.index_val

/-- info: 'ExactHistory.Communication.index_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExactHistory.Communication.index_injective

/-- info: 'ExactHistory.Communication.index_back' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExactHistory.Communication.index_back

/-- info: 'ExactHistory.Communication.opportunity_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.opportunity_injective

/-- info: 'ExactHistory.Communication.origin_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExactHistory.Communication.origin_injective

/-- info: 'ExactHistory.Communication.fact_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.fact_injective

/-- info: 'ExactHistory.Communication.opportunity_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.opportunity_valid

/-- info: 'ExactHistory.Communication.fact_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.fact_valid

/-- info: 'ExactHistory.Communication.opportunity_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.opportunity_range

/-- info: 'ExactHistory.Communication.fact_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.fact_range

/-- info: 'ExactHistory.Communication.ledger_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.ledger_injective

/-- info: 'ExactHistory.Communication.interpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.interpretation

/-- info: 'ExactHistory.Communication.check_interpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.check_interpretation

/-- info: 'ExactHistory.Communication.record_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.record_equality

/-- info: 'ExactHistory.Communication.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.initial

/-- info: 'ExactHistory.Communication.between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.between

/-- info: 'ExactHistory.Communication.csl_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.csl_comparison

/--
error: Type mismatch
  record
has type
  Record space C
but is expected to have type
  Record space D
-/
#guard_msgs in
open Aeneas.Std exact_history MinervaOrder ExactHistory.Communication in
example (space : IdentitySpace) {Name : Type*}
    (C D : CommunicationHistory.Configuration (Fin space.outputs.val) (Fin space.inputs.val)
      (Fin space.events.val) Name) (record : Record space C) : Record space D := record
