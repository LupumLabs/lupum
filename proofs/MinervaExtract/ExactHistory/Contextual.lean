import ExactHistory.PhysicalRefinement
import MinervaOrder.ContextualProbes
import MinervaOrder.CommunicationIndexing

/-!
Contextual records retain their checked physical tables, source correspondence,
and executed-event support through the generated validation/comparison kernel.
-/

namespace ExactHistory.Contextual

open Aeneas Aeneas.Std Result exact_history physical MinervaOrder
open CommunicationHistory

structure Source (tables : Tables) (valid : Physical.Valid tables) where
  contextOutputs : ℕ
  subject : Fin (Physical.space tables).events.val → Std.Usize
  context : CommunicationHistory.Contextual.Context (Fin contextOutputs)
    (Fin (Physical.space tables).inputs.val) Std.Usize
  indexing : OutputIndexing (CommunicationHistory.Contextual.assembly subject context)
    (Physical.configuration tables valid)

namespace Source

variable {tables : Tables} {valid : Physical.Valid tables} (source : Source tables valid)

abbrev Model := CommunicationHistory.Contextual.assembly source.subject source.context

def ledger (word : List (Fin (Physical.space tables).events.val)) :
    Ledger (Physical.configuration tables valid) :=
  source.indexing.ledger (CommunicationHistory.Contextual.record source.subject source.context word)

theorem replay (word : List (Fin (Physical.space tables).events.val)) (unique : word.Nodup) :
    (Physical.configuration tables valid).replay word (Physical.configuration tables valid).initial =
      some (word.toFinset, source.ledger word) := by
  rw [source.indexing.replay_initial,
    CommunicationHistory.Contextual.replay_record source.subject source.context word unique]
  rfl

theorem ledger_eq_iff_heads (left right : List (Fin (Physical.space tables).events.val))
    (sameEvents : left.toFinset = right.toFinset) :
    source.ledger left = source.ledger right ↔
      CommunicationHistory.Contextual.heads source.subject source.context left =
        CommunicationHistory.Contextual.heads source.subject source.context right :=
  source.indexing.ledger_injective.eq_iff.trans
    (CommunicationHistory.Contextual.record_eq_iff_heads source.subject source.context left right sameEvents)

def Encodes (raw : exact_history.Checked) (word : List (Fin (Physical.space tables).events.val)) : Prop :=
  Communication.Represents (Physical.space tables) (Physical.configuration tables valid) raw
    (source.ledger word)

structure Record (done : Finset (Fin (Physical.space tables).events.val)) where
  raw : exact_history.Checked
  word : List (Fin (Physical.space tables).events.val)
  unique : word.Nodup
  support : word.toFinset = done
  faithful : source.Encodes raw word

theorem record_replay {done : Finset (Fin (Physical.space tables).events.val)}
    (record : source.Record done) :
    (Physical.configuration tables valid).replay record.word (Physical.configuration tables valid).initial =
      some (done, source.ledger record.word) := by
  simpa only [record.support] using source.replay record.word record.unique

theorem comparison {done : Finset (Fin (Physical.space tables).events.val)}
    (left right : source.Record done) (budget : Std.Usize) :
    ∃ r, exact_history.Checked.equal_facts left.raw right.raw budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.raw.facts.val right.raw.facts.val ≤ budget.val then
          .ok (decide (CommunicationHistory.Contextual.heads source.subject source.context left.word =
            CommunicationHistory.Contextual.heads source.subject source.context right.word),
            budget.val - comparisonWork left.raw.facts.val right.raw.facts.val)
        else .error .WorkBudget := by
  obtain ⟨r, hr, hp⟩ := Communication.record_equality (Physical.space tables)
    (Physical.configuration tables valid)
    ⟨left.raw, source.ledger left.word, left.faithful⟩
    ⟨right.raw, source.ledger right.word, right.faithful⟩ budget
  refine ⟨r, hr, ?_⟩
  have same := source.ledger_eq_iff_heads left.word right.word (left.support.trans right.support.symm)
  simpa only [same] using hp

theorem check_encoded (word : List (Fin (Physical.space tables).events.val))
    (facts : Slice exact_history.Fact) (budget remaining : Std.Usize)
    (encoded : source.Encodes ⟨facts⟩ word)
    (work : facts.val.length + remaining.val = budget.val) :
    IdentitySpace.check_facts (Physical.space tables) facts budget = ok (.Ok (⟨facts⟩, remaining)) := by
  apply (check_accepts_iff (Physical.space tables) facts budget ⟨facts⟩ remaining).mpr
  refine ⟨rfl, ?_, work⟩
  intro f member
  have inLedger : f ∈ Communication.encodeLedger (Physical.space tables)
      (Physical.configuration tables valid) (source.ledger word) := by
    rw [← encoded]
    exact List.mem_toFinset.mpr member
  obtain ⟨fact, _, rfl⟩ := Finset.mem_image.mp inLedger
  exact Communication.fact_valid _ _ fact

theorem initial_fact (u : Opportunity source.Model) :
    exact_history.Fact.initial
      (Communication.encodeOpportunity (Physical.space tables) (Physical.configuration tables valid)
        (source.indexing.opportunity u)) (decide (u ∈ source.Model.available ∅)) =
      ok (if .offer u none ∈ source.Model.initialLedger then
        some (Communication.encodeFact (Physical.space tables) (Physical.configuration tables valid)
          (source.indexing.fact (.offer u none))) else none) := by
  have lowered := Communication.initial (Physical.space tables) (Physical.configuration tables valid)
    (source.indexing.opportunity u)
  have seed : .offer (source.indexing.opportunity u) none = source.indexing.fact (.offer u none) := rfl
  simpa only [Configuration.mem_available, source.indexing.available, seed,
    ← source.indexing.initial, source.indexing.mem_ledger] using lowered

theorem boundary_fact (done : Finset (Fin (Physical.space tables).events.val))
    (b : Fin (Physical.space tables).events.val) (u : Opportunity source.Model) :
    exact_history.Fact.between
      (Communication.encodeOpportunity (Physical.space tables) (Physical.configuration tables valid)
        (source.indexing.opportunity u)) (Communication.index b)
      (decide (u ∈ source.Model.available done))
      (decide (u ∈ source.Model.available (insert b done))) false =
      ok (if .offer u (some b) ∈ source.Model.delta done b then
        some (Communication.encodeFact (Physical.space tables) (Physical.configuration tables valid)
          (source.indexing.fact (.offer u (some b))))
      else if .lost u b ∈ source.Model.delta done b then
        some (Communication.encodeFact (Physical.space tables) (Physical.configuration tables valid)
          (source.indexing.fact (.lost u b))) else none) := by
  have lowered := Communication.between (Physical.space tables) (Physical.configuration tables valid)
    done b (source.indexing.opportunity u)
  have silent : (Physical.configuration tables valid).consumed b = ∅ := by
    simp [Configuration.consumed, source.indexing.selected, CommunicationHistory.Contextual.assembly]
  have offered : .offer (source.indexing.opportunity u) (some b) =
      source.indexing.fact (.offer u (some b)) := rfl
  have lost : .lost (source.indexing.opportunity u) b = source.indexing.fact (.lost u b) := rfl
  simpa only [Configuration.mem_available, source.indexing.available, silent, Finset.notMem_empty,
    decide_false, offered, lost, ← source.indexing.delta, source.indexing.mem_ledger] using lowered

end Source

theorem accepted_source {tables : Tables} {budget : Std.Usize} {raw : physical.Configuration}
    {remaining : Std.Usize} (accepted : Tables.check tables budget = ok (.Ok (raw, remaining)))
    (source : Source raw.tables (Physical.check_valid accepted).2.1)
    (word : List (Fin (Physical.space raw.tables).events.val)) (unique : word.Nodup) :
    (Physical.configuration raw.tables (Physical.check_valid accepted).2.1).replay word
      (Physical.configuration raw.tables (Physical.check_valid accepted).2.1).initial =
        some (word.toFinset, source.ledger word) := source.replay word unique

end ExactHistory.Contextual

/-- info: 'ExactHistory.Contextual.Source.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Source.replay

/-- info: 'ExactHistory.Contextual.Source.ledger_eq_iff_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Source.ledger_eq_iff_heads

/-- info: 'ExactHistory.Contextual.Source.record_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Source.record_replay

/-- info: 'ExactHistory.Contextual.Source.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Source.comparison

/-- info: 'ExactHistory.Contextual.Source.check_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Source.check_encoded

/-- info: 'ExactHistory.Contextual.Source.initial_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Source.initial_fact

/-- info: 'ExactHistory.Contextual.Source.boundary_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Source.boundary_fact

/-- info: 'ExactHistory.Contextual.accepted_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.accepted_source

/--
error: Type mismatch
  record
has type
  source.Record done
but is expected to have type
  other.Record done
-/
#guard_msgs in
open Aeneas.Std exact_history physical ExactHistory.Contextual in
example {tables : Tables} {valid : ExactHistory.Physical.Valid tables}
    (source other : Source tables valid) {done : Finset (Fin (ExactHistory.Physical.space tables).events.val)}
    (record : source.Record done) : other.Record done := record

/--
error: Type mismatch
  record
has type
  source.Record done
but is expected to have type
  source.Record other
-/
#guard_msgs in
open Aeneas.Std exact_history physical ExactHistory.Contextual in
example {tables : Tables} {valid : ExactHistory.Physical.Valid tables}
    (source : Source tables valid) (done other : Finset (Fin (ExactHistory.Physical.space tables).events.val))
    (record : source.Record done) : source.Record other := record
