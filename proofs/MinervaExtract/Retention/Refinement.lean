import Retention.Funs
import MinervaOrder.OccurrenceRetention

/-!
# Generated retained-diagnostic refinement

The source is the proof-local Rust kernel. Effect inputs below come from the
semantic availability sets; no production effect producer is inferred.
-/

namespace Retention

open Aeneas.Std Result
open MinervaOrder.OccurrenceHistory
open MinervaOrder.OccurrenceHistory.Retention

def encodeOffers : Offers → retention.Offers
  | .absent => .Absent
  | .single seed => .Single seed
  | .multiple seed => .Multiple seed

def decodeOffers : retention.Offers → Offers
  | .Absent => .absent
  | .Single seed => .single seed
  | .Multiple seed => .multiple seed

def encode (d : Diagnostic) : retention.Diagnostic := ⟨encodeOffers d.offers, d.lost⟩

def decode (d : retention.Diagnostic) : Diagnostic := ⟨decodeOffers d.offers, d.lost⟩

theorem decode_encode (d : Diagnostic) : decode (encode d) = d := by
  rcases d with ⟨offers, lost⟩
  cases offers <;> rfl

theorem encode_decode (d : retention.Diagnostic) : encode (decode d) = d := by
  rcases d with ⟨offers, lost⟩
  cases offers <;> rfl

theorem observe (d : Diagnostic) (effect : retention.Effect) :
    retention.Diagnostic.observe (encode d) effect = ok (encode (match effect with
      | .Unchanged => d
      | .Offered => ⟨d.offers.record, d.lost⟩
      | .Lost => ⟨d.offers, true⟩)) := by
  rcases d with ⟨offers, lost⟩
  cases effect <;> cases offers <;> rfl

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {h : ι → ℕ} {C : Context h}

def effect (s : State C) (e : Increment C) (t : State C) (u : Increment C) :
    retention.Effect :=
  if u ∈ available C t \ available C s then .Offered
  else if u ∈ (available C s \ available C t).erase e then .Lost
  else .Unchanged

theorem between (s : State C) (e : Increment C) (t : State C) (u : Increment C) :
    retention.Effect.between (decide (u ∈ available C s)) (decide (u ∈ available C t))
      (decide (u = e)) = ok (effect s e t u) := by
  by_cases hs : u ∈ available C s <;> by_cases ht : u ∈ available C t <;>
    by_cases he : u = e <;> simp_all [retention.Effect.between, effect]

/-- The generated calls receive the complete semantic boundary observation. -/
def observeUpdate (d : retention.Diagnostic) (s : State C) (e : Increment C)
    (t : State C) (u : Increment C) : Result retention.Diagnostic := do
  let effect ← retention.Effect.between (decide (u ∈ available C s))
    (decide (u ∈ available C t)) (decide (u = e))
  d.observe effect

theorem observe_update (retained : Finset (Increment C)) (q : Summary retained)
    (s : State C) (e : Increment C) (t : State C) (u : {u // u ∈ retained}) :
    observeUpdate (encode (q u)) s e t u.1 =
      ok (encode (updateSummary retained q s e t u)) := by
  simp only [observeUpdate, between, bind_tc_ok, observe]
  by_cases hs : u.1 ∈ available C s <;> by_cases ht : u.1 ∈ available C t <;>
    by_cases he : u.1 = e <;> simp_all [effect, updateSummary]

theorem initial (u : Increment C) :
    retention.Diagnostic.initial (decide (u ∈ available C (seed C))) =
      ok (encode (diagnostic (initialLedger C) u)) := by
  rw [diagnostic_initial]
  by_cases hu : u ∈ available C (seed C) <;>
    simp [retention.Diagnostic.initial, encode, encodeOffers, hu]

/-- Reachable strict steps supply the offer freshness needed by distinct counting. -/
theorem history_step (retained : Finset (Increment C)) (q : History C)
    {e : Increment C} {t : State C} (hs : (MinervaOrder.OccurrenceHistory.system C).step q.state e t)
    (u : {u // u ∈ retained}) :
    observeUpdate (encode (summarize retained q.ledger u)) q.state e t u.1 =
      ok (encode (summarize retained (update C q.ledger q.state e t) u)) := by
  rw [summarize_update retained q hs]
  exact observe_update retained _ _ _ _ _

/-- info: 'Retention.decode_encode' does not depend on any axioms -/
#guard_msgs in
#print axioms Retention.decode_encode

/-- info: 'Retention.encode_decode' does not depend on any axioms -/
#guard_msgs in
#print axioms Retention.encode_decode

/-- info: 'Retention.observe' does not depend on any axioms -/
#guard_msgs in
#print axioms Retention.observe

/-- info: 'Retention.between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Retention.between

/-- info: 'Retention.observe_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Retention.observe_update

/-- info: 'Retention.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Retention.initial

/-- info: 'Retention.history_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Retention.history_step

end Retention
