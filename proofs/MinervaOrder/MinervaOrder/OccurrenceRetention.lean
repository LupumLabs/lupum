import MinervaOrder.OccurrenceHistory
import MinervaOrder.SpineReplacement
import Mathlib.Tactic.DeriveFintype

/-!
# Retained opportunity diagnostics

The observer retains capped distinct-offer evidence and loss for a fixed set
of invocation-scoped opportunities. Actual steps introduce fresh boundaries;
the incremental monitor never counts replayed notifications as new facts.
-/

namespace MinervaOrder.OccurrenceHistory.Retention

open Spine

inductive Offers
  | absent
  | single (seeded : Bool)
  | multiple (seeded : Bool)
  deriving DecidableEq, Repr, Fintype

namespace Offers

def ofCount : ℕ → Bool → Offers
  | 0, _ => .absent
  | 1, seed => .single seed
  | _ + 2, seed => .multiple seed

def record : Offers → Offers
  | .absent => .single false
  | .single seed => .multiple seed
  | .multiple seed => .multiple seed

def count : Offers → ℕ
  | .absent => 0
  | .single _ => 1
  | .multiple _ => 2

def seeded : Offers → Bool
  | .absent => false
  | .single seed | .multiple seed => seed

theorem count_ofCount (n : ℕ) (seed : Bool) :
    (ofCount n seed).count = min n 2 := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> simp [ofCount, count]

theorem record_ofCount (n : ℕ) (seed : Bool) (h : n = 0 → seed = false) :
    (ofCount n seed).record = ofCount (n + 1) seed := by
  cases n with
  | zero => simp [ofCount, record, h rfl]
  | succ n => cases n <;> rfl

theorem seeded_has_offer (o : Offers) (h : o.seeded = true) : 0 < o.count := by
  cases o <;> simp_all [seeded, count]

end Offers

structure Diagnostic where
  offers : Offers
  lost : Bool
  deriving DecidableEq, Repr, Fintype

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {h : ι → ℕ} {C : Context h}

def offerBoundaries (L : Ledger C) (u : Increment C) : Finset (Option (Increment C)) :=
  Finset.univ.filter fun b => .offer u b ∈ L

def lossBoundaries (L : Ledger C) (u : Increment C) : Finset (Increment C) :=
  Finset.univ.filter fun b => .lost u b ∈ L

def diagnostic (L : Ledger C) (u : Increment C) : Diagnostic :=
  ⟨Offers.ofCount (offerBoundaries L u).card (decide (.offer u none ∈ L)),
    decide ((lossBoundaries L u).Nonempty)⟩

theorem diagnostic_count (L : Ledger C) (u : Increment C) :
    (diagnostic L u).offers.count = min (offerBoundaries L u).card 2 :=
  Offers.count_ofCount _ _

theorem diagnostic_seeded (L : Ledger C) (u : Increment C) :
    (diagnostic L u).offers.seeded = decide (.offer u none ∈ L) := by
  have empty : (offerBoundaries L u).card = 0 → .offer u none ∉ L := by
    intro hc hb
    have hm : none ∈ offerBoundaries L u := by simp [offerBoundaries, hb]
    rw [Finset.card_eq_zero.mp hc] at hm
    simp at hm
  dsimp [diagnostic]
  cases hc : (offerBoundaries L u).card with
  | zero => simp [Offers.ofCount, Offers.seeded, empty hc]
  | succ n => cases n <;> rfl

theorem diagnostic_initial (u : Increment C) :
    diagnostic (initialLedger C) u =
      if u ∈ available C (seed C) then ⟨.single true, false⟩ else ⟨.absent, false⟩ := by
  have offers : offerBoundaries (initialLedger C) u =
      if u ∈ available C (seed C) then {none} else ∅ := by
    ext b
    cases b <;> simp [offerBoundaries, initialLedger] <;> split <;> simp_all
  have losses : lossBoundaries (initialLedger C) u = ∅ := by
    ext b
    simp [lossBoundaries, initialLedger]
  simp only [diagnostic, offers, losses]
  split <;> simp_all [initialLedger, Offers.ofCount]

abbrev Summary (retained : Finset (Increment C)) := {u // u ∈ retained} → Diagnostic

omit [Fintype ι] in
theorem summary_card (retained : Finset (Increment C)) :
    Fintype.card (Summary retained) = 10 ^ retained.card := by
  have hd : Fintype.card Diagnostic = 10 := by decide
  simp [Summary, hd]

def summarize (retained : Finset (Increment C)) (L : Ledger C) : Summary retained :=
  fun u => diagnostic L u.1

def updateSummary (retained : Finset (Increment C)) (q : Summary retained)
    (s : State C) (e : Increment C) (t : State C) : Summary retained := fun u =>
  ⟨if u.1 ∈ available C t \ available C s then (q u).offers.record else (q u).offers,
    (q u).lost || decide (u.1 ∈ (available C s \ available C t).erase e)⟩

theorem offerBoundaries_update (L : Ledger C) (s t : State C) (e u : Increment C) :
    offerBoundaries (update C L s e t) u =
      if u ∈ available C t \ available C s then insert (some e) (offerBoundaries L u)
      else offerBoundaries L u := by
  split_ifs with hu <;> ext b <;>
    simp [offerBoundaries, update, delta, eq_comm] <;>
    simp only [Finset.mem_sdiff] at hu <;> tauto

theorem lossBoundaries_update (L : Ledger C) (s t : State C) (e u : Increment C) :
    lossBoundaries (update C L s e t) u =
      if u ∈ (available C s \ available C t).erase e then insert e (lossBoundaries L u)
      else lossBoundaries L u := by
  split_ifs with hu <;> ext b <;>
    simp [lossBoundaries, update, delta, eq_comm] <;>
    simp only [Finset.mem_erase, Finset.mem_sdiff, ne_eq, eq_comm] at hu <;> tauto

theorem seed_offer_update (L : Ledger C) (s t : State C) (e u : Increment C) :
    .offer u none ∈ update C L s e t ↔ .offer u none ∈ L := by
  simp [update, delta]

private theorem boundary_committed {q : State C × Ledger C}
    (hq : (observed C).Reach (initial C) q) :
    ∀ u b, .offer u (some b) ∈ q.2 → b ∈ committed C q.1 := by
  have propagate {p q : State C × Ledger C} {w : List (Increment C)}
      (hw : (observed C).Path w p q)
      (start : ∀ u b, .offer u (some b) ∈ p.2 → b ∈ committed C p.1) :
      ∀ u b, .offer u (some b) ∈ q.2 → b ∈ committed C q.1 := by
    induction hw with
    | nil => exact start
    | @cons e p r q w hs hp ih =>
      apply ih
      intro u b hb
      have hb' : some b ∈ offerBoundaries (update C p.2 p.1 e r.1) u := by
        simpa [offerBoundaries, ← hs.2] using hb
      rw [offerBoundaries_update] at hb'
      split at hb'
      · rcases Finset.mem_insert.mp hb' with hb' | hb'
        · cases Option.some.inj hb'
          exact (commitment_fresh hs.1).2
        · exact committed_mono (step_mono hs.1) (start u b (by simpa [offerBoundaries] using hb'))
      · exact committed_mono (step_mono hs.1) (start u b (by simpa [offerBoundaries] using hb'))
  obtain ⟨w, hw⟩ := (LTS.reach_iff_path _).mp hq
  exact propagate hw (by intro u b hb; simp [initial, initialLedger] at hb)

theorem offer_fresh (q : History C) {e : Increment C} {t : State C}
    (hs : (system C).step q.state e t) (u : Increment C) :
    some e ∉ offerBoundaries q.ledger u := by
  intro he
  have hb := boundary_committed q.2 u e (by simpa [offerBoundaries, History.ledger] using he)
  exact (commitment_fresh hs).1 hb

theorem diagnostic_update (L : Ledger C) (s t : State C) (e u : Increment C)
    (fresh : some e ∉ offerBoundaries L u) :
    diagnostic (update C L s e t) u =
      ⟨if u ∈ available C t \ available C s then (diagnostic L u).offers.record
        else (diagnostic L u).offers,
        (diagnostic L u).lost || decide (u ∈ (available C s \ available C t).erase e)⟩ := by
  have no_seed : (offerBoundaries L u).card = 0 → decide (.offer u none ∈ L) = false := by
    intro hc
    have hn : .offer u none ∉ L := by
      intro hb
      have hm : none ∈ offerBoundaries L u := by simp [offerBoundaries, hb]
      rw [Finset.card_eq_zero.mp hc] at hm
      simp at hm
    simp [hn]
  apply congrArg₂ Diagnostic.mk
  · dsimp [diagnostic]
    simp only [offerBoundaries_update, seed_offer_update]
    split <;> simp only [Finset.card_insert_of_notMem fresh]
    exact (Offers.record_ofCount _ _ no_seed).symm
  · dsimp [diagnostic]
    rw [lossBoundaries_update]
    split <;> simp_all

theorem summarize_update (retained : Finset (Increment C)) (q : History C)
    {e : Increment C} {t : State C} (hs : (system C).step q.state e t) :
    summarize retained (update C q.ledger q.state e t) =
      updateSummary retained (summarize retained q.ledger) q.state e t := by
  funext u
  exact diagnostic_update _ _ _ _ _ (offer_fresh q hs u.1)

theorem summarize_insert_existing (retained : Finset (Increment C)) (L : Ledger C)
    (f : Fact C) (hf : f ∈ L) : summarize retained (insert f L) = summarize retained L := by
  rw [Finset.insert_eq_of_mem hf]

theorem consumed_loss_unchanged (retained : Finset (Increment C)) (q : Summary retained)
    (s t : State C) (e : {u // u ∈ retained}) :
    (updateSummary retained q s e.1 t e).lost = (q e).lost := by
  simp [updateSummary]

def project (retained : Finset (Increment C)) (q : History C) : State C × Summary retained :=
  (q.state, summarize retained q.ledger)

def system (retained : Finset (Increment C)) : LTS (State C × Summary retained) (Increment C) :=
  (OccurrenceHistory.system C).withMonitor (updateSummary retained)

def initial (retained : Finset (Increment C)) : State C × Summary retained :=
  project retained (History.start C)

theorem bisimulation (retained : Finset (Increment C)) :
    Bisimulation (History.transition C) (system retained) (fun p q => project retained p = q) := by
  constructor
  · rintro p _ rfl e r hs
    refine ⟨project retained r, ⟨hs.1, ?_⟩, rfl⟩
    change summarize retained r.ledger =
      updateSummary retained (summarize retained p.ledger) p.state e r.state
    have hl : r.ledger = update C p.ledger p.state e r.state := hs.2
    rw [hl]
    exact summarize_update retained p hs.1
  · rintro _ p rfl e t hs
    refine ⟨p.extend e t.1 hs.1, ⟨hs.1, rfl⟩, ?_⟩
    change project retained (p.extend e t.1 hs.1) = t
    apply Prod.ext
    · rfl
    change summarize retained (update C p.ledger p.state e t.1) = t.2
    rw [summarize_update retained p hs.1]
    exact hs.2.symm

def observation (retained : Finset (Increment C)) {O : Type*}
    (result : State C × Summary retained → O) :
    Observation (History C) (State C × Summary retained) O :=
  ⟨project retained, fun q => result (project retained q)⟩

theorem replacement (retained : Finset (Increment C)) {O : Type*}
    (result : State C × Summary retained → O) :
    StrongReplacement (History.transition C) (system retained)
      (observation retained result) ⟨id, result⟩ (fun p q => project retained p = q) :=
  ⟨bisimulation retained, fun _ _ h => h, fun _ _ h _ => congrArg result h⟩

theorem outcomes_eq (retained : Finset (Increment C)) {O : Type*}
    (result : State C × Summary retained → O) (q : History C) :
    (History.transition C).outcomes (fun p => result (project retained p)) q =
      (system retained).outcomes result (project retained q) :=
  (replacement retained result).outcomes_eq rfl

theorem terminal_iff (retained : Finset (Increment C)) (q : History C) :
    (History.transition C).Terminal q ↔ (system retained).Terminal (project retained q) :=
  (bisimulation retained).terminal_iff rfl

theorem continuation_lift (retained : Finset (Increment C)) (q : History C)
    {w : List (Increment C)} {t : State C × Summary retained}
    (hw : (system retained).Path w (project retained q) t) :
    ∃ r : History C, (History.transition C).Path w q r ∧ project retained r = t :=
  (bisimulation retained).2.path rfl hw

theorem reachable_project (retained : Finset (Increment C)) (q : History C) :
    (system retained).Reach (initial retained) (project retained q) := by
  obtain ⟨r, hr, heq⟩ := (bisimulation retained).1.reach
    (show project retained (History.start C) = initial retained from rfl) q.start_reach
  exact heq ▸ hr

end MinervaOrder.OccurrenceHistory.Retention

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Offers.count_ofCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Offers.count_ofCount

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Offers.record_ofCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Offers.record_ofCount

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Offers.seeded_has_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Offers.seeded_has_offer

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.diagnostic_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.diagnostic_count

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.diagnostic_seeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.diagnostic_seeded

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.diagnostic_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.diagnostic_initial

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.summary_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.summary_card

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.offerBoundaries_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.offerBoundaries_update

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.lossBoundaries_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.lossBoundaries_update

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.seed_offer_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.seed_offer_update

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.offer_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.offer_fresh

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.diagnostic_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.diagnostic_update

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.summarize_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.summarize_update

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.summarize_insert_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.summarize_insert_existing

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.consumed_loss_unchanged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.consumed_loss_unchanged

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.bisimulation

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.replacement

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.outcomes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.outcomes_eq

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.terminal_iff

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.continuation_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.continuation_lift

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.reachable_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.reachable_project
