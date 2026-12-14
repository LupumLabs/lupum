import MinervaOrder.OccurrenceHistory
import MinervaOrder.SpineHistoryPassage

/-!
# Passage of selected occurrence histories

The receiver context is a family indexed only by the supplied observation.
The archived sender remains a full history, even when different senders
produce the same observation. Receiver histories retain their context index.
-/

namespace MinervaOrder.OccurrenceHistory.Passage

open Spine

variable {ι κ O : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  {h : ι → ℕ} {k : O → κ → ℕ}

abbrev State (C : Context h) (K : ∀ o, Context (k o)) (observe : History C → O) :=
  HistoryPassage.State (History.transition C) observe (fun o => History (K o))

def system (C : Context h) (K : ∀ o, Context (k o)) (observe : History C → O) :=
  HistoryPassage.system (History.transition C) (fun o => History.transition (K o))
    observe (fun o => History.start (K o))

variable {C : Context h} {K : ∀ o, Context (k o)} {observe : History C → O}

def upstream (q : History C) : State C K observe := HistoryPassage.upstream q

def record (s : History C) (ht : (History.transition C).Terminal s)
    (r : History (K (observe s))) : State C K observe := HistoryPassage.downstream s ht r

theorem reach_record_iff (q s : History C) (ht : (History.transition C).Terminal s)
    (r : History (K (observe s))) :
    (system C K observe).Reach (upstream q) (record s ht r) ↔ (History.transition C).Reach q s := by
  exact (HistoryPassage.reach_downstream_iff (T := History.transition C)
    (U := fun o => History.transition (K o)) (observe := observe)
    (receive := fun o => History.start (K o)) q s ht r).trans
      ⟨And.left, fun hq => ⟨hq, r.start_reach⟩⟩

theorem record_reachable (s : History C) (ht : (History.transition C).Terminal s)
    (r : History (K (observe s))) :
    (system C K observe).Reach (upstream (History.start C)) (record s ht r) :=
  (reach_record_iff _ _ _ _).mpr s.start_reach

theorem record_terminal_iff (s : History C) (ht : (History.transition C).Terminal s)
    (r : History (K (observe s))) :
    (system C K observe).Terminal (record s ht r) ↔
      (History.transition (K (observe s))).Terminal r :=
  HistoryPassage.downstream_terminal_iff _ _ _

/-- Equality composes exactly on the retained sender and its indexed receiver. -/
theorem record_eq_iff (s t : History C)
    (hs : (History.transition C).Terminal s) (ht : (History.transition C).Terminal t)
    (r : History (K (observe s))) (u : History (K (observe t))) :
    record s hs r = record t ht u ↔
      (⟨s, r⟩ : Σ s, History (K (observe s))) = ⟨t, u⟩ :=
  HistoryPassage.downstream_eq_iff _ _ _ _ _ _

theorem sender_preserved (s : History C) (ht : (History.transition C).Terminal s)
    (r : History (K (observe s))) {q : State C K observe}
    (hr : (system C K observe).Reach (record s ht r) q) :
    HistoryPassage.archive q = some s :=
  HistoryPassage.archive_persistent rfl hr

end MinervaOrder.OccurrenceHistory.Passage

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.reach_record_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.reach_record_iff

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.record_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.record_reachable

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.record_terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.record_terminal_iff

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.record_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.record_eq_iff

/-- info: 'MinervaOrder.OccurrenceHistory.Passage.sender_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Passage.sender_preserved
