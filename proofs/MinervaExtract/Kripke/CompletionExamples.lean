import Kripke.Completion

/-!
# Row boundaries and state identity

Disabled slots leave rows open. Steps after the first end marker are absent
from the enumerated relation, even when the callback supplies them.
-/

namespace Kripke.CompletionExamples

open Aeneas Aeneas.Std Result minerva
open MinervaOrder.Intuitionistic
open MinervaOrder.Spine (LTS)

private def callback : kripke.Model Unit Bool Unit Unit where
  corecmpEqInst.partialEqInst.eq _ _ := ok false
  initial _ _ := ok (.Ok none)
  successor _ _ i := ok (.Ok (if i.val = 0 then .Disabled
    else if i.val = 1 then .End else .Step () true))

private def nodes : List (kripke.search.Node Bool Unit) :=
  [⟨false, none⟩, ⟨false, none⟩, ⟨true, none⟩]

theorem false_negative_equality_sound : EqSound callback := by
  intro a b h
  cases h

theorem duplicate_records_share_world : knownAt nodes ⟨0, by decide⟩ =
    knownAt nodes ⟨1, by decide⟩ :=
  (knownAt_eq_iff nodes _ _).mpr rfl

theorem distinct_states_remain_distinct : knownAt nodes ⟨0, by decide⟩ ≠
    knownAt nodes ⟨2, by decide⟩ := by
  intro h
  have := (knownAt_eq_iff nodes _ _).mp h
  cases this

private def pending : ReadRows callback () nodes where
  next _ := 0#usize
  read _ := ⟨fun j hj => by simp at hj, fun j hj => by simp at hj⟩

theorem disabled_is_not_closed (s : Known nodes) : ¬pending.closed s := by
  simp [ReadRows.closed, pending, Slot, callback]

private def exhausted : ReadRows callback () nodes where
  next _ := 1#usize
  read _ := by
    constructor
    · intro j hj
      have hj0 : j.val = 0 := by simp at hj; omega
      exact ⟨.Disabled, by simp [Slot, callback, hj0], by simp⟩
    · intro j hj a t slot
      have hj0 : j.val = 0 := by simp at hj; omega
      simp [Slot, callback, hj0] at slot

theorem end_closes_row (s : Known nodes) : exhausted.closed s := by
  simp [ReadRows.closed, exhausted, Slot, callback]

theorem callback_step_after_end : Slot callback () false 2#usize (.Step () true) := by
  simp [Slot, callback]

theorem no_enumerated_steps (s t : Bool) : ¬(enumerated callback ()).step s () t := by
  rintro ⟨i, slot, prefixOpen⟩
  have beforeEnd := step_lt_end callback () slot prefixOpen
    (show Slot callback () s 1#usize .End by simp [Slot, callback])
  have hi0 : i.val = 0 := by simp at beforeEnd; omega
  simp [Slot, callback, hi0] at slot

private def emptySystem : LTS Bool Unit := ⟨fun _ _ _ => False⟩

private theorem presents_empty : Presents callback () emptySystem :=
  fun s _ t => ⟨fun h => no_enumerated_steps s t h, False.elim⟩

private def omittedFuture : LTS Bool Unit := ⟨fun s _ t => s = false ∧ t = true⟩

theorem omitted_future_rejects_presentation : ¬Presents callback () omittedFuture := by
  intro presents
  exact no_enumerated_steps false true ((presents false () true).mpr ⟨rfl, rfl⟩)

theorem exhausted_forcing (N : Model (SpineFrame.World emptySystem) Unit)
    (w : Known nodes) (φ : Formula Unit) :
    (exhausted.exploration emptySystem presents_empty N).model.Forces ⟨w⟩ φ ↔
      N.Forces ⟨w.val⟩ φ :=
  exhausted.forces_iff_of_closed_cone emptySystem presents_empty N
    (fun v _ => end_closes_row v) φ

theorem pending_identity_forced (N : Model (SpineFrame.World emptySystem) Unit)
    (w : Known nodes) (φ : Formula Unit) : N.Forces ⟨w.val⟩ (.imp φ φ) :=
  pending.evidence_sound emptySystem presents_empty N
    (.deduction (Derives.identity ∅ φ) (fun _ h => False.elim h))

private def cyclicCallback : kripke.Model Unit Bool Unit Unit where
  corecmpEqInst := callback.corecmpEqInst
  initial := callback.initial
  successor _ s i := ok (.Ok (if i.val = 0 then .Step () (!s) else .End))

private def cyclicRows : ReadRows cyclicCallback () nodes where
  next _ := 1#usize
  read s := by
    constructor
    · intro j hj
      have hj0 : j.val = 0 := by simp at hj; omega
      exact ⟨.Step () (!s.val), by simp [Slot, cyclicCallback, hj0], by simp⟩
    · intro j hj a t slot
      have hj0 : j.val = 0 := by simp at hj; omega
      have ht : (!s.val) = t := by simpa [Slot, cyclicCallback, hj0] using slot
      rw [← ht]
      cases s.val with
      | false => exact ⟨2, by decide, rfl⟩
      | true => exact ⟨0, by decide, rfl⟩

private def cycleSystem : LTS Bool Unit := ⟨fun s _ t => (!s) = t⟩

private theorem presents_cycle : Presents cyclicCallback () cycleSystem := by
  intro s a t
  constructor
  · rintro ⟨i, slot, prefixOpen⟩
    have beforeEnd := step_lt_end cyclicCallback () slot prefixOpen
      (show Slot cyclicCallback () s 1#usize .End by simp [Slot, cyclicCallback])
    have hi0 : i.val = 0 := by simp at beforeEnd; omega
    simpa [Slot, cyclicCallback, hi0, cycleSystem] using slot
  · intro step
    refine ⟨0#usize, ?_, fun j hj => by simp at hj⟩
    cases a
    simpa [Slot, cyclicCallback, cycleSystem] using step

theorem closed_cycle_forcing (N : Model (SpineFrame.World cycleSystem) Unit)
    (w : Known nodes) (φ : Formula Unit) :
    (cyclicRows.exploration cycleSystem presents_cycle N).model.Forces ⟨w⟩ φ ↔
      N.Forces ⟨w.val⟩ φ :=
  cyclicRows.forces_iff_of_closed_cone cycleSystem presents_cycle N
    (fun v _ => by simp [ReadRows.exploration, ReadRows.closed, cyclicRows, Slot, cyclicCallback]) φ

private def rootedCallback : kripke.Model Unit Bool Unit Unit where
  corecmpEqInst := callback.corecmpEqInst
  initial _ i := ok (.Ok (if i.val = 0 then some false else none))
  successor _ s i := ok (.Ok (if s = false ∧ i.val = 0 then .Step () true else .End))

private def rootedNodes : List (kripke.search.Node Bool Unit) :=
  [⟨false, none⟩, ⟨true, some (0#usize, ())⟩]

private def rootedRows : ReadRows rootedCallback () rootedNodes where
  next s := if s.val then 0#usize else 1#usize
  read s := by
    cases s.val with
    | false =>
      change RowStored rootedCallback () rootedNodes false 1#usize
      constructor
      · intro j hj
        have hj0 : j.val = 0 := by simp at hj; omega
        exact ⟨.Step () true, by simp [Slot, rootedCallback, hj0], by simp⟩
      · intro j hj a t slot
        have hj0 : j.val = 0 := by simp at hj; omega
        have ht : true = t := by simpa [Slot, rootedCallback, hj0] using slot
        rw [← ht]
        exact ⟨1, by decide, rfl⟩
    | true => simp [RowStored, Open]

private theorem rooted_rows_closed (s : Known rootedNodes) : rootedRows.closed s := by
  cases hs : s.val <;> simp [ReadRows.closed, rootedRows, Slot, rootedCallback, hs]

theorem rooted_table : ClosedTable rootedCallback () rootedNodes where
  roots s root := by
    obtain ⟨i, hi, slot⟩ := root_lt_none rootedCallback () root
      (show rootedCallback.initial () 1#usize = ok (.Ok none) by simp [rootedCallback])
    have hi0 : i.val = 0 := by simp at hi; omega
    have hs : false = s := by simpa [rootedCallback, hi0] using slot
    rw [← hs]
    exact ⟨0, by decide, rfl⟩
  rows k hk :=
    ⟨rootedRows.next (knownAt rootedNodes ⟨k, hk⟩),
      rooted_rows_closed (knownAt rootedNodes ⟨k, hk⟩),
      rootedRows.read (knownAt rootedNodes ⟨k, hk⟩)⟩

theorem rooted_initial_is_stored : Root rootedCallback () false ∧ Stored rootedNodes false := by
  have root : Root rootedCallback () false :=
    ⟨0#usize, by simp [rootedCallback], fun j hj => by simp at hj⟩
  exact ⟨root, rooted_table.roots false root⟩

theorem rooted_table_forcing
    (N : Model (SpineFrame.World (enumerated rootedCallback ())) Unit)
    (w : Known rootedNodes) (φ : Formula Unit) :
    ((ReadRows.ofClosedTable rooted_table).exploration (enumerated rootedCallback ())
      (fun _ _ _ => Iff.rfl) N).model.Forces ⟨w⟩ φ ↔ N.Forces ⟨w.val⟩ φ :=
  (ReadRows.ofClosedTable rooted_table).forces_iff_of_closed_cone _ _ N
    (ReadRows.ofClosedTable_cone rooted_table _ _ N w) φ

end Kripke.CompletionExamples

/-- info: 'Kripke.CompletionExamples.false_negative_equality_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.false_negative_equality_sound

/-- info: 'Kripke.CompletionExamples.duplicate_records_share_world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.duplicate_records_share_world

/-- info: 'Kripke.CompletionExamples.distinct_states_remain_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.distinct_states_remain_distinct

/-- info: 'Kripke.CompletionExamples.disabled_is_not_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.disabled_is_not_closed

/-- info: 'Kripke.CompletionExamples.end_closes_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.end_closes_row

/-- info: 'Kripke.CompletionExamples.callback_step_after_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.callback_step_after_end

/-- info: 'Kripke.CompletionExamples.no_enumerated_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.no_enumerated_steps

/-- info: 'Kripke.CompletionExamples.omitted_future_rejects_presentation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.omitted_future_rejects_presentation

/-- info: 'Kripke.CompletionExamples.exhausted_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.exhausted_forcing

/-- info: 'Kripke.CompletionExamples.pending_identity_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.pending_identity_forced

/-- info: 'Kripke.CompletionExamples.closed_cycle_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.closed_cycle_forcing

/-- info: 'Kripke.CompletionExamples.rooted_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.rooted_table

/-- info: 'Kripke.CompletionExamples.rooted_initial_is_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.rooted_initial_is_stored

/-- info: 'Kripke.CompletionExamples.rooted_table_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.CompletionExamples.rooted_table_forcing
