import Minerva.Transition.PairedRowSpend
import Std.Data.HashMap.Lemmas

set_option autoImplicit false

/-!
# Finite tables and bounded prefix spends for priced rows

The table enumerates the actual priced rows at each concrete state and
command. A prefix keeps its attained largest spend at each reachable state.
An action must fit the cap on every row from these peaks before advancing
any public reply. The next peaks retain the association between the
predecessor's spend and the exact successor of its row.
-/

namespace Minerva.Transition.PairedRowBudget

open Minerva.Transition.TypedExitTesting
open Minerva.Transition.PairedRowSpend

universe i
variable {I : Interface.{i}} {v : I.View} {b d : Nat} {p : Pricing I}

abbrev Outcome (a : I.Command v) :=
  (Σ r : I.Response a, I.State (I.next r)) ⊕ I.Terminal

/-- Executable enumerations and their exact interpretation in the priced interface. -/
structure Table {I : Interface.{i}} (p : Pricing I) where
  views : List I.View
  states : (v : I.View) → List (I.State v)
  commands : (v : I.View) → List (I.Command v)
  responses : {v : I.View} → (a : I.Command v) → List (I.Response a)
  allViews : ∀ v, v ∈ views
  allStates : ∀ {v} (s : I.State v), s ∈ states v
  allCommands : ∀ {v} (a : I.Command v), a ∈ commands v
  allResponses : ∀ {v} {a : I.Command v} (r : I.Response a), r ∈ responses a
  rows : {v : I.View} → I.State v → (a : I.Command v) → List (Outcome a × Nat)
  exactRow : ∀ {v} (s : I.State v) (a : I.Command v) (o : Outcome a) (inc : Nat),
    (o, inc) ∈ rows s a ↔ p.priced s a o inc

/-- A present peak is a spend within the cap. An absent peak denotes an unreachable state. -/
abbrev Peaks (I : Interface.{i}) (b : Nat) (v : I.View) := I.State v → Option (Fin (b + 1))

namespace Peaks

def history (peaks : Peaks I b v) : History I v :=
  fun s k => (peaks s).map Fin.val = some k

theorem history_le (peaks : Peaks I b v) {s : I.State v} {k : Nat}
    (reached : peaks.history s k) : k ≤ b := by
  obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.1 reached
  exact Nat.le_of_lt_succ j.isLt

def initial (b : Nat) (U : Finset (I.State v)) [DecidableEq (I.State v)] : Peaks I b v :=
  fun s => if s ∈ U then some ⟨0, Nat.zero_lt_succ _⟩ else none

theorem history_initial (b : Nat) (U : Finset (I.State v)) [DecidableEq (I.State v)] :
    (initial b U).history = PairedRowSpend.initial (fun s => s ∈ U) := by
  funext s k
  by_cases hs : s ∈ U <;> simp [history, initial, PairedRowSpend.initial, hs, eq_comm]

end Peaks

/-- Check every priced alternative from each reached state before choosing a reply. -/
def affordable (T : Table p) (peaks : Peaks I b v) (a : I.Command v) : Bool :=
  (T.states v).all fun s =>
    (peaks s).all fun past => (T.rows s a).all fun (_, inc) => decide (past.val + inc ≤ b)

theorem affordable_iff (T : Table p) (peaks : Peaks I b v) (a : I.Command v) :
    affordable T peaks a = true ↔
      ∀ s past, peaks.history s past → ∀ o inc, p.priced s a o inc → past + inc ≤ b := by
  simp only [affordable, List.all_eq_true, Option.all_eq_true]
  constructor
  · intro check s past reached o inc row
    obtain ⟨j, present, rfl⟩ := Option.map_eq_some_iff.1 reached
    exact of_decide_eq_true (check s (T.allStates s) j present (o, inc) ((T.exactRow ..).2 row))
  · rintro bounds s _ j present ⟨o, inc⟩ row
    exact decide_eq_true (bounds s j.val (Option.map_eq_some_iff.2 ⟨j, present, rfl⟩)
      o inc ((T.exactRow ..).1 row))

theorem affordable_of_safe (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    (branch : (r : I.Response a) → Client I d (I.next r))
    (safe : Safe p (.act a branch) peaks.history b) : affordable T peaks a = true := by
  apply (affordable_iff ..).2
  intro s past reached o inc row
  cases o with
  | inl rt =>
      obtain ⟨r, t⟩ := rt
      exact continuing_spend_le p safe reached row
  | inr reason => exact ((safe_act_iff ..).1 safe).1 s past reached reason inc row

theorem terminalsWithin_of_affordable (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    (ok : affordable T peaks a = true) : TerminalsWithin p peaks.history a b :=
  fun s past reached reason inc row => (affordable_iff ..).1 ok s past reached (.inr reason) inc row

/-- Extract the typed target at the requested reply. -/
def reachedState {a : I.Command v} (r : I.Response a)
    [DecidableEq (I.Response a)] : Outcome a → Option (I.State (I.next r))
  | .inl rt => if h : rt.1 = r then some (h ▸ rt.2) else none
  | .inr _ => none

theorem reachedState_eq_some {a : I.Command v} (r : I.Response a)
    [DecidableEq (I.Response a)] (o : Outcome a) (t : I.State (I.next r)) :
    reachedState r o = some t ↔ o = .inl ⟨r, t⟩ := by
  constructor
  · cases o with
    | inl rt =>
      obtain ⟨r', t'⟩ := rt
      intro hit
      by_cases hr : r' = r
      · subst r'
        have equal : t' = t := by simpa [reachedState] using hit
        subst t'
        rfl
      · simp [reachedState, hr] at hit
    | inr reason => simp [reachedState]
  · rintro rfl
    simp [reachedState]

-- Read a source peak once, pairing it with each actual continuing row of this reply.
private def incomingTotals (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    (r : I.Response a) [DecidableEq (I.Response a)] : List (I.State (I.next r) × Nat) :=
  (T.states v).flatMap fun s =>
    (peaks s).toList.flatMap fun past =>
      (T.rows s a).filterMap fun (o, inc) =>
        (reachedState r o).map fun t => (t, past.val + inc)

private theorem mem_incomingTotals_iff (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    (r : I.Response a) [DecidableEq (I.Response a)] (t : I.State (I.next r)) (k : Nat) :
    (t, k) ∈ incomingTotals T peaks a r ↔ advance p peaks.history a r t k := by
  simp only [incomingTotals, List.mem_flatMap, Option.mem_toList, List.mem_filterMap,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨s, _, past, present, ⟨o, inc⟩, row, u, reached, eq⟩
    cases eq
    obtain rfl := (reachedState_eq_some r o t).1 reached
    exact ⟨s, past.val, inc, Option.map_eq_some_iff.2 ⟨past, present, rfl⟩,
      (T.exactRow ..).1 row, rfl⟩
  · rintro ⟨s, past, inc, reached, row, rfl⟩
    obtain ⟨j, present, rfl⟩ := Option.map_eq_some_iff.1 reached
    exact ⟨s, T.allStates s, j, present, (.inl ⟨r, t⟩, inc), (T.exactRow ..).2 row,
      t, (reachedState_eq_some r _ t).2 rfl, rfl⟩

private def amountsAt {S : Type i} [DecidableEq S] (incoming : List (S × Nat)) (t : S) : List Nat :=
  incoming.filterMap fun (u, k) => if u = t then some k else none

private theorem mem_amountsAt_iff {S : Type i} [DecidableEq S] (incoming : List (S × Nat))
    (t : S) (k : Nat) : k ∈ amountsAt incoming t ↔ (t, k) ∈ incoming := by
  constructor
  · intro hit
    obtain ⟨⟨u, j⟩, listed, eq⟩ := List.mem_filterMap.1 hit
    change (if u = t then some j else none) = some k at eq
    split at eq
    · rename_i same
      subst u
      cases eq
      exact listed
    · cases eq
  · intro hit
    refine List.mem_filterMap.2 ⟨(t, k), hit, ?_⟩
    simp

/-- Index the largest amount contributed at each reached key. -/
def arrivalIndex {S : Type i} [DecidableEq S] [Hashable S]
    (incoming : List (S × Nat)) : Std.HashMap S Nat :=
  incoming.foldr
    (fun (t, k) index => index.alter t fun peak => some (peak.elim k (max k))) ∅

private theorem getElem?_arrivalIndex {S : Type i} [DecidableEq S] [Hashable S]
    (incoming : List (S × Nat)) (t : S) :
    (arrivalIndex incoming)[t]? = (amountsAt incoming t).max? := by
  induction incoming with
  | nil => simp [arrivalIndex, amountsAt]
  | cons arrival rest ih =>
    obtain ⟨u, k⟩ := arrival
    change ((arrivalIndex rest).alter u fun peak => some (peak.elim k (max k)))[t]? = _
    by_cases same : u = t
    · subst u
      rw [Std.HashMap.getElem?_alter_self, ih]
      simp [amountsAt]
    · rw [Std.HashMap.getElem?_alter]
      simpa [beq_eq_false_iff_ne.2 same, amountsAt, same] using ih

theorem arrivalIndex_maxima {S : Type i} [DecidableEq S] [Hashable S]
    (incoming : List (S × Nat)) (t : S) :
    (∀ k, (arrivalIndex incoming)[t]? = some k → (t, k) ∈ incoming) ∧
      (∀ k, (t, k) ∈ incoming → ∃ j, (arrivalIndex incoming)[t]? = some j ∧ k ≤ j) := by
  rw [getElem?_arrivalIndex]
  constructor
  · exact fun k h => (mem_amountsAt_iff ..).1 (List.max?_mem h)
  · intro k reached
    have mem := (mem_amountsAt_iff ..).2 reached
    obtain ⟨j, hit⟩ := Option.isSome_iff_exists.1 (List.isSome_max?_of_mem mem)
    exact ⟨j, hit, by simpa [hit] using List.le_max?_getD_of_mem (k := j) mem⟩

private theorem incomingTotals_le (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    (r : I.Response a) [DecidableEq (I.Response a)] (ok : affordable T peaks a = true)
    {t : I.State (I.next r)} {k : Nat} (hit : (t, k) ∈ incomingTotals T peaks a r) : k ≤ b := by
  obtain ⟨s, past, inc, reached, row, rfl⟩ := (mem_incomingTotals_iff ..).1 hit
  exact (affordable_iff ..).1 ok s past reached (.inl ⟨r, t⟩) inc row

/-- Index the attained maxima of actual arrivals once. The peak at an absent
target is `none`, distinct from an arrival with zero spend. -/
-- Inline at child construction so the returned lookup captures the completed index.
@[macro_inline] def advancePeaks (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    (r : I.Response a) [DecidableEq (I.Response a)] [DecidableEq (I.State (I.next r))]
    [Hashable (I.State (I.next r))]
    (ok : affordable T peaks a = true) : Peaks I b (I.next r) :=
  let incoming := incomingTotals T peaks a r
  let index := arrivalIndex incoming
  fun t => (index[t]?).pmap (p := fun k => k < b + 1) (fun k bound => ⟨k, bound⟩) (by
    intro k hit
    rw [getElem?_arrivalIndex] at hit
    exact Nat.lt_succ_of_le (incomingTotals_le T peaks a r ok
      ((mem_amountsAt_iff ..).1 (List.max?_mem hit))))

theorem advancePeaks_maxima (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    (r : I.Response a) [DecidableEq (I.Response a)] [DecidableEq (I.State (I.next r))]
    [Hashable (I.State (I.next r))]
    (ok : affordable T peaks a = true) :
    Maxima (advance p peaks.history a r) (fun t => (advancePeaks T peaks a r ok t).map Fin.val) := by
  let incoming := incomingTotals T peaks a r
  have forget (t : I.State (I.next r)) :
      (advancePeaks T peaks a r ok t).map Fin.val = (amountsAt incoming t).max? := by
    simp [advancePeaks, Option.map_pmap, getElem?_arrivalIndex, incoming]
  constructor
  · intro t k hit
    exact (mem_incomingTotals_iff ..).1 ((mem_amountsAt_iff ..).1
      (List.max?_mem ((forget t).symm.trans hit)))
  · intro t k reached
    have mem := (mem_amountsAt_iff incoming t k).2
      ((mem_incomingTotals_iff T peaks a r t k).2 reached)
    obtain ⟨j, hit⟩ := Option.isSome_iff_exists.1 (List.isSome_max?_of_mem mem)
    exact ⟨j, (forget t).trans hit, by simpa [hit] using List.le_max?_getD_of_mem (k := j) mem⟩

theorem advancePeaks_equivalent (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    (r : I.Response a) [DecidableEq (I.Response a)] [DecidableEq (I.State (I.next r))]
    [Hashable (I.State (I.next r))]
    (ok : affordable T peaks a = true) :
    Equivalent (advance p peaks.history a r) (advancePeaks T peaks a r ok).history :=
  maxima_equivalent (advancePeaks_maxima T peaks a r ok)

end Minerva.Transition.PairedRowBudget

/-- info: 'Minerva.Transition.PairedRowBudget.Peaks.history_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Peaks.history_le

/-- info: 'Minerva.Transition.PairedRowBudget.Peaks.history_initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Peaks.history_initial

/-- info: 'Minerva.Transition.PairedRowBudget.affordable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.affordable_iff

/-- info: 'Minerva.Transition.PairedRowBudget.affordable_of_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.affordable_of_safe

/-- info: 'Minerva.Transition.PairedRowBudget.terminalsWithin_of_affordable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.terminalsWithin_of_affordable

/-- info: 'Minerva.Transition.PairedRowBudget.reachedState_eq_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.reachedState_eq_some

/-- info: 'Minerva.Transition.PairedRowBudget.arrivalIndex_maxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.arrivalIndex_maxima

/-- info: 'Minerva.Transition.PairedRowBudget.advancePeaks_maxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.advancePeaks_maxima

/-- info: 'Minerva.Transition.PairedRowBudget.advancePeaks_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.advancePeaks_equivalent
