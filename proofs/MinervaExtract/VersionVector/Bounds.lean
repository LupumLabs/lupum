/- The production excess witness retains the first offending coordinate. -/
import VersionVector.Proofs

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace VersionVector.Bounds

abbrev Vector := metis.version_vector.VersionVector
abbrev Excess := metis.version_vector.bounds.Excess

/-- First-match semantics retain the lookup bound alongside its observation. -/
def first (upper : Vector) : List (Key × Value) → Option Excess
  | [] => none
  | (station, observed) :: rest =>
      let bound := getValue station upper.counters.entries
      if bound.val < observed.val then some { station, observed, bound }
      else first upper rest

private theorem body_exact (upper : Vector) (entries : List (Key × Value)) :
    metis.version_vector.bounds.VersionVector.first_excess_loop.body upper
        { remaining := entries } = ok (match entries with
      | [] => done none
      | (station, observed) :: rest =>
          let bound := getValue station upper.counters.entries
          if bound.val < observed.val then done (some { station, observed, bound })
          else cont { remaining := rest }) := by
  cases entries with
  | nil => rfl
  | cons pair rest =>
      rcases pair with ⟨station, observed⟩
      unfold metis.version_vector.bounds.VersionVector.first_excess_loop.body
      simp only [alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
        bind_tc_ok]
      change (do
        let bound ← metis.version_vector.VersionVector.get upper station
        if observed > bound then ok (done (some ({ station, observed, bound } : Excess)))
        else ok (cont (⟨rest⟩ : alloc.collections.btree.map.Iter Key Value))) = _
      rw [get_eq_pure]
      simp only [bind_tc_ok]
      split <;> split <;> first | rfl | scalar_tac

private theorem loop_exact (upper : Vector)
    (iter : alloc.collections.btree.map.Iter Key Value) :
    metis.version_vector.bounds.VersionVector.first_excess_loop iter upper
      ⦃ result => result = first upper iter.remaining ⦄ := by
  unfold metis.version_vector.bounds.VersionVector.first_excess_loop
  apply loop.spec_decr_nat
    (measure := fun (state : alloc.collections.btree.map.Iter Key Value) =>
      state.remaining.length)
    (inv := fun state => first upper state.remaining = first upper iter.remaining)
    (post := fun result => result = first upper iter.remaining)
  · intro state invariant
    rcases state with ⟨entries⟩
    rw [body_exact]
    cases entries with
    | nil => exact invariant
    | cons pair rest =>
        rcases pair with ⟨station, observed⟩
        by_cases exceeds : (getValue station upper.counters.entries).val < observed.val
        · simpa [first, exceeds] using invariant
        · simp only [if_neg exceeds]
          exact ⟨by simpa [first, exceeds] using invariant, by simp⟩
  · rfl

/-- The actual map traversal is total and returns the first strict excess. -/
theorem first_excess_exact (self upper : Vector) :
    metis.version_vector.bounds.VersionVector.first_excess self upper =
      ok (first upper self.counters.entries) := by
  unfold metis.version_vector.bounds.VersionVector.first_excess
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  obtain ⟨result, returned, exactResult⟩ := WP.spec_imp_exists
    (loop_exact upper { remaining := self.counters.entries })
  simpa [exactResult] using returned

/-- No witness is equivalent to every stored coordinate satisfying its bound. -/
theorem first_none_iff (upper : Vector) (entries : List (Key × Value)) :
    first upper entries = none ↔
      ∀ pair ∈ entries, pair.2.val ≤ (getValue pair.1 upper.counters.entries).val := by
  induction entries with
  | nil => simp [first]
  | cons pair rest ih =>
      rcases pair with ⟨station, observed⟩
      by_cases exceeds : (getValue station upper.counters.entries).val < observed.val
      · simp [first, exceeds, Nat.not_le.mpr exceeds]
      · simp [first, exceeds, ih, Nat.le_of_not_gt exceeds]

/-- Only the upper lookup carrier needs ordering for denotational comparison. -/
theorem first_excess_none_iff (self upper : Vector)
    (upperOrdered : Ordered upper.counters.entries) :
    metis.version_vector.bounds.VersionVector.first_excess self upper = ok none ↔
      EntriesLE self.counters.entries upper.counters.entries := by
  rw [first_excess_exact, Result.ok.injEq, first_none_iff,
    entriesLE_iff_forall_entry _ _ upperOrdered]

/-- The returned row is preceded only by coordinates within their bounds. -/
theorem first_some_prefix (upper : Vector) (entries : List (Key × Value))
    (excess : Excess) (selected : first upper entries = some excess) :
    ∃ before after,
      entries = before ++ (excess.station, excess.observed) :: after ∧
      (∀ pair ∈ before, pair.2.val ≤ (getValue pair.1 upper.counters.entries).val) ∧
      excess.bound = getValue excess.station upper.counters.entries ∧
      excess.bound.val < excess.observed.val := by
  induction entries with
  | nil => simp [first] at selected
  | cons pair rest ih =>
      rcases pair with ⟨station, observed⟩
      by_cases exceeds : (getValue station upper.counters.entries).val < observed.val
      · simp only [first, if_pos exceeds, Option.some.injEq] at selected
        cases selected
        exact ⟨[], rest, rfl, by simp, rfl, exceeds⟩
      · simp only [first, if_neg exceeds] at selected
        obtain ⟨before, after, shape, bounded, exactBound, strict⟩ := ih selected
        refine ⟨(station, observed) :: before, after, by simp [shape], ?_, exactBound, strict⟩
        simpa using And.intro (Nat.le_of_not_gt exceeds) bounded

/-- Strict excess makes the checked successor total, positive, and still observed. -/
theorem first_above_bound_spec (excess : Excess)
    (strict : excess.bound.val < excess.observed.val) :
    metis.version_vector.bounds.Excess.first_above_bound excess
      ⦃ counter => counter.val = excess.bound.val + 1 ∧
        0 < counter.val ∧ counter.val ≤ excess.observed.val ⦄ := by
  unfold metis.version_vector.bounds.Excess.first_above_bound
  apply WP.spec_mono (Std.U64.add_spec (x := excess.bound) (y := 1#u64) (by scalar_tac))
  intro counter exactCounter
  have exactValue : counter.val = excess.bound.val + 1 := by
    simpa only [show (1#u64).val = 1 from rfl] using exactCounter
  exact ⟨exactValue, by omega, by omega⟩

/-- Ascending source order makes every earlier station satisfy its bound. -/
theorem first_some_minimal (upper : Vector) (entries : List (Key × Value))
    (excess : Excess) (ordered : Ordered entries)
    (selected : first upper entries = some excess) :
    ∀ pair ∈ entries, pair.1.val < excess.station.val →
      pair.2.val ≤ (getValue pair.1 upper.counters.entries).val := by
  induction entries with
  | nil => simp
  | cons pair rest ih =>
      rcases pair with ⟨station, observed⟩
      by_cases exceeds : (getValue station upper.counters.entries).val < observed.val
      · simp only [first, if_pos exceeds, Option.some.injEq] at selected
        cases selected
        intro pair member earlier
        rcases List.mem_cons.mp member with same | member
        · cases same
          exact False.elim (Nat.lt_irrefl _ earlier)
        · have later := ordered_head_lt ordered pair member
          exact False.elim (Nat.lt_asymm later earlier)
      · simp only [first, if_neg exceeds] at selected
        intro pair member earlier
        rcases List.mem_cons.mp member with same | member
        · cases same
          exact Nat.le_of_not_gt exceeds
        · exact ih (MinervaExtract.ListChain.tail ordered) selected pair member earlier

/-- The source selector observes the same witness without a new failure mode. -/
theorem extraction_root_spec (self upper : Vector) :
    metis.version_vector.bounds.version_vector_excess_extraction_root self upper
      ⦃ result => match result with
        | none => first upper self.counters.entries = none
        | some (station, observed, counter) =>
            ∃ excess, first upper self.counters.entries = some excess ∧
              station = excess.station ∧ observed = excess.observed ∧
              counter.val = excess.bound.val + 1 ∧
              0 < counter.val ∧ counter.val ≤ observed.val ⦄ := by
  unfold metis.version_vector.bounds.version_vector_excess_extraction_root
  rw [first_excess_exact]
  cases selected : first upper self.counters.entries with
  | none => simp [core.option.Option.map]
  | some excess =>
      obtain ⟨_, _, _, _, _, strict⟩ := first_some_prefix upper _ excess selected
      obtain ⟨counter, returned, exactCounter, positive, bounded⟩ :=
        WP.spec_imp_exists (first_above_bound_spec excess strict)
      simp only [bind_tc_ok, core.option.Option.map,
        metis.version_vector.bounds.version_vector_excess_extraction_root.closure.Insts.CoreOpsFunctionFnOnceTupleExcessTupleU32U64U64.call_once,
        metis.version_vector.bounds.Excess.impl.station,
        metis.version_vector.bounds.Excess.impl.observed, returned]
      exact ⟨excess, rfl, rfl, rfl, exactCounter, positive, bounded⟩

/-- info: 'VersionVector.Bounds.first_excess_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first_excess_exact
/-- info: 'VersionVector.Bounds.first_excess_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first_excess_none_iff
/-- info: 'VersionVector.Bounds.first_some_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first_some_prefix
/-- info: 'VersionVector.Bounds.first_above_bound_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first_above_bound_spec
/-- info: 'VersionVector.Bounds.first_some_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first_some_minimal
/-- info: 'VersionVector.Bounds.extraction_root_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extraction_root_spec

end VersionVector.Bounds

/-- info: 'VersionVector.Bounds.first_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Bounds.first_none_iff
