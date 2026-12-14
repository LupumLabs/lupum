/- Generated `is_at_most` refinement to the shared VersionVector order. -/
import Epoch.Funs
import VersionVector.Semantics

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Epoch.VersionVectorOrder

abbrev Vector := minerva.metis.version_vector.VersionVector

private def entriesChecked (upper : Vector) (entries : List (VersionVector.Key ×
    VersionVector.Value)) : Prop :=
  ∀ pair ∈ entries,
    pair.2.val ≤
      (VersionVector.getValue pair.1 upper.counters.entries).val

private def seekBorrowedPure (query : VersionVector.Key) :
    List (VersionVector.Key × VersionVector.Value) →
      List (VersionVector.Key × VersionVector.Value) ×
        Option (VersionVector.Key × VersionVector.Value) ×
        List (VersionVector.Key × VersionVector.Value)
  | [] => ([], none, [])
  | pair@(heldKey, _) :: rest =>
      if query.val < heldKey.val then ([], none, pair :: rest)
      else if query.val = heldKey.val then ([], some pair, rest)
      else
        let (before, found, after) := seekBorrowedPure query rest
        (pair :: before, found, after)

private theorem seekBorrowed_eq_pure
    (query : VersionVector.Key)
    (entries : List (VersionVector.Key × VersionVector.Value)) :
    Epoch.CollectionModel.seekBorrowed
        (core.borrow.Borrow.Blanket VersionVector.Key) core.cmp.OrdU32 query
        entries = ok (seekBorrowedPure query entries) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : query.val < heldKey.val
      · have compared : compare query.val heldKey.val = .lt :=
          Nat.compare_eq_lt.mpr before
        simp [Epoch.CollectionModel.seekBorrowed, seekBorrowedPure,
          core.borrow.Borrow.Blanket,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, before, compared]
      · by_cases equal : query.val = heldKey.val
        · simp [Epoch.CollectionModel.seekBorrowed, seekBorrowedPure,
            core.borrow.Borrow.Blanket,
            core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, equal]
        · have after : heldKey.val < query.val := by omega
          have compared : compare query.val heldKey.val = .gt :=
            Nat.compare_eq_gt.mpr after
          simp [Epoch.CollectionModel.seekBorrowed, seekBorrowedPure,
            core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, before, equal, compared, ih]
          rcases split : seekBorrowedPure query rest with
            ⟨prior, found, later⟩
          simp

private theorem seekBorrowedPure_found
    (query : VersionVector.Key)
    (entries : List (VersionVector.Key × VersionVector.Value)) :
    (seekBorrowedPure query entries).2.1.map Prod.snd =
      VersionVector.lookupPure query entries := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : query.val < heldKey.val
      · simp [seekBorrowedPure, VersionVector.lookupPure, before]
      · by_cases equal : query.val = heldKey.val
        · simp [seekBorrowedPure, VersionVector.lookupPure, equal]
        · rcases split : seekBorrowedPure query rest with
            ⟨prior, found, after⟩
          simpa [seekBorrowedPure, VersionVector.lookupPure, before, equal,
            split] using ih

/-- Generated lookup agrees with the shared ordered-map observation. -/
theorem get_eq_pure (vector : Vector) (station : VersionVector.Key) :
    minerva.metis.version_vector.VersionVector.get vector station =
      ok (VersionVector.getValue station vector.counters.entries) := by
  unfold minerva.metis.version_vector.VersionVector.get
    alloc.collections.btree.map.BTreeMap.get
  rw [seekBorrowed_eq_pure]
  rcases split : seekBorrowedPure station vector.counters.entries with
    ⟨before, found, after⟩
  have foundExact := seekBorrowedPure_found station vector.counters.entries
  rw [split] at foundExact
  simp only [Option.map, VersionVector.lookupPure] at foundExact
  change _ = ok (MinervaExtract.OrderedEntries.get
    vector.counters.entries station)
  unfold MinervaExtract.OrderedEntries.get
  rw [← foundExact]
  cases found <;>
    simp [core.option.OptionShared0T.copied, core.option.Option.unwrap_or]

private theorem body_nil (upper : Vector) :
    minerva.metis.version_vector.lattice.VersionVector.is_at_most_loop.body
        upper { remaining := [] } = ok (.done true) := by
  simp [
    minerva.metis.version_vector.lattice.VersionVector.is_at_most_loop.body,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]

private theorem body_exceeds (upper : Vector)
    (station : VersionVector.Key) (counter : VersionVector.Value)
    (rest : List (VersionVector.Key × VersionVector.Value))
    (exceeds :
      (VersionVector.getValue station upper.counters.entries).val < counter.val) :
    minerva.metis.version_vector.lattice.VersionVector.is_at_most_loop.body
        upper { remaining := (station, counter) :: rest } =
      ok (.done false) := by
  unfold minerva.metis.version_vector.lattice.VersionVector.is_at_most_loop.body
  simp only [
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    bind_tc_ok]
  change (do
    let observed ← minerva.metis.version_vector.VersionVector.get upper station
    if counter > observed then ok (done false)
    else ok (cont (⟨rest⟩ : alloc.collections.btree.map.Iter
      VersionVector.Key VersionVector.Value))) = ok (done false)
  rw [get_eq_pure]
  simp only [bind_tc_ok]
  split
  · rfl
  · scalar_tac

private theorem body_within (upper : Vector)
    (station : VersionVector.Key) (counter : VersionVector.Value)
    (rest : List (VersionVector.Key × VersionVector.Value))
    (within :
      counter.val ≤ (VersionVector.getValue station upper.counters.entries).val) :
    minerva.metis.version_vector.lattice.VersionVector.is_at_most_loop.body
        upper { remaining := (station, counter) :: rest } =
      ok (.cont { remaining := rest }) := by
  unfold minerva.metis.version_vector.lattice.VersionVector.is_at_most_loop.body
  simp only [
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    bind_tc_ok]
  change (do
    let observed ← minerva.metis.version_vector.VersionVector.get upper station
    if counter > observed then ok (done false)
    else ok (cont (⟨rest⟩ : alloc.collections.btree.map.Iter
      VersionVector.Key VersionVector.Value))) =
      ok (cont (⟨rest⟩ : alloc.collections.btree.map.Iter
        VersionVector.Key VersionVector.Value))
  rw [get_eq_pure]
  simp only [bind_tc_ok]
  split
  · scalar_tac
  · rfl

private theorem is_at_most_loop_exact
    (iter : alloc.collections.btree.map.Iter VersionVector.Key
      VersionVector.Value)
    (upper : Vector) :
    minerva.metis.version_vector.lattice.VersionVector.is_at_most_loop
        iter upper
      ⦃ result => result = true ↔ entriesChecked upper iter.remaining ⦄ := by
  unfold minerva.metis.version_vector.lattice.VersionVector.is_at_most_loop
  let target := entriesChecked upper iter.remaining
  apply loop.spec_decr_nat
    (measure := fun (state : alloc.collections.btree.map.Iter
      VersionVector.Key VersionVector.Value) => state.remaining.length)
    (inv := fun state => entriesChecked upper state.remaining ↔ target)
    (post := fun result => result = true ↔ target)
    (body := fun state =>
      minerva.metis.version_vector.lattice.VersionVector.is_at_most_loop.body
        upper state)
    (x := iter)
  · intro state invariant
    rcases state with ⟨schedule⟩
    cases schedule with
    | nil =>
        rw [body_nil]
        simpa [entriesChecked] using invariant
    | cons pair rest =>
        rcases pair with ⟨station, counter⟩
        by_cases within : counter.val ≤
            (VersionVector.getValue station upper.counters.entries).val
        · rw [body_within upper station counter rest within]
          constructor
          · simpa [entriesChecked, within] using invariant
          · simp
        · have exceeds :
              (VersionVector.getValue station upper.counters.entries).val <
                counter.val := by omega
          rw [body_exceeds upper station counter rest exceeds]
          simpa [entriesChecked, within] using invariant
  · rfl

/-- The generated order check terminates and decides the shared denotational
    order. Only the upper lookup carrier must be canonical. -/
theorem is_at_most_exact (self upper : Vector)
    (upperOrdered : VersionVector.Ordered upper.counters.entries) :
    minerva.metis.version_vector.lattice.VersionVector.is_at_most self upper
      ⦃ result => result = true ↔
        VersionVector.EntriesLE self.counters.entries
          upper.counters.entries ⦄ := by
  unfold minerva.metis.version_vector.lattice.VersionVector.is_at_most
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  refine WP.spec_mono
    (is_at_most_loop_exact { remaining := self.counters.entries } upper) ?_
  intro result resultExact
  rw [VersionVector.entriesLE_iff_forall_entry _ _ upperOrdered]
  exact resultExact

/-- The successful Boolean spelling of `is_at_most_exact`. -/
theorem is_at_most_true_iff_entriesLE (self upper : Vector)
    (upperOrdered : VersionVector.Ordered upper.counters.entries) :
    minerva.metis.version_vector.lattice.VersionVector.is_at_most self upper =
        ok true ↔
      VersionVector.EntriesLE self.counters.entries upper.counters.entries := by
  obtain ⟨result, call, resultExact⟩ := WP.spec_imp_exists
    (is_at_most_exact self upper upperOrdered)
  rw [call]
  simp only [Result.ok.injEq]
  exact resultExact

/-! ## Axiom footprint -/

/-- info: 'Epoch.VersionVectorOrder.get_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_eq_pure

/-- info: 'Epoch.VersionVectorOrder.is_at_most_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms is_at_most_exact

/-- info: 'Epoch.VersionVectorOrder.is_at_most_true_iff_entriesLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms is_at_most_true_iff_entriesLE

end Epoch.VersionVectorOrder
