/- Contract-relative proofs for the extracted FIFO gate contacts. -/
import Fifo.Semantics
import Fifo.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Fifo

abbrev Vector := minerva.metis.version_vector.VersionVector

private theorem lookup_eq (entries : List (Key × Value)) (query : Key) :
    Fifo.CollectionModel.lookup (core.borrow.Borrow.Blanket Key)
      core.cmp.OrdU32 query entries =
      ok (held entries query) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases hlt : query.val < heldKey.val
      · have hcmp : compare query.val heldKey.val = .lt :=
          Nat.compare_eq_lt.mpr hlt
        simp [Fifo.CollectionModel.lookup, core.borrow.Borrow.Blanket.borrow,
          core.cmp.impls.OrdU32.cmp, hcmp, held, hlt]
      · by_cases heq : query.val = heldKey.val
        · have hcmp : compare query.val heldKey.val = .eq :=
            Nat.compare_eq_eq.mpr heq
          simp [Fifo.CollectionModel.lookup, core.borrow.Borrow.Blanket.borrow,
            core.cmp.impls.OrdU32.cmp, heq, held]
        · have hgt : heldKey.val < query.val := by omega
          have hne : heldKey.val ≠ query.val := ne_of_lt hgt
          have hcmp : compare query.val heldKey.val = .gt :=
            Nat.compare_eq_gt.mpr hgt
          simp [Fifo.CollectionModel.lookup, core.borrow.Borrow.Blanket.borrow,
            core.cmp.impls.OrdU32.cmp, hcmp, ih, held, hlt, heq]

private theorem get_eq (vector : Vector) (sender : Key) :
    minerva.metis.version_vector.VersionVector.get vector sender =
      ok (counter vector.counters.entries sender) := by
  unfold minerva.metis.version_vector.VersionVector.get
    alloc.collections.btree.map.BTreeMap.get
  rw [lookup_eq]
  cases hHeld : held vector.counters.entries sender <;>
    simp [MinervaExtract.OrderedEntries.get, hHeld,
      core.option.OptionShared0T.copied,
      core.option.Option.unwrap_or, Option.getD]

private theorem seek_eq (key : Key) (entries : List (Key × Value)) :
    Fifo.CollectionModel.seek core.cmp.OrdU32 key entries =
      ok (seekPure key entries) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases hlt : key.val < heldKey.val
      · have hcmp : compare key.val heldKey.val = .lt :=
          Nat.compare_eq_lt.mpr hlt
        simp [Fifo.CollectionModel.seek, seekPure, core.cmp.impls.OrdU32.cmp,
          hlt, hcmp]
      · by_cases heq : key.val = heldKey.val
        · simp [Fifo.CollectionModel.seek, seekPure, core.cmp.impls.OrdU32.cmp,
            heq]
        · have hgt : heldKey.val < key.val := by omega
          have hcmp : compare key.val heldKey.val = .gt :=
            Nat.compare_eq_gt.mpr hgt
          simp [Fifo.CollectionModel.seek, core.cmp.impls.OrdU32.cmp, hcmp, ih]
          rcases hrest : seekPure key rest with ⟨before, found, after⟩
          simp [hlt, heq, hrest]

private theorem btree_insert_eq (key : Key) (value : Value)
    (entries : List (Key × Value)) :
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU32 { entries := entries } key value =
      ok ((seekPure key entries).2.1, { entries := insertValue key value entries }) := by
  unfold alloc.collections.btree.map.BTreeMap.insert
  rw [seek_eq]
  rcases hsplit : seekPure key entries with ⟨before, found, after⟩
  simp only [bind_tc_ok]
  have rebuilt := seekPure_insertValue key value entries
  simp [hsplit] at rebuilt
  simp [rebuilt]

/-- The owned contact returns exactly one shipped FIFO progress transition. -/
theorem advance_eq (delivered : Vector) (sender : Key) (seq : Value) :
    minerva.metis.gate.fifo.fifo_advance_extraction_root delivered sender seq =
      ok ⟨⟨advancePure sender seq delivered.counters.entries⟩⟩ := by
  obtain ⟨⟨entries⟩⟩ := delivered
  unfold minerva.metis.gate.fifo.fifo_advance_extraction_root
    minerva.metis.gate.fifo.Fifo.Insts.MinervaMetisGateGateU64VersionVector.advance
    minerva.metis.version_vector.VersionVector.observe
  rw [get_eq]
  simp only [bind_tc_ok]
  split
  · rename_i advances
    rw [btree_insert_eq]
    have fires : (counter entries sender).val < seq.val := by scalar_tac
    simp [MinervaExtract.OrderedEntries.observe, fires]
  · rename_i stays
    have holds : ¬(counter entries sender).val < seq.val := by scalar_tac
    simp [MinervaExtract.OrderedEntries.observe, holds]

/-- info: 'Fifo.advance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fifo.advance_eq

/-- The source-selected contact computes the shipped FIFO regions exactly.
    Checked succession closes the deliverable region at `u64::MAX`; stale is
    the whole lower region. -/
theorem regions (delivered : Vector) (sender : Key) (seq : Value) :
    minerva.metis.gate.fifo.fifo_policy_extraction_root delivered sender seq
      ⦃ result =>
        let before := counter delivered.counters.entries sender
        result.1 = (before.val < Std.U64.max ∧ seq.val = before.val + 1) ∧
        result.2 = (seq.val ≤ before.val) ⦄ := by
  unfold minerva.metis.gate.fifo.fifo_policy_extraction_root
    minerva.metis.gate.fifo.Fifo.Insts.MinervaMetisGateGateU64VersionVector.deliverable
    minerva.metis.gate.fifo.Fifo.Insts.MinervaMetisGateGateU64VersionVector.stale
  rw [get_eq]
  generalize hnext : U64.checked_add
    (counter delivered.counters.entries sender) 1#u64 = next
  have hspec := U64.checked_add_bv_spec
    (counter delivered.counters.entries sender) 1#u64
  rw [hnext] at hspec
  cases next with
  | none =>
      simp [hnext]
      constructor
      · have hCounter :
            (counter delivered.counters.entries sender).val ≤ Std.U64.max := by
          scalar_tac
        have hOne : (1#u64).val = 1 := rfl
        have : (counter delivered.counters.entries sender).val = Std.U64.max := by
          omega
        simp [this]
      · simp
  | some next =>
      rcases hspec with ⟨hBound, hValue, _⟩
      simp [hnext]
      constructor
      · constructor
        · intro heq
          have heq' : seq = next := by simpa using heq
          have : seq.val = next.val := by
            exact UScalar.val_eq_of_eq heq'
          have hOne : (1#u64).val = 1 := rfl
          omega
        · rintro ⟨_, hseq⟩
          have heq : seq = next := by
            apply UScalar.eq_of_val_eq
            have hOne : (1#u64).val = 1 := rfl
            omega
          simp [heq]
      · simp

/-- info: 'Fifo.regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fifo.regions

end Fifo
