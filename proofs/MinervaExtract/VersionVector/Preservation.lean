/- Primitive production-operation preservation for `VersionVector`. -/
import VersionVector.EncoderProofs

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace VersionVector.Wire

private theorem get_total (vector : Vector) (station : Key) :
    minerva.metis.version_vector.VersionVector.get vector station
      ⦃ _ => True ⦄ := by
  unfold minerva.metis.version_vector.VersionVector.get
    alloc.collections.btree.map.BTreeMap.get
  rw [VersionVector.lookup_eq_pure]
  simp [core.option.OptionShared0T.copied,
    core.option.Option.unwrap_or]

/-- The generated empty constructor establishes the complete encoder
    invariant. -/
theorem new_wellFormed :
    minerva.metis.version_vector.version_vector_new_extraction_root
      ⦃ vector => EncoderWellFormed vector ⦄ := by
  unfold minerva.metis.version_vector.version_vector_new_extraction_root
    minerva.metis.version_vector.VersionVector.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new EncoderWellFormed
    MinervaExtract.OrderedEntries.Canonical
    MinervaExtract.OrderedEntries.Positive
    MinervaExtract.OrderedEntries.Ordered
  simp

/-- Generated increment preserves canonical storage and returns its updated
    vector with the emitted positive count. -/
theorem increment_preserves_wellFormed (vector : Vector) (station : Key)
    (wellFormed : EncoderWellFormed vector) :
    minerva.metis.version_vector.version_vector_increment_extraction_root
        vector station
      ⦃ result => EncoderWellFormed result.1 ∧ 0 < result.2.val ⦄ := by
  rcases wellFormed with ⟨positive, ordered⟩
  unfold minerva.metis.version_vector.version_vector_increment_extraction_root
    minerva.metis.version_vector.VersionVector.increment
  step with (get_total vector station)
  unfold core.num.U64.saturating_add lift
  simp only [bind_tc_ok]
  rw [VersionVector.btree_insert_eq]
  simp only [bind_tc_ok]
  have nextPositive : 0 < (UScalar.saturating_add counter 1#u64).val := by
    have counterBound : counter.val < 2 ^ 64 := counter.hBounds
    have oneValue : (1#u64).val = 1 := by simp
    simp only [UScalar.saturating_add, UScalar.max_def, UScalar.val] at *
    rw [BitVec.toNat_ofNat]
    simp only [UScalarTy.numBits] at *
    omega
  exact
    ⟨⟨VersionVector.positive_insertValue station
          (UScalar.saturating_add counter 1#u64) vector.counters.entries positive
          nextPositive,
        VersionVector.ordered_insertValue station
          (UScalar.saturating_add counter 1#u64) vector.counters.entries ordered⟩,
      nextPositive⟩

/-- Generated observation preserves the encoder invariant in both the no-op
    and strictly advancing branches. -/
theorem observe_preserves_wellFormed (vector : Vector) (station : Key)
    (counter : Value) (wellFormed : EncoderWellFormed vector) :
    minerva.metis.version_vector.version_vector_observe_extraction_root
        vector station counter
      ⦃ result => EncoderWellFormed result ⦄ := by
  rcases wellFormed with ⟨positive, ordered⟩
  unfold minerva.metis.version_vector.version_vector_observe_extraction_root
    minerva.metis.version_vector.VersionVector.observe
  step with (get_total vector station)
  split
  · rename_i advances
    rw [VersionVector.btree_insert_eq]
    simp only [bind_tc_ok]
    have counterPositive : 0 < counter.val := by scalar_tac
    exact
      ⟨VersionVector.positive_insertValue station counter
          vector.counters.entries positive counterPositive,
        VersionVector.ordered_insertValue station counter
          vector.counters.entries ordered⟩
  · exact ⟨positive, ordered⟩

/-- Values obtained by finite histories through the selected constructor
    kernel. Each edge records the exact generated production result. -/
inductive ConstructorReachable : Vector → Prop where
  | new {vector : Vector} (step :
      minerva.metis.version_vector.version_vector_new_extraction_root =
        ok vector) :
      ConstructorReachable vector
  | increment {before after : Vector} {station : Key} {counter : Value}
      (reachable : ConstructorReachable before) (step :
      minerva.metis.version_vector.version_vector_increment_extraction_root
          before station = ok (after, counter)) :
      ConstructorReachable after
  | observe {before after : Vector} {station : Key} {counter : Value}
      (reachable : ConstructorReachable before) (step :
      minerva.metis.version_vector.version_vector_observe_extraction_root
          before station counter = ok after) :
      ConstructorReachable after

/-- Every value reachable through the selected constructor kernel satisfies
    the semantic encoder invariant. -/
theorem constructorReachable_wellFormed (vector : Vector)
    (reachable : ConstructorReachable vector) :
    EncoderWellFormed vector := by
  induction reachable with
  | @new vector step =>
      simpa [step] using new_wellFormed
  | @increment before after station counter reachable step wellFormed =>
      have preserved := increment_preserves_wellFormed before station wellFormed
      simp [step] at preserved
      exact preserved.left
  | @observe before after station counter reachable step wellFormed =>
      have preserved :=
        observe_preserves_wellFormed before station counter wellFormed
      simpa [step] using preserved

/-- Generated merge preserves every semantic condition required by canonical
    encoding. Resource representability remains independent. -/
theorem merge_preserves_wellFormed (left right : Vector)
    (leftWellFormed : EncoderWellFormed left)
    (rightWellFormed : EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
      left right
      ⦃ result => EncoderWellFormed result ⦄ := by
  rcases leftWellFormed with ⟨leftPositive, leftOrdered⟩
  rcases rightWellFormed with ⟨rightPositive, _⟩
  step with VersionVector.merge_fold
  unfold EncoderWellFormed
  rw [result_post]
  exact
    ⟨VersionVector.positive_foldMax left.counters.entries right.counters.entries
        leftPositive rightPositive,
      VersionVector.ordered_foldMax left.counters.entries right.counters.entries
        leftOrdered⟩

/-- The generated derived clone returns exactly its input under the
    executable collection model, so provenance transports across it. -/
theorem clone_exact (vector : Vector) :
    minerva.metis.version_vector.version_vector_clone_extraction_root vector =
      ok vector := by
  obtain ⟨⟨entries⟩⟩ := vector
  unfold minerva.metis.version_vector.version_vector_clone_extraction_root
    minerva.metis.version_vector.VersionVector.Insts.CoreCloneClone.clone
  simp [alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone]

/-- The generated derived default constructs the same empty state as the
    selected constructor, so it establishes the complete encoder
    invariant. -/
theorem default_wellFormed :
    minerva.metis.version_vector.version_vector_default_extraction_root
      ⦃ vector => EncoderWellFormed vector ⦄ := by
  unfold minerva.metis.version_vector.version_vector_default_extraction_root
    minerva.metis.version_vector.VersionVector.Insts.CoreDefaultDefault.default
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
    EncoderWellFormed MinervaExtract.OrderedEntries.Canonical
    MinervaExtract.OrderedEntries.Positive
    MinervaExtract.OrderedEntries.Ordered
  simp

/-- Generated meet establishes the complete encoder invariant with no
    semantic premise: every stored coordinate enters through the
    strict-advance observation, so arbitrary generated inhabitants are
    admitted. -/
theorem meet_preserves_wellFormed (left right : Vector) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => EncoderWellFormed result ⦄ := by
  step with VersionVector.meet_fold_exact
  unfold EncoderWellFormed
  rw [result_post]
  exact ⟨VersionVector.positive_meetFold _ _ _ trivial,
    VersionVector.ordered_meetFold _ _ _ (by simp [VersionVector.Ordered])⟩

/-- Meet support never exceeds its left schedule, so the independent wire
    bound is inherited rather than assumed. -/
theorem meet_preserves_representable_of_left (left right : Vector)
    (representable : EncoderRepresentable left) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => EncoderRepresentable result ⦄ := by
  step with VersionVector.meet_fold_exact
  unfold EncoderRepresentable EncoderCountRepresentable at representable ⊢
  rw [result_post]
  have bound := VersionVector.length_meetFold
    right.counters.entries left.counters.entries []
  simp only [List.length_nil, Nat.zero_add] at bound
  omega

/-- Generated difference establishes the complete encoder invariant with no
    semantic premise: a retained count strictly leads a coordinate that is at
    least zero, and retained stations arrive in ascending schedule order. -/
theorem difference_preserves_wellFormed (left right : Vector) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ result => EncoderWellFormed result ⦄ := by
  step with VersionVector.difference_fold_exact
  unfold EncoderWellFormed
  rw [result_post]
  exact ⟨VersionVector.positive_differenceFold _ _ _ trivial,
    VersionVector.ordered_differenceFold _ _ _ (by simp [VersionVector.Ordered])⟩

/-- Difference support never exceeds its left schedule, so the independent
    wire bound is inherited rather than assumed. -/
theorem difference_preserves_representable (left right : Vector)
    (representable : EncoderRepresentable left) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ result => EncoderRepresentable result ⦄ := by
  step with VersionVector.difference_fold_exact
  unfold EncoderRepresentable EncoderCountRepresentable at representable ⊢
  rw [result_post]
  have bound := VersionVector.length_differenceFold
    right.counters.entries left.counters.entries []
  simp only [List.length_nil, Nat.zero_add] at bound
  omega

/-- info: 'VersionVector.Wire.new_wellFormed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.new_wellFormed

/-- info: 'VersionVector.Wire.increment_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.increment_preserves_wellFormed

/-- info: 'VersionVector.Wire.observe_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.observe_preserves_wellFormed

/-- info: 'VersionVector.Wire.constructorReachable_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.constructorReachable_wellFormed

/-- info: 'VersionVector.Wire.merge_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.merge_preserves_wellFormed

/-- info: 'VersionVector.Wire.clone_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms VersionVector.Wire.clone_exact

/-- info: 'VersionVector.Wire.default_wellFormed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.default_wellFormed

/-- info: 'VersionVector.Wire.meet_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.meet_preserves_wellFormed

/-- info: 'VersionVector.Wire.meet_preserves_representable_of_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.meet_preserves_representable_of_left

/-- info: 'VersionVector.Wire.difference_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.difference_preserves_wellFormed

/-- info: 'VersionVector.Wire.difference_preserves_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.difference_preserves_representable

end VersionVector.Wire
