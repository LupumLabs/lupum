/- Production provenance closure for `VersionVector`.

   Every relation edge records an exact generated production result. The
   schedule models for the two generic-iterator reads compose only generated
   production steps; the caller-iterator boundary is a named adequacy
   assumption in the governed claim, never a relation constructor. -/
import VersionVector.ParserCompleteness

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace VersionVector.Wire

/-- Values carrying exact generated production provenance. No constructor
    admits a value by property; moves ride equality through
    `productionReachable_of_eq`, and the derived `Clone` and `Default`
    producers are exact generated edges of their own. -/
inductive ProductionReachable : Vector → Prop where
  | new {vector : Vector} (step :
      minerva.metis.version_vector.version_vector_new_extraction_root =
        ok vector) :
      ProductionReachable vector
  | increment {before after : Vector} {station : Key} {counter : Value}
      (reachable : ProductionReachable before) (step :
      minerva.metis.version_vector.version_vector_increment_extraction_root
          before station = ok (after, counter)) :
      ProductionReachable after
  | observe {before after : Vector} {station : Key} {counter : Value}
      (reachable : ProductionReachable before) (step :
      minerva.metis.version_vector.version_vector_observe_extraction_root
          before station counter = ok after) :
      ProductionReachable after
  | merge {left right merged : Vector}
      (leftReachable : ProductionReachable left)
      (rightReachable : ProductionReachable right) (step :
      minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
          left right = ok merged) :
      ProductionReachable merged
  | meet {left right met : Vector}
      (leftReachable : ProductionReachable left)
      (rightReachable : ProductionReachable right) (step :
      minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
          left right = ok met) :
      ProductionReachable met
  | difference {left right owed : Vector}
      (leftReachable : ProductionReachable left)
      (rightReachable : ProductionReachable right) (step :
      minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
          left right = ok owed) :
      ProductionReachable owed
  | decodePrefix {bytes tail : Slice Std.U8} {vector : Vector} (step :
      minerva.metis.version_vector.wire.VersionVector.from_prefix bytes =
        ok (core.result.Result.Ok (vector, tail))) :
      ProductionReachable vector
  | decodeBytes {bytes : Slice Std.U8} {vector : Vector} (step :
      minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
          bytes = ok (core.result.Result.Ok vector)) :
      ProductionReachable vector
  | cloned {before after : Vector}
      (reachable : ProductionReachable before) (step :
      minerva.metis.version_vector.version_vector_clone_extraction_root
          before = ok after) :
      ProductionReachable after
  | default {vector : Vector} (step :
      minerva.metis.version_vector.version_vector_default_extraction_root =
        ok vector) :
      ProductionReachable vector

/-- Representation transports carry provenance by equality, never by a
    relation edge. -/
theorem productionReachable_of_eq {left right : Vector}
    (reachable : ProductionReachable left) (transport : left = right) :
    ProductionReachable right :=
  transport ▸ reachable

/-- The primitive constructor kernel embeds into the closed relation. -/
theorem constructorReachable_production {vector : Vector}
    (reachable : ConstructorReachable vector) : ProductionReachable vector := by
  induction reachable with
  | new step => exact .new step
  | increment _ step ih => exact .increment ih step
  | observe _ step ih => exact .observe ih step

/-- Every production-reachable value satisfies the semantic encoder
    invariant. The codec's semantic premise follows from provenance. -/
theorem productionReachable_wellFormed (vector : Vector)
    (reachable : ProductionReachable vector) : EncoderWellFormed vector := by
  induction reachable with
  | @new vector step =>
      simpa [step] using new_wellFormed
  | @increment before after station counter _ step wellFormed =>
      have preserved := increment_preserves_wellFormed before station wellFormed
      simp [step] at preserved
      exact preserved.left
  | @observe before after station counter _ step wellFormed =>
      have preserved :=
        observe_preserves_wellFormed before station counter wellFormed
      simpa [step] using preserved
  | @merge left right merged _ _ step leftWellFormed rightWellFormed =>
      have preserved :=
        merge_preserves_wellFormed left right leftWellFormed rightWellFormed
      simpa [step] using preserved
  | @meet left right met _ _ step _ _ =>
      have preserved := meet_preserves_wellFormed left right
      simpa [step] using preserved
  | @difference left right owed _ _ step _ _ =>
      have preserved := difference_preserves_wellFormed left right
      simpa [step] using preserved
  | @decodePrefix bytes tail vector step =>
      exact from_prefix_success_wellFormed bytes tail vector step
  | @decodeBytes bytes vector step =>
      exact from_bytes_success_wellFormed bytes vector step
  | @cloned before after _ step wellFormed =>
      rw [clone_exact before] at step
      cases step
      exact wellFormed
  | @default vector step =>
      simpa [step] using default_wellFormed

/-! ### Schedule models for the generic-iterator reads

    The production `restrict` and `try_glue` loops are generic over caller
    iterators, and the pinned translator pair cannot reach them (R-159
    records the three failure modes). Each model below runs the loop body
    over an explicit finite station schedule; every step is an exact
    generated production function. -/

/-- The per-station production step of the generic `restrict` loop: the
    generated coordinate read followed by the generated observation. -/
def restrictStep (vector acc : Vector) (station : Key) : Result Vector := do
  let counter ← minerva.metis.version_vector.VersionVector.get vector station
  minerva.metis.version_vector.version_vector_observe_extraction_root acc
    station counter

/-- The production `restrict` body over an explicit finite roster schedule,
    starting from the generated empty constructor. -/
def restrictSchedule (vector : Vector) (schedule : List Key) : Result Vector := do
  let empty ← minerva.metis.version_vector.version_vector_new_extraction_root
  schedule.foldlM (restrictStep vector) empty

private theorem restrictStep_reachable {vector acc next : Vector}
    {station : Key} (reachable : ConstructorReachable acc)
    (step : restrictStep vector acc station = ok next) :
    ConstructorReachable next := by
  unfold restrictStep at step
  rw [VersionVector.get_eq_pure] at step
  simp only [bind_tc_ok] at step
  exact .observe reachable step

private theorem restrictFold_reachable (vector : Vector) (schedule : List Key) :
    ∀ {acc result : Vector}, ConstructorReachable acc →
      List.foldlM (restrictStep vector) acc schedule = ok result →
      ConstructorReachable result := by
  induction schedule with
  | nil =>
      intro acc result hAcc run
      simp only [List.foldlM_nil] at run
      cases run
      exact hAcc
  | cons station rest ih =>
      intro acc result hAcc run
      simp only [List.foldlM_cons] at run
      cases stepEq : restrictStep vector acc station with
      | fail error => rw [stepEq] at run; simp at run
      | div => rw [stepEq] at run; simp at run
      | ok next =>
          rw [stepEq] at run
          simp only [bind_tc_ok] at run
          exact ih (restrictStep_reachable hAcc stepEq) run

/-- Every restriction schedule lands inside the constructor kernel: the model
    only replays generated `new`, `get`, and `observe` results. -/
theorem restrictSchedule_reachable (vector : Vector) (schedule : List Key)
    {result : Vector} (run : restrictSchedule vector schedule = ok result) :
    ConstructorReachable result := by
  unfold restrictSchedule at run
  cases newEq :
      minerva.metis.version_vector.version_vector_new_extraction_root with
  | fail error => rw [newEq] at run; simp at run
  | div => rw [newEq] at run; simp at run
  | ok empty =>
      rw [newEq] at run
      simp only [bind_tc_ok] at run
      exact restrictFold_reachable vector schedule (.new newEq) run

/-- Restriction results are production reachable and well formed for every
    roster schedule, duplicates and arbitrary order included. -/
theorem restrictSchedule_production (vector : Vector) (schedule : List Key)
    {result : Vector} (run : restrictSchedule vector schedule = ok result) :
    ProductionReachable result :=
  constructorReachable_production (restrictSchedule_reachable vector schedule run)

theorem restrictSchedule_wellFormed (vector : Vector) (schedule : List Key)
    {result : Vector} (run : restrictSchedule vector schedule = ok result) :
    EncoderWellFormed result :=
  constructorReachable_wellFormed result
    (restrictSchedule_reachable vector schedule run)

/-- Typed outcome of the glue schedule model, mirroring the production
    `Result<VersionVector, Disagreement>`. -/
inductive GlueOutcome where
  | glued (vector : Vector)
  | refused (station : Key) (here there : Value)

/-- The production `try_glue` body over an explicit overlap schedule: exact
    generated reads decide agreement in schedule order, and success is
    exactly the generated merge. -/
def glueSchedule (left right : Vector) : List Key → Result GlueOutcome
  | [] => do
      let merged ←
        minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
          left right
      ok (.glued merged)
  | station :: rest => do
      let here ← minerva.metis.version_vector.VersionVector.get left station
      let there ← minerva.metis.version_vector.VersionVector.get right station
      if here = there then glueSchedule left right rest
      else ok (.refused station here there)

/-- A successful glue certifies agreement on every overlap station and
    returns exactly the generated merge result. -/
theorem glueSchedule_success_merge (left right : Vector) (overlap : List Key)
    {merged : Vector}
    (run : glueSchedule left right overlap = ok (.glued merged)) :
    (∀ station ∈ overlap,
        VersionVector.getValue station left.counters.entries =
          VersionVector.getValue station right.counters.entries) ∧
      minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
          left right = ok merged := by
  induction overlap with
  | nil =>
      unfold glueSchedule at run
      cases mergeEq :
          minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
            left right with
      | fail error => rw [mergeEq] at run; simp at run
      | div => rw [mergeEq] at run; simp at run
      | ok value =>
          rw [mergeEq] at run
          simp only [bind_tc_ok, ok.injEq, GlueOutcome.glued.injEq] at run
          exact ⟨by simp, by rw [run]⟩
  | cons station rest ih =>
      unfold glueSchedule at run
      simp only [VersionVector.get_eq_pure, bind_tc_ok] at run
      split at run
      · rename_i agrees
        obtain ⟨restAgree, mergeEq⟩ := ih run
        refine ⟨?_, mergeEq⟩
        intro queried membership
        rcases List.mem_cons.mp membership with sameStation | inRest
        · exact sameStation ▸ agrees
        · exact restAgree queried inRest
      · simp at run

/-- A refusal names the first disagreeing overlap station, in schedule
    order, with both exact generated coordinates; no vector is produced. -/
theorem glueSchedule_first_refusal (left right : Vector) (overlap : List Key)
    {station : Key} {here there : Value}
    (run : glueSchedule left right overlap =
      ok (.refused station here there)) :
    ∃ front tail, overlap = front ++ station :: tail ∧
      (∀ agreed ∈ front,
        VersionVector.getValue agreed left.counters.entries =
          VersionVector.getValue agreed right.counters.entries) ∧
      here = VersionVector.getValue station left.counters.entries ∧
      there = VersionVector.getValue station right.counters.entries ∧
      here ≠ there := by
  induction overlap with
  | nil =>
      unfold glueSchedule at run
      cases mergeEq :
          minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
            left right with
      | fail error => rw [mergeEq] at run; simp at run
      | div => rw [mergeEq] at run; simp at run
      | ok value => rw [mergeEq] at run; simp at run
  | cons first rest ih =>
      unfold glueSchedule at run
      simp only [VersionVector.get_eq_pure, bind_tc_ok] at run
      split at run
      · rename_i agrees
        obtain ⟨front, tail, decomposition, frontAgree, hereExact, thereExact,
          disagree⟩ := ih run
        refine ⟨first :: front, tail, by rw [decomposition, List.cons_append],
          ?_, hereExact, thereExact, disagree⟩
        intro agreed membership
        rcases List.mem_cons.mp membership with sameStation | inFront
        · exact sameStation ▸ agrees
        · exact frontAgree agreed inFront
      · rename_i disagrees
        simp only [ok.injEq, GlueOutcome.refused.injEq] at run
        obtain ⟨stationExact, hereExact, thereExact⟩ := run
        subst stationExact hereExact thereExact
        exact ⟨[], rest, rfl, by simp, rfl, rfl, disagrees⟩

/-- Glue success is the merge edge of the provenance relation. -/
theorem glueSchedule_success_production (left right : Vector)
    (overlap : List Key) {merged : Vector}
    (leftReachable : ProductionReachable left)
    (rightReachable : ProductionReachable right)
    (run : glueSchedule left right overlap = ok (.glued merged)) :
    ProductionReachable merged :=
  .merge leftReachable rightReachable
    (glueSchedule_success_merge left right overlap run).2

/-- Glue success preserves the encoder invariant through merge
    preservation; the refusal branch produces no vector. -/
theorem glueSchedule_success_wellFormed (left right : Vector)
    (overlap : List Key) {merged : Vector}
    (leftWellFormed : EncoderWellFormed left)
    (rightWellFormed : EncoderWellFormed right)
    (run : glueSchedule left right overlap = ok (.glued merged)) :
    EncoderWellFormed merged := by
  have mergeEq := (glueSchedule_success_merge left right overlap run).2
  have preserved :=
    merge_preserves_wellFormed left right leftWellFormed rightWellFormed
  simpa [mergeEq] using preserved

/-! ### The codec boundary over provenance -/

/-- The prefix round trip over provenance: a production-reachable value
    needs only the independent wire bound. -/
theorem productionReachable_prefix_round_trip (vector : Vector)
    (reachable : ProductionReachable vector)
    (representable : EncoderRepresentable vector) :
    minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
        vector
      ⦃ encoded =>
        match encoded with
        | core.result.Result.Ok bytes =>
            minerva.metis.version_vector.wire.VersionVector.from_prefix
                (vecSlice bytes)
              ⦃ decoded => decoded =
                core.result.Result.Ok (vector, emptySlice) ⦄
        | core.result.Result.Err _ => False ⦄ :=
  encoder_prefix_round_trip vector
    ⟨representable, productionReachable_wellFormed vector reachable⟩

/-- The whole-frame round trip over provenance. -/
theorem productionReachable_round_trip (vector : Vector)
    (reachable : ProductionReachable vector)
    (representable : EncoderRepresentable vector) :
    minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
        vector
      ⦃ encoded =>
        match encoded with
        | core.result.Result.Ok bytes =>
            minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
                (vecSlice bytes)
              ⦃ decoded => decoded = core.result.Result.Ok vector ⦄
        | core.result.Result.Err _ => False ⦄ :=
  encoder_round_trip vector
    ⟨representable, productionReachable_wellFormed vector reachable⟩

/-- Meet inherits admissibility whole: semantic validity unconditionally,
    the wire bound from its left input. -/
theorem meet_preserves_admissible_of_left (left right : Vector)
    (representable : EncoderRepresentable left) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => EncoderAdmissible result ⦄ := by
  step with VersionVector.meet_fold_exact
  constructor
  · unfold EncoderRepresentable EncoderCountRepresentable at representable ⊢
    rw [result_post]
    have bound := VersionVector.length_meetFold
      right.counters.entries left.counters.entries []
    simp only [List.length_nil, Nat.zero_add] at bound
    omega
  · unfold EncoderWellFormed
    rw [result_post]
    exact ⟨VersionVector.positive_meetFold _ _ _ trivial,
      VersionVector.ordered_meetFold _ _ _ (by simp [VersionVector.Ordered])⟩

/-- Difference inherits admissibility whole, in the same shape. -/
theorem difference_preserves_admissible (left right : Vector)
    (representable : EncoderRepresentable left) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ result => EncoderAdmissible result ⦄ := by
  step with VersionVector.difference_fold_exact
  constructor
  · unfold EncoderRepresentable EncoderCountRepresentable at representable ⊢
    rw [result_post]
    have bound := VersionVector.length_differenceFold
      right.counters.entries left.counters.entries []
    simp only [List.length_nil, Nat.zero_add] at bound
    omega
  · unfold EncoderWellFormed
    rw [result_post]
    exact ⟨VersionVector.positive_differenceFold _ _ _ trivial,
      VersionVector.ordered_differenceFold _ _ _ (by simp [VersionVector.Ordered])⟩

/-- A meet of a representable left input round-trips with no premise on the
    result: support cannot grow, so admissibility carries whole. Strictly
    stronger than the merge corollary, whose support can grow. -/
theorem meet_encoder_round_trip_of_left (left right : Vector)
    (representable : EncoderRepresentable left) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ met =>
        minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
            met
          ⦃ encoded =>
            match encoded with
            | core.result.Result.Ok bytes =>
                minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
                    (vecSlice bytes)
                  ⦃ decoded => decoded = core.result.Result.Ok met ⦄
            | core.result.Result.Err _ => False ⦄ ⦄ := by
  step with (meet_preserves_admissible_of_left left right representable)
  exact encoder_round_trip met met_post

/-- A difference of a representable left input round-trips with no premise
    on the result. -/
theorem difference_encoder_round_trip (left right : Vector)
    (representable : EncoderRepresentable left) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ owed =>
        minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
            owed
          ⦃ encoded =>
            match encoded with
            | core.result.Result.Ok bytes =>
                minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
                    (vecSlice bytes)
                  ⦃ decoded => decoded = core.result.Result.Ok owed ⦄
            | core.result.Result.Err _ => False ⦄ ⦄ := by
  step with (difference_preserves_admissible left right representable)
  exact encoder_round_trip owed owed_post

/-- info: 'VersionVector.Wire.productionReachable_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.productionReachable_wellFormed

/-- info: 'VersionVector.Wire.productionReachable_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.productionReachable_of_eq

/-- info: 'VersionVector.Wire.constructorReachable_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.constructorReachable_production

/-- info: 'VersionVector.Wire.restrictSchedule_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.restrictSchedule_reachable

/-- info: 'VersionVector.Wire.restrictSchedule_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.restrictSchedule_production

/-- info: 'VersionVector.Wire.restrictSchedule_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.restrictSchedule_wellFormed

/-- info: 'VersionVector.Wire.glueSchedule_success_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.glueSchedule_success_merge

/-- info: 'VersionVector.Wire.glueSchedule_first_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.glueSchedule_first_refusal

/-- info: 'VersionVector.Wire.glueSchedule_success_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.glueSchedule_success_production

/-- info: 'VersionVector.Wire.glueSchedule_success_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.glueSchedule_success_wellFormed

/-- info: 'VersionVector.Wire.productionReachable_prefix_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.productionReachable_prefix_round_trip

/-- info: 'VersionVector.Wire.productionReachable_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.productionReachable_round_trip

/-- info: 'VersionVector.Wire.meet_preserves_admissible_of_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.meet_preserves_admissible_of_left

/-- info: 'VersionVector.Wire.difference_preserves_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.difference_preserves_admissible

/-- info: 'VersionVector.Wire.meet_encoder_round_trip_of_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.meet_encoder_round_trip_of_left

/-- info: 'VersionVector.Wire.difference_encoder_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.difference_encoder_round_trip

end VersionVector.Wire
