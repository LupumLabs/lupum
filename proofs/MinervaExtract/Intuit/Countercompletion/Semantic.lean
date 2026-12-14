import Intuit.Countercompletion.Worlds

namespace Intuit.Countercompletion

open Aeneas Aeneas.Std intuit

private theorem target_bound {P : presentation.Presentation} (valid : Presentation.Valid P)
    (world : Fin P.reachability.frame.worlds.val) (slot : ℕ) (target : Std.Usize)
    (upper : slot < (Intuit.Rows.header P.reachability.rows world.val).«end».val)
    (entry : P.reachability.rows.entries.val.getD slot none = some target) :
    target.val < P.reachability.frame.worlds.val := by
  have inside : world.val < P.reachability.rows.prefixes.val.length := by
    simpa only [valid.built.worlds, Slice.len_val] using world.isLt
  have bound := (valid.rows.1 world.val inside).2
  have targetInside := valid.rows.2.2 slot (by omega) target entry
  simpa only [valid.built.worlds, Slice.len_val] using targetInside

theorem valid_of_worlds (C : completion.Completion) (shape : Shape C)
    (checked : ∀ world, world < C.embedding.val.length → WorldAt C world) : Valid C := by
  have atWorld (world : Fin C.observation.reachability.frame.worlds.val) : WorldAt C world.val :=
    checked world.val (by rw [shape.size]; exact world.isLt)
  refine ⟨shape, ?_, ?_, ?_⟩
  · intro world atom
    exact (atWorld world).1 atom.val (by simpa only [shape.vocabulary] using atom.isLt)
  · intro world next step
    obtain ⟨slot, raw, lower, upper, entry, same⟩ :=
      (Presentation.semantic_mem_iff shape.observation world next).mp step
    obtain ⟨candidateSlot, candidateLower, candidateUpper, candidateEntry⟩ :=
      (atWorld world).2.1 slot lower upper raw entry
    apply (Presentation.semantic_mem_iff shape.candidate _ _).mpr
    refine ⟨candidateSlot, C.embedding.val.getD raw.val 0#usize,
      candidateLower, candidateUpper, candidateEntry, ?_⟩
    change mapped C raw.val = mapped C next.val
    rw [same]
  · intro world closed next step
    rw [Presentation.semantic_closed] at closed
    obtain ⟨slot, raw, lower, upper, entry, same⟩ :=
      (Presentation.semantic_mem_iff shape.candidate _ _).mp step
    obtain ⟨knownSlot, knownLower, knownUpper, known, knownEntry, knownImage⟩ :=
      (atWorld world).2.2 closed slot lower upper raw entry
    let previous : Fin C.observation.reachability.frame.worlds.val :=
      ⟨known.val, target_bound shape.observation world knownSlot known knownUpper knownEntry⟩
    refine ⟨previous, (Presentation.semantic_mem_iff shape.observation world previous).mpr
      ⟨knownSlot, known, knownLower, knownUpper, knownEntry, rfl⟩, ?_⟩
    apply Fin.ext
    exact (congrArg UScalar.val knownImage).trans same

theorem Valid.worlds {C : completion.Completion} (valid : Valid C) :
    ∀ world, world < C.embedding.val.length → WorldAt C world := by
  intro world inside
  let observed : Fin C.observation.reachability.frame.worlds.val :=
    ⟨world, by rwa [valid.size] at inside⟩
  refine ⟨?_, ?_, ?_⟩
  · intro atom atomInside
    exact valid.atoms observed ⟨atom, by simpa only [← valid.vocabulary] using atomInside⟩
  · intro slot lower upper raw entry
    let next : Fin C.observation.reachability.frame.worlds.val :=
      ⟨raw.val, target_bound valid.observation observed slot raw upper entry⟩
    have step := valid.steps ((Presentation.semantic_mem_iff valid.observation observed next).mpr
      ⟨slot, raw, lower, upper, entry, rfl⟩)
    obtain ⟨candidateSlot, target, candidateLower, candidateUpper, candidateEntry, same⟩ :=
      (Presentation.semantic_mem_iff valid.candidate _ _).mp step
    have targetImage : target = C.embedding.val.getD raw.val 0#usize := UScalar.eq_of_val_eq same
    exact ⟨candidateSlot, candidateLower, candidateUpper, candidateEntry.trans (congrArg some targetImage)⟩
  · intro closed slot lower upper raw entry
    let next : Fin C.candidate.reachability.frame.worlds.val :=
      ⟨raw.val, target_bound valid.candidate (embedding C valid.toShape observed) slot raw upper entry⟩
    have step := (Presentation.semantic_mem_iff valid.candidate (embedding C valid.toShape observed) next).mpr
      ⟨slot, raw, lower, upper, entry, rfl⟩
    obtain ⟨known, knownStep, knownImage⟩ := valid.closed observed
      ((Presentation.semantic_closed valid.observation observed).trans closed) next step
    obtain ⟨knownSlot, target, knownLower, knownUpper, knownEntry, same⟩ :=
      (Presentation.semantic_mem_iff valid.observation observed known).mp knownStep
    refine ⟨knownSlot, knownLower, knownUpper, target, knownEntry, ?_⟩
    apply UScalar.eq_of_val_eq
    change mapped C target.val = raw.val
    rw [same]
    exact congrArg (fun value : Fin C.candidate.reachability.frame.worlds.val => value.val) knownImage

theorem Shape.embedding_valid {C : completion.Completion} (shape : Shape C) :
    ∀ world, world < C.embedding.val.length → EmbeddingAt C world := by
  intro world inside
  let current : Fin C.observation.reachability.frame.worlds.val :=
    ⟨world, by rwa [shape.size] at inside⟩
  refine ⟨shape.bounded current, ?_⟩
  intro previous earlier same
  have bound : world < C.observation.reachability.frame.worlds.val := current.isLt
  let before : Fin C.observation.reachability.frame.worlds.val := ⟨previous, by omega⟩
  have equal := shape.distinct (a₁ := before) (a₂ := current) (congrArg UScalar.val same)
  have values := congrArg Fin.val equal
  change previous = world at values
  omega

theorem valid_iff_checks (C : completion.Completion)
    (observation : Presentation.Valid C.observation) (candidate : Presentation.Valid C.candidate)
    (vocabulary : C.observation.atoms = C.candidate.atoms)
    (size : C.embedding.val.length = C.observation.reachability.frame.worlds.val) :
    Valid C ↔ (∀ world, world < C.embedding.val.length → EmbeddingAt C world) ∧
      (∀ world, world < C.embedding.val.length → WorldAt C world) := by
  constructor
  · intro valid
    exact ⟨valid.toShape.embedding_valid, valid.worlds⟩
  · rintro ⟨embedding, worlds⟩
    exact valid_of_worlds C (shape_of_embedding C observation candidate vocabulary size embedding) worlds

end Intuit.Countercompletion

/-- info: 'Intuit.Countercompletion.valid_of_worlds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.valid_of_worlds

/-- info: 'Intuit.Countercompletion.Valid.worlds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Valid.worlds

/-- info: 'Intuit.Countercompletion.Shape.embedding_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Shape.embedding_valid

/-- info: 'Intuit.Countercompletion.valid_iff_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.valid_iff_checks
