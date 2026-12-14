/- Producer contacts indexed by the admitted frontier execution they refine. -/
import Hlc.FrontierFamily
import Producer.Proofs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Producer.Frontier

open VersionVector.CausalLabels

/-- Atomic endpoint agreement for one admitted receipt step.

This explicit refinement permits retries but requires their normal return to
match the admitted endpoint. Ownership and source shape do not imply it. -/
structure ObservationAlignment
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before : Hlc.FrontierFamily.ProducerState roster owner}
    {key : Hlc.FrontierFamily.ProbeKey p m}
    (step : Hlc.FrontierFamily.ReceiveStep roster fits common before key)
    (atomicBefore : Atomic.Snapshot) : Prop where
  position : ∀ atomicAfter,
    Atomic.ObserveRel atomicBefore atomicAfter step.clockStep.reading
        (common.remote key).pair →
      atomicAfter.position = step.after.clock

/-- One generated Producer receipt aligned with one admitted frontier step. -/
structure Observation
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before : Hlc.FrontierFamily.ProducerState roster owner}
    {key : Hlc.FrontierFamily.ProbeKey p m}
    (step : Hlc.FrontierFamily.ReceiveStep roster fits common before key)
    (event : UnitEvent)
    (sourceBefore sourceAfter : OwnedProducer)
    (atomicBefore atomicAfter : Atomic.Snapshot) : Prop where
  sourceBeforeKnowledge : sourceBefore.knowledge = before.vector
  sourceAfterKnowledge : sourceAfter.knowledge = step.vectorAfter
  atomicBeforePosition : atomicBefore.position = before.clock
  returned :
    minerva.metis.producer.producer_clock_observe_extraction_root
      sourceBefore event = ok (sourceAfter, event)
  stampPosition : Atomic.StampPosition event.stamp (common.remote key).pair
  transition : Atomic.ObserveRel atomicBefore atomicAfter
    step.clockStep.reading (common.remote key).pair
  atomicAfterPosition : atomicAfter.position = step.after.clock

/-- Build an aligned receipt from the opaque-clock capability and source return. -/
theorem Observation.ofConformance
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before : Hlc.FrontierFamily.ProducerState roster owner}
    {key : Hlc.FrontierFamily.ProbeKey p m}
    (step : Hlc.FrontierFamily.ReceiveStep roster fits common before key)
    (sourceBefore sourceAfter : OwnedProducer)
    (atomicBefore : Atomic.Snapshot) (event : UnitEvent)
    (sourceBeforeKnowledge : sourceBefore.knowledge = before.vector)
    (sourceAfterKnowledge : sourceAfter.knowledge = step.vectorAfter)
    (atomicBeforePosition : atomicBefore.position = before.clock)
    (laws : ObservationConformance sourceBefore.clock atomicBefore
      step.clockStep.reading)
    (alignment : ObservationAlignment step atomicBefore)
    (stampPosition : Atomic.StampPosition event.stamp
      (common.remote key).pair)
    (returned :
      minerva.metis.producer.producer_clock_observe_extraction_root
        sourceBefore event = ok (sourceAfter, event)) :
    ∃ atomicAfter,
      Observation step event sourceBefore sourceAfter atomicBefore atomicAfter := by
  rcases observe_stamp_observeRel sourceBefore sourceAfter atomicBefore
      step.clockStep.reading laws event (common.remote key).pair stampPosition
      returned with ⟨atomicAfter, transition⟩
  exact ⟨atomicAfter, {
    sourceBeforeKnowledge
    sourceAfterKnowledge
    atomicBeforePosition
    returned
    stampPosition
    transition
    atomicAfterPosition := alignment.position atomicAfter transition
  }⟩

/-- The full event dependency merge reaches the same vector as the admitted step. -/
theorem Observation.mergesKnowledge
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before : Hlc.FrontierFamily.ProducerState roster owner}
    {key : Hlc.FrontierFamily.ProbeKey p m}
    {step : Hlc.FrontierFamily.ReceiveStep roster fits common before key}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot}
    {event : UnitEvent}
    (observation : Observation step event sourceBefore sourceAfter
      atomicBefore atomicAfter) :
    minerva.metis.version_vector.lattice.VersionVector.merge
      before.vector event.deps = ok step.vectorAfter := by
  have merged := observe_merges_knowledge sourceBefore sourceAfter
    event observation.returned
  rwa [observation.sourceBeforeKnowledge,
    observation.sourceAfterKnowledge] at merged

/-- A generated receipt preserves the opaque owned Clock value. -/
theorem Observation.preservesClock
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before : Hlc.FrontierFamily.ProducerState roster owner}
    {key : Hlc.FrontierFamily.ProbeKey p m}
    {step : Hlc.FrontierFamily.ReceiveStep roster fits common before key}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot}
    {event : UnitEvent}
    (observation : Observation step event sourceBefore sourceAfter
      atomicBefore atomicAfter) :
    sourceAfter.clock = sourceBefore.clock :=
  observe_preserves_clock sourceBefore sourceAfter event
    observation.returned

/-- Source and atomic receipt execution indexed by one exact joint run. -/
inductive Run
    {Author : Type} {p owner : Author} {m : Nat}
    (roster : RosterEmbedding Author) (fits : m < 2 ^ 64)
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    (common : Hlc.FrontierFamily.CommonProbes p m target seed) :
    {before after : Hlc.FrontierFamily.ProducerState roster owner} →
    {keys : List (Hlc.FrontierFamily.ProbeKey p m)} →
    Hlc.FrontierFamily.JointRun roster fits common before keys after →
    OwnedProducer → Atomic.Snapshot → OwnedProducer → Atomic.Snapshot → Type
  | nil (state : Hlc.FrontierFamily.ProducerState roster owner)
      (source : OwnedProducer) (atomic : Atomic.Snapshot)
      (sourceKnowledge : source.knowledge = state.vector)
      (atomicPosition : atomic.position = state.clock) :
      Run roster fits common (.nil state) source atomic source atomic
  | cons
      {before after : Hlc.FrontierFamily.ProducerState roster owner}
      {key : Hlc.FrontierFamily.ProbeKey p m}
      {keys : List (Hlc.FrontierFamily.ProbeKey p m)}
      (step : Hlc.FrontierFamily.ReceiveStep roster fits common before key)
      (rest : Hlc.FrontierFamily.JointRun roster fits common
        step.after keys after)
      {sourceBefore sourceMiddle sourceAfter : OwnedProducer}
      {atomicBefore atomicMiddle atomicAfter : Atomic.Snapshot}
      (event : UnitEvent)
      (observation : Observation step event sourceBefore sourceMiddle
        atomicBefore atomicMiddle)
      (tail : Run roster fits common rest sourceMiddle atomicMiddle
        sourceAfter atomicAfter) :
      Run roster fits common (.cons step rest) sourceBefore atomicBefore
        sourceAfter atomicAfter

/-- The first source producer represents the joint run's initial vector. -/
theorem Run.initialKnowledge
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before after : Hlc.FrontierFamily.ProducerState roster owner}
    {keys : List (Hlc.FrontierFamily.ProbeKey p m)}
    {joint : Hlc.FrontierFamily.JointRun roster fits common before keys after}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot}
    (run : Run roster fits common joint sourceBefore atomicBefore
      sourceAfter atomicAfter) :
    sourceBefore.knowledge = before.vector := by
  cases run with
  | nil _ _ _ sourceKnowledge _ => exact sourceKnowledge
  | cons _ _ _ observation _ => exact observation.sourceBeforeKnowledge

/-- The final source producer represents the joint run's final vector. -/
theorem Run.finalKnowledge
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before after : Hlc.FrontierFamily.ProducerState roster owner}
    {keys : List (Hlc.FrontierFamily.ProbeKey p m)}
    {joint : Hlc.FrontierFamily.JointRun roster fits common before keys after}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot}
    (run : Run roster fits common joint sourceBefore atomicBefore
      sourceAfter atomicAfter) :
    sourceAfter.knowledge = after.vector := by
  induction run with
  | nil _ _ _ sourceKnowledge _ => exact sourceKnowledge
  | cons _ _ _ _ tail ih => exact ih

/-- The initial atomic snapshot is the joint run's initial clock position. -/
theorem Run.initialPosition
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before after : Hlc.FrontierFamily.ProducerState roster owner}
    {keys : List (Hlc.FrontierFamily.ProbeKey p m)}
    {joint : Hlc.FrontierFamily.JointRun roster fits common before keys after}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot}
    (run : Run roster fits common joint sourceBefore atomicBefore
      sourceAfter atomicAfter) :
    atomicBefore.position = before.clock := by
  cases run with
  | nil _ _ _ _ atomicPosition => exact atomicPosition
  | cons _ _ _ observation _ => exact observation.atomicBeforePosition

/-- The final atomic snapshot is the joint run's final clock position. -/
theorem Run.finalPosition
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before after : Hlc.FrontierFamily.ProducerState roster owner}
    {keys : List (Hlc.FrontierFamily.ProbeKey p m)}
    {joint : Hlc.FrontierFamily.JointRun roster fits common before keys after}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot}
    (run : Run roster fits common joint sourceBefore atomicBefore
      sourceAfter atomicAfter) :
    atomicAfter.position = after.clock := by
  induction run with
  | nil _ _ _ _ atomicPosition => exact atomicPosition
  | cons _ _ _ _ tail ih => exact ih

/-- Every receipt in a joint run preserves the same opaque Clock value. -/
theorem Run.preservesClock
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before after : Hlc.FrontierFamily.ProducerState roster owner}
    {keys : List (Hlc.FrontierFamily.ProbeKey p m)}
    {joint : Hlc.FrontierFamily.JointRun roster fits common before keys after}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot}
    (run : Run roster fits common joint sourceBefore atomicBefore
      sourceAfter atomicAfter) :
    sourceAfter.clock = sourceBefore.clock := by
  induction run with
  | nil => rfl
  | cons _ _ _ observation _ ih =>
      exact ih.trans observation.preservesClock

/-- Producer execution of exactly one branch's admitted receipt schedule. -/
abbrev BranchRun
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    (branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier)
    (sourceBefore : OwnedProducer) (atomicBefore : Atomic.Snapshot)
    (sourceAfter : OwnedProducer) (atomicAfter : Atomic.Snapshot) :=
  Run roster fits common branch.receipts sourceBefore atomicBefore
    sourceAfter atomicAfter

/-- Atomic endpoint agreement for one admitted branch mint.

The denotational stamp and opaque return do not identify the hidden atomic
post-state without this refinement. -/
structure MintAlignment
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    (branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier)
    (atomicBefore : Atomic.Snapshot) (kairotic : Std.U16)
    (event : UnitEvent) : Prop where
  position : ∀ atomicAfter,
    Atomic.MintRel atomicBefore atomicAfter target (roster.station p)
        kairotic event.stamp →
      atomicAfter.position = some (target, 0#u16)

/-- One generated final mint aligned with the branch's denotational stamp. -/
structure Mint
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    (branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier)
    (sourceBefore sourceAfter : OwnedProducer)
    (atomicBefore atomicAfter : Atomic.Snapshot)
    (kairotic : Std.U16) (event : UnitEvent) : Prop where
  sourceBeforeKnowledge : sourceBefore.knowledge = branch.beforeFinal.vector
  atomicBeforePosition : atomicBefore.position = branch.beforeFinal.clock
  returned : minerva.metis.producer.producer_clock_produce_extraction_root
    sourceBefore kairotic = ok (sourceAfter, event)
  branchStamp : branch.stamp kairotic = ok event.stamp
  transition : Atomic.MintRel atomicBefore atomicAfter target
    (roster.station p) kairotic event.stamp
  atomicAfterPosition : atomicAfter.position = some (target, 0#u16)

/-- Build a final mint from Clock conformance and denotational stamp agreement. -/
theorem Mint.ofConformance
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    (branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier)
    (sourceBefore sourceAfter : OwnedProducer)
    (atomicBefore : Atomic.Snapshot) (kairotic : Std.U16)
    (event : UnitEvent)
    (sourceBeforeKnowledge : sourceBefore.knowledge = branch.beforeFinal.vector)
    (atomicBeforePosition : atomicBefore.position = branch.beforeFinal.clock)
    (laws : ClockConformance sourceBefore.clock atomicBefore target
      (roster.station p))
    (returned : minerva.metis.producer.producer_clock_produce_extraction_root
      sourceBefore kairotic = ok (sourceAfter, event))
    (branchStamp : branch.stamp kairotic = ok event.stamp)
    (alignment : MintAlignment branch atomicBefore kairotic event) :
    ∃ atomicAfter,
      Mint branch sourceBefore sourceAfter atomicBefore atomicAfter kairotic
        event := by
  rcases produce_stamp_mintRel sourceBefore sourceAfter atomicBefore target
      (roster.station p) laws kairotic event returned with
    ⟨atomicAfter, transition⟩
  exact ⟨atomicAfter, {
    sourceBeforeKnowledge
    atomicBeforePosition
    returned
    branchStamp
    transition
    atomicAfterPosition := alignment.position atomicAfter transition
  }⟩

/-- The final source event carries the branch's complete canonical identity. -/
theorem Mint.packed
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    {branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot} {kairotic : Std.U16}
    {event : UnitEvent}
    (mint : Mint branch sourceBefore sourceAfter atomicBefore atomicAfter
      kairotic event) :
    minerva.kairos.stamp.Kairos.new
      minerva.U16.Insts.MinervaKairosStampToU16
      target 0#u16 (roster.station p) kairotic = ok event.stamp := by
  rw [← branch.stamp_eq_packed kairotic]
  exact mint.branchStamp

/-- The final source event snapshots the returned producer knowledge. -/
theorem Mint.snapshotsKnowledge
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    {branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot} {kairotic : Std.U16}
    {event : UnitEvent}
    (mint : Mint branch sourceBefore sourceAfter atomicBefore atomicAfter
      kairotic event) :
    event.deps = sourceAfter.knowledge :=
  produce_snapshots_returned_knowledge sourceBefore sourceAfter kairotic
    event mint.returned

/-- A generated final mint preserves the opaque owned Clock value. -/
theorem Mint.preservesClock
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    {branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot} {kairotic : Std.U16}
    {event : UnitEvent}
    (mint : Mint branch sourceBefore sourceAfter atomicBefore atomicAfter
      kairotic event) :
    sourceAfter.clock = sourceBefore.clock :=
  produce_preserves_clock sourceBefore sourceAfter kairotic event mint.returned

/-- The final atomic snapshot is the branch's canonical mint position. -/
theorem Mint.finalPosition
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    {branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier}
    {sourceBefore sourceAfter : OwnedProducer}
    {atomicBefore atomicAfter : Atomic.Snapshot} {kairotic : Std.U16}
    {event : UnitEvent}
    (mint : Mint branch sourceBefore sourceAfter atomicBefore atomicAfter
      kairotic event) :
    atomicAfter.position = some (target, 0#u16) :=
  mint.atomicAfterPosition

/-- Complete generated Producer execution for one admitted frontier branch. -/
structure BranchExecution
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    (branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier)
    (sourceInitial sourceBeforeMint sourceAfterMint : OwnedProducer)
    (atomicInitial atomicBeforeMint atomicAfterMint : Atomic.Snapshot)
    (kairotic : Std.U16) where
  receipts : BranchRun branch sourceInitial atomicInitial sourceBeforeMint
    atomicBeforeMint
  event : UnitEvent
  mint : Mint branch sourceBeforeMint sourceAfterMint atomicBeforeMint
    atomicAfterMint kairotic event

/-- The complete branch execution preserves one opaque owned Clock value. -/
theorem BranchExecution.preservesClock
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    {branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier}
    {sourceInitial sourceBeforeMint sourceAfterMint : OwnedProducer}
    {atomicInitial atomicBeforeMint atomicAfterMint : Atomic.Snapshot}
    {kairotic : Std.U16}
    (execution : BranchExecution branch sourceInitial sourceBeforeMint
      sourceAfterMint atomicInitial atomicBeforeMint atomicAfterMint kairotic) :
    sourceAfterMint.clock = sourceInitial.clock :=
  execution.mint.preservesClock.trans execution.receipts.preservesClock

/-- The complete branch execution mints the canonical common identity. -/
theorem BranchExecution.packed
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    {branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier}
    {sourceInitial sourceBeforeMint sourceAfterMint : OwnedProducer}
    {atomicInitial atomicBeforeMint atomicAfterMint : Atomic.Snapshot}
    {kairotic : Std.U16}
    (execution : BranchExecution branch sourceInitial sourceBeforeMint
      sourceAfterMint atomicInitial atomicBeforeMint atomicAfterMint kairotic) :
    minerva.kairos.stamp.Kairos.new
      minerva.U16.Insts.MinervaKairosStampToU16
      target 0#u16 (roster.station p) kairotic =
        ok execution.event.stamp :=
  execution.mint.packed

/-- The complete execution ends at the canonical mint position. -/
theorem BranchExecution.finalPosition
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    {branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier}
    {sourceInitial sourceBeforeMint sourceAfterMint : OwnedProducer}
    {atomicInitial atomicBeforeMint atomicAfterMint : Atomic.Snapshot}
    {kairotic : Std.U16}
    (execution : BranchExecution branch sourceInitial sourceBeforeMint
      sourceAfterMint atomicInitial atomicBeforeMint atomicAfterMint kairotic) :
    atomicAfterMint.position = some (target, 0#u16) :=
  execution.mint.finalPosition

/-! Receipt, mint, and complete execution footprints remain distinct. -/

/-- info: 'Producer.Frontier.Observation.ofConformance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Observation.ofConformance

/-- info: 'Producer.Frontier.Observation.mergesKnowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Observation.mergesKnowledge

/-- info: 'Producer.Frontier.Observation.preservesClock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Observation.preservesClock

/-- info: 'Producer.Frontier.Run.initialKnowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Run.initialKnowledge

/-- info: 'Producer.Frontier.Run.finalKnowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Run.finalKnowledge

/-- info: 'Producer.Frontier.Run.initialPosition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Run.initialPosition

/-- info: 'Producer.Frontier.Run.finalPosition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Run.finalPosition

/-- info: 'Producer.Frontier.Run.preservesClock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Run.preservesClock

/-- info: 'Producer.Frontier.Mint.ofConformance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms Mint.ofConformance

/-- info: 'Producer.Frontier.Mint.packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms Mint.packed

/-- info: 'Producer.Frontier.Mint.snapshotsKnowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms Mint.snapshotsKnowledge

/-- info: 'Producer.Frontier.Mint.preservesClock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms Mint.preservesClock

/-- info: 'Producer.Frontier.Mint.finalPosition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms Mint.finalPosition

/-- info: 'Producer.Frontier.BranchExecution.preservesClock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.observe,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms BranchExecution.preservesClock

/-- info: 'Producer.Frontier.BranchExecution.packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.observe,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms BranchExecution.packed

/-- info: 'Producer.Frontier.BranchExecution.finalPosition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.observe,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms BranchExecution.finalPosition

end Producer.Frontier
