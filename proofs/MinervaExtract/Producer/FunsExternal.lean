/- Explicit external boundary for the opaque production clock.

   These declarations are not an atomic model. `Producer.Atomic` states the
   state-indexed normal-return relations required of clock calls. Client
   theorems keep mint and receipt capabilities as separate named premises. -/
import Producer.Types

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

@[rust_fun "core::result::{core::result::Result<@T, @E>}::map"]
axiom core.result.Result.map
  {T : Type} {E : Type} {U : Type} {F : Type}
  (fnOnce : core.ops.function.FnOnce F T U) :
  core.result.Result T E → F → Result (core.result.Result U E)

/-- Construction correspondence is part of the checked clock boundary. -/
axiom minerva.kairos.clock.Clock.with_default_config
  {TS : Type} (timeSource : minerva.kairos.time.TimeSource TS) :
  TS → Std.U32 → Result (core.result.Result
    (minerva.kairos.clock.Clock TS) minerva.kairos.clock.error.ClockError)

/-- Spatial identity is immutable for the lifetime of a production clock. -/
axiom minerva.kairos.clock.Clock.station_id
  {TS : Type} (timeSource : minerva.kairos.time.TimeSource TS) :
  minerva.kairos.clock.Clock TS → Result Std.U32

/-- Minting is constrained by `Producer.Atomic.MintRel`. -/
axiom minerva.kairos.clock.Clock.now
  {TS T : Type} (timeSource : minerva.kairos.time.TimeSource TS)
  (toU16 : minerva.kairos.stamp.ToU16 T) :
  minerva.kairos.clock.Clock TS → T → Result minerva.kairos.stamp.Kairos

/-- Receipt advancement is constrained by `Producer.Atomic.ObserveRel`. -/
axiom minerva.kairos.clock.Clock.observe
  {TS : Type} (timeSource : minerva.kairos.time.TimeSource TS) :
  minerva.kairos.clock.Clock TS → minerva.kairos.stamp.Kairos → Result Unit
