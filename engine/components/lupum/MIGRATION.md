# Moving an environment from 0.1.4 to 0.1.5

This is an intentional pre-1.0 source break aligned across `lupum`,
`maximum`, `lupum-plugin`, `maximus`, and `lupi` 0.1.5. Callers staying on
the previous `Component` API should pin `lupum = "=0.1.4"`. This change
does not migrate gateway messages or stored data.

## Replace setup first

| Previous API | Replacement |
| --- | --- |
| `Component` returning a replacement state | `Environment` preparing a `Proposal` and committing a `Delta` |
| `World`, `Resource`, `Plugin`, `Schedule` | `EnvWorld`, `EnvResource`, `EnvPlugin<E>`, `EnvSchedule<E>` |
| `System` registration on the running app | `EnvAppBuilder::{on_admit,on_verify,on_observe,add_view}` |
| Runtime schedule checks | `builder.build()?` returns a sealed `EnvApp` |
| Mandatory `Operation::view` and `select` | `Operation::manifest` and `Input: Into<Action>` |
| `lupum_plugin::Adapter::select` | Under `viewport`, bind controls via `ControlBindings` and call `Adapter::interact` with the committed display revision, control index, `Action`, and `CancelSignal` |
| `view::{Scene,Frame,Layer,Plot,Control}` | `viewport::{ViewportScene,SceneFrame,RenderLayer,Series1D,ViewportControl}` |
| Renderer events in the admitted input | `ViewRequest` for inspection and `ControlBindings` for authorized actions |
| `Camera3d` and raw vertex colors | `ViewportCamera` and `Option<Box<[LinearRgba]>>` |
| `TelemetryLedger` occupying a layer | `SceneFrame::telemetry` with an optional lane per entry |

Use `lupum::prelude::*` alongside `bevy::prelude::*`. The prelude includes
core environment types, RLVR authoring items (including `EpisodeBatch`,
`LaneScore`, `VerifierSession`, and `ExactSum64`), and non-colliding
viewport entry types (`ViewId`, `ViewRequest`, `Presentation`,
`ViewportPolicy`, `SceneBuilder`, `ViewportCamera`, and `OrthoScaling`).
Qualify spatial and scene geometry types through `lupum::viewport`. The
crate no longer exports entire dependencies. Import `Capability` and
`CapabilitySet` from `lupum`, along with `HostPolicy`, `PolicyGrant`,
`PrincipalId`, `ToolPolicy` and `WolfgangConfig` when using `host`. Find
additional task names, episode identifiers and advantage types under
`lupum::rlvr`. Match extensible enums with a fallback that rejects
unsupported input.

Choose concrete types for `State`, `Scratch`, `Action`, `Delta`,
`Observation`, `Certificate`, `Refusal` and `Error`. Keep semantic values
in state. Use `EnvWorld::new(capacity)` when plugins need a bounded set of
resources. Each type has one slot. Use newtypes for distinct roles and
`insert_forkable` for every resource in a branchable world.

Start with `EnvAppBuilder::new(state, scratch, limits, capacity)`. The
capacity bounds the total number of stage and view registrations. With a
seed, implement `Reset` and use `EnvAppBuilder::from_seed` to get both the
builder and first observation. Install each `EnvPlugin` before building.
A failed registration poisons the builder even if a plugin ignores the
error. Successful branches share the sealed schedule.

## Choose the outcome before committing

Admit runs before the solver. The solver reads committed state and an
action and writes its workspace. Verify sees the proposal. A plugin can
return `VerifyAction::Accept`, `Keep` or `Refuse { reason, observation }`.
The first refusal wins. Observe inspects the resulting candidate before
publication. Only accepted candidates expose prepared scratch.

| Event | Solver state | Recorded decision in a verified episode |
| --- | --- | --- |
| Acceptance | Install the delta exactly once | Record the observation, certificate and verdict |
| Refusal | Preserve the previous state | Record the reason, observation and verdict |
| Error, cancellation or discarded candidate | Preserve the previous state | Retain the prior digest, memory, checks and score |

A failing verdict can still describe a valid accepted transition. Enforce
solver invariants before commit. Implement `commit` as an infallible update.
For an explicit `PendingStep`, finish external checks before committing.
Dropping it discards the proposal. Never rely on scratch retaining useful
contents after a refusal, interruption or another lane's step.

Use `u64` for steps and work and `usize` for bytes. An attempt, including
reset, costs one step and one credit before solver work. Charge fixed
costs up front. Reserve variable costs and settle the actual amount.
Dropping a reservation retains its charge. Overruns forfeit the reservation
and poison the attempt. Poll `ctx.checkpoint()` in bounded loops, use
`ctx.split()` while holding a reservation, or share `ctx.cancel()` with
scoped workers. The cancellation callback must be `Sync`.

## Verify typed evidence and replay

Enable `rlvr` for headless training. Give every action, observation,
certificate and refusal a `Canonical` encoding. Keep enum tags and field
order stable. The bulk `f32_slice`, `f64_slice`, `u32_slice` and `u64_slice`
encoders produce the same bytes as the corresponding canonical slices.
Stop expensive traversal when `Encoder::failed()` becomes true. Include
one recording credit per started KiB of framed evidence in the budget.

1. Construct an `Episode` with a bounded record size, stable task identity
   and seed. Implement `Verifier::Memory: Default` for per-episode history.
   Pass the checked sum of `outcome.spent_work()` and `ctx.spent_work()` to
   `Verdict::new`, excluding attempt and recording fees, or publication fails
   with `EpisodeError::Cost`. Return a verdict and replacement memory
   together. Replay starts from the default value.
2. Call `Rubric::check` for up to 64 ordered comparisons. Use unique
   printable ASCII IDs without spaces. Record all applicable checks even
   when an earlier check failed. A failed hard check rules out a passing
   verdict. An invalid comparison poisons the attempt.
3. Inspect `checks()` and `transcript().gate_mask()` after publication.
   Bit zero records the first check. Nonempty rubrics commit IDs, operators,
   hardness, exact measurements, thresholds and pass bits under a v2 domain.
   Empty rubrics preserve the v1 encoding.
4. Use `EpisodeSummary` to separate acceptances and refusals from passed
   and failed verdicts. The first failure is one-based. An empty episode
   never passes. Select `GateMode::AllSteps` to retain any failure or
   `LatestStep` for a horizon verdict. Both modes keep the last graded score.

To unit-test a judge directly, use
`VerifierSession::new(&task, seed, &judge, max_record_bytes)` from
`lupum::rlvr`. Call `verify(&action, &outcome, &mut credits, cancel)` on
typed fixtures. The session provides a metered context and a fresh rubric
for each call. Inspect `checks()`, `memory()` and `transcript()` after
each decision. The fixture supplies solver work. Only recording and
verification draw credits. Use an episode to test solver behavior.

For a comparison, implement `Forkable` on state and keep a bounded action
log per lane outside the group. Pass **one** scratch value to
`ForkGroup::new(base, spec, verifier, scratch, cancel)`. Training and replay
use it sequentially. Use `new_with_factory` for separate workspaces when
needed. Its `FnMut` can capture a pool. Budget both the training allocations
and fresh sequential replay workspaces.

Each branch inherits the base's remaining limits. The owner budgets both
passes across all lanes. Pass one nonempty log per lane to `finish` in
lane order. Divergence prevents publication of the batch, even if the
final states match. The [reservoir example](examples/counterfactual.rs)
exercises this distinction. Inspect `batch.lane_checks(lane)` for the
last replayed rubric. A valid lane with no checks returns an empty slice.
Use the summary for failures on earlier steps.

Use `advantages()` for mean-centered and leave-one-out values. Use
`advantages_with_cost` for a penalty on cumulative recorded work.
Passing lanes rank above failing lanes. Already separated charged scores
are preserved. Reward staging can return `AdvantageError::Storage`. The
optimizer owns its internal allocations.

## Extract views without stepping

Enable `viewport` or the combined `lupum` feature. Register up to 16
unique `ViewId(u16)` keys with `add_view`. The conventional default is
zero. Start a request with `ViewRequest::new(id)` and chain `with_compare`,
`with_slice` or `with_frame_range` as needed. Check domain-specific
limits in the extractor. Reject options you cannot honor. A static view
can call `request.require_default_framing()?` before building the frame.
The host checks the exact request and relies on the extractor to render
the requested content.

Use the same read-only `present` operation on the app, an episode, a group
lane or a pending step. Provide a separate viewer allowance and cancellation
signal. Switching views or comparing projections leaves step budgets and
transcripts alone. A committed extractor sees state, a pending acceptance
also exposes the delta and scratch, and a refusal exposes the reason and
observation without scratch.

Use `SceneBuilder::new(mesh)` to collect channels, layers, measurements
and controls. Reuse the returned indices. To extend an assembled proposal,
use `SceneBuilder::from_frame`. Admission happens separately through
`ViewportScene::decode(frame, &policy)`.

### One mesh per frame

Set independent ceilings in `ViewportPolicy::new(max_bytes, max_items)`.
Bytes use `u32`. Display work uses `u64` so full-resolution volume
budgets can include every pixel, ray step and layer.
A structured grid counts all cells, including masked cells, up to
2,097,152. Lower that ceiling with `max_cells`. An explicit mesh has
independent ceilings of 524,288 vertices and 65,536 simplices. Budget
labels, descriptors, controls and overlays as well as sample payloads.

Declare `BoundaryMode` per axis. A periodic axis still stores the explicit
far seam for vertex, edge and face blocks. For staggered fields, concatenate
X, Y and Z blocks. An edge grows on perpendicular axes and a face grows
along its normal. `scene.field_blocks(channel)` gives checked offsets,
extents and strides in samples. Components are interleaved. Occupancy masks
remain X-fastest.

Declare colors in linear space. Convert quaternion components with
`from_xyzw` instead of relying on byte alignment. Perspective uses infinite
reverse-Z with finite culling distance. Choose `OrthoScaling::FixedVertical`
or `WindowScale` for orthographic framing. Grant volume rendering explicitly
and budget pixels times steps, up to 2,048 steps per pixel.

### Exact measurements and overlays

Use up to 64 `Telemetry` entries with exact `U64`, `I64`, `Bool` or `F64`
values, independently of the 16 render layers. Names must be unique across
fields and measurements. A global entry has `lane: None`. Packing a
`ViewLane` assigns lane numbers to its entries. Verify the lane, name, unit
and value against independent evidence with `verify_telemetry`.

Use `MeshSource::Screen` for a standalone chart. A `Series1D` can draw a
line or bars from `SeriesData::Samples`, or min/max bins from `Envelope`.
Set the horizontal origin and stride, units, vertical scale and offset,
and stored range. Admission charges every sample or bin and its payload.

`ShaderMask::new` accepts `MaskFormat::R8` or `Rgba8` with distinct channel
meanings. Unsigned normalization is the default. Supply signed scales per
channel with `with_encodings`. A crop's stored rectangle includes the rim.
Use `padded_row_bytes(256)` to plan a staging copy. The atlas itself stays
tightly packed. Grant rendering with `allow_shader_mask`. A failed
`verify_mask` rejects the frame. `require_verified_mask(true)` also rejects
missing evidence and frames without any mask.

A `TimeBase` uses an exact rational tick period in seconds. Block `i`
starts at `first_sample + i * block_stride`. Its origin selects a
representative tick within that block. A 48 kHz recording at 125 bins per
second has stride 384. Supply an absolute half-open valid interval to
compare tracks. `common_finalized_interval` requires equal tick periods
and excludes each held tail before intersecting. For a shared timeline,
match mask frame counts and the representative positions of declared clocks.

## Bind a JSON host

Enable `host` for JSON admission. Implement `Operation` with a manifest and
an input convertible into a solver action. Observations and refusal reasons
need only `Serialize` for output. Use `NoRefusal` for an uninhabited reason.
Validate native values before returning a proposal. The host streams JSON
directly into a fallibly reserved buffer bounded by the remaining byte ceiling,
a 64-level JSON container nesting cap, and a separate 64-level recursion guard
for transparent `Option::Some` and newtype wrappers (failing closed with
`RolloutError::Size` or `RolloutError::Output` before allocating oversized
buffers) and rejects
non-finite `f32` and `f64` values with `RolloutError::Output` rather than
emitting JSON `null` (if you convert measurements into `serde_json::Value`
first, validate them before conversion because `serde_json::Value` maps
non-finite floats to `null` before serialization). The host checks the
serialized bytes and rejects masking that changes object keys or value types.
Never export raw receipts or native error chains. Use the redacted host
diagnostics at the boundary.

* `trusted_native` starts with unit scratch. Use `trusted_native_app` for a
  configured app.
* `trusted_native_from_seed` starts a headless rollout with a checked
  `ReceiptOutcome::Reset` at revision zero. Tool admission checks the exact
  decimal seed. Reset consumes an attempt and metered work.
* For a seeded display, pass `viewport::SeedViewport { views, policy,
  bindings }` to `trusted_native_from_seed_with_viewport`. Each entry of
  `views` pairs a `ViewId` with a `ViewExtractor`. The view receives
  `viewport::Presentation::Committed` at revision zero. The configured
  controls become usable after the first displayed settlement.
* `trusted_native_with_viewport` installs a separate display policy and
  view-specific `ControlBindings`. Grant controls explicitly. A parameter
  uses binary64 bounds and named units. A `Choice` pairs a zero-based
  ordinal with a host-approved maximum count. Boxed mappings can capture
  configuration and reject unsupported choices.

Call `prepare_checked` before publication. Admission spends the attempt
even on denial. On refusal the checked reason and observation share one
byte ceiling both before and after masking. Inspect the checked fields with
`PendingSettlement::outcome()`. Masking either field disables display.
Every refusal preserves any prior display restriction on unchanged state.
A preview can read the previous state, so a masked state must first be
replaced by a committed, unmasked acceptance before display resumes.
If presentation is mandatory while the restriction is active, no subsequent
settlement can commit. Start a new rollout under an appropriate grant.
Every committed decision advances the revision. With `rlvr`,
`Group::score` scores the current receipt once. Verifier errors allow retry.
`rlvr::Encoder::field` and bulk slice encoders enforce a 64-level nesting cap.

Read-only `present` never grants control or capture permission. Call
`stage_presentation` to select an admitted view for publication. Inspect
`staged_scene()` before commit and `displayed()` afterwards. Pass the exact
displayed revision to `interact`. A later headless commit clears the grants.

For cancellation through publication use `Rollout::prepare_checked` or
`Rollout::interact_checked`. The plugin equivalents are `Adapter::call_checked`
and, replacing the removed `Adapter::select` under the `viewport` feature,
`Adapter::interact` (taking the committed display revision, a bound control
index, an `Action`, and a `CancelSignal`). The signal passed to
`stage_presentation` covers extraction and admission only. Finish cleanup and
check host cancellation before committing.

A viewport policy checks requested frames. To make evidence mandatory,
set `require_presentation(request)` and stage that exact request. Use
`verify_evidence` to check a private candidate, policy-checked fields and
any staged frame before every subsequent settlement. Handle the result of
`pending.commit()?`. Denial, cancellation and dropped settlements preserve
the last committed state, receipt and display.

## Applying the contract to simulation workloads

| Workload | Implementation choice |
| --- | --- |
| navier | Keep `(x * ny + y) * nz + z` with `FieldLayout::ZFastest`. Move accumulated judge totals into verifier memory and publish heat as exact global telemetry. |
| mhd | Keep `x + nx * (y + ny * z)` with `XFastest`. Use `PairedView` or grouped lanes with local indices, `compare_lanes` and shared overlays. Supply independent `verify_flux` evidence and require pinned flux for every channel when needed. |
| helena | Assign separate view IDs to projections. Keep calibrated series and temporal masks on their integer clocks and compare finalized intervals only. |
| fusion | Select meshes through separate views. Keep site classifications and optical transfer functions in the renderer. |
