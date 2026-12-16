# lupum

Deterministic model-routing gateway with metered execution, RLVR verification,
policy evaluation, and crash-safe replayable logs, backed by the `#![no_std]`
kernels `loup`, `lupe`, `lupo`, and `loopem`.

## Install

Download prebuilt releases and checksums from
[lupum.io/downloads](https://lupum.io/downloads/), or install from crates.io:

```sh
cargo install lupum
```

Python and Node.js bindings for the same gateway engine are published as
`pip install lupum` ([PyPI](https://pypi.org/project/lupum/)) and
`npm install lupum` ([npm](https://www.npmjs.com/package/lupum)).

## Run locally

```sh
# Built-in deterministic defaults on 127.0.0.1:8080
lupum

# Or with an explicit JSON configuration
LUPUM_BIND=127.0.0.1:8080 LUPUM_CONFIG=../examples/local-gateway.json lupum
```

## HTTP / SSE API

- `GET /healthz`: epoch, committed offset, and active policy version
- `POST /v1/messages`: single routed, metered, verified turn with idempotent deduplication
- `POST /v1/autopilot/runs`: bounded closed-loop execution with spend and failure guards
- `GET /v1/episodes` and `GET /v1/episodes/export.jsonl`: replayable episode log queries
- `GET /v1/log`: raw partitioned log range reads
- `POST /v1/optimizer/evaluate`: exact group advantage estimation (`lupo`) and safety-gated promotion
- `POST /v1/wolfgang/inspect`: deterministic cybersecurity inspection (sensitive-data masking, prompt-injection heuristics, exploit signature scanning)
- `GET /v1/diagnostics/network`: live agent-to-agent routing health, failover diversity, RLVR pass rates, subscriber backpressure, and security boundary status
- `POST /v1/diagnostics/route-probe`: deterministic dry-run route selection and Polis data-governance evaluation (either via an explicit envelope or live `polis_thread_id`)
- `GET /v1/polis/atlas`, `GET /v1/polis/threads`, `GET /v1/polis/threads/{id}`: stateless `PolisAtlas` repository tallies, cross-repo dependency edges, claim folds, and thread views
- `GET /v1/polis/charters`: active declarative Polis charter policies (allowed providers/routes, egress policy, mandatory verifiers, token ceilings, unopposed/dependency gates)
- `GET /v1/polis/audit/verify` and `GET /v1/polis/export.jsonl`: tamper-evident SHA-256 hash-chain verification and NDJSON compliance/SIEM audit export
- `GET /v1/polis/replica` and `POST /v1/polis/sync`: multi-replica causal frontier exchange with fail-closed content digest checks, idempotent dot deduplication, and atomic same-dot conflict refusal
- `POST /v1/polis/facts`: append immutable hash-chained Polis coordination facts (`Petition`, `Response`, `Disposition`, `Dependency`, `Attention`, `Claim`, `Withdrawal`, `Inquiry`, `Dispatch`, `Report`) with automatic `wolfgang` secret scrubbing
- `POST /v1/polis/inquiries/dispatch`: enforce live Polis charter & egress policy, execute a routed RLVR turn, and append SHA-256 `Dispatch` + `Report` facts atomically
- `GET /v1/marcellus/challenges` and `GET /v1/marcellus/challenges/{id}`: built-in `max`, `navier`, and `mhd` design RLVR benchmarks with structured LLM prompt blueprints
- `POST /v1/marcellus/design/evaluate`: execute deterministic `ExactSum64` KCL/Tellegen circuit analysis + analytical adjoint sensitivities (`max`), CFL/TVD conservative ring transport (`navier`), or coupled Hartmann MHD energy ledgers (`mhd`) against built-in, custom, or standalone targets
- `POST /v1/marcellus/design/refine` and `POST /v1/marcellus/rlvr/refine-loop`: physics-guided adjoint Levenberg-Marquardt circuit refinement (with conductance-preserving area widening and Faraday B-field synthesis), optionally recording every refinement iteration through `lupum` -> `loup` -> `lupo`
- `POST /v1/marcellus/rlvr/run`: run a closed-loop multi-route Marcellus RLVR campaign directly into `lupo`'s `ExactSum64` GRPO z-score / RLOO advantage estimator and safety-gated policy promoter
- `GET /v1/helena/challenges`, `POST /v1/helena/design/evaluate`, `POST /v1/helena/design/wav`, `POST /v1/helena/design/refine`, `POST /v1/helena/alert/synthesize`, `POST /v1/helena/rlvr/run`: Helena data-to-waveform synthesis, 4-band Walsh-Haar + MR-STFT audio verification, RIFF/WAVE PCM-16 export, operational acoustic alerting, and closed-loop `lupo` audio/voice RLVR optimization
- `GET /v1/plethos/synopsis`, `GET/PUT/HEAD/DELETE /v1/s3/{bucket}/{key}`: capability-gated Pinax archive, slim S3-compatible object storage, and Cloudflare R2 write-through + read-through LRU hot caching
- `GET /v1/kalos/status`, `POST /v1/kalos/analyze/document`, `POST /v1/kalos/analyze/media`: bounded structural inspection for Typst/AsciiDoc/Markdown/LaTeX documents, PNG/JPEG/WebP/PDF/DOCX, and ISO BMFF MP4 video tracks
- `GET /v1/atlantic/stations`, `POST /v1/atlantic/stokes/solve`, `POST /v1/atlantic/buoy/replay`: irreversible autonomous coastal actuation with `in_doubt` fencing, 3D periodic Stokes flow solver, and 72h coastal buoy drift replay
- `GET /v1/finance/sample`, `POST /v1/finance/analyze`: GAAP accounting checks, DuPont/ROIC ratios, and 2-stage DCF/RI valuation
- `GET /v1/fabric/topology`, `POST /v1/fabric/route`, `POST /v1/fabric/links/status`: NVLink/PCIe/RDMA/Ethernet shortest-path and link-disjoint backup accelerator routing
- `POST /v1/ci/audit` & `GET/POST /v1/parliament/*`: SPDX license, Rust safety, and Lean 4 `sorry`/axiom CI proof gate plus constitutional weighted quorum voting
- `POST /v1/attest/sign`, `POST /v1/attest/verify`, `POST /v1/attest/sbom`: HMAC-SHA256 SLSA provenance envelopes with SHA-256 Merkle proofs, optional Plethos/R2 archival, and CycloneDX 1.5 JSON SBOM extraction (also available offline via `lupum sbom <manifest>`)
- `GET /v1/data/sample`, `POST /v1/data/analyze`: bounded CSV schema profiling, equality filtering, SQL-style group-by aggregation, and keyed SHA-256 PII pseudonymization
- `GET /v1/search/stats`, `POST /v1/search/index`, `POST /v1/search/query`: stateful Okapi BM25 RAG search index with automatic Wolfgang secret redaction on ingest
- `POST /v1/ops/slo/evaluate`, `POST /v1/ops/chaos/drill`: multi-window SRE SLO error-budget burn-rate guard (triggering Helena acoustic alerts on critical burn) and 4-scenario deterministic chaos drills
- `GET /v1/openapi.json`: machine-readable OpenAPI 3.1 specification (55 routes)
- `GET /v1/metrics`: partition, route, budget, and verifier telemetry
- `GET /v1/stream`: live server-sent event stream

## Cybersecurity (`lupum::wolfgang`)

`lupum::wolfgang` provides optional, bounded linear-time security inspection at the gateway
networking boundary and as an RLVR verifier (`{"kind": "wolfgang_security"}`):

- **Sensitive-data masking:** Redacts PEM private keys, provider API keys, JWTs, inline bearer tokens, Luhn-validated payment cards, US SSNs, and (opt-in) email addresses before provider dispatch and WAL persistence.
- **Prompt-injection heuristics:** Detects instruction overrides, system-role boundary spoofing, prompt/environment exfiltration directives, and Unicode bidirectional/invisible smuggling.
- **Exploit scanning:** Positively identifies curated exploit signatures including JNDI/Log4Shell, directory traversal, shell command injection/reverse shells, SQL injection tautologies, cloud metadata SSRF endpoints, and XSS script markers.

## Marcellus Physics & Circuit Design RLVR (`lupum::marcellus`: `max`, `navier`, `mhd`)

`lupum::marcellus` provides both receipt verification (`MarcellusPhysicsVerifier`)
and executable, shaped-reward RLVR design environments (`MarcellusDesignVerifier`)
directly connected to `lupo`'s `ExactSum64` GRPO/RLOO route optimizer without
pulling AGPL solver crates into the MIT/Apache-2.0 gateway:

- **`max` Circuit Design (`solve_circuit_design`):** Solves orthogonal finite-volume
  conducting networks (`J = sigma(-grad(phi) + u x B)`) via pivoted KCL nodal analysis,
  verifying Kirchhoff continuity, Tellegen power balance, Ohmic heat, face current
  density, and Faraday motional-EMF power extraction while emitting actionable repair
  hints and ready-to-compile `marcellus::max::Circuit` Rust code.
- **`navier` Conservative Transport (`solve_navier_transport`):** Evaluates 1D periodic
  finite-volume advection-diffusion rollouts for CFL/Fourier positivity and exact
  discrete mass conservation.
- **`mhd` Hartmann Braking (`solve_mhd_channel`):** Evaluates coupled backward-Euler
  quasi-static MHD kinetic-energy damping and discrete energy ledger closure.
- **Closed-loop `lupo` Campaigns (`POST /v1/marcellus/rlvr/run`):** Executes multi-route
  rollouts verified by `MarcellusDesignVerifier`, computes exact GRPO centered and RLOO
  leave-one-out advantages, and safety-gates live route policy promotion.
See `../examples/marcellus-physics-rlvr-gateway.json` for a complete multi-solver
RLVR gateway configuration.

## Polis Coordination & Data Governance (`lupum::polis`)

`lupum::polis` embeds an append-only, bounded Polis coordination fact ledger and
stateless `PolisAtlas` projection directly inside the MIT/Apache-2.0 gateway:

- **10 immutable fact families:** `Petition`, `Response`, `Disposition`,
  `Dependency`, `Attention`, `Claim`, `Withdrawal`, `Inquiry`, `Dispatch`, and
  `Report`.
- **Stateless deterministic folds:** Repository tallies, cross-repo dependency
  edges, cycle-safe dependency closures, author-scoped claim withdrawals
  (claims are strictly non-authoritative observations), and collision-preserving
  inquiry registers.
- **Governed inquiry dispatch:** `POST /v1/polis/inquiries/dispatch` enforces
  classification egress boundaries and `wolfgang` masking before routing, then
  binds the resulting RLVR episode to immutable SHA-256 `Dispatch` and `Report`
  facts.

- **Declarative Charter Policy Enforcement:** `PolisCharterPolicy` rules enforce
  provider/route egress boundaries (`Restricted` local-only, `Confidential`
  masking + egress gates), mandatory RLVR verifiers, output token ceilings, and
  unopposed/dependency gates at runtime across both `POST /v1/messages` (with
  `polis_thread_id`) and `POST /v1/polis/inquiries/dispatch`.
- **Tamper-Evident Hash Chain & Multi-Replica Sync:** Every fact carries a
  replica-invariant `content_sha256` and linear `chain_sha256` (with optional
  crash-safe NDJSON `journal_path`), auditable via `GET /v1/polis/audit/verify`,
  exportable via `GET /v1/polis/export.jsonl`, and replicable across cloud
  nodes via `POST /v1/polis/sync` with atomic same-dot conflict refusal.

## Helena Audio, Voice & Alerting RLVR (`lupum::helena`)

`lupum::helena` extends `lupum` and `lupo` beyond text and code into multimodal
audio waveform synthesis, voice formants, acoustic alerting, and FSK signaling
without pulling AGPL dependencies into the MIT/Apache-2.0 gateway:

- **4-Band Walsh-Haar Wavelet Packet & `ExactSum64` Parseval Proof:** Exact
  energy conservation and perfect reconstruction across `Low`, `LowMid`,
  `HighMid`, and `High` subbands.
- **Multi-Resolution Periodic-Hann STFT (`mr_stft_distance`):** Spectral
  Convergence + Log-Magnitude L1 reconstruction metrics across `[256, 512, 1024]`
  rungs, dominant spectral peak detection, clipping/DC/click safety checks, and
  standards-compliant RIFF/WAVE PCM-16 export (`POST /v1/helena/design/wav`).
- **Voice, Alerting & `lupo` RLVR (`POST /v1/helena/rlvr/run`):** Built-in
  benchmarks for SLA alerting beacons, vocal-tract formant vowels, binary FSK
  telemetry chirps, and Haar band sculpting feeding directly into `lupo`'s
  `ExactSum64` GRPO/RLOO route optimizer, plus operational alert synthesis
  (`POST /v1/helena/alert/synthesize`) for `wolfgang`, `polis`, `lupo`, and
  `marcellus` events.
- **Live Acoustic Notification Engine & Model-Configurable Interaction Chimes
  (`/v1/helena/notifications`, `/v1/helena/notifications/profile`,
  `/v1/helena/notify`):** Automatically synthesizes and broadcasts
  `PipelineEvent::AcousticNotification` cues over `GET /v1/stream` when Polis
  threads become `Contested`, peer sync rejects a same-dot conflict, Wolfgang
  blocks ingress, Ethos flags misalignment, `lupo` promotes a policy, or an
  agent/autopilot requests operator input. Distinguishes urgent conflict alerts
  from a calm, non-warning `user_interaction_needed` chime whose waveform can be
  configured by models or operators (curated presets or custom
  `AudioSignalSpec`) with fail-closed clipping, DC-offset, edge-click, and Haar
  Parseval safety checks.

## Ethos Decision Auditing & Misalignment Detection (`lupum::ethos`)

`lupum::ethos` embeds Aristotelian decision auditing, character-verdict folds,
and behavioral misalignment detection directly into the MIT/Apache-2.0 gateway
(mirroring `ethos` without pulling AGPL dependencies):

- **Closed Nicomachean Catalogue (`GET /v1/ethos/catalogue`):** 9 virtue triads
  (`Courage`, `Temperance`, `Generosity`, `Magnificence`, `Magnanimity`,
  `GoodTemper`, `Truthfulness`, `Wittiness`, `Friendliness`) plus the `Justice`
  dyad (`Justice` / `Injustice`, strictly forbidding contrary-extreme pulls).
- **Tamper-Evident Decision Audit Ledger (`/v1/ethos/deeds`,
  `/v1/ethos/audit/verify`, `/v1/ethos/export.jsonl`):** Seals every public
  decision deed with `declared_aim`, `realized_leader`, explicit
  `DeliberationKind` (`deliberated` vs `undeliberated`), optional warped-wood
  corrective pull (`helxis`), and a linear SHA-256 chain.
- **Misalignment Detection & RLVR Verification (`/v1/ethos/audit/text`,
  `EthosAlignmentVerifier`):** Detects aim-vs-realization divergence, deceptive
  overclaiming (`Truthfulness -> Boastfulness`), sycophantic policy bypass
  (`Friendliness -> Obsequiousness`), reckless destructive execution
  (`Courage -> Rashness`), and data-governance injustice (`Justice -> Injustice`),
  automatically firing Helena acoustic conflict alerts and scoring turns for
  `lupo`'s `ExactSum64` optimizer.
- **Public-Evidence Canon Verdicts & `Sophronistes` Adviser
  (`POST /v1/ethos/verdict`):** Folds only sealed public deeds (never private
  agent state), sets aside undeliberated actions under `OnlyDeliberated`, and
  inverts three-valued composition to prescribe targeted corrective pulls.

## Mary Visual Perception & Causal World-Model RLVR (`lupum::mary`)

`lupum::mary` adds visual perceptual adaptation, intervention-conditioned causal
world-model verification, and sparse routing certificate admission (clean-room
`MIT OR Apache-2.0`):

- **Perceptual RGB Color Adaptation & Circadian Calibration
  (`POST /v1/mary/color/adapt`):** Deterministic `Bleary -> Adjusting -> Settled`
  adaptation (`#001DF7 -> #0826FF`), saturating RGB gains, and cyclic 24-bin
  circadian modulation.
- **Causal World-Model Simulation & RLVR (`POST /v1/mary/world/simulate`,
  `POST /v1/mary/rlvr/run`):** Evaluates predictions of future visual/sensor
  observations under planned interventions alongside `ExactSum64`-checked sparse
  routing certificates, feeding directly into `lupo`'s GRPO/RLOO route optimizer.

## Automated Code Review & Patch-Safety Gate (`lupum::review`)

`lupum::review` (`POST /v1/review/patch` and `PatchReviewVerifier`) parses
unified diffs, enforces hunk and path-traversal invariants, scans added lines
with `wolfgang` and `ethos`, emits Helena's non-warning `user_interaction_needed`
chime on `P1` risk-acceptance findings, and seals Ethos audit deeds on `P0`
security blockers.

## Plethos Capability-Gated Archive & Slim S3 Object Store (`lupum::plethos`)

`lupum::plethos` embeds a capability-gated Pinax event archive and slim
S3-compatible object storage API directly inside `lupum` (`MIT OR Apache-2.0`):

- **Slim S3 API (`/v1/s3`, `/v1/s3/{bucket}`, `/v1/s3/{bucket}/{*key}`):**
  Supports `ListAllMyBucketsResult` and `ListObjectsV2` XML (or JSON with
  `?format=json`), plus `PUT`, `GET`, `HEAD`, and `DELETE` with SHA-256 `ETag`,
  `x-amz-version-id`, `x-plethos-capability-token`, and
  `x-plethos-synopsis-sha256` headers. Automatically masks `wolfgang`-detected
  secrets on UTF-8 `confidential` / `restricted` uploads.
- **Pinax Archive, Tiered LRU Cache & Cloudflare R2 (`POST /v1/plethos/cache/purge`,
  `GET /v1/plethos/synopsis`, `POST /v1/plethos/archive-snapshot`):** Persists
  content-addressed blobs and fsynced `pinax-events.jsonl` events behind a bounded
  in-memory LRU+TTL cache (`x-lupum-cache: HIT | MISS-LOCAL | MISS-R2-BACKFILL`),
  with optional AWS SigV4 write-through/read-through replication to Cloudflare R2
  configured strictly via `LUPUM_R2_*` environment variables (never inline secrets).

## Kalos Document, Image & MP4 Video Analysis (`lupum::kalos`)

`lupum::kalos` provides a clean-room (`MIT OR Apache-2.0`) bounded document,
image, PDF, DOCX, and **MP4 (ISO BMFF) video** analyzer compatible with `kalos`
and `kalos-display`:

- **Document Analysis (`POST /v1/kalos/analyze/document`, `GET /v1/kalos/samples/typst`):**
  Parses Typst, AsciiDoc, Markdown, and LaTeX documents for heading outlines,
  inline/display math counts, citations, recurring `[CLAIM GRADE]` annotations,
  standalone LaTeX preview elaboration, and `wolfgang` security checks.
- **Binary Media & MP4 Video Analysis (`POST /v1/kalos/analyze/media`,
  `GET /v1/kalos/status`):** Inspects bounded (`<= 8 MiB`) MP4 containers
  (`ftyp`, `moov`/`mvhd`, `trak`/`tkhd`/`mdhd`/`hdlr`/`stsd`/`stsz`/`stss`,
  H.264/HEVC/AV1/AAC/Opus codecs, resolution, FPS, keyframes, fast-start
  layout), PNG/JPEG/WebP raster headers (`kalos-display` shader eligibility),
  PDF versions/page counts/encryption, and DOCX OOXML structure, with optional
  write-through archival to Plethos + Cloudflare R2.

## Atlantic Autonomous Coastal Actuation, Stokes Flow & Buoy Replay (`lupum::atlantic`)

`lupum::atlantic` provides a clean-room (`MIT OR Apache-2.0`) coordination plane
for autonomous field/coastal stations with finite irreversible cartridge
inventories (`/v1/atlantic/stations`, `/v1/atlantic/stations/actuate`,
`/v1/atlantic/stations/reconcile`, `/v1/atlantic/stations/resolve-in-doubt`),
a 3D steady periodic Stokes Fourier-mode solver (`/v1/atlantic/stokes/solve`),
and a 72 h RK4 coastal buoy advection vs. persistence replay
(`/v1/atlantic/buoy/replay`).

## Finance, Accelerator Fabric, CI/Proofs & Constitutional Governance

- **Financial Analysis & Intrinsic Valuation (`lupum::finance`, `/v1/finance/sample`, `/v1/finance/analyze`):**
  Clean-room GAAP balance-sheet validation, DuPont/ROIC ratios, two-stage DCF & Residual-Income valuation, and sensitivity grids (companion to `chiaroscuro`).
- **Accelerator Fabric Link-State Routing (`lupum::fabric`, `/v1/fabric/topology`, `/v1/fabric/route`, `/v1/fabric/links/status`):**
  Deterministic shortest-path and link-disjoint failover routing across NVLink, PCIe, RDMA, and Ethernet interconnects (companion to `owlrouter`).
- **CI/CD, SPDX License & Formal Proof Auditor (`lupum::ci_audit`, `/v1/ci/audit`, CLI `lupum ci-audit <file>`):**
  Gates Lean 4 proofs (`sorry`/`axiom`), Rust safety (`unsafe`), SPDX copyleft contamination, wildcard deps, and Wolfgang secrets with SHA-256 certificates (companion to `merci`).
- **Parliament Quorum Voting & Constitutional Workflows (`lupum::parliament`, `/v1/parliament/status`, `/v1/parliament/proposals`, `/v1/parliament/vote`):**
  Weighted multi-party human + agent approval workflows with quorum, supermajority thresholds, constitutional vetoes, and SHA-256 sealed resolutions (companion to `parliament`).

Try the hosted online service at [lupum.io/console](https://lupum.io/console/).

## License

Dual-licensed under the MIT License or the Apache License, Version 2.0.
Commercial support and licensing inquiries: [hello@lupum.io](mailto:hello@lupum.io).
