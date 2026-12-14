# Minerva Research Report

## Executive ranking

**Cross-node stability meet and causal-GC line**: extends `VersionVector`, `Ideal`, and a new cluster-scoped stability tracker; **grade: exact**. This is the cleanest next move because the literature on causal stabilization, global stable time, and causally consistent snapshots maps directly onto a pointwise meet over delivered cuts, and the payoff is immediate: safe forgetting, stable reads, and a principled “everyone has delivered this” watermark.

**Gate products and a small algebra of gate combinators**: extends `Gate` and `Ideal`; **grade: exact** for conjunction and monotone mapping, **coarse** for anything beyond that. Literature on monotone distributed programming and product lattices strongly supports `And<A,B>` and related product constructions; it does not support a rich Boolean algebra of gates without qualification.

**Dotted recording surface with stable garbage collection**: extends `VersionVector`, `Event::deps`, wire codecs, and possibly `Producer`; **grade: exact**. Dotted version vectors are the strongest exact refinement I found that preserves your station-keyed world, keeps concurrency incomparability honest, and improves precision where plain version vectors deliberately forget processual detail.

**Typed deinotes resolver seam**: extends `frontier()`, `Event`, and a new `Resolver` trait; **grade: coarse overall, exact for join-based subclasses**. The literature strongly supports semilattice merges, semantic reconciliation, multi-value preservation, and accountability-oriented rejection, but it does **not** support one universal algebra covering every resolver shape. The right design is a typed sum of resolver families, not a one-size-fits-all law.

**Trust-aware attested causal receive**: extends `Gate`, `Clock`, `Producer::observe`, and authenticated metadata; **grade: coarse**. There is solid literature for Byzantine-tolerant causal broadcast, secure causality, accountable logs, and verifiable logical clocks, but each relies on explicit assumptions about signatures, synchrony, or quorum certificates. This is a good materials path, but only if Minerva stays honest about the trust model.

**Tentative and revisable delivery as a sibling machine, not a relaxed `Ideal`**: extends Minerva with a new `TentativeIdeal` or `RevisableIdeal`; **grade: coarse**. Bayou and related revisable systems support the *need* for rollback and re-execution, but they argue against trying to smuggle revisability into the current `Gate` contract by merely making `stale` non-terminal. Published systems that reopen decisions also retain history and support reordering.

## Gate-axis findings

The literature sorts naturally into three buckets relative to Minerva’s current `Gate` laws.

**Fits the contract as-is.** Plain causal delivery, per-source FIFO, causal-barrier variants, bounded-lifetime `Δ`-causal delivery, quorum/threshold releases, and many crash-tolerant or authenticated causal-broadcast rules all admit a monotone `advance`, a terminal `stale`, and an up-closed notion of “stable enough to release or drop.” Birman, Schiper, Stephenson style causal multicast is the classic case; COPS, GentleRain, Cure, Okapi, and allied causal stores differ mainly in how they compute or compress dependencies and stability, not in the underlying monotonicity of the release condition. Causal-barrier systems and opportunistic `Δ`-causal broadcast likewise fit by treating missing predecessors or expired lifetime as terminal information once the relevant horizon is crossed.

For these fits, the shapes are straightforward. **Causal** uses `Dep = VersionVector` and `Progress = VersionVector`, with `deliverable(progress, sender, dep)` meaning “the full dependency vector is now covered,” `advance` as componentwise max, and `stale` reserved for impossible or malformed dependencies. **FIFO** uses `Dep = u64` and per-sender scalar progress. **Threshold/quorum** uses `Dep` as either a contributor set or a threshold descriptor and `Progress` as a contributor accumulator or count; deliverability is monotone in the set of distinct contributors. **Deadline or freshness-bounded delivery** can be expressed with `Dep = {vv, deadline}` or `Dep = {barrier, ttl}` and `Progress = {causal-progress, local-time/watermark}` so long as timeout is one-way and expiry is terminal.

**Needs a documented sibling contract.** Bayou-style tentative order, rollback, and re-execution do not naturally fit the current `Ideal` because release is not final: tentative writes can later be reordered by a commit order, requiring rollback and replay. Undo/redo in collaborative replicated registers points in the same direction: the system must preserve lineage and permit later semantic revision, not merely decide “deliver or stale” and forget. The minimal honest relaxation is therefore not “make `stale` non-terminal” in place, but rather to introduce a separate machine with explicit tentative/final states and retained history.

**Does not fit naturally.** Operational transformation engines, probabilistic staleness models, and other systems whose key abstraction is *resolution under a changing semantic view* rather than *monotone stability of a buffered event* are not natural `Gate`s. Probabilistically Bounded Staleness gives expected recency guarantees for partial quorums, but its central output is a probability distribution over freshness, not a terminal structural predicate over dependencies. OT likewise transforms operations against concurrent edits rather than test a monotone buffer predicate. These are valuable adjacent literatures, but they belong in resolver or policy layers, not the current `Gate` seam.

This is also where the backlog item on “causal+ / causal with exceptions” sharpens. **Causal+** as in COPS is still monotone: it is causal consistency plus convergent conflict handling, not a revisable release rule. **Causal with bounded exceptions** is natural only when the exception budget is itself monotone, such as expiring messages after a lifetime or releasing after a contributor threshold. If “exception” means “a once-dropped dependency can become wanted again,” the literature leads back to Bayou-like tentative machines rather than an ordinary gate.

## Dossiers on the best natural paths

**Cross-node stability meet**

**Extends:** `VersionVector`, `Ideal`, and a new cluster-scoped `StabilityTracker`.

**Construction:** maintain each node’s delivered cut `D_n : VersionVector`, and compute `Stable = meet_n D_n`, i.e. the pointwise minimum over all members in the chosen scope. Any event or dot at or below `Stable` is known to have been delivered everywhere in that scope and is therefore safe to garbage-collect, compact, or expose as globally stable. In Rust terms, the natural API is a pure lattice operation on a membership-scoped map of delivered vectors, with a separate dissemination material that gossips each node’s latest `D_n`. Because your vectors are station-keyed and counters are natural numbers, the join is pointwise `max` and the meet is pointwise `min` once the membership universe is fixed.

**Grounding literature:** GentleRain computes a scalar global stable time to decide when remote updates become visible; Cure explicitly contrasts that scalar with a vector-based stabilization mechanism; Xiang and Vaidya generalize global stabilization to partial replication; Okapi mixes vector and scalar stabilization to trade metadata against visibility latency. These all point to the same Minerva lesson: a stable lower bound over what everybody has seen or delivered is a first-class primitive, not a side effect.

**Implementation reality:** this path preserves production/recording/decision separation. The meet is about *recorded progress across nodes*, not about changing causal production or pretending that a meet somehow “causes” anything. It also preserves no-std and bounded-resource goals if membership is explicit and finite. The stress point is scope: in dynamic membership or partial replication, the meet is meaningful only relative to a declared member set or shard map. That is not a flaw; it is the honest statement of the object’s domain. **Grade: exact.**

**Gate products and combinators**

**Extends:** `Gate`, `Ideal`.

**Construction:** define `And<A,B>` with `Dep = (A::Dep, B::Dep)` and `Progress = (A::Progress, B::Progress)`. `deliverable` is conjunction, `advance` is componentwise, and `stale` is disjunction. This works because the current `Gate` laws are preserved under product: monotone progress stays monotone componentwise, terminal stale stays terminal componentwise, and disjointness of `stale` from `deliverable` is inherited. The right algebra then has a very small basis: product (`And`), dependency mapping (`MapDep`), and perhaps projection/adaptation for scoped gates. What does **not** seem natural is a privileged `Or<A,B>` gate, because “deliver if either gate says yes” destroys the crisp meaning of the enabled frontier and makes stale/disjointness much less useful.

**Grounding literature:** the closest published support is indirect but solid. Bloom’s lattice programming model and the CALM line both show that monotone constructions compose cleanly and coordination arises when a computation leaves the monotone fragment. Product lattices and monotone morphisms are therefore the mathematically natural home for conjunctive gate composition. I did **not** find a named “algebra of delivery gates” in the literature that exactly matches Minerva’s seam; this recommendation is a synthesis, but a conservative one.

**Implementation reality:** this is unusually well aligned with Minerva’s values. It is materials, not framework. It makes invariants type-visible. It opens genuinely new capability because a user can demand, for example, “causal **and** quorum” or “FIFO **and** attested.” It also clarifies your ontology: Causal is not the default gate but a basis element in a small compositional family. The only caveat is social, not technical: resist adding too many combinators before several real callers justify them. **Grade: exact for `And` and monotone adapters; coarse beyond that.**

**Dotted recording surface**

**Extends:** `VersionVector`, `Event::deps`, wire form, possibly `Producer`.

**Construction:** keep the current station-keyed version vector as the core progress object, but add a dotted causal-context form for cases where Minerva needs to preserve one newly observed or produced event exactly rather than only as part of a quotient state. The obvious shape is a canonical pair of a base version vector plus a distinguished dot `(station_id, counter)`, serialized in a sorted, length-prefixed, byte-identical form. That lets Minerva preserve exact overwrite/concurrency facts where plain version vectors intentionally forget them, while keeping `PartialOrd` and withholding `Ord` exactly as today.

**Grounding literature:** Dotted Version Vectors were designed precisely to retain exact causality while staying concise and server-keyed; Riak adopted dotted version vectors as the causal-context mechanism for conflict handling. Delta-state CRDTs show how to disseminate incremental joins without requiring a fully reliable op channel. By contrast, Interval Tree Clocks solve actor dynamism by abandoning fixed global identities, which cuts against your station-keyed design; matrix clocks generalize causality knowledge but grow too aggressively; plausible clocks intentionally trade exactness for compactness and therefore fail your “honest grading” standard for causal delivery metadata.

**Implementation reality:** this is the strongest recording-surface path because it preserves your existing commitments rather than replacing them. It keeps the semilattice story, keeps `Ord` withheld, keeps canonical wire identity feasible, and gives a much better substrate for stable GC and some resolver designs. The open question is API placement: whether dots should live in `deps`, in an optional auxiliary context, or in a dedicated `CausalContext` type parallel to `VersionVector`. The literature supports all three; Minerva’s separation discipline argues for a separate material. **Grade: exact.**

**Typed deinotes resolver seam**

**Extends:** `frontier()`, `Event`, new `Resolver` seam.

**Construction:** the best-grounded abstraction is a read-only frontier plus a caller-owned typed decision interface, not an embedded policy engine. The seam should distinguish at least three resolver families: a **join resolver** for semilattice-valued payloads; a **selection resolver** that deterministically picks one winner among incomparable siblings and preserves evidence or tie-break rationale; and a **validation/accountability resolver** that may reject or quarantine an event with cryptographic or semantic evidence. The return type should therefore be a sum, not a single “merged value”: something like `KeepAll`, `Select`, `Fold`, or `Reject{evidence}`. Keeping these cases distinct is the type-level way to prevent “miraculating” a chosen linearization into a causal fact.

**Grounding literature:** CRDTs provide the exact semilattice case; Dynamo and Riak provide the multi-value-preservation plus application-assisted reconciliation case; Bayou provides dependency checks and per-write merge procedures; Ficus provides semantically knowledgeable file-type-specific resolvers; accountable BFT logs and ledgers provide the “distrust the liar and keep evidence” case. These converge on one design lesson: there is real published support for several resolver *species*, but not for a universal resolver algebra.

**Algebra:** semilattice-based resolvers are exact and form a join-semilattice or idempotent commutative monoid. Validator composition can often be modeled as conjunction over evidence-producing predicates, which is monoidal. Deterministic selectors can compose only when their score/ranking model itself composes associatively; the literature does not give a universal law there. OT and collaborative text systems are a warning: transformation-based reconciliation is powerful, but it is not a simple semilattice and often requires richer operational context. **Grade: coarse overall, exact for the join-resolver subclass.**

**Trust-aware attested causal receive**

**Extends:** `Gate`, `Clock`, `Producer::observe`, authenticated metadata.

**Construction:** the minimal honest design is an **attested causal gate** whose dependency descriptor carries not only causal context but also verifiable claims about origin and sequencing. One plausible shape is `Dep = { causal: VersionVector or DottedContext, auth: CertificateSet, stamp: Kairos }`, `Progress = { delivered, verified, local_skew_bounds }`. Deliverability requires both causal satisfaction and authentication satisfaction; `advance` monotonically extends delivered knowledge and verified certificates; `stale` is terminal for malformed, unverifiable, or policy-violating data. A stricter variant also caps tolerated remote skew, treating impossible future-stamp claims as policy-invalid until independently attested.

**Grounding literature:** Reiter and Gong already framed secure causality as protection against causal denial and forgery. Auvolat, Frey, Raynal, and Taïani define Byzantine-tolerant causal broadcast for broadcasts over Byzantine-reliable broadcast. Misra and Kshemkalyani show a sharp impossibility boundary in fully asynchronous Byzantine causal ordering and recover algorithms under bounded-delay assumptions. Chrono proposes verifiable logical clocks for P2P settings. 2P-BFT-Log and IA-CCF show how signed logs and receipts can make equivocation and contradictory statements auditable rather than merely suspected.

**Implementation reality:** this path is genuinely new but assumption-heavy. It remains materials-aligned if Minerva stops at authenticated metadata, verification hooks, and bounded-skew rejection policy, leaving transport and key management outside the core. The main danger is overselling. Full Byzantine causal delivery is not available in the fully asynchronous, no-assumptions setting you support today; the literature explicitly proves impossibility boundaries there. **Grade: coarse.**

**Tentative and revisable delivery**

**Extends:** new `TentativeIdeal` or `RevisableIdeal`, not the current `Ideal`.

**Construction:** preserve the current `Ideal` as the irreversible machine, and add a sibling material whose state separates **tentatively released**, **finalized**, and **retracted** events. Tentative release must not imply forgetting; rollback needs retained history, replay order, and compensating callbacks or restartable application folds. The natural API is therefore not a tweaked `stale` but explicit methods such as `pop_tentative()`, `finalize(up_to)`, and `retract(token)` or their equivalent. This keeps the current holdback guarantee intact for `Ideal` while admitting Bayou-like revisability in a distinct decision layer.

**Grounding literature:** Bayou is the canonical published match. Tentative writes are locally visible, may be reordered later by the commit order, and require servers to roll back and redo writes for convergence. That is already the answer to your minimal-relaxation question: the minimal relaxation that stays honest is “separate tentative from final,” because Bayou demonstrates that revision implies retained, replayable history. Recent work on undo/redo in replicated registers reinforces the same point from local-first collaboration: revision is not just a gate predicate, it is an operation-history problem.

**Implementation reality:** this is the clearest case where the literature argues **against** mutating the existing abstraction in place. A `Gate` with non-terminal stale could be defined, but it would no longer justify the current “release then forget” machine. The best natural path is therefore a sibling artifact, not a local law tweak. **Grade: coarse.**

## Secondary backlog items and what to set aside

Two already-charted items look **useful but not strategically first**.

**Trailing-antichain reader `max(I)`.** Under a causal gate, the maximal delivered events are a mathematically natural dual to the frontier and are useful for audit and garbage collection; under arbitrary gates, the notion becomes much less canonical. That makes this a good helper for `Causal`, but not a seam-defining path. I would treat it as a gate-specific read-only view that becomes especially valuable once the cross-node meet exists. **Grade: exact for `Causal`, coarse otherwise.**

**Generic `Clock<TimeSource>`.** The HLC and GentleRain+/CausalSpartan lines support abstracting time sources and keeping effects behind seams, and your current values clearly favor that. But this is mostly an ergonomics and testability improvement, not a new capability frontier, and the literature does not make it strategically obligatory. It is natural, just not urgent. **Grade: exact but low-leverage.**

Other directions are better treated as **tempting but mostly decorative or non-natural for the core**.

**Richer production objects from true concurrency** are exact in a mathematical sense: event structures, configuration structures, and pomsets preserve concurrency rather than quotienting it away, but they are substantially heavier than your current `Event + deps` materials and pull Minerva toward semantic framework territory. I would read them as a source of offline analysis tools and design vocabulary, not as the next base production object.

**The kairotic field is largely original.** The closest analogues I found were plausible clocks, arbitrary-dimension clock abstractions, and specialized schemes that enrich causal delivery by ordering some concurrent pairs, such as direct-follow order. Those are useful comparators, but none really replicate a caller-defined qualitative tag placed *between* logical causality and node identity as part of the primary ordering primitive. The evidence here is thin enough that the right grade is “partial analogue,” not “published precedent.”

**Type-safe expressibility in Rust is promising but asymmetric.** Typestate/session-type/refinement work in Rust and adjacent tools shows that some lifecycle and protocol constraints can be carried at the type level. Ferrite shows shared and linear session protocols can be encoded in Rust; Flux shows refinement types for Rust; Mendel demonstrates that library-defined capabilities can verify clients of interiorly mutable abstractions. But the specific `Gate` laws you care about (monotone `advance`, terminal stale, and the separation between production/recording/decision) are mostly semantic properties of implementations, not just API shape, and stable Rust alone will not prove them. The honest path is: use Rust’s type system to prevent category mistakes in the public API, and use refinement/proof tooling for the deeper laws.

**The algebraic-geometry horizon remains mostly decorative today.** Goguen and Goguen-style sheaf semantics do provide real semantics for distributed/concurrent systems; Hansen and Ghrist show useful computational sheaf machinery; and a 2025 preprint on task sheaves for distributed systems is genuinely interesting. But I did not find literature strong enough to recommend a sheaf-theoretic primitive as a near-term Minerva material beyond the very coarse intuition that “global section” resembles a stitched-together global state. Your own instinct is right: this should not outrank the concrete lattice-and-causality paths above.

## Decorative versus load-bearing

The **load-bearing** conclusions are these. A cross-node meet is the most naturally grounded next artifact. Gate products are mathematically native to your current laws. Dotted causal context is the best exact enrichment of the recording surface. A typed resolver seam is justified, but only as a family of resolver species, not a universal algebra. Trust-aware receive is real, but only under explicit authentication and timing assumptions. Revisability is real too, but it belongs in a sibling tentative machine, not in a quiet weakening of `Ideal`.

The **tempting but not load-bearing** directions are also now clear enough to set aside with confidence. Recasting the whole production layer in event structures or pomsets is mathematically attractive but too framework-heavy for the current materials ethos. The kairotic dimension has no close published twin; keep treating it as Minerva’s own bet, not a standard move. Sheaf and spectral language is a useful way to think, but not yet a buildable core primitive on the evidence I found. And `Clock<TimeSource>` plus `max(I)` are good utility extensions, but they are not where the deepest new capability lies.

## Prioritized reading list

**For the open gate axis and stabilization**

- Birman, Schiper, Stephenson, *Lightweight Causal and Atomic Group Multicast* (1991). The canonical causal-delivery baseline and still the cleanest reference point for `Causal`.
- Lloyd et al., *COPS* (SOSP 2011). Causal+ as causal order plus convergent conflict handling; useful for what still fits the gate seam.
- Du et al., *GentleRain* (SoCC 2014). Scalar stabilization and visibility watermarking.
- Akkoorath et al., *Cure* (2016). Vector stabilization and transactional causal semantics; especially relevant to meet-versus-scalar tradeoffs.
- Xiang and Vaidya, *Global Stabilization for Causally Consistent Partial Replication* (2018). Best direct source for the cross-node stability line under partial replication.
- Didona, Spirovska, Zwaenepoel, *Okapi* (2017). Hybrid stabilization design that is unusually close to Minerva’s concerns about metadata and latency.
- Auvolat et al., *Byzantine-tolerant causal broadcast* (2021). Best primary source for the trustworthy-broadcast variant.
- Misra and Kshemkalyani, *Byzantine-Tolerant Causal Ordering for Unicasts, Multicasts, and Broadcasts* (TPDS 2024). Important impossibility boundary plus constructive recovery under stronger assumptions.

**For the recording surface and compact causality**

- Preguiça et al., *Dotted Version Vectors* (2010). The strongest exact candidate for enriching `Event::deps` without abandoning station-keyed vectors.
- Almeida, Baquero, Fonte, *Interval Tree Clocks* (2008). Best alternative when identity dynamism matters more than fixed station keys.
- Almeida, Shoker, Baquero, *Delta-state CRDTs* (2018). Essential if Minerva wants incremental dissemination without losing lattice clarity.
- Drummond and Barbosa, *On reducing the complexity of matrix clocks* (2003). Useful mainly as a warning about metadata blow-up.
- Torres-Rojas and Ahamad, *Plausible clocks* (1999). Good comparator for why approximate clocks are not acceptable for exact causal gates.

**For resolvers and typed expressibility**

- Shapiro et al., *Conflict-Free Replicated Data Types* (2011) and Preguiça, *CRDTs: An Overview* (2018). The exact algebraic case for join-based resolvers.
- DeCandia et al., *Dynamo* (2007). Application-assisted reconciliation and multi-value preservation in production.
- Terry et al., *Managing Update Conflicts in Bayou* (1995). Tentative execution, merge procedures, rollback, and stabilization.
- Reiher et al., *Resolving File Conflicts in the Ficus File System* (1994). Semantically knowledgeable resolvers in practice.
- Chen, Balzer, Toninho, *Ferrite* (2022). Best Rust-adjacent source for typed protocol enforcement.
- Lehmann et al., *Flux: Liquid Types for Rust* (2022). Best source for what refinement types can plausibly verify in Rust today.
- Poli et al., *Reasoning about Interior Mutability in Rust using Library-Defined Capabilities* (2024). Closest to the “library-level invariants beyond surface types” problem Minerva actually has.

**For secondary horizons**

- Winskel, *An Introduction to Event Structures* and related earlier survey chapters. Best way to judge whether richer production objects are worth the cost.
- Pratt/ pomset realisability follow-on work such as Guanciale and Tuosto (2018). Good for “explicit concurrency without interleaving collapse,” but likely an offline or specification layer, not a core runtime one.
- Goguen, *Sheaf semantics for concurrent interacting objects* (2009), plus Felber, Flores, Rincon Galeana, *A Sheaf-Theoretic Characterization of Tasks in Distributed Systems* (2025 preprint). Read only after the lattice/stability work, and grade strictly.

**Open questions and limitations**

The weakest parts of the literature remain exactly where your prompt anticipated weakness: the kairotic dimension, a universal algebra of resolvers, and any attempt to turn the sheaf/spectral analogy into a near-term buildable primitive. I found partial analogues and promising adjacent work, but not enough to recommend those as first-rank extensions without overselling them. The other important limitation is scope: cross-node meet and trust-aware stability both require an explicit statement of membership and trust assumptions, and the literature is clear that hiding those assumptions would be a category mistake.
