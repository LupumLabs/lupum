# Alma immutable-binding boundary

This extraction targets `CollabDelta::validate_compatible_with` and its private
binding validators and inventory stages at the Alma revision in `sources.json`.
It invokes Cargo on the frozen application checkout;
there is no copied Rust algorithm or public extraction wrapper. The source pins
include every path package and Cargo.lock. The caller and sibling repositories
must be clean at their exact revisions before and after extraction.

`validate_binding_inventories` originally had two early-returning loops. Pinned Aeneas
refused that shape. The reviewed refactor moves the document and cursor loops
into separate helpers without changing their order, map traversal, predicates,
or returned errors. Glyph validation remains a separate, earlier operation.

```sh
ALMA_ROOT=/path/to/frozen/alma \
AENEAS_ROOT=/path/to/pinned/aeneas \
CARGO_TARGET_DIR=/path/to/build/cache \
proofs/MinervaExtract/alma-replay/extract.sh
python3 -m unittest discover -s proofs/MinervaExtract/alma-replay -v
ELAN=/path/to/elan proofs/verify-lean.sh Minerva Helly
```

Repository locators in `sources.json` are relative to Alma, matching its frozen
path dependencies. `--write` adopts only an output already matching the reviewed
raw hashes. Changing the source or model boundary requires separately reviewing
the pins, raw hashes, external signatures, and generated declarations.

`artifacts.json` covers all four raw outputs, including both external templates.
Checkout-dependent Minerva provenance comments and terminal newlines are normalized.
All raw outputs remain in `signatures/`; templates are not compiled as axioms.
`included-types.json` exposes the transitive concrete carrier boundary. The 33
entries in `shared-types.json` compare complete declarations to canonical
`Station`, `VersionVector`, `EpochBasis`, and `Hlc` types before aliasing them.
Namespace qualification and layout whitespace are normalized; string literals in
shared declarations are refused. `DotMap` has no existing canonical declaration
and retains its generated structure. Native field invariants are separate obligations.

The concrete inventory constructor, movement/cursor-entry loops, and outer
cursor-register traversal are extracted. Only text traversal remains an explicit
operation parameter. The caller retains its inventory parameter for reuse;
`Minerva.Verification.Helly.Alma.Inventory.caller_exact` instantiates it with this constructor and proves
its chronological specification, leaving the text-stage obligation visible.
Native `Cut::eq` and `VersionVector::eq` are extracted in full.

The private Rust commitment helper accepts a concrete text/movement payload that
determines its domain tag. The former `FnOnce(&mut Hasher)` argument translated to
an interface without its mutated-state return and did not type-check. The source
refactor fixes that interface; generated algorithm bodies are not repaired. The
adoption checks exact digest/stage binding sites and preserves every branch,
argument, and result layer. Inverse tests restore all inserted bindings and compare
complete raw bodies; missing/duplicate definitions and changed call counts are
refused. The pinned duplicate-field repair and discriminant qualifier remain.
No external function axioms are added.

`Minerva.Verification.Helly.Alma.Comparisons` proves the generated glyph, document, and cursor
comparison predicates, plus chronological propagation of document refusal before
cursor validation, including outer failure and divergence. Document agreement
means equal kind and commitment. Its optional glyph commitment is deliberately
excluded because glyph validation has its own earlier boundary.

The imported `EpochBasis.Funs` supplies the existing nonzero, borrowing, and
ordered-list BTreeMap models. Array comparisons use the existing Aeneas slice
model. `Helly.Alma.MapEqualityModel` extends the list model with map equality:
lengths are checked before any method call, followed by each key and then value,
with short-circuiting and propagation of partial method outcomes. This matches the
pinned Rust `alloc::BTreeMap::eq` schedule at `library/alloc/src/collections/btree/map.rs:2606`;
it does not verify the native tree implementation or its iterator. Generic laws
require the supplied methods to decide modeled equality; the generated U32/U64
instance discharges those premises. No new primitive axioms are introduced. Native map adequacy, compiler and
translator adequacy, and commitment collision resistance remain outside these
theorems. The comparison laws establish commitment equality, not payload equality.

`Minerva.Verification.Helly.Alma.Validation` verifies the full generated loops against a first-conflict
specification, including termination and exact errors. Inventory composition keeps
document refusal ahead of cursor validation. For ordered incoming maps, success
is equivalent to an exact common assignment in each comparison domain. Ordered
known maps additionally make every stored binding observable through lookup;
`assignment_binding_iff` states that correspondence for either map. The proof
reuses the generalized canonical Dot lookup law from `EpochBasis.RefoundMap`.
A contradictory duplicate-key input passes against an empty known map, so map
representation invariants are necessary for a claim about all raw stored rows.

`Minerva.Verification.Helly.Alma.Caller` proves that the parameterized concrete caller equals an
independent chronological specification: generation, basis, lineage, glyphs,
known inventory, incoming inventory, then document/cursor validation. It preserves
inner refusals, outer failures, and divergence without successful-construction
premises. Lineage comparison is discharged against the existing byte-array model.
`Minerva.Verification.Helly.Alma.Basis` proves that the actual generated basis comparison decides
structural carrier equality relative to the map model. Existing canonical-vector
extensionality connects successful comparison to agreement of all causal
coordinates when both vectors are positive and ordered. `scope_pass_of_denotation`
uses that semantic agreement to discharge the caller's basis gate. A stored-zero
negative control shows why arbitrary generated records lack the extensional law.
The success theorem requires equal bases and lineages, actual successful inventory returns, and ordered incoming
maps; it then characterizes acceptance by exact joints in all three domains.
These premises do not assert that native constructors always succeed.

`Minerva.Verification.Helly.Alma.HashInputs` proves exact document and cursor commitment transcripts,
including domain tags, station/counter endianness, origin/after/before anchors, and
actual generated Kairos wire construction. `HashModel` interprets update as byte
concatenation and accepts an arbitrary digest function. This is a forward input
law, not a proof of native BLAKE3 or an injective encoding/digest theorem.

`Minerva.Verification.Helly.Alma.Inventory` proves termination, exact first-duplicate refusal, and map
results for actual generated movement and cursor-entry extensions. It reuses the
canonical Dot-map insertion and ordering theorems. Even an equal duplicate is
refused after insertion; the returned helper map contains the replacement. The
enclosing constructor discards that local map on refusal. Successful extension
retains exactly the prior and supplied bindings, with no additional entries.
An ordered held map stays ordered on both success and refusal; incoming-list
ordering is not required. `register_loop` and `registers_exact` discharge the
actual outer cursor-register traversal, including termination and chronological
duplicate refusal. `registers_formed` derives output ordering and exact support
from successful generated construction starting at the empty map. It requires no
input ordering premise. Exact support means pair membership, not retention of
input order or contributor multiplicity. Commitment inputs include each entry's
register station and anchor; no digest injectivity is assumed. A repeated-dot
negative control crosses register boundaries and does not
require different commitments. Constructor and caller correspondence preserve
inner refusals, outer failures, and divergence of the remaining text stage.
`constructor_cursor_return` recovers the actual successful cursor subcall from a
whole-inventory return. `Inventory.successful_inventories_joint_iff` uses its
formation evidence to remove the caller's cursor-ordering premise; glyph and
document ordering, scope equality, and successful construction remain explicit.

`Helly.Alma.InventoryModel` supplies only native `BTreeMap.iter` against the canonical list
carriers. Both borrowed iterator wrappers and `Dotted.store` are extracted.
Narrower passive-read bounds avoid the unrelated DotStore GAT boundary, and an
explicit Rust match makes the inner borrowed iterator step translatable. Text
traversal still encounters opaque RPIT `DotSet::dots`; full monomorphization
separately fails at an erased region. These are translation limitations, not
mathematical impossibility results.

The [borrowed-traversal source probe](iterator-probe.md) records the original
failed and successful extraction experiments. Their successful boundary is now
used here; the handwritten DotFun iterator model and proof-local cursor-stage
parameter have been removed.

Native collection/iterator and cryptographic adequacy, text
formation, and the owner reservation lifecycle remain obligations. These proofs
do not authorize editor effects or construct a native joint map. Exact-joint
existence is semantic. Production behavior and public Rust APIs are unchanged.

The current replay follows Alma's reviewed `minerva-alma-ed724177` dependency,
not Minerva's moving `dev` branch. Its lock digest and ten path packages are
checked against actual locked Cargo metadata. The native helper intake preserves
commitment bytes, traversal order, and refusal chronology. Fresh extraction from accepted Alma `e58bd2bb` reproduces all four admitted
raw hashes and signatures exactly; no generated algorithm is changed. Git selectors
in the parent environment cannot redirect source identity checks. Frozen indexes
must have no assume-unchanged or skip-worktree flags, which can hide source edits.
Source Git calls disable filesystem-monitor hooks. Tracked bytes, file types and
executable bits must match the pinned tree directly, independently of Git's stat
cache and clean filters. Both Cargo config filenames must be absent in the Alma
checkout, its ancestors and the selected Cargo home, including ignored files and
dangling links. Only `CARGO_HOME` and `CARGO_TARGET_DIR` are admitted Cargo
environment overrides; compiler flags, wrappers and Charon's toolchain bypass
are refused. Relative Cargo-home selection follows Alma's working directory.
The source snapshots include configuration absence and Cargo-home selection.
Metadata and extraction use the reviewed Charon toolchain. A failed
include-pattern producer stops extraction before Charon runs.
