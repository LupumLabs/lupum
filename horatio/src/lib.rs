//! Compiler-linked contract contexts and reviewed Charon LLBC checks and repairs.
//!
//! Each operation accepts a size-bounded [`LlbcDocument`] and checks its declared
//! structural profile. [`contracts`] derives observation arguments without
//! rewriting the program. Repair operations also check their transformation's
//! postconditions. Structural acceptance does not establish semantic correctness.
//!
//! # Capability boundary
//!
//! Output wrappers such as [`ProductionLlbc`], [`ProbeLlbc`],
//! [`ProducerLlbc`], and [`HaveSetAdapterLlbc`] have private constructors.
//! Possessing one therefore records which validation path admitted its bytes.
//! Bridge results keep that output coupled to its census until the caller
//! explicitly separates them with `into_parts`.
//! [`PreparedNativeAudit`] instead borrows the exact unmodified input admitted
//! by its operation-shape check; it carries no native execution theorem.
//!
//! The library performs no filesystem I/O. The `horatio` binary owns bounded
//! reads, private staging, and atomic publication without replacement.
//!
//! # Released marker repair
//!
//! The shipped wrapper is:
//!
//! ```rust,ignore
//! pub struct Released<T, G: Gate> {
//!     event: Event<T, G::Dep>,
//!     _gate: PhantomData<fn(G) -> G>,
//! }
//! ```
//!
//! The function-shaped phantom is load-bearing Rust: it keeps the brand
//! invariant, does not inherit `G`'s auto traits, and does not imply
//! ownership of `G` for drop checking. The pinned Aeneas backend refuses
//! arrow types, so the marker stops translation of the release graph
//! (S476). Its argument is never observed: Aeneas models `PhantomData`
//! as a constant type, so the argument is parametrically discarded.
//!
//! This tool applies the reviewed erasure: in the LLBC
//! document, and only there, the marker's one arrow node becomes the
//! brand's own type variable. The generated wrapper keeps `G` as a
//! nominal proof-level index, so distinct brands stay distinct types in
//! Lean, while the Rust source keeps the arrow spelling and every
//! type-system consequence it carries.
//!
//! The rule is exact-shape and fail-closed. It matches one declaration,
//! one field, one phantom argument, and the whole-document arrow census;
//! any other spelling is a refusal, not a heuristic acceptance. The tool
//! also proves the identity round-trip byte for byte before it edits, so
//! serialization can never smuggle a second change past the drift gate.
//!
//! Erasing the runtime marker proves nothing about safe-client
//! reachability: the generated record is freely inhabitable in Lean, and
//! the claim ledger carries construction authority as a separate named
//! premise (R-155).
#![deny(missing_docs)]
#![forbid(unsafe_code)]

mod differential;
mod encoding;
mod graph;
mod have_set_adapter;
pub mod lifecycle_borrows;
pub mod lifecycle_marker;
mod mutate;
mod prepared_native;
mod producer;
mod recognize;

pub mod bounds_observation;
pub mod causal_merge;
pub mod cone;
pub mod contracts;
pub mod control;
pub mod intuitif;
pub mod petri_call_frame;
pub mod proof_tooling;
pub mod reader_binding;
pub mod shared_bounds_owner_flow;
pub mod structural_admission;
pub mod vav_native_contact;

use serde_json::Value;
use std::{fmt, num::NonZeroUsize};

pub use differential::validate_differential;
pub use have_set_adapter::{
    HaveSetAdapterBridge, HaveSetAdapterBridgeReport, HaveSetAdapterLlbc, bridge_have_set_adapter,
};
pub use prepared_native::commit::{
    PreparedCommitAudit, SOURCE_PATHS as PREPARED_COMMIT_SOURCE_PATHS, audit_prepared_commit,
};
pub use prepared_native::denial::{
    PreparedDenialAudit, SOURCE_PATHS as PREPARED_DENIAL_SOURCE_PATHS, audit_prepared_denial,
};
pub use prepared_native::{
    PreparedNativeAudit, PreparedReceiverPrefix, ReceiverPrefixSource, ScalarControl, ScalarCut,
    audit_prepared_native, retained_prepared_receiver_prefix,
};
pub use producer::{
    ProducerBridge, ProducerBridgeInputs, ProducerBridgeReport, ProducerLlbc, bridge_producer,
};

use recognize::recognize;

/// The wrapper the rule may touch, as Charon spells its path.
const WRAPPER_PATH: [&str; 5] = ["minerva", "metis", "ideal", "released", "Released"];

/// Maximum accepted size of one seam artifact.
///
/// Tracked generated artifacts are below one MiB. The larger ceiling leaves
/// translator growth headroom while bounding parsing, comparison, and probe
/// allocation.
pub const MAX_ARTIFACT_BYTES: usize = 64 * 1024 * 1024;

/// A text artifact crossing the Charon/Aeneas-to-Lean seam.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ArtifactKind {
    /// Charon's serialized LLBC document.
    Llbc,
    /// Aeneas's generated type declarations.
    LeanTypes,
    /// Aeneas's generated function declarations.
    LeanFunctions,
    /// Aeneas's generated type extension template.
    LeanTypesExternal,
    /// Aeneas's generated function extension template.
    LeanFunctionsExternal,
}

impl ArtifactKind {
    /// Returns the maximum accepted UTF-8 byte length.
    pub const fn byte_limit(self) -> usize {
        MAX_ARTIFACT_BYTES
    }
}

impl fmt::Display for ArtifactKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Llbc => "LLBC document",
            Self::LeanTypes => "generated Lean types",
            Self::LeanFunctions => "generated Lean functions",
            Self::LeanTypesExternal => "generated Lean type template",
            Self::LeanFunctionsExternal => "generated Lean function template",
        })
    }
}

/// A named refusal. Every deviation from the reviewed shape fails the
/// extraction rather than being heuristically accepted.
#[derive(Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Refusal {
    /// A seam artifact exceeds its resource ceiling.
    ArtifactTooLarge(ArtifactKind),
    /// The LLBC JSON cannot be decoded or lacks required document structure.
    Document(String),
    /// Parsing and reprinting the untouched document changes its bytes,
    /// so an edit could not be proved to be the only change.
    RoundTrip,
    /// The wrapper declaration count is not exactly one.
    WrapperCount(usize),
    /// The wrapper declaration deviates from the reviewed identity:
    /// local, transparent, no lang item.
    WrapperIdentity(&'static str),
    /// The field list deviates from `[event, _gate]`, both private.
    FieldList(&'static str),
    /// The marker field's type is not the phantom of exactly one argument.
    MarkerShape(&'static str),
    /// The phantom's argument is not the reviewed arrow: a safe Rust
    /// `fn(G) -> G` over the wrapper's own brand binder.
    ArrowShape(&'static str),
    /// The brand parameter the arrow names is not `G`, or its recorded
    /// variance is not invariant.
    BrandShape(&'static str),
    /// The document holds an arrow type outside the reviewed marker.
    StrayArrow(usize),
    /// A hash-consed node does not have the unique definition or
    /// sanctioned reference set required by the rewrite.
    HashCons(&'static str),
    /// A reference to the marker's arrow occurs outside a phantom
    /// application, so the rewrite would not be confined to the marker.
    AliasedArrow,
    /// The wrapper's generic roster deviates from the reviewed
    /// `<T, G, Clause0_Dep, Clause0_Progress>` shape.
    Roster(&'static str),
    /// The event field's type does not resolve to the event structure.
    EventShape(&'static str),
    /// A rewrite postcondition failed; the output was withheld.
    Postcondition(&'static str),
    /// The two Aeneas translations differ outside the exact sentinel.
    Differential(&'static str),
    /// The lifecycle's invariant lifetime marker deviates from its admitted shape.
    LifecycleMarker(&'static str),
    /// The owned producer contact does not contain exactly one reviewed clock.
    ProducerClockCount(usize),
    /// The full source graph or its extraction options deviate.
    ProducerSource(&'static str),
    /// A private by-value producer root deviates.
    ProducerRoot(&'static str),
    /// The atomic clock implementation deviates.
    ProducerLoop(&'static str),
    /// The opaque producer view exposes a different clock surface.
    ProducerOpaque(&'static str),
    /// The full and opaque views do not derive from the same source and tool settings.
    ProducerCorrespondence(&'static str),
    /// The have-set adapter graph deviates from its reviewed source contact.
    HaveSetAdapterSource(&'static str),
    /// The promoted empty-slice fallback deviates from its reviewed LLBC shape.
    HaveSetAdapterFallback(&'static str),
    /// The prepared native operation contact differs from its reviewed lowering.
    PreparedNative(&'static str),
    /// A linked contract cannot be interpreted by the selected observation profile.
    Contract(&'static str),
    /// The precise-drop ULLBC control view cannot retain the supplied shape.
    Control(&'static str),
}

impl fmt::Display for Refusal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ArtifactTooLarge(kind) => write!(
                formatter,
                "{kind} exceeds the {}-byte limit",
                kind.byte_limit()
            ),
            Self::Document(detail) => write!(formatter, "document: {detail}"),
            Self::RoundTrip => {
                write!(formatter, "identity round-trip is not byte-exact")
            }
            Self::WrapperCount(count) => {
                write!(
                    formatter,
                    "expected one Released declaration, found {count}"
                )
            }
            Self::WrapperIdentity(detail) => write!(formatter, "wrapper identity: {detail}"),
            Self::FieldList(detail) => write!(formatter, "field list: {detail}"),
            Self::MarkerShape(detail) => write!(formatter, "marker shape: {detail}"),
            Self::ArrowShape(detail) => write!(formatter, "arrow shape: {detail}"),
            Self::BrandShape(detail) => write!(formatter, "brand shape: {detail}"),
            Self::StrayArrow(count) => {
                write!(formatter, "expected one arrow node, found {count}")
            }
            Self::HashCons(detail) => write!(formatter, "hash-cons graph: {detail}"),
            Self::AliasedArrow => {
                write!(formatter, "an arrow reference occurs outside the marker")
            }
            Self::Roster(detail) => write!(formatter, "generic roster: {detail}"),
            Self::EventShape(detail) => write!(formatter, "event shape: {detail}"),
            Self::Postcondition(detail) => write!(formatter, "postcondition: {detail}"),
            Self::Differential(detail) => write!(formatter, "differential probe: {detail}"),
            Self::LifecycleMarker(detail) => write!(formatter, "lifecycle marker: {detail}"),
            Self::ProducerClockCount(count) => {
                write!(
                    formatter,
                    "expected one producer Clock declaration, found {count}"
                )
            }
            Self::ProducerSource(detail) => write!(formatter, "producer source graph: {detail}"),
            Self::ProducerRoot(detail) => write!(formatter, "producer root: {detail}"),
            Self::ProducerLoop(detail) => write!(formatter, "producer atomic loop: {detail}"),
            Self::ProducerOpaque(detail) => write!(formatter, "producer opaque view: {detail}"),
            Self::ProducerCorrespondence(detail) => {
                write!(formatter, "producer view correspondence: {detail}")
            }
            Self::HaveSetAdapterSource(detail) => {
                write!(formatter, "have-set adapter source graph: {detail}")
            }
            Self::HaveSetAdapterFallback(detail) => {
                write!(formatter, "have-set adapter fallback: {detail}")
            }
            Self::PreparedNative(detail) => write!(formatter, "prepared native contact: {detail}"),
            Self::Contract(detail) => write!(formatter, "contract context: {detail}"),
            Self::Control(detail) => write!(formatter, "ULLBC control: {detail}"),
        }
    }
}

impl std::error::Error for Refusal {}

/// A Charon hash-consed type-node identifier.
///
/// The constructor is crate-private because an identifier is meaningful only
/// after Horatio has recognized the containing LLBC graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeNodeId(u64);

impl TypeNodeId {
    /// Returns the serialized numeric identifier.
    pub const fn get(self) -> u64 {
        self.0
    }
}

impl fmt::Display for TypeNodeId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(formatter)
    }
}

/// A Charon function-declaration identifier.
///
/// The constructor is crate-private because an identifier is meaningful only
/// after Horatio has recognized the containing LLBC graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FunctionId(u64);

impl FunctionId {
    /// Returns the serialized numeric identifier.
    pub const fn get(self) -> u64 {
        self.0
    }
}

impl fmt::Display for FunctionId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(formatter)
    }
}

/// A Charon structured-statement identifier.
///
/// The constructor is crate-private because an identifier is meaningful only
/// after Horatio has recognized the containing LLBC graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatementId(u64);

impl StatementId {
    /// Returns the serialized numeric identifier.
    pub const fn get(self) -> u64 {
        self.0
    }
}

impl fmt::Display for StatementId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(formatter)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TypeDeclarationId(u64);

impl TypeDeclarationId {
    fn get(self) -> u64 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TypeParameterIndex(u64);

impl TypeParameterIndex {
    fn get(self) -> u64 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TypeVariable {
    node: TypeNodeId,
    parameter: TypeParameterIndex,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RewritePlan {
    wrapper_index: usize,
    marker_declaration_id: TypeDeclarationId,
    arrow: TypeNodeId,
    brand: TypeVariable,
    sanctioned_references: NonZeroUsize,
}

struct RecognizedDocument {
    document: Value,
    plan: RewritePlan,
}

/// A size-validated Charon LLBC document.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LlbcDocument<'a>(&'a str);

impl<'a> TryFrom<&'a str> for LlbcDocument<'a> {
    type Error = Refusal;

    fn try_from(input: &'a str) -> Result<Self, Self::Error> {
        check_size(ArtifactKind::Llbc, input, ArtifactKind::Llbc.byte_limit())?;
        Ok(Self(input))
    }
}

impl LlbcDocument<'_> {
    /// Returns the bounded serialized document.
    pub const fn as_str(&self) -> &str {
        self.0
    }
}

impl fmt::Debug for LlbcDocument<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_artifact("LlbcDocument", self.0, formatter)
    }
}

/// LLBC prepared for the proof-producing Aeneas translation.
#[derive(PartialEq, Eq)]
pub struct ProductionLlbc(String);

impl ProductionLlbc {
    /// Returns the serialized LLBC document.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Returns the serialized LLBC document.
    pub fn into_string(self) -> String {
        self.0
    }
}

impl fmt::Debug for ProductionLlbc {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_artifact("ProductionLlbc", &self.0, formatter)
    }
}

/// LLBC containing the nested marker sentinel.
#[derive(PartialEq, Eq)]
pub struct ProbeLlbc(String);

impl ProbeLlbc {
    /// Returns the serialized LLBC document.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Returns the serialized LLBC document.
    pub fn into_string(self) -> String {
        self.0
    }
}

impl fmt::Debug for ProbeLlbc {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_artifact("ProbeLlbc", &self.0, formatter)
    }
}

/// Both rewrites derived from one recognized input graph.
#[derive(Debug, PartialEq, Eq)]
pub struct Rewrites {
    production: ProductionLlbc,
    probe: ProbeLlbc,
    report: Report,
}

impl Rewrites {
    /// Returns the LLBC consumed by the proof build.
    pub const fn production(&self) -> &ProductionLlbc {
        &self.production
    }

    /// Returns the LLBC consumed only by the differential check.
    pub const fn probe(&self) -> &ProbeLlbc {
        &self.probe
    }

    /// Returns the stable rewrite census.
    pub const fn report(&self) -> &Report {
        &self.report
    }

    /// Separates the two rewrites from their census without discarding data.
    pub fn into_parts(self) -> (ProductionLlbc, ProbeLlbc, Report) {
        (self.production, self.probe, self.report)
    }
}

/// One generated Aeneas file set before resource validation.
pub struct UncheckedLeanFiles<'a> {
    /// The generated type declarations.
    pub types: &'a str,
    /// The generated function declarations.
    pub functions: &'a str,
    /// The generated type extension template.
    pub types_external: &'a str,
    /// The generated function extension template.
    pub functions_external: &'a str,
}

struct BoundedLeanFiles<'a>(UncheckedLeanFiles<'a>);

impl<'a> TryFrom<UncheckedLeanFiles<'a>> for BoundedLeanFiles<'a> {
    type Error = Refusal;

    fn try_from(files: UncheckedLeanFiles<'a>) -> Result<Self, Self::Error> {
        check_size(
            ArtifactKind::LeanTypes,
            files.types,
            ArtifactKind::LeanTypes.byte_limit(),
        )?;
        check_size(
            ArtifactKind::LeanFunctions,
            files.functions,
            ArtifactKind::LeanFunctions.byte_limit(),
        )?;
        check_size(
            ArtifactKind::LeanTypesExternal,
            files.types_external,
            ArtifactKind::LeanTypesExternal.byte_limit(),
        )?;
        check_size(
            ArtifactKind::LeanFunctionsExternal,
            files.functions_external,
            ArtifactKind::LeanFunctionsExternal.byte_limit(),
        )?;
        Ok(Self(files))
    }
}

/// Caller-assigned production and probe roles before resource validation.
///
/// The field names are the trust boundary: Horatio can compare the two roles,
/// but only the caller knows which translation produced each file set.
pub struct UncheckedDifferentialFiles<'a> {
    /// Files generated from the proof-producing LLBC.
    pub production: UncheckedLeanFiles<'a>,
    /// Files generated from the sentinel-bearing probe LLBC.
    pub probe: UncheckedLeanFiles<'a>,
}

/// Size-bounded production and probe inputs ready for differential validation.
///
/// Construction fixes the caller-assigned roles so they cannot be reversed at
/// the comparison call. It does not establish correspondence between them.
pub struct DifferentialInputs<'a> {
    production: BoundedLeanFiles<'a>,
    probe: BoundedLeanFiles<'a>,
}

impl<'a> TryFrom<UncheckedDifferentialFiles<'a>> for DifferentialInputs<'a> {
    type Error = Refusal;

    fn try_from(files: UncheckedDifferentialFiles<'a>) -> Result<Self, Self::Error> {
        Ok(Self {
            production: BoundedLeanFiles::try_from(files.production)?,
            probe: BoundedLeanFiles::try_from(files.probe)?,
        })
    }
}

/// What the erasure did, for the extraction log.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Report {
    arrow_id: TypeNodeId,
    brand_id: TypeNodeId,
    redirected: NonZeroUsize,
}

impl Report {
    /// Returns the erased arrow node's hash-consing identifier.
    pub const fn arrow_id(&self) -> TypeNodeId {
        self.arrow_id
    }

    /// Returns the replacement brand type variable's hash-consing identifier.
    pub const fn brand_id(&self) -> TypeNodeId {
        self.brand_id
    }

    /// Returns the nonzero number of redirected arrow references.
    pub const fn redirected_references(&self) -> NonZeroUsize {
        self.redirected
    }
}

/// Recognizes the reviewed graph once and derives both LLBC variants.
///
/// # Errors
///
/// Every deviation from the reviewed shape returns a [`Refusal`].
pub fn rewrite(input: LlbcDocument<'_>) -> Result<Rewrites, Refusal> {
    recognize(input.0)?.rewrite()
}

fn parse_exact(input: &str) -> Result<Value, Refusal> {
    let document: Value =
        serde_json::from_str(input).map_err(|error| Refusal::Document(error.to_string()))?;
    let reprinted =
        serde_json::to_string(&document).map_err(|error| Refusal::Document(error.to_string()))?;
    if reprinted != input {
        return Err(Refusal::RoundTrip);
    }
    Ok(document)
}

fn check_size(kind: ArtifactKind, input: &str, byte_limit: usize) -> Result<(), Refusal> {
    if input.len() > byte_limit {
        return Err(Refusal::ArtifactTooLarge(kind));
    }
    Ok(())
}

fn fmt_artifact(name: &str, contents: &str, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
    formatter
        .debug_struct(name)
        .field("bytes", &contents.len())
        .finish_non_exhaustive()
}

#[cfg(test)]
mod tests {
    use super::{ArtifactKind, LlbcDocument, ProbeLlbc, ProductionLlbc, Refusal, check_size};

    #[test]
    fn artifact_size_limit_is_inclusive() {
        assert_eq!(check_size(ArtifactKind::Llbc, "1234", 4), Ok(()));
        assert_eq!(
            check_size(ArtifactKind::Llbc, "12345", 4),
            Err(Refusal::ArtifactTooLarge(ArtifactKind::Llbc))
        );
    }

    #[test]
    fn artifact_debug_is_bounded_and_redacted() {
        const CONTENTS: &str = "sensitive LLBC contents";
        let input = LlbcDocument::try_from(CONTENTS).unwrap();
        let production = ProductionLlbc(CONTENTS.into());
        let probe = ProbeLlbc(CONTENTS.into());

        for rendered in [
            format!("{input:?}"),
            format!("{production:?}"),
            format!("{probe:?}"),
        ] {
            assert!(!rendered.contains(CONTENTS));
            assert!(rendered.contains("bytes: 23"));
        }
    }
}
