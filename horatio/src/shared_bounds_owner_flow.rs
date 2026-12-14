//! Normal-return owner flow in the retained shared Bounds LLBC fragment.
//!
//! This is source-structure evidence conditional on compiler and artifact
//! fidelity. It does not establish native exclusive authority, progress, loan
//! validity, unwind custody, or correspondence between ULLBC and LLBC. Source
//! bindings cover the two policy files; reached canonical bodies are inspected
//! as embedded artifact bodies. Scalar policy correctness remains a separate
//! generated-theorem obligation. No filesystem I/O is performed.

use std::fmt;

use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::LlbcDocument;

mod flow;
mod model;
#[cfg(test)]
mod tests;

const MAX_BYTES: usize = 2 * 1024 * 1024;
const MAX_NODES: usize = 200_000;
// LLBC JSON envelopes are deeper than individual recursive owned types.
const MAX_ENCODED_DOCUMENT_DEPTH: usize = 128;
const MAX_DEPTH: usize = 64;
const MAX_ITEMS: usize = 128;
const MAX_LOCALS: usize = 128;
const MAX_STATEMENTS: usize = 4096;
const MAX_PATHS: usize = 256;
// Encoded-node limits do not bound expansion through shared type references.
const MAX_TYPE_NODES: usize = 1024;
const MAX_TYPE_WORK: usize = 200_000;
const SOURCE_PATHS: [&str; 2] = [
    "proofs/Issy/lifecycle/shared_bounds.rs",
    "proofs/Issy/lifecycle/shared_bounds_client.rs",
];

/// One current source buffer, supplied by the caller without filesystem access.
#[derive(Clone, Copy, Debug)]
pub struct SourceBinding<'s> {
    /// Canonical repository-relative path, one of the two policy source paths.
    pub path: &'s str,
    /// Exact source bytes decoded as UTF-8.
    pub contents: &'s str,
}

/// Classification of a refused structural contact.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Reason {
    /// Invalid JSON, shared-node encoding, or artifact envelope.
    Encoding,
    /// A bounded resource allowance was exhausted.
    Limit,
    /// Supplied sources do not bind exactly to the embedded sources.
    SourceBinding,
    /// Missing, ambiguous, or inconsistent nominal declarations.
    Declaration,
    /// An unsupported or inconsistent type/place/call instantiation.
    Type,
    /// An instruction lies outside the admitted fragment.
    Operation,
    /// An unreviewed call or call sequence occurs.
    Call,
    /// A returned owner or invocation lacks the required origin.
    OwnerOrigin,
    /// An owned value or mutable reference was copied instead of moved.
    Move,
    /// A write or mutable call exceeds the reviewed scalar footprint.
    Footprint,
    /// An unresolved or unsupported alias occurs.
    Alias,
    /// A branch is incomplete, nonreturning, or contains unsupported control flow.
    ControlFlow,
}

/// A bounded refusal retaining its declaration and statement location.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Error {
    /// Typed refusal category.
    pub reason: Reason,
    /// Charon function declaration ID, when available.
    pub function: Option<usize>,
    /// Charon statement ID, when available.
    pub statement: Option<usize>,
}

impl From<Reason> for Error {
    fn from(reason: Reason) -> Self {
        Self {
            reason,
            function: None,
            statement: None,
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "shared Bounds owner flow: {:?}", self.reason)?;
        if let Some(id) = self.function {
            write!(f, " in function {id}")?;
        }
        if let Some(id) = self.statement {
            write!(f, " at statement {id}")?;
        }
        Ok(())
    }
}

impl std::error::Error for Error {}

type Result<T> = std::result::Result<T, Error>;

/// Exact source contact established before body inspection.
#[derive(Clone, Debug, Serialize)]
pub struct SourceContact {
    /// Canonical supplied repository-relative path.
    pub path: &'static str,
    /// Embedded Charon file ID.
    pub file: usize,
    /// Hash of the equal supplied and embedded UTF-8 bytes.
    pub sha256: String,
}

/// Census and location of one complete inspected function body.
#[derive(Clone, Debug, Serialize)]
pub struct FunctionReport {
    /// Charon declaration ID.
    pub declaration: usize,
    /// Reviewed nominal function role.
    pub name: &'static str,
    /// Original item source span, including its embedded file ID.
    pub span: Value,
    /// Hash of the complete retained body, including all branch and cleanup arms.
    pub body_sha256: String,
    /// Number of distinct actual instructions, including cleanup instructions.
    pub instructions: usize,
    /// Number of actual normal branch arms inspected.
    pub branch_arms: usize,
    /// Number of symbolic normal-return paths, without a feasibility claim.
    pub normal_returns: usize,
}

/// A named external summary used by the structural pass.
#[derive(Clone, Debug, Serialize)]
pub struct AuditedSummary {
    /// Charon declaration ID.
    pub declaration: usize,
    /// Exact nominal summary name.
    pub name: &'static str,
    /// Limited structural effect assumed for this opaque callee.
    pub assumption: &'static str,
}

/// Evidence coupled to the exact admitted document by the private context.
#[derive(Clone, Debug, Serialize)]
pub struct Report {
    /// Hash of the exact unmodified input bytes.
    pub document_sha256: String,
    /// The two source contacts.
    pub sources: Vec<SourceContact>,
    /// Complete inspected functions, including reached mutable canonical callees.
    pub functions: Vec<FunctionReport>,
    /// Individually named opaque callee summaries.
    pub summaries: Vec<AuditedSummary>,
    /// Remaining semantic and fidelity assumptions.
    pub assumptions: Vec<&'static str>,
}

/// Semantic route through the checked canonical and side matches.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum FollowupRouteTag {
    /// The first invocation returned `Ok`.
    CanonicalOk,
    /// The first invocation returned `Err` and its request selected `Left`.
    CanonicalErrLeft,
    /// The first invocation returned `Err` and its request selected `Right`.
    CanonicalErrRight,
}

/// One instantiated `SharedBounds::invoke` call in a followup route.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct FollowupCall {
    /// Containing structured block ID.
    pub block: usize,
    /// Actual call statement ID.
    pub statement: usize,
    /// Destination local containing the actual returned `Reply`.
    pub reply_local: usize,
}

/// Checked entry into a match arm in the retained body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct FollowupArm {
    /// Block containing the switch statement.
    pub switch_block: usize,
    /// Actual match switch statement ID.
    pub switch_statement: usize,
    /// Actual discriminated variant in the resolved enum declaration.
    pub variant: usize,
    /// Entered arm block ID.
    pub arm_block: usize,
}

/// One normal route through `SharedBounds::invoke_with_followup`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct FollowupRoute {
    /// Outcome and, on refusal, side of the first returned invocation.
    pub tag: FollowupRouteTag,
    /// Call consuming the entry receiver and using the entry request.
    pub first: FollowupCall,
    /// Arm selected by the first returned invocation's canonical result.
    pub canonical: FollowupArm,
    /// On refusal, arm selected by the first returned invocation's request side.
    pub side: Option<FollowupArm>,
    /// Call consuming the actual owner returned by `first`.
    pub second: FollowupCall,
    /// Block containing the reached return statement.
    pub return_block: usize,
    /// Return of the two actual invocations in order and the second returned owner.
    pub return_statement: usize,
}

/// Checked occurrence certificate for the admitted followup body.
///
/// The private constructor ties this evidence to the context that admitted it.
/// The certificates describe structural normal paths and leave scalar request
/// and reply equations to the generated proof.
#[derive(Debug, Serialize)]
pub struct FollowupCertificate {
    document_sha256: String,
    caller: usize,
    callee: usize,
    entry_block: usize,
    receiver_local: usize,
    request_local: usize,
    return_local: usize,
    owner_type: usize,
    request_type: usize,
    reply_type: usize,
    invocation_type: usize,
    canonical_type: usize,
    side_type: usize,
    two_reply_type: usize,
    routes: [FollowupRoute; 3],
}

impl FollowupCertificate {
    /// Returns the exact retained document's SHA-256 digest.
    pub fn document_sha256(&self) -> &str {
        &self.document_sha256
    }

    /// Returns the resolved `SharedBounds::invoke_with_followup` declaration ID.
    pub fn caller(&self) -> usize {
        self.caller
    }

    /// Returns the resolved `SharedBounds::invoke` declaration ID for both calls.
    pub fn callee(&self) -> usize {
        self.callee
    }

    /// Returns the actual caller entry block ID.
    pub fn entry_block(&self) -> usize {
        self.entry_block
    }

    /// Borrows the routes in `Ok`, `Err` with `Left`, `Err` with `Right` order.
    pub fn routes(&self) -> &[FollowupRoute; 3] {
        &self.routes
    }
}

/// Location membership for a supplied owner-origin rejection.
#[derive(Clone, Debug, Serialize)]
pub struct RejectionReport {
    /// Hash of the exact document containing the located instruction.
    pub document_sha256: String,
    /// Resolved actual invoke declaration ID.
    pub function: usize,
    /// Resolved nominal invoke role.
    pub name: &'static str,
    /// Actual normal-body statement ID.
    pub statement: usize,
    /// Original statement source span.
    pub span: Value,
    /// Hash of the complete actual located instruction.
    pub instruction_sha256: String,
}

/// Private-constructor location contact retaining its exact document.
///
/// This checks membership, not whether an arbitrary caller-supplied error was
/// produced by `inspect`. A runner must supply its actual inspection rejection.
pub struct RejectionContact<'a> {
    input: LlbcDocument<'a>,
    report: RejectionReport,
    _admitted: Value,
}

impl<'a> RejectionContact<'a> {
    /// Returns the exact document containing the rejection location.
    pub fn document(&self) -> LlbcDocument<'a> {
        self.input
    }
    /// Borrows the checked normal-body location receipt.
    pub fn report(&self) -> &RejectionReport {
        &self.report
    }
}

impl fmt::Debug for RejectionContact<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RejectionContact")
            .field("input", &self.input)
            .field("report", &self.report)
            .finish()
    }
}

/// A private-constructor contact retaining the admitted input and complete bodies.
pub struct Context<'a> {
    input: LlbcDocument<'a>,
    report: Report,
    followup: FollowupCertificate,
    _admitted: Value,
}

impl<'a> Context<'a> {
    /// Returns the exact unmodified admitted document.
    pub fn document(&self) -> LlbcDocument<'a> {
        self.input
    }
    /// Borrows the report coupled to that document and its embedded sources.
    pub fn report(&self) -> &Report {
        &self.report
    }
    /// Borrows the branch, call, and return occurrences in the admitted followup.
    pub fn followup(&self) -> &FollowupCertificate {
        &self.followup
    }
}

impl fmt::Debug for Context<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Context")
            .field("input", &self.input)
            .field("functions", &self.report.functions.len())
            .finish()
    }
}

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn array(v: &Value) -> Result<&[Value]> {
    v.as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| Reason::Encoding.into())
}

fn index(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| Reason::Encoding.into())
}

fn fields(v: &Value, names: &[&str]) -> Result<()> {
    let map = v.as_object().ok_or(Reason::Encoding)?;
    if map.len() != names.len() || names.iter().any(|name| !map.contains_key(*name)) {
        return Err(Reason::Encoding.into());
    }
    Ok(())
}

fn tag(v: &Value) -> Result<(&str, &Value)> {
    let map = v
        .as_object()
        .filter(|map| map.len() == 1)
        .ok_or(Reason::Encoding)?;
    let (key, value) = map.iter().next().ok_or(Reason::Encoding)?;
    Ok((key, value))
}

fn bind_sources(document: &Value, sources: &[SourceBinding<'_>]) -> Result<Vec<SourceContact>> {
    if sources.len() != SOURCE_PATHS.len() {
        return Err(Reason::SourceBinding.into());
    }
    let files = array(&document["translated"]["files"])?;
    if files.len() > MAX_ITEMS {
        return Err(Reason::Limit.into());
    }
    let mut contacts = Vec::new();
    for path in SOURCE_PATHS {
        let matches: Vec<_> = sources.iter().filter(|s| s.path == path).collect();
        let [supplied] = matches.as_slice() else {
            return Err(Reason::SourceBinding.into());
        };
        let local = path
            .strip_prefix("proofs/Issy/")
            .ok_or(Reason::SourceBinding)?;
        let matches: Vec<_> = files
            .iter()
            .filter(|f| f["name"] == serde_json::json!({"Local":local}))
            .collect();
        let [embedded] = matches.as_slice() else {
            return Err(Reason::SourceBinding.into());
        };
        let id = index(&embedded["id"])?;
        if files.get(id) != Some(*embedded)
            || embedded["crate_name"] != "issy_lifecycle"
            || embedded["contents"].as_str() != Some(supplied.contents)
        {
            return Err(Reason::SourceBinding.into());
        }
        contacts.push(SourceContact {
            path,
            file: id,
            sha256: hash(supplied.contents.as_bytes()),
        });
    }
    Ok(contacts)
}

/// Inspects the fixed normal-return shared Bounds owner-flow fragment.
///
/// Required bindings are `proofs/Issy/lifecycle/shared_bounds.rs` and
/// `proofs/Issy/lifecycle/shared_bounds_client.rs`. Bindings are compared with
/// actual embedded buffers, without pinning a baseline body or scalar policy.
/// All selected body instructions and arms remain in the admitted document.
/// Both `invoke_twice` and `invoke_with_followup` require exactly two calls that
/// thread the receiver through each actual returned owner. The followup also
/// checks the first request's origin, both switch scrutinees, and retention of
/// the actual invocations. Scalar equations remain generated-theorem obligations.
/// Mutable callees are checked for scalar-only footprints. Opaque
/// `core::option::Option::is_none` and the immutable `core::num::u32::MAX`
/// constant contact use individually named report summaries.
///
/// # Errors
/// Refuses ambiguous bindings, unsupported operations or aliases, origin
/// replacement, incomplete/nonreturning branches, and exhausted resource bounds.
pub fn inspect<'a>(input: LlbcDocument<'a>, sources: &[SourceBinding<'_>]) -> Result<Context<'a>> {
    if input.as_str().len() > MAX_BYTES {
        return Err(Reason::Limit.into());
    }
    let document = crate::parse_exact(input.as_str()).map_err(|_| Error::from(Reason::Encoding))?;
    let nodes = model::Nodes::new(&document)?;
    let contacts = bind_sources(&document, sources)?;
    let model = model::Model::new(&document, nodes)?;
    let document_sha256 = hash(input.as_str().as_bytes());
    let (functions, followup) = flow::inspect(&model, &document_sha256)?;
    let report = Report {
        document_sha256,
        sources: contacts,
        functions,
        summaries: vec![
            AuditedSummary {
                declaration: model.ids.is_none,
                name: "core::option::Option::is_none",
                assumption: "Opaque shared-reference-to-bool call has no writes, escapes, owner construction or replacement; its boolean value and termination are not proved here.",
            },
            AuditedSummary {
                declaration: model.ids.u32_max_initializer,
                name: "core::num::u32::MAX",
                assumption: "Immutable NamedConst read contacts only its opaque zero-argument U32 initializer and has no owner construction or replacement; its numerical value remains a generated-theorem and compiler-fidelity obligation.",
            },
        ],
        assumptions: vec![
            "Rust/rustc/Charon fidelity and artifact custody; this pass proves no native compiler adequacy.",
            "Encoded types, region instantiations and safe references correspond to the compiled program; structural paths are checked, but loan validity and exclusive alias semantics are not proved.",
            "The supplied two policy buffers bind exactly; canonical callee bodies bind to embedded sources, not separately supplied current canonical files.",
            "Scalar guard, payload and debit values remain generated-theorem obligations; no progress, unique external authority, unwind custody or ULLBC-to-LLBC correspondence claim.",
        ],
    };
    Ok(Context {
        input,
        report,
        followup,
        _admitted: document,
    })
}

/// Binds an owner-origin rejection to an actual normal invoke instruction.
///
/// Reuses the same bounded document/model decoding and complete instruction
/// census. It does not rerun flow or certify the supplied error's provenance.
/// Call with the error returned by inspection of this exact input.
///
/// # Errors
/// Refuses missing or foreign IDs, cleanup-only locations, malformed sources or
/// bodies, a different rejection category, and exhausted resource allowances.
pub fn locate_rejection<'a>(
    input: LlbcDocument<'a>,
    sources: &[SourceBinding<'_>],
    rejection: &Error,
) -> Result<RejectionContact<'a>> {
    if input.as_str().len() > MAX_BYTES {
        return Err(Reason::Limit.into());
    }
    let document = crate::parse_exact(input.as_str()).map_err(|_| Error::from(Reason::Encoding))?;
    let nodes = model::Nodes::new(&document)?;
    bind_sources(&document, sources)?;
    let model = model::Model::new(&document, nodes)?;
    let (function, statement, instruction) = flow::locate(&model, rejection)?;
    let report = RejectionReport {
        document_sha256: hash(input.as_str().as_bytes()),
        function,
        name: model::Role::Invoke.name(),
        statement,
        span: instruction["span"].clone(),
        instruction_sha256: hash(&serde_json::to_vec(instruction).map_err(|_| Reason::Encoding)?),
    };
    Ok(RejectionContact {
        input,
        report,
        _admitted: document,
    })
}
