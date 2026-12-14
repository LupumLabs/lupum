//! Compiler-linked contract contexts. Inspection does not establish a contract's truth.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use serde_json::{Value, json};

use crate::{FunctionId, LlbcDocument, Refusal, parse_exact};

mod closures;
mod isar;
pub mod lifecycle;
mod native;
mod records;
mod result;

const MAX_VISITS: usize = 1_000_000;
const MAX_DEPTH: usize = 128;
const MAX_PARAMETERS: usize = 8;
/// Each inert helper postcondition uses two annotated slots; comparison admits 65.
const MAX_HELPER_POSTCONDITIONS: usize = 32;

/// An argument supplied to the linked predicate in source parameter order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Observation {
    /// Value of the zero-based source parameter on entry, before mutation.
    Entry(usize),
    /// Value returned normally by the source function.
    Returned,
    /// Final value of the zero-based mutable source parameter.
    Final(usize),
}

/// Scalar values admitted by the observation interpreters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Scalar {
    /// A Boolean value or branch condition.
    Bool,
    /// An unsigned 32-bit value, without arithmetic in the symbolic profile.
    U32,
}

/// Complete Rust return carrier, distinct from backend failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Returned {
    /// A Boolean value.
    Bool,
    /// A Rust result with one scalar type for both alternatives.
    Result(Scalar),
}

/// A linked predicate and its observation arguments in one exact LLBC document.
///
/// No execution, purity, termination, or ownership theorem follows from this
/// signature interpretation. IDs are local to `document()`.
pub struct ScalarContract<'a> {
    input: LlbcDocument<'a>,
    subject: FunctionId,
    predicate: FunctionId,
    observations: Vec<Observation>,
    entries: Vec<Scalar>,
    returned: Returned,
    mutable: Option<usize>,
    // A second `&mut u32`, after `mutable` in parameter order; only the two-cell profile has one.
    second: Option<usize>,
    isar: Option<isar::Annotation>,
    helper_postconditions: Vec<(FunctionId, FunctionId)>,
}

impl std::fmt::Debug for ScalarContract<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ScalarContract")
            .field("input", &self.input)
            .field("subject", &self.subject)
            .field("predicate", &self.predicate)
            .field("observations", &self.observations)
            .field("entries", &self.entries)
            .field("returned", &self.returned)
            .field(
                "isar_statement_bytes",
                &self.isar.as_ref().map(|annotation| annotation.text.len()),
            )
            .field("helper_postconditions", &self.helper_postconditions)
            .finish()
    }
}

impl<'a> ScalarContract<'a> {
    /// Isar source carried by the linked predicate, not a proven proposition.
    pub fn isar_statement(&self) -> Option<&str> {
        self.isar
            .as_ref()
            .map(|annotation| annotation.text.as_str())
    }

    /// Literal byte range in the compiler-normalized source file, when available.
    ///
    /// This metadata is not a validated source map. Consumers must bind it to the
    /// predicate's compiler file and compare the literal with `isar_statement()`.
    pub fn isar_source_range(&self) -> Option<std::ops::Range<usize>> {
        self.isar.as_ref()?.source_range.clone()
    }

    /// Checks that enabling the postcondition preserves the extracted function.
    ///
    /// Each document retains at most 65 function slots, including this document's
    /// linked predicate. Live functions are the subject, profile-compatible scalar or
    /// single-cell Result helpers, and shared scalar `Fn` calls in dependency order. Auxiliary
    /// closure methods are compared but cannot be dependencies of live functions.
    /// The standard Result declaration is permitted when used. Sparse identities and closure/trait
    /// links are retained; direct references account for predicate insertion.
    /// Comparison retains executable structure, declaration identities,
    /// types, source text, target information, and extraction options. Only source
    /// locations, control-node IDs, comments, hash-cons numbering, destination
    /// paths, and the subject's postcondition link are omitted.
    /// This is structural correspondence between two Charon extractions, not a
    /// Rust compiler adequacy or contract-truth theorem.
    ///
    /// # Errors
    /// Refuses unsupported declarations or calls, differing structure, malformed shared
    /// nodes, or exhausted traversal bounds.
    pub fn compare_native(&self, native: LlbcDocument<'_>) -> Result<(), Refusal> {
        native::compare(self, native)
    }

    /// Observation convention established from compiler-resolved types.
    pub const fn profile(&self) -> &'static str {
        match (self.returned, self.mutable) {
            (Returned::Result(Scalar::U32), _) if self.second.is_some() => "u32-result-two-cell-v1",
            (Returned::Bool, None) => "boolean-pure-v1",
            (Returned::Result(Scalar::Bool), None) => "boolean-result-pure-v1",
            (Returned::Bool, Some(_)) => "boolean-cell-v1",
            (Returned::Result(Scalar::Bool), Some(_)) => "boolean-result-cell-v1",
            (Returned::Result(Scalar::U32), _) => "u32-result-cell-v1",
        }
    }

    /// Types of entry observations, in source parameter order.
    pub fn entries(&self) -> &[Scalar] {
        &self.entries
    }

    /// Rust return carrier supplied intact to the predicate.
    pub const fn returned(&self) -> Returned {
        self.returned
    }

    /// Exact, unmodified input defining both declaration IDs.
    pub const fn document(&self) -> LlbcDocument<'a> {
        self.input
    }

    /// Source function selected by its resolved path.
    pub const fn subject(&self) -> FunctionId {
        self.subject
    }

    /// Predicate linked by Charon's reciprocal specification metadata.
    pub const fn predicate(&self) -> FunctionId {
        self.predicate
    }

    /// Predicate arguments, preserving source parameter order.
    pub fn observations(&self) -> &[Observation] {
        &self.observations
    }

    /// Inert helper postconditions as `(helper, predicate)` pairs, in helper order.
    ///
    /// Each helper is a top-level function whose postcondition links agree uniquely
    /// in both directions. It has no precondition, and no retained declaration refers
    /// to its predicate. Native comparison drops the predicate slot and the helper's
    /// link. This context does not check the helper annotation; its own root run must.
    pub fn helper_postconditions(&self) -> &[(FunctionId, FunctionId)] {
        &self.helper_postconditions
    }
}

/// Interprets scalar observations linked by compiler specification metadata.
///
/// The subject has one to eight parameters, at most one `&mut bool`, and otherwise
/// Boolean inputs. An Isar contract may instead observe Bool/U32 inputs, one or two
/// `&mut u32`, and `Result<u32, u32>`. The predicate takes all entry values in source
/// parameter order, followed by the return and the final cell values in parameter order.
/// It returns Bool. Each mutable input has its own signature region, numbered in
/// parameter order.
/// Both declarations must be local, safe, transparent, monomorphic Rust functions.
/// The subject's single mutable input may have one lifetime parameter.
/// Charon's parent, child, and specification-source links must agree uniquely.
/// Other top-level functions may carry their own linked postcondition when it is
/// inert; see [`ScalarContract::helper_postconditions`].
/// Local display names are not used to infer argument identity.
///
/// # Errors
/// Refuses unsupported signatures, malformed or ambiguous links, invalid shared
/// type definitions, changed compiler schema, or exhausted traversal bounds.
pub fn scalar_contract<'a>(
    input: LlbcDocument<'a>,
    path: &[&str],
) -> Result<ScalarContract<'a>, Refusal> {
    if path.is_empty()
        || path.len() > 128
        || path.iter().any(|part| part.is_empty() || part.len() > 1024)
    {
        return Err(refused("invalid source path"));
    }
    let document = parse_exact(input.as_str())?;
    if document.get("charon_version") != Some(&json!("0.1.232"))
        || document.get("has_errors") != Some(&json!(false))
        || document.pointer("/translated/options/preset") != Some(&json!("Aeneas"))
    {
        return Err(refused(
            "unsupported compiler schema, preset, or extraction errors",
        ));
    }
    let nodes = Nodes::new(&document)?;
    let functions = array(&document, "/translated/fun_decls")?;
    let mut declarations = BTreeMap::new();
    for (index, function) in functions.iter().enumerate() {
        if function.is_null() {
            continue;
        }
        let id = function
            .get("def_id")
            .and_then(Value::as_u64)
            .ok_or_else(|| refused("missing function identifier"))?;
        if id != index as u64 || declarations.insert(id, function).is_some() {
            return Err(refused(
                "function identifier differs from its declaration slot",
            ));
        }
    }
    let expected_name = json!(
        path.iter()
            .map(|part| json!({"Ident":[part,0]}))
            .collect::<Vec<_>>()
    );
    let selected: Vec<_> = declarations
        .iter()
        .filter(|(_, f)| f.pointer("/item_meta/name") == Some(&expected_name))
        .collect();
    let [(subject_id, subject)] = selected.as_slice() else {
        return Err(refused("source path is missing or ambiguous"));
    };
    let subject_id = **subject_id;
    let predicate_id = linked_predicate(&declarations, subject_id, subject)?;
    let predicate = declarations[&predicate_id];
    let (inputs, returned_kind) = signature(subject, SignatureRole::Subject, &nodes)?;
    let returned = match returned_kind {
        Kind::Scalar(Scalar::Bool) => Returned::Bool,
        Kind::Result(_, scalar) => Returned::Result(scalar),
        _ => return Err(refused("unsupported return carrier")),
    };
    if inputs.is_empty() || inputs.len() > MAX_PARAMETERS {
        return Err(refused("source parameter bound exceeded"));
    }
    let mut mutable = None;
    let mut second = None;
    let mut entries = Vec::with_capacity(inputs.len());
    for (index, ty) in inputs.iter().enumerate() {
        let scalar = match nodes.kind(ty)? {
            Kind::Scalar(scalar) => scalar,
            Kind::Mutable(scalar) if mutable.is_none() => {
                mutable = Some(index);
                scalar
            }
            // The profile rules below admit a second cell only as a `u32` beside the first.
            Kind::Mutable(scalar) if second.is_none() => {
                second = Some(index);
                scalar
            }
            _ => {
                return Err(refused(
                    "expected scalar inputs and at most two mutable parameters",
                ));
            }
        };
        entries.push(scalar);
    }
    let helper_postconditions =
        inert_postconditions(&document, &declarations, &nodes, subject_id, predicate_id)?;
    let inert: BTreeSet<_> = helper_postconditions
        .iter()
        .map(|(_, predicate)| predicate.get())
        .collect();
    let isar = isar::statement(&declarations, predicate_id, &inert)?;
    if (entries.contains(&Scalar::U32) || returned == Returned::Result(Scalar::U32))
        && (isar.is_none()
            || returned != Returned::Result(Scalar::U32)
            || mutable.is_none_or(|index| entries[index] != Scalar::U32)
            || second.is_some_and(|index| entries[index] != Scalar::U32))
    {
        return Err(refused(
            "u32 observations require an Isar Result/u32 cell contract",
        ));
    }
    if second.is_some() && returned != Returned::Result(Scalar::U32) {
        return Err(refused(
            "a second cell requires the Isar Result/u32 two-cell contract",
        ));
    }
    let (predicate_inputs, _) = signature(predicate, SignatureRole::Predicate, &nodes)?;
    let mut expected: Vec<_> = entries.iter().copied().map(Kind::Scalar).collect();
    expected.push(returned_kind);
    expected.extend(
        mutable
            .into_iter()
            .chain(second)
            .map(|index| Kind::Scalar(entries[index])),
    );
    if predicate_inputs.len() != expected.len()
        || predicate_inputs
            .iter()
            .zip(expected)
            .any(|(ty, kind)| nodes.kind(ty) != Ok(kind))
    {
        return Err(refused(
            "predicate does not match entry/return/final observations",
        ));
    }
    let mut observations: Vec<_> = (0..inputs.len()).map(Observation::Entry).collect();
    observations.push(Observation::Returned);
    observations.extend(mutable.into_iter().chain(second).map(Observation::Final));
    Ok(ScalarContract {
        input,
        subject: FunctionId(subject_id),
        predicate: FunctionId(predicate_id),
        observations,
        entries,
        returned,
        mutable,
        second,
        isar,
        helper_postconditions,
    })
}

/// The predicate linked to a top-level subject by reciprocal, unshared metadata.
fn linked_predicate(
    declarations: &BTreeMap<u64, &Value>,
    subject_id: u64,
    subject: &Value,
) -> Result<u64, Refusal> {
    let links = tagged(attributes(subject)?, "HasPostcondition");
    let [link] = links.as_slice() else {
        return Err(refused("expected one postcondition link"));
    };
    let predicate_id = link
        .as_u64()
        .ok_or_else(|| refused("invalid predicate identifier"))?;
    if predicate_id == subject_id || subject.get("src") != Some(&json!("TopLevel")) {
        return Err(refused("subject is not a distinct top-level function"));
    }
    let predicate = declarations
        .get(&predicate_id)
        .ok_or_else(|| refused("missing predicate declaration"))?;
    let expected_parent = json!({"Fun": subject_id});
    let reverse = tagged(attributes(predicate)?, "IsPostcondition");
    if reverse != vec![&expected_parent]
        || predicate.get("src")
            != Some(&json!({"Spec": {"kind": "Postcondition", "item": expected_parent}}))
    {
        return Err(refused(
            "predicate parent and specification source disagree",
        ));
    }
    for (id, function) in declarations {
        let attrs = attributes(function)?;
        if (*id != subject_id && tagged(attrs, "HasPostcondition").contains(&&json!(predicate_id)))
            || (*id != predicate_id && tagged(attrs, "IsPostcondition").contains(&&expected_parent))
            || (*id != predicate_id && function.get("src") == predicate.get("src"))
        {
            return Err(refused("specification link is shared or ambiguous"));
        }
    }
    Ok(predicate_id)
}

/// Linked helper postconditions that are safe to omit from this run's comparison.
///
/// The two-way link and the absence of references make the predicate inert here.
/// Its execution and its claim both stay outside this context.
fn inert_postconditions(
    document: &Value,
    declarations: &BTreeMap<u64, &Value>,
    nodes: &Nodes<'_>,
    subject: u64,
    predicate: u64,
) -> Result<Vec<(FunctionId, FunctionId)>, Refusal> {
    // One pass indexes every specification link and specification source, so each
    // helper check below is a lookup rather than a scan of all declarations.
    let owner = |value: &Value| {
        value
            .as_object()
            .filter(|object| object.len() == 1)?
            .get("Fun")?
            .as_u64()
    };
    let mut links: BTreeMap<(&str, u64), Vec<u64>> = BTreeMap::new();
    let mut specifications: BTreeMap<u64, Vec<(u64, &Value)>> = BTreeMap::new();
    let mut candidates = Vec::new();
    for (&id, function) in declarations {
        let attrs = attributes(function)?;
        for key in ["HasPostcondition", "HasPrecondition"] {
            for target in tagged(attrs, key).into_iter().filter_map(Value::as_u64) {
                links.entry((key, target)).or_default().push(id);
            }
        }
        for key in ["IsPostcondition", "IsPrecondition"] {
            for parent in tagged(attrs, key).into_iter().filter_map(owner) {
                links.entry((key, parent)).or_default().push(id);
            }
        }
        if let Some(source) = function.get("src")
            && let Some(item) = source.pointer("/Spec/item").and_then(owner)
        {
            specifications.entry(item).or_default().push((id, source));
        }
        if id != subject && !tagged(attrs, "HasPostcondition").is_empty() {
            candidates.push(id);
        }
    }
    if candidates.len() > MAX_HELPER_POSTCONDITIONS {
        return Err(refused("helper postcondition inventory exceeds bound"));
    }
    let linked_by = |key, id| links.get(&(key, id)).map_or(&[][..], Vec::as_slice);
    let mut pairs = Vec::new();
    for helper in candidates {
        let function = declarations[&helper];
        let links = tagged(attributes(function)?, "HasPostcondition");
        let [link] = links.as_slice() else {
            return Err(refused("expected one helper postcondition link"));
        };
        let target = link
            .as_u64()
            .ok_or_else(|| refused("invalid predicate identifier"))?;
        let linked = declarations
            .get(&target)
            .ok_or_else(|| refused("missing predicate declaration"))?;
        let parent = json!({"Fun": helper});
        if target == helper
            || target == subject
            || target == predicate
            || function.get("src") != Some(&json!("TopLevel"))
            || tagged(attributes(linked)?, "IsPostcondition") != vec![&parent]
            || linked.get("src")
                != Some(&json!({"Spec": {"kind": "Postcondition", "item": parent}}))
        {
            return Err(refused(
                "helper predicate parent and specification source disagree",
            ));
        }
        let sharing: Vec<u64> = specifications
            .get(&helper)
            .into_iter()
            .flatten()
            .filter(|(_, source)| linked.get("src") == Some(*source))
            .map(|(id, _)| *id)
            .collect();
        if linked_by("HasPostcondition", target) != [helper]
            || linked_by("IsPostcondition", helper) != [target]
            || sharing != [target]
            || [helper, target].into_iter().any(|side| {
                !linked_by("HasPrecondition", side).is_empty()
                    || !linked_by("IsPrecondition", side).is_empty()
            })
        {
            return Err(refused("helper specification link is shared or ambiguous"));
        }
        for side in [function, linked] {
            let attrs = attributes(side)?;
            if !tagged(attrs, "HasPrecondition").is_empty()
                || !tagged(attrs, "IsPrecondition").is_empty()
            {
                return Err(refused("helper postcondition requires no precondition"));
            }
        }
        pairs.push((FunctionId(helper), FunctionId(target)));
    }
    let inert: BTreeSet<_> = pairs.iter().map(|(_, predicate)| predicate.get()).collect();
    if !inert.is_empty() {
        let mut roots: Vec<&Value> = declarations
            .iter()
            .filter(|(id, _)| !inert.contains(id))
            .map(|(_, function)| *function)
            .collect();
        for path in [
            "/translated/global_decls",
            "/translated/trait_decls",
            "/translated/trait_impls",
        ] {
            roots.extend(array(document, path)?);
        }
        let methods = array(document, "/translated/trait_impls")?
            .iter()
            .filter_map(|implementation| implementation.get("methods").and_then(Value::as_array))
            .flatten()
            .filter_map(|method| method.pointer("/skip_binder/id").and_then(Value::as_u64));
        if methods.into_iter().any(|id| inert.contains(&id)) || refers_to(roots, &inert, nodes)? {
            return Err(refused(
                "an executable declaration refers to a helper predicate",
            ));
        }
    }
    Ok(pairs)
}

/// Whether a direct function reference reachable from `pending` names a target.
fn refers_to<'a>(
    mut pending: Vec<&'a Value>,
    targets: &BTreeSet<u64>,
    nodes: &Nodes<'a>,
) -> Result<bool, Refusal> {
    // Each shared definition is visited inline and at most once more by reference.
    let mut remaining = 2 * MAX_VISITS;
    let mut visited = BTreeSet::new();
    while let Some(value) = pending.pop() {
        remaining = remaining
            .checked_sub(1)
            .ok_or_else(|| refused("reference traversal bound exceeded"))?;
        match value {
            Value::Object(map) => {
                if map
                    .get("Fun")
                    .and_then(|function| function.get("Regular"))
                    .and_then(Value::as_u64)
                    .is_some_and(|id| targets.contains(&id))
                {
                    return Ok(true);
                }
                if let Some(id) = map.get("Deduplicated").and_then(Value::as_u64)
                    && visited.insert(id)
                {
                    pending.extend(nodes.definitions.get(&id).copied());
                }
                pending.extend(map.values());
            }
            Value::Array(values) => pending.extend(values),
            _ => {}
        }
    }
    Ok(false)
}

fn refused(reason: &'static str) -> Refusal {
    Refusal::Contract(reason)
}

fn array<'a>(value: &'a Value, path: &str) -> Result<&'a Vec<Value>, Refusal> {
    value
        .pointer(path)
        .and_then(Value::as_array)
        .ok_or_else(|| refused("missing array field"))
}

fn tagged<'a>(attributes: &'a [Value], key: &str) -> Vec<&'a Value> {
    attributes.iter().filter_map(|attr| attr.get(key)).collect()
}

fn attributes(function: &Value) -> Result<&Vec<Value>, Refusal> {
    let attrs = array(function, "/item_meta/attr_info/attributes")?;
    for attr in attrs {
        if let Some(object) = attr.as_object()
            && [
                "HasPostcondition",
                "IsPostcondition",
                "HasPrecondition",
                "IsPrecondition",
            ]
            .iter()
            .any(|key| object.contains_key(*key))
            && object.len() != 1
        {
            return Err(refused("malformed specification attribute"));
        }
    }
    Ok(attrs)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SignatureRole {
    Subject,
    Predicate,
    Helper,
    /// A helper whose postcondition link `scalar_contract` found inert.
    AnnotatedHelper,
}

/// Specification role, locality, safety, ABI and generic checks shared by every profile.
fn function_kind(function: &Value, role: SignatureRole) -> Result<(), Refusal> {
    for attr in attributes(function)? {
        let allowed = match role {
            SignatureRole::Subject | SignatureRole::AnnotatedHelper => Some("HasPostcondition"),
            SignatureRole::Predicate => Some("IsPostcondition"),
            SignatureRole::Helper => None,
        };
        for key in [
            "HasPostcondition",
            "IsPostcondition",
            "HasPrecondition",
            "IsPrecondition",
        ] {
            if Some(key) != allowed && attr.get(key).is_some() {
                return Err(refused(
                    "additional specification roles are outside this profile",
                ));
            }
        }
    }
    if function.pointer("/item_meta/is_local") != Some(&json!(true))
        || function.pointer("/item_meta/opacity") != Some(&json!("Transparent"))
        || function.pointer("/signature/is_unsafe") != Some(&json!(false))
        || function.pointer("/signature/is_variadic") != Some(&json!(false))
        || function.pointer("/signature/abi") != Some(&json!("Rust"))
        || function.get("is_global_initializer") != Some(&Value::Null)
    {
        return Err(refused("unsupported function kind"));
    }
    let generics = function
        .get("generics")
        .and_then(Value::as_object)
        .ok_or_else(|| refused("missing generics"))?;
    if generics.len() != 7 {
        return Err(refused("unsupported generic metadata"));
    }
    for key in [
        "types",
        "const_generics",
        "trait_clauses",
        "regions_outlive",
        "types_outlive",
        "trait_type_constraints",
    ] {
        if generics
            .get(key)
            .and_then(Value::as_array)
            .is_none_or(|values| !values.is_empty())
        {
            return Err(refused("unsupported generic parameters or constraints"));
        }
    }
    Ok(())
}

fn signature<'a>(
    function: &'a Value,
    role: SignatureRole,
    nodes: &Nodes<'_>,
) -> Result<(&'a Vec<Value>, Kind), Refusal> {
    function_kind(function, role)?;
    let inputs = array(function, "/signature/inputs")?;
    let references = inputs
        .iter()
        .filter(|ty| matches!(nodes.kind(ty), Ok(Kind::Mutable(_))))
        .count();
    let regions = array(function, "/generics/regions")?;
    // Charon gives each reference its own region, numbered in parameter order.
    if (role == SignatureRole::Predicate && references > 0)
        || regions.len() != references
        || regions
            .iter()
            .enumerate()
            .any(|(index, region)| region.get("index") != Some(&json!(index)))
    {
        return Err(refused("unsupported lifetime parameters"));
    }
    let mut binder = 0_usize;
    for ty in inputs {
        if matches!(nodes.kind(ty)?, Kind::Mutable(_)) {
            if nodes.resolve(ty)?.pointer("/Ref/0") != Some(&json!({"Var":{"Free":binder}})) {
                return Err(refused(
                    "signature reference does not use its lifetime binder",
                ));
            }
            binder += 1;
        }
    }
    let returned = nodes.kind(
        function
            .pointer("/signature/output")
            .ok_or_else(|| refused("missing return type"))?,
    )?;
    if matches!(returned, Kind::Mutable(_))
        || (role == SignatureRole::Predicate && returned != Kind::Scalar(Scalar::Bool))
    {
        return Err(refused("unsupported return carrier"));
    }
    let body = function
        .pointer("/body/Structured")
        .ok_or_else(|| refused("missing structured body"))?;
    if body.pointer("/locals/arg_count").and_then(Value::as_u64) != Some(inputs.len() as u64) {
        return Err(refused("body parameter count differs from signature"));
    }
    let locals = array(body, "/locals/locals")?;
    if locals.len() <= inputs.len() {
        return Err(refused("missing body parameter locals"));
    }
    for (index, local) in locals.iter().take(inputs.len() + 1).enumerate() {
        let expected = if index == 0 {
            returned
        } else {
            nodes.kind(&inputs[index - 1])?
        };
        if local.get("index").and_then(Value::as_u64) != Some(index as u64)
            || nodes.kind(
                local
                    .get("ty")
                    .ok_or_else(|| refused("missing local type"))?,
            )? != expected
        {
            return Err(refused(
                "body parameter identity or type differs from signature",
            ));
        }
        if matches!(expected, Kind::Mutable(_)) {
            let ty = nodes.resolve(&local["ty"])?;
            let region = &ty["Ref"][0];
            if region.as_object().is_none_or(|map| map.len() != 1)
                || region.get("Body").and_then(Value::as_u64).is_none()
            {
                return Err(refused("body reference lacks a body region"));
            }
        }
    }
    Ok((inputs, returned))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Scalar(Scalar),
    Mutable(Scalar),
    Result(u64, Scalar),
}

struct Nodes<'a> {
    document: &'a Value,
    definitions: BTreeMap<u64, &'a Value>,
}

impl<'a> Nodes<'a> {
    fn new(document: &'a Value) -> Result<Self, Refusal> {
        let mut nodes = Self {
            document,
            definitions: BTreeMap::new(),
        };
        let mut remaining = MAX_VISITS;
        nodes.scan(document, &mut remaining, 0)?;
        Ok(nodes)
    }

    fn scan(
        &mut self,
        value: &'a Value,
        remaining: &mut usize,
        depth: usize,
    ) -> Result<(), Refusal> {
        if depth > MAX_DEPTH {
            return Err(refused("shared-node traversal depth exceeded"));
        }
        *remaining = remaining
            .checked_sub(1)
            .ok_or_else(|| refused("shared-node traversal bound exceeded"))?;
        match value {
            Value::Object(map) => {
                if let Some(node) = map.get("HashConsedValue") {
                    let parts = node
                        .as_array()
                        .ok_or_else(|| refused("invalid shared node"))?;
                    if map.len() != 1 || parts.len() != 2 {
                        return Err(refused("invalid shared node"));
                    }
                    let id = parts[0]
                        .as_u64()
                        .ok_or_else(|| refused("invalid shared-node identifier"))?;
                    if self.definitions.insert(id, &parts[1]).is_some() {
                        return Err(refused("duplicate shared-node definition"));
                    }
                }
                for child in map.values() {
                    self.scan(child, remaining, depth + 1)?;
                }
            }
            Value::Array(values) => {
                for child in values {
                    self.scan(child, remaining, depth + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn resolve(&self, value: &'a Value) -> Result<&'a Value, Refusal> {
        let object = value
            .as_object()
            .ok_or_else(|| refused("invalid shared type"))?;
        if object.len() != 1 {
            return Err(refused("invalid shared type"));
        }
        if let Some(parts) = object.get("HashConsedValue").and_then(Value::as_array) {
            return Ok(&parts[1]);
        }
        let id = object
            .get("Deduplicated")
            .and_then(Value::as_u64)
            .ok_or_else(|| refused("invalid type reference"))?;
        self.definitions
            .get(&id)
            .copied()
            .ok_or_else(|| refused("unresolved type reference"))
    }

    fn kind(&self, value: &'a Value) -> Result<Kind, Refusal> {
        let value = self.resolve(value)?;
        if let Ok(scalar) = Self::scalar(value) {
            return Ok(Kind::Scalar(scalar));
        }
        if value.get("Adt").is_some() {
            return result::kind(self, value);
        }
        let parts = value
            .get("Ref")
            .and_then(Value::as_array)
            .ok_or_else(|| refused("unsupported observation type"))?;
        if value.as_object().is_none_or(|map| map.len() != 1)
            || parts.len() != 3
            || parts[2] != "Mut"
        {
            return Err(refused("unsupported reference type"));
        }
        // Signature binders are pinned by position in `signature`; bodies use body regions.
        let free = parts[0]
            .pointer("/Var/Free")
            .and_then(Value::as_u64)
            .is_some_and(|index| parts[0] == json!({"Var": {"Free": index}}));
        if !free
            && !(parts[0].as_object().is_some_and(|map| map.len() == 1)
                && parts[0].get("Body").and_then(Value::as_u64).is_some())
        {
            return Err(refused("unsupported reference region"));
        }
        Ok(Kind::Mutable(Self::scalar(self.resolve(&parts[1])?)?))
    }

    fn scalar(value: &Value) -> Result<Scalar, Refusal> {
        if value == &json!({"Literal": "Bool"}) {
            Ok(Scalar::Bool)
        } else if value == &json!({"Literal": {"UInt": "U32"}}) {
            Ok(Scalar::U32)
        } else {
            Err(refused("unsupported observation scalar"))
        }
    }
}
