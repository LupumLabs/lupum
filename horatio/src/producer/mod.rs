//! Exact-shape bridge for the owned producer's atomic clock boundary.

use serde_json::Value;
use std::{fmt, num::NonZeroUsize};

use super::graph::{count_key, has_name, resolve};
use super::{FunctionId, LlbcDocument, Refusal, fmt_artifact, parse_exact};

mod source_files;

const CLOCK_PATH: [&str; 4] = ["minerva", "kairos", "clock", "Clock"];
const EXTRACTION_SOURCE_PATH: [&str; 4] = ["minerva", "metis", "producer", "ExtractionTimeSource"];
const PRODUCER_PATH: [&str; 4] = ["minerva", "metis", "producer", "Producer"];
const EVENT_PATH: [&str; 4] = ["minerva", "metis", "event", "Event"];
const VERSION_VECTOR_PATH: [&str; 4] = ["minerva", "metis", "version_vector", "VersionVector"];
const RESULT_PATH: [&str; 3] = ["core", "result", "Result"];
const CLOCK_ERROR_PATH: [&str; 5] = ["minerva", "kairos", "clock", "error", "ClockError"];
const FOLD_PATH: [&str; 5] = ["minerva", "kairos", "clock", "fold", "advance"];
const STATE_PATH: [&str; 5] = ["minerva", "kairos", "clock", "state", "ClockState"];
const KAIROS_PATH: [&str; 4] = ["minerva", "kairos", "stamp", "Kairos"];
const TIME_SOURCE_PATH: [&str; 4] = ["minerva", "kairos", "time", "TimeSource"];
const TO_U16_PATH: [&str; 4] = ["minerva", "kairos", "stamp", "ToU16"];
const CLOCK_OPACITY: &str = "crate::kairos::clock";
const ROOT_PATHS: [&str; 3] = [
    "crate::metis::producer::producer_clock_new_extraction_root",
    "crate::metis::producer::producer_clock_observe_extraction_root",
    "crate::metis::producer::producer_clock_produce_extraction_root",
];
const ROOTS: [(&[&str], &str); 3] = [
    (
        &[
            "minerva",
            "metis",
            "producer",
            "producer_clock_new_extraction_root",
        ],
        r#"pub(super) fn producer_clock_new_extraction_root(
    reading: u64,
    station_id: u32,
) -> Result<Producer<Clock<ExtractionTimeSource>>, crate::kairos::ClockError> {
    Clock::with_default_config(ExtractionTimeSource(reading), station_id).map(Producer::new)
}"#,
    ),
    (
        &[
            "minerva",
            "metis",
            "producer",
            "producer_clock_observe_extraction_root",
        ],
        r#"pub(super) fn producer_clock_observe_extraction_root(
    mut producer: Producer<Clock<ExtractionTimeSource>>,
    event: Event<()>,
) -> (Producer<Clock<ExtractionTimeSource>>, Event<()>) {
    producer.observe(&event);
    (producer, event)
}"#,
    ),
    (
        &[
            "minerva",
            "metis",
            "producer",
            "producer_clock_produce_extraction_root",
        ],
        r#"pub(super) fn producer_clock_produce_extraction_root(
    mut producer: Producer<Clock<ExtractionTimeSource>>,
    kairotic: u16,
) -> (Producer<Clock<ExtractionTimeSource>>, Event<()>) {
    let event = producer.produce(kairotic, ());
    (producer, event)
}"#,
    ),
];
const ADVANCE_FROM_SOURCE: &str = r#"fn advance_from(&self, current_physical: u64, previous: Option<Kairos>) -> (u64, u16) {
        let remote = previous.map(|prev| (prev.physical(), prev.logical()));
        let mut attempt = 1;

        loop {
            let old_state = self.state.load(Ordering::Acquire);

            let advance = fold::advance(ClockState(old_state).last(), current_physical, remote);
            if advance.forward_skew > 0 {
                let _ = self
                    .max_forward_skew
                    .fetch_max(advance.forward_skew, Ordering::Relaxed);
            }
            if advance.backward_skew > 0 {
                let _ = self
                    .max_backward_skew
                    .fetch_max(advance.backward_skew, Ordering::Relaxed);
            }

            let new_state = ClockState::minted(advance.physical, advance.logical).0;

            if self
                .state
                .compare_exchange(old_state, new_state, Ordering::SeqCst, Ordering::Acquire)
                .is_ok()
            {
                let _ = self.peak_attempts.fetch_max(attempt, Ordering::Relaxed);
                return (advance.physical, advance.logical);
            }

            // CAS lost a race; another thread committed a newer state. Recompute
            // and retry. With lock-free 128-bit atomics the loop is lock-free,
            // not wait-free. Backoff spins; it never touches the time source.
            self.config.backoff.backoff(attempt);
            // Saturating: the infallible loop must not panic on overflow even in
            // the impossible u32::MAX-retry limit.
            attempt = attempt.saturating_add(1);
        }
    }"#;
const NOW_SOURCE: &str = r#"pub fn now<T: ToU16>(&self, kairotic: T) -> Kairos {
        let (physical, logical) = self.advance(None);
        Kairos::new(physical, logical, self.station_id, kairotic)
    }"#;
const OBSERVE_SOURCE: &str = r#"pub fn observe(&self, remote: Kairos) {
        let _ = self.advance(Some(remote));
    }"#;
const ADVANCE_SOURCE: &str = r#"fn advance(&self, previous: Option<Kairos>) -> (u64, u16) {
        self.advance_from(self.time_source.now(), previous)
    }"#;

/// The two Charon views required at the producer proof boundary.
pub struct ProducerBridgeInputs<'a> {
    /// Full graph used to recognize the shipped atomic implementation.
    pub source: LlbcDocument<'a>,
    /// Same source selection with the clock module opaque.
    pub opaque: LlbcDocument<'a>,
}

/// Opaque producer LLBC admitted for the producer proof.
#[derive(PartialEq, Eq)]
pub struct ProducerLlbc(String);

impl ProducerLlbc {
    /// Returns the checked opaque Charon view.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Returns the checked opaque Charon view.
    pub fn into_string(self) -> String {
        self.0
    }
}

impl fmt::Debug for ProducerLlbc {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_artifact("ProducerLlbc", &self.0, formatter)
    }
}

/// An admitted opaque producer graph and the census that established it.
#[derive(Debug, PartialEq, Eq)]
pub struct ProducerBridge {
    llbc: ProducerLlbc,
    report: ProducerBridgeReport,
}

impl ProducerBridge {
    /// Returns the admitted opaque producer graph.
    pub const fn llbc(&self) -> &ProducerLlbc {
        &self.llbc
    }

    /// Returns the graph census established by the bridge.
    pub const fn report(&self) -> &ProducerBridgeReport {
        &self.report
    }

    /// Separates the checked graph from its census without discarding data.
    pub fn into_parts(self) -> (ProducerLlbc, ProducerBridgeReport) {
        (self.llbc, self.report)
    }
}

/// Stable identifiers and cardinalities established by the bridge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProducerBridgeReport {
    source_function_id: FunctionId,
    checked_calls: NonZeroUsize,
    opaque_clock_methods: NonZeroUsize,
}

impl ProducerBridgeReport {
    /// Returns the full `Clock::advance_from` body's Charon function identifier.
    pub const fn source_function_id(&self) -> FunctionId {
        self.source_function_id
    }

    /// Returns the number of operational calls checked in that body.
    pub const fn checked_calls(&self) -> NonZeroUsize {
        self.checked_calls
    }

    /// Returns the number of clock methods exposed by the opaque producer view.
    pub const fn opaque_clock_methods(&self) -> NonZeroUsize {
        self.opaque_clock_methods
    }
}

/// Validates the atomic implementation and releases its source-identical opaque view.
///
/// The full view is never translated by Aeneas. It witnesses the exact atomic
/// implementation modeled by the hand-written relation. The opaque view keeps
/// Aeneas on the source-derived producer and knowledge operations without
/// presenting unsupported atomics or interior mutability as pure state.
///
/// # Errors
///
/// Returns [`Refusal`] if either graph or its extraction options deviate, the
/// source and opaque views do not correspond, or the reviewed clock and root
/// postconditions are not established.
pub fn bridge_producer(inputs: ProducerBridgeInputs<'_>) -> Result<ProducerBridge, Refusal> {
    let source = parse_exact(inputs.source.0)?;
    let opaque = parse_exact(inputs.opaque.0)?;
    check_declaration_ids(&source, ProducerView::Source)?;
    check_declaration_ids(&opaque, ProducerView::Opaque)?;
    check_common(&source, &[], ProducerView::Source)?;
    check_common(&opaque, &[CLOCK_OPACITY], ProducerView::Opaque)?;
    check_correspondence(&source, &opaque)?;

    let source_clock = unique_type_id(&source, &CLOCK_PATH, "Clock")?;
    let state = unique_type_id(&source, &STATE_PATH, "ClockState")?;
    check_clock(&source, source_clock)?;
    check_clock_entry_paths(&source, source_clock)?;
    let advance = unique_method(&source, source_clock, "advance_from")?;
    let checked_calls = check_advance_from(&source, advance, state)?;
    let source_function_id = definition_id(advance, "advance_from has no function id")?;

    let opaque_clock_methods = check_opaque_clock(&source, &opaque)?;
    Ok(ProducerBridge {
        llbc: ProducerLlbc(inputs.opaque.0.to_owned()),
        report: ProducerBridgeReport {
            source_function_id: FunctionId(source_function_id),
            checked_calls,
            opaque_clock_methods,
        },
    })
}

#[derive(Clone, Copy)]
enum ProducerView {
    Source,
    Opaque,
}

impl ProducerView {
    const fn refusal(self, detail: &'static str) -> Refusal {
        match self {
            Self::Source => Refusal::ProducerSource(detail),
            Self::Opaque => Refusal::ProducerOpaque(detail),
        }
    }
}

fn check_declaration_ids(document: &Value, view: ProducerView) -> Result<(), Refusal> {
    for (pointer, detail) in [
        (
            "/translated/type_decls",
            "type declaration ids are absent or off-slot",
        ),
        (
            "/translated/trait_decls",
            "trait declaration ids are absent or off-slot",
        ),
        (
            "/translated/trait_impls",
            "trait implementation ids are absent or off-slot",
        ),
        (
            "/translated/global_decls",
            "global declaration ids are absent or off-slot",
        ),
        (
            "/translated/fun_decls",
            "function declaration ids are absent or off-slot",
        ),
    ] {
        let declarations = document
            .pointer(pointer)
            .and_then(Value::as_array)
            .ok_or_else(|| view.refusal(detail))?;
        if declarations
            .iter()
            .enumerate()
            .any(|(index, declaration)| match declaration {
                Value::Null => false,
                Value::Object(_) => {
                    declaration.pointer("/def_id").and_then(Value::as_u64) != Some(index as u64)
                }
                _ => true,
            })
        {
            return Err(view.refusal(detail));
        }
    }
    if !trait_clause_index_vecs_are_positional(document) {
        return Err(view.refusal("trait clause ids are absent or off-slot"));
    }
    Ok(())
}

fn trait_clause_index_vecs_are_positional(value: &Value) -> bool {
    match value {
        Value::Object(object) => {
            for field in ["trait_clauses", "implied_clauses"] {
                if object
                    .get(field)
                    .is_some_and(|clauses| !clause_ids_are_positional(clauses))
                {
                    return false;
                }
            }
            object.values().all(trait_clause_index_vecs_are_positional)
        }
        Value::Array(values) => values.iter().all(trait_clause_index_vecs_are_positional),
        _ => true,
    }
}

fn clause_ids_are_positional(clauses: &Value) -> bool {
    clauses.as_array().is_some_and(|clauses| {
        clauses.iter().enumerate().all(|(index, clause)| {
            clause.pointer("/clause_id").and_then(Value::as_u64) == Some(index as u64)
        })
    })
}

fn check_common(document: &Value, opacity: &[&str], view: ProducerView) -> Result<(), Refusal> {
    if document.pointer("/has_errors").and_then(Value::as_bool) != Some(false)
        || document
            .pointer("/translated/crate_name")
            .and_then(Value::as_str)
            != Some("minerva")
    {
        return Err(view.refusal("crate identity deviates"));
    }
    let options = document
        .pointer("/translated/options")
        .ok_or_else(|| view.refusal("translation options are absent"))?;
    if options.pointer("/preset").and_then(Value::as_str) != Some("Aeneas") {
        return Err(view.refusal("translation preset deviates"));
    }
    if options
        .pointer("/no_dedup_serialized_ast")
        .and_then(Value::as_bool)
        != Some(true)
        || options.pointer("/start_from")
            != Some(&Value::Array(
                ROOT_PATHS
                    .iter()
                    .map(|path| Value::String((*path).into()))
                    .collect(),
            ))
        || options.pointer("/opaque")
            != Some(&Value::Array(
                opacity
                    .iter()
                    .map(|path| Value::String((*path).into()))
                    .collect(),
            ))
    {
        return Err(view.refusal("translation selection deviates"));
    }
    if count_key(document, "Deduplicated") != 0 || count_key(document, "HashConsedValue") != 0 {
        return Err(view.refusal("serialized graph is deduplicated"));
    }
    check_roots(document)
}

fn check_correspondence(source: &Value, opaque: &Value) -> Result<(), Refusal> {
    if source.pointer("/charon_version") != opaque.pointer("/charon_version")
        || source.pointer("/translated/target_information")
            != opaque.pointer("/translated/target_information")
    {
        return Err(Refusal::ProducerCorrespondence(
            "translator or target differs",
        ));
    }

    let mut source_options = source
        .pointer("/translated/options")
        .cloned()
        .ok_or_else(|| ProducerView::Source.refusal("translation options are absent"))?;
    let mut opaque_options = opaque
        .pointer("/translated/options")
        .cloned()
        .ok_or_else(|| ProducerView::Opaque.refusal("translation options are absent"))?;
    for (options, view) in [
        (&mut source_options, ProducerView::Source),
        (&mut opaque_options, ProducerView::Opaque),
    ] {
        *options
            .pointer_mut("/dest_file")
            .ok_or_else(|| view.refusal("destination option is absent"))? = Value::Null;
        *options
            .pointer_mut("/opaque")
            .ok_or_else(|| view.refusal("opacity option is absent"))? = Value::Array(Vec::new());
    }
    if source_options != opaque_options {
        return Err(Refusal::ProducerCorrespondence(
            "translation options differ beyond opacity and destination",
        ));
    }

    source_files::check_correspondence(source, opaque)
}

fn check_roots(document: &Value) -> Result<(), Refusal> {
    for (path, source) in ROOTS {
        let matching: Vec<&Value> = functions(document)
            .filter(|function| has_name(function, path))
            .collect();
        let [root] = matching[..] else {
            return Err(Refusal::ProducerRoot("extraction root is not unique"));
        };
        if root.pointer("/item_meta/is_local").and_then(Value::as_bool) != Some(true)
            || root.pointer("/item_meta/opacity").and_then(Value::as_str) != Some("Transparent")
            || root.pointer("/item_meta/lang_item") != Some(&Value::Null)
            || root
                .pointer("/item_meta/source_text")
                .and_then(Value::as_str)
                != Some(source)
            || root.pointer("/src").and_then(Value::as_str) != Some("TopLevel")
            || root
                .pointer("/signature/is_unsafe")
                .and_then(Value::as_bool)
                != Some(false)
            || root.pointer("/signature/abi").and_then(Value::as_str) != Some("Rust")
            || root
                .pointer("/signature/is_variadic")
                .and_then(Value::as_bool)
                != Some(false)
            || root
                .get("body")
                .and_then(|body| body.get("Structured"))
                .is_none()
        {
            return Err(Refusal::ProducerRoot("extraction root deviates"));
        }
        check_root_signature(document, root, path.last().copied().unwrap_or_default())?;
    }
    Ok(())
}

fn check_root_signature(document: &Value, root: &Value, name: &str) -> Result<(), Refusal> {
    let inputs = root
        .pointer("/signature/inputs")
        .and_then(Value::as_array)
        .ok_or(Refusal::ProducerRoot("root inputs are absent"))?;
    let output = root
        .pointer("/signature/output")
        .ok_or(Refusal::ProducerRoot("root output is absent"))?;
    let valid = match name {
        "producer_clock_new_extraction_root" => {
            inputs.len() == 2
                && is_uint(document, &inputs[0], "U64")
                && is_uint(document, &inputs[1], "U32")
                && named_adt_args(document, output, &RESULT_PATH).is_some_and(|arguments| {
                    arguments.len() == 2
                        && is_owned_producer(document, &arguments[0])
                        && is_nullary_adt(document, &arguments[1], &CLOCK_ERROR_PATH)
                })
        }
        "producer_clock_observe_extraction_root" => {
            inputs.len() == 2
                && is_owned_producer(document, &inputs[0])
                && is_unit_event(document, &inputs[1])
                && is_producer_event_pair(document, output)
        }
        "producer_clock_produce_extraction_root" => {
            inputs.len() == 2
                && is_owned_producer(document, &inputs[0])
                && is_uint(document, &inputs[1], "U16")
                && is_producer_event_pair(document, output)
        }
        _ => false,
    };
    if valid {
        Ok(())
    } else {
        Err(Refusal::ProducerRoot("owned carrier signature deviates"))
    }
}

fn is_owned_producer(document: &Value, ty: &Value) -> bool {
    named_adt_args(document, ty, &PRODUCER_PATH)
        .is_some_and(|arguments| arguments.len() == 1 && is_owned_clock(document, &arguments[0]))
}

fn is_owned_clock(document: &Value, ty: &Value) -> bool {
    named_adt_args(document, ty, &CLOCK_PATH).is_some_and(|arguments| {
        arguments.len() == 1 && is_nullary_adt(document, &arguments[0], &EXTRACTION_SOURCE_PATH)
    })
}

fn is_unit_event(document: &Value, ty: &Value) -> bool {
    named_adt_args(document, ty, &EVENT_PATH).is_some_and(|arguments| {
        arguments.len() == 2
            && tuple_args(document, &arguments[0]).is_some_and(Vec::is_empty)
            && is_nullary_adt(document, &arguments[1], &VERSION_VECTOR_PATH)
    })
}

fn is_producer_event_pair(document: &Value, ty: &Value) -> bool {
    tuple_args(document, ty).is_some_and(|arguments| {
        arguments.len() == 2
            && is_owned_producer(document, &arguments[0])
            && is_unit_event(document, &arguments[1])
    })
}

fn is_nullary_adt(document: &Value, ty: &Value, path: &[&str]) -> bool {
    named_adt_args(document, ty, path).is_some_and(Vec::is_empty)
}

fn named_adt_args<'a>(document: &'a Value, ty: &'a Value, path: &[&str]) -> Option<&'a Vec<Value>> {
    let ty = resolve_type(document, ty)?;
    let id = ty.pointer("/Adt/id/Adt")?.as_u64()?;
    let matching: Vec<&Value> = type_declarations(document)
        .ok()?
        .iter()
        .filter(|declaration| has_name(declaration, path))
        .collect();
    let [declaration] = matching[..] else {
        return None;
    };
    if declaration.pointer("/def_id").and_then(Value::as_u64) != Some(id) {
        return None;
    }
    exact_type_arguments(ty)
}

fn tuple_args<'a>(document: &'a Value, ty: &'a Value) -> Option<&'a Vec<Value>> {
    let ty = resolve_type(document, ty)?;
    (ty.pointer("/Adt/id").and_then(Value::as_str) == Some("Tuple"))
        .then(|| exact_type_arguments(ty))?
}

fn exact_type_arguments(adt: &Value) -> Option<&Vec<Value>> {
    let generics = adt.pointer("/Adt/generics")?;
    if generics.pointer("/regions")?.as_array()?.is_empty()
        && generics.pointer("/const_generics")?.as_array()?.is_empty()
        && generics.pointer("/trait_refs")?.as_array()?.is_empty()
    {
        generics.pointer("/types")?.as_array()
    } else {
        None
    }
}

fn is_uint(document: &Value, ty: &Value, expected: &str) -> bool {
    resolve_type(document, ty)
        .and_then(|ty| ty.pointer("/Literal/UInt"))
        .and_then(Value::as_str)
        == Some(expected)
}

fn unique_type_id(document: &Value, path: &[&str], label: &'static str) -> Result<u64, Refusal> {
    let declarations = type_declarations(document)?;
    let matching: Vec<&Value> = declarations
        .iter()
        .filter(|declaration| has_name(declaration, path))
        .collect();
    let [declaration] = matching[..] else {
        return if label == "Clock" {
            Err(Refusal::ProducerClockCount(matching.len()))
        } else {
            Err(Refusal::ProducerLoop("ClockState is not unique"))
        };
    };
    definition_id(declaration, "type has no declaration id")
}

fn type_declarations(document: &Value) -> Result<&Vec<Value>, Refusal> {
    document
        .pointer("/translated/type_decls")
        .and_then(Value::as_array)
        .ok_or(Refusal::Document("no type_decls array".into()))
}

fn definition_id(declaration: &Value, detail: &'static str) -> Result<u64, Refusal> {
    declaration
        .pointer("/def_id")
        .and_then(Value::as_u64)
        .ok_or(Refusal::ProducerLoop(detail))
}

fn check_clock(document: &Value, clock_id: u64) -> Result<(), Refusal> {
    let clock = type_declarations(document)?
        .iter()
        .find(|declaration| {
            declaration.pointer("/def_id").and_then(Value::as_u64) == Some(clock_id)
        })
        .ok_or(Refusal::ProducerClockCount(0))?;
    let fields = clock
        .pointer("/kind/Struct")
        .and_then(Value::as_array)
        .ok_or(Refusal::ProducerLoop("Clock is not a struct"))?;
    let expected = [
        "time_source",
        "station_id",
        "state",
        "max_forward_skew",
        "max_backward_skew",
        "peak_attempts",
        "config",
    ];
    if fields.len() != expected.len()
        || fields.iter().zip(expected).any(|(field, name)| {
            field.pointer("/name").and_then(Value::as_str) != Some(name)
                || field.pointer("/attr_info/public").and_then(Value::as_bool) != Some(false)
        })
    {
        return Err(Refusal::ProducerLoop("Clock fields deviate"));
    }
    Ok(())
}

fn check_opaque_clock(source: &Value, opaque: &Value) -> Result<NonZeroUsize, Refusal> {
    let source_clock_id = unique_type_id(source, &CLOCK_PATH, "Clock")?;
    let opaque_clock_id = unique_type_id(opaque, &CLOCK_PATH, "Clock")?;
    let clock = type_declarations(opaque)?
        .iter()
        .find(|declaration| {
            declaration.pointer("/def_id").and_then(Value::as_u64) == Some(opaque_clock_id)
        })
        .ok_or(Refusal::ProducerClockCount(0))?;
    if clock.pointer("/item_meta/opacity").and_then(Value::as_str) != Some("Opaque")
        || clock.pointer("/kind").and_then(Value::as_str) != Some("Opaque")
    {
        return Err(Refusal::ProducerOpaque("Clock is not opaque"));
    }
    if type_declarations(opaque)?
        .iter()
        .any(|declaration| has_name(declaration, &STATE_PATH))
    {
        return Err(Refusal::ProducerOpaque(
            "ClockState escaped the opaque boundary",
        ));
    }
    let source_methods: Vec<&Value> = functions(source)
        .filter(|function| is_method(source, function, source_clock_id, None))
        .collect();
    let opaque_methods: Vec<&Value> = functions(opaque)
        .filter(|function| has_inherent_impl_self_type(opaque, function, opaque_clock_id))
        .collect();
    let opaque_trait_method = has_opaque_trait_method_for(opaque, opaque_clock_id)?;
    if opaque_methods.len() != OpaqueClockMethod::COUNT.get() || opaque_trait_method {
        return Err(Refusal::ProducerOpaque("clock method surface deviates"));
    }

    for expected in OpaqueClockMethod::ALL {
        let Some(source_method) =
            unique_capability_method(source, &source_methods, source_clock_id, expected)
        else {
            return Err(Refusal::ProducerSource(
                "source clock method surface deviates",
            ));
        };
        let Some(opaque_method) =
            unique_capability_method(opaque, &opaque_methods, opaque_clock_id, expected)
        else {
            return Err(Refusal::ProducerOpaque("clock method surface deviates"));
        };
        if !expected.signature_matches(source, source_method) {
            return Err(Refusal::ProducerSource(
                "source clock method signature deviates",
            ));
        }
        if !expected.signature_matches(opaque, opaque_method)
            || !opaque_envelope_matches(opaque_method)
        {
            return Err(Refusal::ProducerOpaque("clock method signature deviates"));
        }
    }
    Ok(OpaqueClockMethod::COUNT)
}

fn unique_capability_method<'a>(
    document: &Value,
    methods: &[&'a Value],
    clock_id: u64,
    expected: OpaqueClockMethod,
) -> Option<&'a Value> {
    let matching: Vec<&Value> = methods
        .iter()
        .copied()
        .filter(|method| is_method(document, method, clock_id, Some(expected.name())))
        .collect();
    let [method] = matching[..] else {
        return None;
    };
    Some(method)
}

fn opaque_envelope_matches(method: &Value) -> bool {
    method
        .pointer("/item_meta/is_local")
        .and_then(Value::as_bool)
        == Some(true)
        && method.pointer("/item_meta/opacity").and_then(Value::as_str) == Some("Opaque")
        && method.pointer("/item_meta/lang_item") == Some(&Value::Null)
        && method.pointer("/is_global_initializer") == Some(&Value::Null)
        && method.pointer("/src").and_then(Value::as_str) == Some("TopLevel")
        && method.pointer("/body").and_then(Value::as_str) == Some("Opaque")
}

#[derive(Clone, Copy)]
enum OpaqueClockMethod {
    WithDefaultConfig,
    Observe,
    StationId,
    Now,
}

impl OpaqueClockMethod {
    const ALL: [Self; 4] = [
        Self::WithDefaultConfig,
        Self::Observe,
        Self::StationId,
        Self::Now,
    ];
    const COUNT: NonZeroUsize =
        NonZeroUsize::new(Self::ALL.len()).expect("nonempty method surface");

    const fn name(self) -> &'static str {
        match self {
            Self::WithDefaultConfig => "with_default_config",
            Self::Observe => "observe",
            Self::StationId => "station_id",
            Self::Now => "now",
        }
    }

    fn signature_matches(self, document: &Value, method: &Value) -> bool {
        if method
            .pointer("/signature/is_unsafe")
            .and_then(Value::as_bool)
            != Some(false)
            || method
                .pointer("/item_meta/attr_info/public")
                .and_then(Value::as_bool)
                != Some(true)
            || method.pointer("/signature/abi").and_then(Value::as_str) != Some("Rust")
            || method
                .pointer("/signature/is_variadic")
                .and_then(Value::as_bool)
                != Some(false)
        {
            return false;
        }

        let Some(inputs) = method
            .pointer("/signature/inputs")
            .and_then(Value::as_array)
        else {
            return false;
        };
        let Some(output) = method.pointer("/signature/output") else {
            return false;
        };

        match self {
            Self::WithDefaultConfig => {
                exact_method_generics(document, method, &["TS"], false, &[(&TIME_SOURCE_PATH, 0)])
                    && inputs.len() == 2
                    && is_type_var(document, &inputs[0], 0)
                    && is_uint(document, &inputs[1], "U32")
                    && named_adt_args(document, output, &RESULT_PATH).is_some_and(|arguments| {
                        arguments.len() == 2
                            && is_clock_of_type_var(document, &arguments[0], 0)
                            && is_nullary_adt(document, &arguments[1], &CLOCK_ERROR_PATH)
                    })
            }
            Self::Observe => {
                exact_method_generics(document, method, &["TS"], true, &[(&TIME_SOURCE_PATH, 0)])
                    && inputs.len() == 2
                    && is_shared_clock_ref(document, &inputs[0])
                    && is_nullary_adt(document, &inputs[1], &KAIROS_PATH)
                    && tuple_args(document, output).is_some_and(Vec::is_empty)
            }
            Self::StationId => {
                exact_method_generics(document, method, &["TS"], true, &[(&TIME_SOURCE_PATH, 0)])
                    && inputs.len() == 1
                    && is_shared_clock_ref(document, &inputs[0])
                    && is_uint(document, output, "U32")
            }
            Self::Now => {
                exact_method_generics(
                    document,
                    method,
                    &["TS", "T"],
                    true,
                    &[(&TIME_SOURCE_PATH, 0), (&TO_U16_PATH, 1)],
                ) && inputs.len() == 2
                    && is_shared_clock_ref(document, &inputs[0])
                    && is_type_var(document, &inputs[1], 1)
                    && is_nullary_adt(document, output, &KAIROS_PATH)
            }
        }
    }
}

fn exact_method_generics(
    document: &Value,
    method: &Value,
    type_names: &[&str],
    has_receiver: bool,
    trait_bounds: &[(&[&str], u64)],
) -> bool {
    let Some(generics) = method.pointer("/generics") else {
        return false;
    };
    let Some(regions) = generics.pointer("/regions").and_then(Value::as_array) else {
        return false;
    };
    let Some(types) = generics.pointer("/types").and_then(Value::as_array) else {
        return false;
    };
    let Some(clauses) = generics.pointer("/trait_clauses").and_then(Value::as_array) else {
        return false;
    };
    if regions.len() != usize::from(has_receiver)
        || has_receiver && regions[0].pointer("/index").and_then(Value::as_u64) != Some(0)
        || types.len() != type_names.len()
        || types
            .iter()
            .zip(type_names)
            .enumerate()
            .any(|(index, (parameter, name))| {
                parameter.pointer("/index").and_then(Value::as_u64) != Some(index as u64)
                    || parameter.pointer("/name").and_then(Value::as_str) != Some(name)
            })
        || !empty_array(generics, "/const_generics")
        || !empty_array(generics, "/regions_outlive")
        || !empty_array(generics, "/trait_type_constraints")
        || clauses.len() != trait_bounds.len()
        || !exact_receiver_outlives(generics, has_receiver)
    {
        return false;
    }

    clauses
        .iter()
        .zip(trait_bounds)
        .enumerate()
        .all(|(clause_id, (clause, (path, type_index)))| {
            clause.pointer("/clause_id").and_then(Value::as_u64) == Some(clause_id as u64)
                && trait_clause_matches(document, clause, path, *type_index)
        })
}

fn exact_receiver_outlives(generics: &Value, has_receiver: bool) -> bool {
    let Some(outlives) = generics.pointer("/types_outlive").and_then(Value::as_array) else {
        return false;
    };
    if !has_receiver {
        return outlives.is_empty();
    }
    let [bound] = &outlives[..] else {
        return false;
    };
    empty_array(bound, "/regions")
        && bound
            .pointer("/skip_binder")
            .and_then(Value::as_array)
            .is_some_and(|pair| {
                pair.len() == 2
                    && is_untagged_type_var(&pair[0], 0)
                    && pair[1].pointer("/Var/Free").and_then(Value::as_u64) == Some(0)
            })
}

fn trait_clause_matches(document: &Value, clause: &Value, path: &[&str], type_index: u64) -> bool {
    let Some(id) = clause
        .pointer("/trait_/skip_binder/id")
        .and_then(Value::as_u64)
    else {
        return false;
    };
    let Some(arguments) = clause
        .pointer("/trait_/skip_binder/generics/types")
        .and_then(Value::as_array)
    else {
        return false;
    };
    trait_declarations(document).is_some_and(|declarations| {
        let matching: Vec<&Value> = declarations
            .iter()
            .filter(|declaration| has_name(declaration, path))
            .collect();
        let [declaration] = matching[..] else {
            return false;
        };
        declaration.pointer("/def_id").and_then(Value::as_u64) == Some(id)
    }) && empty_array(clause, "/trait_/regions")
        && empty_array(clause, "/trait_/skip_binder/generics/regions")
        && empty_array(clause, "/trait_/skip_binder/generics/const_generics")
        && empty_array(clause, "/trait_/skip_binder/generics/trait_refs")
        && arguments.len() == 1
        && is_untagged_type_var(&arguments[0], type_index)
}

fn trait_declarations(document: &Value) -> Option<&Vec<Value>> {
    document
        .pointer("/translated/trait_decls")
        .and_then(Value::as_array)
}

fn empty_array(value: &Value, pointer: &str) -> bool {
    value
        .pointer(pointer)
        .and_then(Value::as_array)
        .is_some_and(Vec::is_empty)
}

fn is_type_var(document: &Value, ty: &Value, index: u64) -> bool {
    resolve_type(document, ty).is_some_and(|ty| is_untagged_type_var(ty, index))
}

fn is_untagged_type_var(ty: &Value, index: u64) -> bool {
    ty.get("Untagged")
        .unwrap_or(ty)
        .pointer("/TypeVar/Free")
        .and_then(Value::as_u64)
        == Some(index)
}

fn is_clock_of_type_var(document: &Value, ty: &Value, index: u64) -> bool {
    named_adt_args(document, ty, &CLOCK_PATH).is_some_and(|arguments| {
        arguments.len() == 1 && is_type_var(document, &arguments[0], index)
    })
}

fn is_shared_clock_ref(document: &Value, ty: &Value) -> bool {
    resolve_type(document, ty)
        .and_then(|ty| ty.pointer("/Ref").and_then(Value::as_array))
        .is_some_and(|reference| {
            reference.len() == 3
                && reference[0].pointer("/Var/Free").and_then(Value::as_u64) == Some(0)
                && is_clock_of_type_var(document, &reference[1], 0)
                && reference[2].as_str() == Some("Shared")
        })
}

fn unique_method<'a>(
    document: &'a Value,
    type_id: u64,
    method: &str,
) -> Result<&'a Value, Refusal> {
    let matching: Vec<&Value> = functions(document)
        .filter(|function| is_method(document, function, type_id, Some(method)))
        .collect();
    let [function] = matching[..] else {
        return Err(Refusal::ProducerLoop("advance_from is not unique"));
    };
    Ok(function)
}

fn check_clock_entry_paths(document: &Value, clock_id: u64) -> Result<(), Refusal> {
    let now = unique_method(document, clock_id, "now")?;
    check_method_source(now, NOW_SOURCE, 2, "now")?;
    let observe = unique_method(document, clock_id, "observe")?;
    check_method_source(observe, OBSERVE_SOURCE, 2, "observe")?;
    let advance = unique_method(document, clock_id, "advance")?;
    check_method_source(advance, ADVANCE_SOURCE, 2, "advance")?;

    let now_body = structured_body(now, "now")?;
    let now_callees = regular_callees(now_body);
    require_inherent_calls(document, &now_callees, clock_id, "advance", 1)?;
    if count_key(now_body, "Call") != 2 {
        return Err(Refusal::ProducerLoop("now call census"));
    }

    let observe_body = structured_body(observe, "observe")?;
    let observe_callees = regular_callees(observe_body);
    require_inherent_calls(document, &observe_callees, clock_id, "advance", 1)?;
    if count_key(observe_body, "Call") != 1 {
        return Err(Refusal::ProducerLoop("observe call census"));
    }

    let advance_from = unique_method(document, clock_id, "advance_from")?;
    let advance_from_id = definition_id(advance_from, "advance_from has no function id")?;
    let advance_body = structured_body(advance, "advance")?;
    let advance_callees = regular_callees(advance_body);
    if advance_callees != [advance_from_id]
        || count_key(advance_body, "Call") != 2
        || trait_call_count(document, advance_body, &TIME_SOURCE_PATH)? != 1
    {
        return Err(Refusal::ProducerLoop("single time-source sample"));
    }
    Ok(())
}

fn check_method_source(
    function: &Value,
    source: &str,
    inputs: usize,
    label: &'static str,
) -> Result<(), Refusal> {
    if function
        .pointer("/item_meta/source_text")
        .and_then(Value::as_str)
        != Some(source)
        || function
            .pointer("/signature/inputs")
            .and_then(Value::as_array)
            .map(Vec::len)
            != Some(inputs)
    {
        return Err(Refusal::ProducerLoop(label));
    }
    structured_body(function, label).map(|_| ())
}

fn structured_body<'a>(function: &'a Value, label: &'static str) -> Result<&'a Value, Refusal> {
    function
        .get("body")
        .filter(|body| body.get("Structured").is_some())
        .ok_or(Refusal::ProducerLoop(label))
}

fn trait_call_count(document: &Value, node: &Value, trait_path: &[&str]) -> Result<usize, Refusal> {
    let declarations = document
        .pointer("/translated/trait_decls")
        .and_then(Value::as_array)
        .ok_or(Refusal::ProducerLoop("trait declarations are absent"))?;
    let matching: Vec<u64> = declarations
        .iter()
        .filter(|declaration| has_name(declaration, trait_path))
        .filter_map(|declaration| declaration.pointer("/def_id").and_then(Value::as_u64))
        .collect();
    let [trait_id] = matching[..] else {
        return Err(Refusal::ProducerLoop("TimeSource is not unique"));
    };
    Ok(count_trait_calls(node, trait_id))
}

fn count_trait_calls(node: &Value, trait_id: u64) -> usize {
    match node {
        Value::Object(map) => usize::from(
            node.pointer(
                "/kind/Call/call/func/Regular/kind/Trait/0/Untagged/trait_decl_ref/skip_binder/id",
            )
            .and_then(Value::as_u64)
                == Some(trait_id),
        ) + map
            .values()
            .map(|value| count_trait_calls(value, trait_id))
            .sum::<usize>(),
        Value::Array(values) => values
            .iter()
            .map(|value| count_trait_calls(value, trait_id))
            .sum(),
        _ => 0,
    }
}

fn is_method(document: &Value, function: &Value, type_id: u64, method: Option<&str>) -> bool {
    let Some(name) = function
        .pointer("/item_meta/name")
        .and_then(Value::as_array)
    else {
        return false;
    };
    let Some(type_declaration) = type_declarations(document)
        .ok()
        .and_then(|declarations| declarations.get(type_id as usize))
    else {
        return false;
    };
    let Some(type_name) = type_declaration
        .pointer("/item_meta/name")
        .and_then(Value::as_array)
    else {
        return false;
    };
    let Some(module_len) = type_name.len().checked_sub(1) else {
        return false;
    };
    if name.len() != module_len + 2
        || !name[..module_len]
            .iter()
            .zip(&type_name[..module_len])
            .all(|(actual, expected)| actual == expected)
    {
        return false;
    }
    let implementation = &name[module_len];
    let terminal = &name[module_len + 1];
    let Some(inherent) = implementation.pointer("/Impl/Ty") else {
        return false;
    };
    let canonical_impl = implementation
        .as_object()
        .is_some_and(|object| object.len() == 1)
        && inherent.as_object().is_some_and(|object| {
            object.len() == 3
                && object.contains_key("params")
                && object.contains_key("skip_binder")
                && object.get("kind").and_then(Value::as_str) == Some("InherentImplBlock")
        });
    let canonical_self = canonical_impl
        && (!has_name(type_declaration, &CLOCK_PATH)
            || canonical_clock_impl(document, inherent, type_id));
    canonical_self
        && method.is_none_or(|expected| ident(terminal, expected))
        && inherent
            .pointer("/skip_binder")
            .and_then(|ty| resolve_type(document, ty))
            .and_then(|ty| ty.pointer("/Adt/id/Adt"))
            .and_then(Value::as_u64)
            == Some(type_id)
}

fn has_inherent_impl_self_type(document: &Value, function: &Value, type_id: u64) -> bool {
    function
        .pointer("/item_meta/name")
        .and_then(Value::as_array)
        .is_some_and(|name| {
            name.iter().any(|element| {
                element
                    .pointer("/Impl/Ty/skip_binder")
                    .and_then(|ty| resolve_type(document, ty))
                    .and_then(|ty| ty.pointer("/Adt/id/Adt"))
                    .and_then(Value::as_u64)
                    == Some(type_id)
            })
        })
}

fn has_opaque_trait_method_for(document: &Value, type_id: u64) -> Result<bool, Refusal> {
    let implementations = document
        .pointer("/translated/trait_impls")
        .and_then(Value::as_array)
        .ok_or(Refusal::ProducerOpaque(
            "trait method implementation is unresolved",
        ))?;
    let function_declarations = document
        .pointer("/translated/fun_decls")
        .and_then(Value::as_array)
        .ok_or(Refusal::ProducerOpaque(
            "trait method implementation is unresolved",
        ))?;
    let mut targets_type = false;
    for (implementation_id, implementation) in implementations.iter().enumerate() {
        if implementation.is_null() {
            continue;
        }
        let self_type = implementation
            .pointer("/impl_trait/generics/types/0")
            .and_then(|ty| resolve_type(document, ty))
            .ok_or(Refusal::ProducerOpaque(
                "trait method implementation is unresolved",
            ))?;
        let trait_id = implementation
            .pointer("/impl_trait/id")
            .and_then(Value::as_u64)
            .ok_or(Refusal::ProducerOpaque(
                "trait method implementation is unresolved",
            ))?;
        let trait_id_index = usize::try_from(trait_id)
            .map_err(|_| Refusal::ProducerOpaque("trait method identity deviates"))?;
        let trait_declaration = trait_declarations(document)
            .and_then(|declarations| declarations.get(trait_id_index))
            .filter(|declaration| !declaration.is_null())
            .ok_or(Refusal::ProducerOpaque("trait method identity deviates"))?;
        let declared_methods = trait_declaration
            .pointer("/methods")
            .and_then(Value::as_array)
            .ok_or(Refusal::ProducerOpaque("trait method identity deviates"))?;
        let methods = implementation
            .pointer("/methods")
            .and_then(Value::as_array)
            .ok_or(Refusal::ProducerOpaque(
                "trait method implementation is unresolved",
            ))?;
        for (method_id, method) in methods.iter().enumerate() {
            if method.is_null() {
                continue;
            }
            let declared_method = declared_methods
                .get(method_id)
                .filter(|method| !method.is_null())
                .ok_or(Refusal::ProducerOpaque("trait method identity deviates"))?;
            let function_id = method
                .pointer("/skip_binder/id")
                .and_then(Value::as_u64)
                .and_then(|id| usize::try_from(id).ok())
                .ok_or(Refusal::ProducerOpaque("trait method identity deviates"))?;
            let function = function_declarations
                .get(function_id)
                .filter(|function| !function.is_null())
                .ok_or(Refusal::ProducerOpaque("trait method identity deviates"))?;
            if method
                .pointer("/kind/TraitMethod/0")
                .and_then(Value::as_u64)
                != Some(trait_id)
                || method
                    .pointer("/kind/TraitMethod/1")
                    .and_then(Value::as_u64)
                    != Some(method_id as u64)
                || declared_method
                    .pointer("/kind/TraitMethod/0")
                    .and_then(Value::as_u64)
                    != Some(trait_id)
                || declared_method
                    .pointer("/kind/TraitMethod/1")
                    .and_then(Value::as_u64)
                    != Some(method_id as u64)
                || !trait_method_identity_matches(
                    function,
                    implementation,
                    declared_method,
                    implementation_id as u64,
                    trait_id,
                    method_id as u64,
                )
            {
                return Err(Refusal::ProducerOpaque("trait method identity deviates"));
            }
            targets_type |= opaque_trait_method_expands_capability(
                document,
                function,
                implementation,
                self_type,
                type_id,
            );
        }
    }

    for function in functions(document) {
        let Some(trait_source) = function.pointer("/src/TraitImpl") else {
            continue;
        };
        let implementation_id = trait_source
            .pointer("/impl_ref/id")
            .and_then(Value::as_u64)
            .and_then(|id| usize::try_from(id).ok())
            .ok_or(Refusal::ProducerOpaque("trait method identity deviates"))?;
        let trait_id = trait_source
            .pointer("/trait_ref/id")
            .and_then(Value::as_u64)
            .ok_or(Refusal::ProducerOpaque("trait method identity deviates"))?;
        let method_id = trait_source
            .pointer("/item_id/Method")
            .and_then(Value::as_u64)
            .and_then(|id| usize::try_from(id).ok())
            .ok_or(Refusal::ProducerOpaque("trait method identity deviates"))?;
        let implementation = implementations
            .get(implementation_id)
            .filter(|implementation| !implementation.is_null())
            .ok_or(Refusal::ProducerOpaque("trait method identity deviates"))?;
        if implementation
            .pointer("/impl_trait/id")
            .and_then(Value::as_u64)
            != Some(trait_id)
        {
            return Err(Refusal::ProducerOpaque("trait method identity deviates"));
        }
        let trait_id_index = usize::try_from(trait_id)
            .map_err(|_| Refusal::ProducerOpaque("trait method identity deviates"))?;
        let declared_method = trait_declarations(document)
            .and_then(|declarations| declarations.get(trait_id_index))
            .and_then(|declaration| declaration.pointer("/methods"))
            .and_then(Value::as_array)
            .and_then(|methods| methods.get(method_id))
            .filter(|method| !method.is_null())
            .ok_or(Refusal::ProducerOpaque("trait method identity deviates"))?;
        let referenced_function_id = implementation
            .pointer("/methods")
            .and_then(Value::as_array)
            .and_then(|methods| methods.get(method_id))
            .and_then(|method| method.pointer("/skip_binder/id"))
            .and_then(Value::as_u64);
        let function_id = function.pointer("/def_id").and_then(Value::as_u64);
        if referenced_function_id != function_id
            || !trait_method_identity_matches(
                function,
                implementation,
                declared_method,
                implementation_id as u64,
                trait_id,
                method_id as u64,
            )
        {
            return Err(Refusal::ProducerOpaque("trait method identity deviates"));
        }
        let self_type = implementation
            .pointer("/impl_trait/generics/types/0")
            .and_then(|ty| resolve_type(document, ty))
            .ok_or(Refusal::ProducerOpaque(
                "trait method implementation is unresolved",
            ))?;
        targets_type |= opaque_trait_method_expands_capability(
            document,
            function,
            implementation,
            self_type,
            type_id,
        );
    }

    for function in functions(document) {
        let Some(name) = function
            .pointer("/item_meta/name")
            .and_then(Value::as_array)
        else {
            continue;
        };
        for element in name {
            if element.pointer("/Impl/Trait").is_none() {
                continue;
            }
            let self_type = trait_impl_self_type(document, element)
                .and_then(|ty| resolve_type(document, ty))
                .ok_or(Refusal::ProducerOpaque(
                    "trait method implementation is unresolved",
                ))?;
            let implementation_id = usize::try_from(
                element
                    .pointer("/Impl/Trait")
                    .and_then(Value::as_u64)
                    .ok_or(Refusal::ProducerOpaque(
                        "trait method implementation is unresolved",
                    ))?,
            )
            .map_err(|_| Refusal::ProducerOpaque("trait method implementation is unresolved"))?;
            let implementation = implementations
                .get(implementation_id)
                .filter(|implementation| !implementation.is_null())
                .ok_or(Refusal::ProducerOpaque(
                    "trait method implementation is unresolved",
                ))?;
            targets_type |= opaque_trait_method_expands_capability(
                document,
                function,
                implementation,
                self_type,
                type_id,
            );
        }
    }
    Ok(targets_type)
}

fn opaque_trait_method_expands_capability(
    document: &Value,
    function: &Value,
    implementation: &Value,
    self_type: &Value,
    type_id: u64,
) -> bool {
    function.pointer("/body/Structured").is_none()
        && self_type_may_be(document, self_type, type_id)
        && (self_type_is(document, self_type, type_id)
            || item_is_owned(function)
            || trait_implementation_is_owned(document, implementation))
}

fn self_type_is(document: &Value, self_type: &Value, type_id: u64) -> bool {
    resolve_type(document, self_type)
        .unwrap_or(self_type)
        .pointer("/Adt/id/Adt")
        .and_then(Value::as_u64)
        == Some(type_id)
}

fn trait_implementation_is_owned(document: &Value, implementation: &Value) -> bool {
    if item_is_owned(implementation) {
        return true;
    }
    implementation
        .pointer("/impl_trait/id")
        .and_then(Value::as_u64)
        .and_then(|id| usize::try_from(id).ok())
        .and_then(|id| trait_declarations(document)?.get(id))
        .is_some_and(item_is_owned)
}

fn item_is_owned(item: &Value) -> bool {
    item.pointer("/item_meta/name/0/Ident/0")
        .and_then(Value::as_str)
        == Some("minerva")
        && item
            .pointer("/item_meta/name/0/Ident/1")
            .and_then(Value::as_u64)
            == Some(0)
}
fn self_type_may_be(document: &Value, self_type: &Value, type_id: u64) -> bool {
    let self_type = resolve_type(document, self_type).unwrap_or(self_type);
    if let Some(adt_id) = self_type.pointer("/Adt/id/Adt").and_then(Value::as_u64) {
        return adt_id == type_id;
    }
    !(self_type
        .pointer("/Adt/id")
        .and_then(Value::as_str)
        .is_some()
        || self_type.get("Literal").is_some()
        || self_type.get("Ref").is_some()
        || self_type.get("RawPtr").is_some()
        || self_type.get("Array").is_some()
        || self_type.get("Slice").is_some())
}

fn trait_method_identity_matches(
    function: &Value,
    implementation: &Value,
    declared_method: &Value,
    implementation_id: u64,
    trait_id: u64,
    method_id: u64,
) -> bool {
    let Some(name) = function
        .pointer("/item_meta/name")
        .and_then(Value::as_array)
    else {
        return false;
    };
    let Some(declared_name) = declared_method
        .pointer("/skip_binder/item_meta/name")
        .and_then(Value::as_array)
    else {
        return false;
    };
    let Some(declared_terminal) = declared_name.last() else {
        return false;
    };
    let direct = function
        .pointer("/src/TraitImpl/impl_ref/id")
        .and_then(Value::as_u64)
        == Some(implementation_id)
        && function
            .pointer("/src/TraitImpl/trait_ref/id")
            .and_then(Value::as_u64)
            == Some(trait_id)
        && function
            .pointer("/src/TraitImpl/item_id/Method")
            .and_then(Value::as_u64)
            == Some(method_id)
        && implementation
            .pointer("/item_meta/name")
            .and_then(Value::as_array)
            .is_some_and(|implementation_name| {
                name.len() == implementation_name.len() + 1
                    && name[..implementation_name.len()] == implementation_name[..]
                    && name.last() == Some(declared_terminal)
            });
    let default = function
        .pointer("/src/TraitDecl/trait_ref/id")
        .and_then(Value::as_u64)
        == Some(trait_id)
        && function
            .pointer("/src/TraitDecl/item_id/Method")
            .and_then(Value::as_u64)
            == Some(method_id)
        && name == declared_name;
    direct || default
}

fn trait_impl_self_type<'a>(document: &'a Value, element: &Value) -> Option<&'a Value> {
    let implementation_id = usize::try_from(element.pointer("/Impl/Trait")?.as_u64()?).ok()?;
    document
        .pointer("/translated/trait_impls")?
        .as_array()?
        .get(implementation_id)?
        .pointer("/impl_trait/generics/types/0")
}

fn canonical_clock_impl(document: &Value, inherent: &Value, clock_id: u64) -> bool {
    let Some(params) = inherent.pointer("/params") else {
        return false;
    };
    let Some(types) = params.pointer("/types").and_then(Value::as_array) else {
        return false;
    };
    let Some(clauses) = params.pointer("/trait_clauses").and_then(Value::as_array) else {
        return false;
    };
    let [parameter] = &types[..] else {
        return false;
    };
    let [clause] = &clauses[..] else {
        return false;
    };
    empty_array(params, "/regions")
        && parameter.pointer("/index").and_then(Value::as_u64) == Some(0)
        && parameter.pointer("/name").and_then(Value::as_str) == Some("TS")
        && parameter.pointer("/variance").and_then(Value::as_str) == Some("Unknown")
        && empty_array(params, "/const_generics")
        && empty_array(params, "/regions_outlive")
        && empty_array(params, "/types_outlive")
        && empty_array(params, "/trait_type_constraints")
        && clause.pointer("/clause_id").and_then(Value::as_u64) == Some(0)
        && clause.pointer("/origin").and_then(Value::as_str) == Some("WhereClauseOnImpl")
        && trait_clause_matches_bound(document, clause, &TIME_SOURCE_PATH, 1, 0)
        && is_clock_of_bound_type_var(document, &inherent["skip_binder"], clock_id, 0, 0)
}

fn trait_clause_matches_bound(
    document: &Value,
    clause: &Value,
    path: &[&str],
    debruijn: u64,
    type_index: u64,
) -> bool {
    let Some(id) = clause
        .pointer("/trait_/skip_binder/id")
        .and_then(Value::as_u64)
    else {
        return false;
    };
    let Some(arguments) = clause
        .pointer("/trait_/skip_binder/generics/types")
        .and_then(Value::as_array)
    else {
        return false;
    };
    trait_declarations(document).is_some_and(|declarations| {
        let matching: Vec<&Value> = declarations
            .iter()
            .filter(|declaration| has_name(declaration, path))
            .collect();
        let [declaration] = matching[..] else {
            return false;
        };
        declaration.pointer("/def_id").and_then(Value::as_u64) == Some(id)
    }) && empty_array(clause, "/trait_/regions")
        && empty_array(clause, "/trait_/skip_binder/generics/regions")
        && empty_array(clause, "/trait_/skip_binder/generics/const_generics")
        && empty_array(clause, "/trait_/skip_binder/generics/trait_refs")
        && arguments.len() == 1
        && is_bound_type_var(&arguments[0], debruijn, type_index)
}

fn is_clock_of_bound_type_var(
    document: &Value,
    ty: &Value,
    clock_id: u64,
    debruijn: u64,
    type_index: u64,
) -> bool {
    let Some(ty) = resolve_type(document, ty) else {
        return false;
    };
    ty.pointer("/Adt/id/Adt").and_then(Value::as_u64) == Some(clock_id)
        && exact_type_arguments(ty).is_some_and(|arguments| {
            let [argument] = &arguments[..] else {
                return false;
            };
            is_bound_type_var(argument, debruijn, type_index)
        })
}

fn is_bound_type_var(ty: &Value, debruijn: u64, type_index: u64) -> bool {
    ty.get("Untagged")
        .unwrap_or(ty)
        .pointer("/TypeVar/Bound")
        .and_then(Value::as_array)
        .is_some_and(|bound| {
            bound.len() == 2
                && bound[0].as_u64() == Some(debruijn)
                && bound[1].as_u64() == Some(type_index)
        })
}

fn ident(element: &Value, expected: &str) -> bool {
    element.pointer("/Ident/0").and_then(Value::as_str) == Some(expected)
        && element.pointer("/Ident/1").and_then(Value::as_u64) == Some(0)
}

fn resolve_type<'a>(document: &'a Value, ty: &'a Value) -> Option<&'a Value> {
    ty.get("Untagged").or_else(|| resolve(document, ty))
}

fn check_advance_from(
    document: &Value,
    function: &Value,
    state_id: u64,
) -> Result<NonZeroUsize, Refusal> {
    const CHECKED_CALLS: NonZeroUsize = NonZeroUsize::new(12).expect("nonempty call census");
    if function
        .pointer("/item_meta/is_local")
        .and_then(Value::as_bool)
        != Some(true)
        || function
            .pointer("/item_meta/opacity")
            .and_then(Value::as_str)
            != Some("Transparent")
        || function.pointer("/item_meta/lang_item") != Some(&Value::Null)
        || function.pointer("/src").and_then(Value::as_str) != Some("TopLevel")
        || function
            .pointer("/item_meta/source_text")
            .and_then(Value::as_str)
            != Some(ADVANCE_FROM_SOURCE)
    {
        return Err(Refusal::ProducerLoop("advance_from identity deviates"));
    }
    if function
        .pointer("/signature/is_unsafe")
        .and_then(Value::as_bool)
        != Some(false)
        || function.pointer("/signature/abi").and_then(Value::as_str) != Some("Rust")
        || function
            .pointer("/signature/is_variadic")
            .and_then(Value::as_bool)
            != Some(false)
        || function
            .pointer("/signature/inputs")
            .and_then(Value::as_array)
            .map(Vec::len)
            != Some(3)
    {
        return Err(Refusal::ProducerLoop("advance_from signature deviates"));
    }
    let body = function
        .get("body")
        .filter(|body| body.get("Structured").is_some())
        .ok_or(Refusal::ProducerLoop("advance_from body is not structured"))?;
    let callees = regular_callees(body);
    require_calls(document, &callees, &FOLD_PATH, 1, "fold::advance")?;
    require_inherent_calls(document, &callees, state_id, "last", 1)?;
    require_inherent_calls(document, &callees, state_id, "minted", 1)?;
    for (method, count) in [
        ("map", 1),
        ("load", 1),
        ("compare_exchange", 1),
        ("fetch_max", 3),
        ("is_ok", 1),
        ("backoff", 1),
        ("saturating_add", 1),
    ] {
        require_terminal_calls(document, &callees, method, count)?;
    }
    if callees.len() != CHECKED_CALLS.get() {
        return Err(Refusal::ProducerLoop("advance_from call census"));
    }
    Ok(CHECKED_CALLS)
}

fn regular_callees(node: &Value) -> Vec<u64> {
    match node {
        Value::Object(map) => {
            let mut calls = Vec::new();
            if let Some(id) = node
                .pointer("/kind/Call/call/func/Regular/kind/Fun/Regular")
                .and_then(Value::as_u64)
            {
                calls.push(id);
            }
            calls.extend(map.values().flat_map(regular_callees));
            calls
        }
        Value::Array(values) => values.iter().flat_map(regular_callees).collect(),
        _ => Vec::new(),
    }
}

fn require_calls(
    document: &Value,
    callees: &[u64],
    path: &[&str],
    expected: usize,
    label: &'static str,
) -> Result<(), Refusal> {
    let count: usize = functions(document)
        .filter(|function| has_name(function, path))
        .filter_map(|function| function.pointer("/def_id").and_then(Value::as_u64))
        .map(|id| callees.iter().filter(|callee| **callee == id).count())
        .sum();
    if count != expected {
        return Err(Refusal::ProducerLoop(label));
    }
    Ok(())
}

fn require_inherent_calls(
    document: &Value,
    callees: &[u64],
    type_id: u64,
    method: &'static str,
    expected: usize,
) -> Result<(), Refusal> {
    let count: usize = functions(document)
        .filter(|function| is_method(document, function, type_id, Some(method)))
        .filter_map(|function| function.pointer("/def_id").and_then(Value::as_u64))
        .map(|id| callees.iter().filter(|callee| **callee == id).count())
        .sum();
    if count != expected {
        return Err(Refusal::ProducerLoop(method));
    }
    Ok(())
}

fn require_terminal_calls(
    document: &Value,
    callees: &[u64],
    terminal: &'static str,
    expected: usize,
) -> Result<(), Refusal> {
    let count: usize = functions(document)
        .filter(|function| {
            function
                .pointer("/item_meta/name")
                .and_then(Value::as_array)
                .and_then(|name| name.last())
                .is_some_and(|name| ident(name, terminal))
        })
        .filter_map(|function| function.pointer("/def_id").and_then(Value::as_u64))
        .map(|id| callees.iter().filter(|callee| **callee == id).count())
        .sum();
    if count != expected {
        return Err(Refusal::ProducerLoop(terminal));
    }
    Ok(())
}

fn functions(document: &Value) -> impl Iterator<Item = &Value> {
    document
        .pointer("/translated/fun_decls")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
}
