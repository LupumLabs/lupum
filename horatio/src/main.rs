//! Command-line boundary for recorded LLBC audits, repairs, and output checks.
#![forbid(unsafe_code)]

mod manifest;
mod publication;

use horatio::{
    ArtifactKind, DifferentialInputs, LlbcDocument, Refusal, UncheckedDifferentialFiles,
    UncheckedLeanFiles,
};
use manifest::ValidatedProducerOutput;
use publication::{StagedOutput, StagedProducerDirectory, StagedRewriteBundle};
use std::{
    fs::File,
    io::{Read, Write},
    path::Path,
    process::ExitCode,
};

fn main() -> ExitCode {
    match run(std::env::args().skip(1)) {
        Ok(message) => {
            println!("{message}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run(arguments: impl Iterator<Item = String>) -> Result<String, String> {
    let arguments: Vec<String> = arguments.collect();
    match arguments.as_slice() {
        [command, input, bundle] if command == "rewrite" => {
            rewrite(Path::new(input), Path::new(bundle))
        }
        [command, input, output] if command == "prepare-lifecycle-marker" => {
            let text = read(Path::new(input), ArtifactKind::Llbc)?;
            let prepared = horatio::lifecycle_marker::prepare(
                LlbcDocument::try_from(text.as_str()).map_err(refused)?,
            )
            .map_err(refused)?;
            StagedOutput::create(Path::new(output))?
                .write(prepared.as_str().as_bytes())?
                .publish(Path::new(output))?;
            Ok(format!(
                "horatio: prepared {} lifecycle phantom arrows",
                prepared.arrows()
            ))
        }
        [command, input, output] if command == "prepare-dependent-writer-marker" => {
            let text = read(Path::new(input), ArtifactKind::Llbc)?;
            let prepared = horatio::lifecycle_marker::prepare_dependent_writer(
                LlbcDocument::try_from(text.as_str()).map_err(refused)?,
            )
            .map_err(refused)?;
            StagedOutput::create(Path::new(output))?
                .write(prepared.as_str().as_bytes())?
                .publish(Path::new(output))?;
            Ok(format!(
                "horatio: prepared {} dependent writer phantom arrows",
                prepared.arrows()
            ))
        }
        [command, input, source_root, output] if command == "emit-dependent-writer-route" => {
            emit_writer_route(Path::new(input), Path::new(source_root), Path::new(output))
        }
        [command, input]
            if matches!(
                command.as_str(),
                "inspect-lifecycle-borrows" | "emit-lifecycle-origins"
            ) =>
        {
            let text = read(Path::new(input), ArtifactKind::Llbc)?;
            let context = horatio::lifecycle_borrows::inspect(
                LlbcDocument::try_from(text.as_str()).map_err(refused)?,
            )
            .map_err(|error| error.to_string())?;
            if command == "emit-lifecycle-origins" {
                return context.lean_origins().map_err(|error| error.to_string());
            }
            let report = serde_json::to_string(&context).map_err(|error| error.to_string())?;
            if report.len() > ArtifactKind::Llbc.byte_limit() {
                return Err("lifecycle borrow context exceeds its byte bound".into());
            }
            Ok(report)
        }
        [command, production, probe] if command == "validate" => {
            validate(Path::new(production), Path::new(probe))
        }
        [command, source, opaque, output] if command == "bridge-producer" => {
            bridge_producer(Path::new(source), Path::new(opaque), Path::new(output))
        }
        [command, input, output] if command == "bridge-have-set-adapter" => {
            bridge_have_set_adapter(Path::new(input), Path::new(output))
        }
        [command, input] if command == "audit-prepared-native" => {
            audit_prepared_native(Path::new(input))
        }
        [command, input, source_root]
            if matches!(command.as_str(), "inspect-prepared-commit" | "emit-prepared-commit") =>
        {
            prepared_commit(Path::new(input), Path::new(source_root), command == "emit-prepared-commit")
        }
        [command, input, source_root]
            if matches!(
                command.as_str(),
                "inspect-prepared-denial" | "emit-prepared-denial"
            ) =>
        {
            prepared_denial(
                Path::new(input),
                Path::new(source_root),
                command == "emit-prepared-denial",
            )
        }
        [command, input] if command == "inspect-prepared-control" => {
            inspect_prepared_control(Path::new(input))
        }
        [command] if command == "emit-prepared-receiver-prefix-retained" => {
            Ok(horatio::retained_prepared_receiver_prefix().map_err(refused)?.lean_program())
        }
        [command, input] if command == "emit-prepared-receiver-prefix" => {
            let text = read(Path::new(input), ArtifactKind::Llbc)?;
            let document = LlbcDocument::try_from(text.as_str()).map_err(refused)?;
            Ok(horatio::audit_prepared_native(document).map_err(refused)?
                .receiver_prefix().lean_program())
        }
        [command, input, subject] if command == "inspect-scalar-contract" => {
            inspect_scalar_contract(Path::new(input), subject, None)
        }
        [command, input, subject] if command == "inspect-lifecycle-outcome" => {
            inspect_lifecycle_outcome(Path::new(input), subject)
        }
        [command, input, source]
            if matches!(
                command.as_str(),
                "inspect-petri-call-frame" | "emit-petri-call-profile"
            ) =>
        {
            inspect_petri_call_frame(
                Path::new(input),
                Path::new(source),
                command == "emit-petri-call-profile",
            )
        }
        [command, input, sources] if command == "inspect-vav-native-contact" => {
            vav_native_contact(Path::new(input), Path::new(sources), None)
        }
        [command, input, sources, output] if command == "emit-vav-native-contact" => {
            vav_native_contact(
                Path::new(input), Path::new(sources),
                Some((Path::new(output), horatio::vav_native_contact::Mode::Production)),
            )
        }
        [command, input, sources, output, flag]
            if command == "emit-vav-native-contact" && flag == "--controls" => {
            vav_native_contact(
                Path::new(input), Path::new(sources),
                Some((Path::new(output), horatio::vav_native_contact::Mode::Controls)),
            )
        }
        [command, input, subject]
            if matches!(
                command.as_str(),
                "inspect-ullbc-control" | "inspect-ullbc-storage" | "inspect-ullbc-guards"
            ) =>
        {
            let text = read(Path::new(input), ArtifactKind::Llbc)?;
            let document = LlbcDocument::try_from(text.as_str()).map_err(refused)?;
            let path: Vec<_> = subject.split("::").collect();
            let control = horatio::control::inspect(document, &path).map_err(refused)?;
            let report = if command == "inspect-ullbc-guards" {
                serde_json::to_string(
                    &horatio::control::guards::inspect(&control).map_err(|e| e.to_string())?,
                )
            } else if command == "inspect-ullbc-storage" {
                serde_json::to_string(
                    &horatio::control::storage::inspect(&control).map_err(refused)?,
                )
            } else {
                serde_json::to_string(&control)
            }
            .map_err(|error| format!("cannot render ULLBC control: {error}"))?;
            if report.len() > ArtifactKind::Llbc.byte_limit() {
                return Err("ULLBC control report byte bound exceeded".into());
            }
            Ok(report)
        }
        [command, native, input, subject] if command == "compare-scalar-contract" => {
            inspect_scalar_contract(Path::new(input), subject, Some(Path::new(native)))
        }
        [command, source, destination] if command == "snapshot-producer-output" => {
            snapshot_producer_output(Path::new(source), Path::new(destination))
        }
        _ => Err("usage: horatio rewrite <input.llbc> <bundle-dir>\n\
             or: horatio prepare-lifecycle-marker <input.llbc> <output.llbc>\n\
             or: horatio prepare-dependent-writer-marker <input.llbc> <output.llbc>\n\
             or: horatio emit-dependent-writer-route <input.llbc> <source-root> <output-dir>\n\
             or: horatio inspect-lifecycle-borrows <input.llbc>\n\
             or: horatio emit-lifecycle-origins <input.llbc>\n\
             or: horatio validate <production-dir> <probe-dir>\n\
             or: horatio bridge-producer <source.llbc> <opaque.llbc> <output.llbc>\n\
             or: horatio bridge-have-set-adapter <input.llbc> <output.llbc>\n\
             or: horatio audit-prepared-native <input.llbc>\n\
             or: horatio inspect-prepared-commit <input.llbc> <source-root>\n\
             or: horatio emit-prepared-commit <input.llbc> <source-root>\n\
             or: horatio inspect-prepared-denial <input.llbc> <source-root>\n\
             or: horatio emit-prepared-denial <input.llbc> <source-root>\n\
             or: horatio inspect-prepared-control <input.llbc>\n\
             or: horatio emit-prepared-receiver-prefix <input.llbc>\n\
             or: horatio emit-prepared-receiver-prefix-retained\n\
             or: horatio inspect-scalar-contract <input.llbc> <crate::function>\n\
             or: horatio inspect-lifecycle-outcome <input.llbc> <crate::function>\n\
             or: horatio inspect-petri-call-frame <vave.llbc> <vave-petri.rs>\n\
             or: horatio emit-petri-call-profile <vave.llbc> <vave-petri.rs>\n\
             or: horatio inspect-vav-native-contact <vav.llbc> <source-root>\n\
             or: horatio emit-vav-native-contact <vav.llbc> <source-root> <output-dir> [--controls]\n\
             or: horatio inspect-ullbc-control <input.ullbc> <crate::function>\n\
             or: horatio inspect-ullbc-guards <input.ullbc> <crate::function>\n\
             or: horatio inspect-ullbc-storage <input.ullbc> <crate::function>\n\
             or: horatio compare-scalar-contract <native.llbc> <input.llbc> <crate::function>\n\
             or: horatio snapshot-producer-output <generated-dir> <snapshot-dir>"
            .into()),
    }
}

fn writer_route_sources(source_root: &Path) -> Result<Vec<String>, String> {
    horatio::lifecycle_borrows::writer_route::SOURCE_PATHS
        .iter()
        .map(|path| read_bounded(&source_root.join(path), ArtifactKind::Llbc, 1024 * 1024))
        .collect()
}

fn recheck_writer_route_sources(source_root: &Path, before: &[String]) -> Result<(), String> {
    if writer_route_sources(source_root)? != before {
        return Err("writer route source changed before publication".into());
    }
    Ok(())
}

fn emit_writer_route(input: &Path, source_root: &Path, output: &Path) -> Result<String, String> {
    use horatio::lifecycle_borrows::writer_route::{self, SourceBinding};
    let text = read(input, ArtifactKind::Llbc)?;
    let sources = writer_route_sources(source_root)?;
    let bindings: Vec<_> = writer_route::SOURCE_PATHS
        .iter()
        .zip(&sources)
        .map(|(path, contents)| SourceBinding { path, contents })
        .collect();
    let context = writer_route::inspect(
        LlbcDocument::try_from(text.as_str()).map_err(refused)?,
        &bindings,
    )
    .map_err(|error| error.to_string())?;
    recheck_writer_route_sources(source_root, &sources)?;
    publication::publish_writer_route(output, &context)?;
    Ok(format!(
        "horatio: published retained writer route in {}",
        output.display()
    ))
}

fn inspect_scalar_contract(
    input: &Path,
    subject: &str,
    native: Option<&Path>,
) -> Result<String, String> {
    let text = read(input, ArtifactKind::Llbc)?;
    let document = LlbcDocument::try_from(text.as_str()).map_err(refused)?;
    let path: Vec<_> = subject.split("::").collect();
    let context = horatio::contracts::scalar_contract(document, &path).map_err(refused)?;
    if let Some(native) = native {
        let text = read(native, ArtifactKind::Llbc)?;
        context
            .compare_native(LlbcDocument::try_from(text.as_str()).map_err(refused)?)
            .map_err(refused)?;
    }
    let mut rendered = serde_json::json!({
        "profile": context.profile(),
        "subject": context.subject().get(),
        "predicate": context.predicate().get(),
        "observations": context.observations(),
        "entry_types": context.entries(),
    });
    if let Some(statement) = context.isar_statement() {
        rendered["isar_statement"] = serde_json::json!(statement);
    }
    if let Some(range) = context.isar_source_range() {
        rendered["isar_source_range"] = serde_json::json!([range.start, range.end]);
    }
    // Inert annotations are listed so that no consumer mistakes them for checked ones.
    let helpers = context.helper_postconditions();
    if !helpers.is_empty() {
        rendered["helper_postconditions"] = serde_json::json!(
            helpers
                .iter()
                .map(|(helper, predicate)| [helper.get(), predicate.get()])
                .collect::<Vec<_>>()
        );
    }
    serde_json::to_string_pretty(&rendered)
        .map_err(|error| format!("cannot render contract context: {error}"))
}

fn inspect_lifecycle_outcome(input: &Path, subject: &str) -> Result<String, String> {
    use horatio::contracts::lifecycle;
    let text = read(input, ArtifactKind::Llbc)?;
    let document = LlbcDocument::try_from(text.as_str()).map_err(refused)?;
    let path: Vec<_> = subject.split("::").collect();
    let context = lifecycle::outcome_contract(document, &path).map_err(refused)?;
    let mut rendered = serde_json::json!({
        "profile": lifecycle::PROFILE,
        "subject": context.subject().get(),
        "predicate": context.predicate().get(),
        "observations": context.observations(),
        "entry_types": context.entries(),
        "returned_type": "decision",
        "isar_statement": context.isar_statement(),
    });
    if let Some(range) = context.isar_source_range() {
        rendered["isar_source_range"] = serde_json::json!([range.start, range.end]);
    }
    serde_json::to_string_pretty(&rendered)
        .map_err(|error| format!("cannot render lifecycle outcome context: {error}"))
}

fn audit_prepared_native(input: &Path) -> Result<String, String> {
    let text = read(input, ArtifactKind::Llbc)?;
    let document = LlbcDocument::try_from(text.as_str()).map_err(refused)?;
    let audit = horatio::audit_prepared_native(document).map_err(refused)?;
    Ok(format!(
        "horatio: checked prepared native shapes (bank {}, cumulative {}, scalar {})",
        audit.events(),
        audit.cumulative(),
        audit.append()
    ))
}

fn prepared_commit(input: &Path, source_root: &Path, emit: bool) -> Result<String, String> {
    let text = read_bounded(input, ArtifactKind::Llbc, 4 * 1024 * 1024)?;
    if !std::fs::symlink_metadata(source_root)
        .map_err(|error| format!("cannot inspect prepared commit source root: {error}"))?
        .is_dir()
    {
        return Err("prepared commit source root is not a regular directory".into());
    }
    let mut remaining = 1024 * 1024;
    let sources = horatio::PREPARED_COMMIT_SOURCE_PATHS
        .iter()
        .map(|path| {
            let contents = read_bounded(&source_root.join(path), ArtifactKind::Llbc, remaining)?;
            remaining -= contents.len();
            Ok((*path, contents))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let bindings = sources
        .iter()
        .map(|(path, text)| (*path, text.as_str()))
        .collect::<Vec<_>>();
    let audit = horatio::audit_prepared_commit(
        LlbcDocument::try_from(text.as_str()).map_err(refused)?,
        &bindings,
    )
    .map_err(refused)?;
    if emit {
        audit.lean_program().map_err(refused)
    } else {
        audit.report_json().map_err(refused)
    }
}

fn prepared_denial(input: &Path, source_root: &Path, emit: bool) -> Result<String, String> {
    let text = read_bounded(input, ArtifactKind::Llbc, 4 * 1024 * 1024)?;
    if !std::fs::symlink_metadata(source_root)
        .map_err(|error| format!("cannot inspect prepared denial source root: {error}"))?
        .is_dir()
    {
        return Err("prepared denial source root is not a regular directory".into());
    }
    let mut remaining = 1024 * 1024;
    let sources = horatio::PREPARED_DENIAL_SOURCE_PATHS
        .iter()
        .map(|path| {
            let contents = read_bounded(&source_root.join(path), ArtifactKind::Llbc, remaining)?;
            remaining -= contents.len();
            Ok((*path, contents))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let bindings = sources
        .iter()
        .map(|(path, text)| (*path, text.as_str()))
        .collect::<Vec<_>>();
    let audit = horatio::audit_prepared_denial(
        LlbcDocument::try_from(text.as_str()).map_err(refused)?,
        &bindings,
    )
    .map_err(refused)?;
    if emit {
        audit.lean_program().map_err(refused)
    } else {
        audit.report_json().map_err(refused)
    }
}

fn inspect_prepared_control(input: &Path) -> Result<String, String> {
    let text = read(input, ArtifactKind::Llbc)?;
    let document = LlbcDocument::try_from(text.as_str()).map_err(refused)?;
    let audit = horatio::audit_prepared_native(document).map_err(refused)?;
    serde_json::to_string_pretty(audit.scalar_control())
        .map_err(|error| format!("cannot render scalar control report: {error}"))
}

fn bridge_have_set_adapter(input: &Path, output: &Path) -> Result<String, String> {
    let input_text = read(input, ArtifactKind::Llbc)?;
    let input = LlbcDocument::try_from(input_text.as_str()).map_err(refused)?;
    let bridge = horatio::bridge_have_set_adapter(input).map_err(refused)?;
    let (llbc, report) = bridge.into_parts();
    StagedOutput::create(output)?
        .write(llbc.as_str().as_bytes())?
        .publish(output)?;
    Ok(format!(
        "horatio: repaired have-set adapter function {} fallback statement {}",
        report.source_function_id(),
        report.fallback_statement_id()
    ))
}

fn snapshot_producer_output(source: &Path, destination: &Path) -> Result<String, String> {
    ValidatedProducerOutput::open(source)
        .and_then(|output| output.publish(destination))
        .map_err(|error| error.to_string())?;
    Ok(format!(
        "horatio: published exact Producer output snapshot in {}",
        destination.display()
    ))
}

fn bridge_producer(source: &Path, opaque: &Path, output: &Path) -> Result<String, String> {
    let source_text = read(source, ArtifactKind::Llbc)?;
    let opaque_text = read(opaque, ArtifactKind::Llbc)?;
    let source = LlbcDocument::try_from(source_text.as_str()).map_err(refused)?;
    let opaque = LlbcDocument::try_from(opaque_text.as_str()).map_err(refused)?;
    let bridge = horatio::bridge_producer(horatio::ProducerBridgeInputs { source, opaque })
        .map_err(refused)?;
    let (llbc, report) = bridge.into_parts();
    StagedOutput::create(output)?
        .write(llbc.as_str().as_bytes())?
        .publish(output)?;
    Ok(format!(
        "horatio: checked producer clock function {} ({} calls, {} opaque methods)",
        report.source_function_id(),
        report.checked_calls(),
        report.opaque_clock_methods()
    ))
}

fn rewrite(input: &Path, bundle: &Path) -> Result<String, String> {
    let input_text = read(input, ArtifactKind::Llbc)?;
    let input = LlbcDocument::try_from(input_text.as_str()).map_err(refused)?;
    let rewrites = horatio::rewrite(input).map_err(refused)?;
    let (production, probe, report) = rewrites.into_parts();
    let production = production.into_string();
    let probe = probe.into_string();
    StagedRewriteBundle::create(bundle)?
        .write(production.as_bytes(), probe.as_bytes())?
        .publish(bundle)?;

    Ok(format!(
        "horatio: prepared production node {} and probe node {} ({} sanctioned references)",
        report.brand_id(),
        report.arrow_id(),
        report.redirected_references()
    ))
}

fn validate(production: &Path, probe: &Path) -> Result<String, String> {
    let production = GeneratedFiles::read(production)?;
    let probe = GeneratedFiles::read(probe)?;
    let inputs = DifferentialInputs::try_from(UncheckedDifferentialFiles {
        production: production.view(),
        probe: probe.view(),
    })
    .map_err(refused)?;
    horatio::validate_differential(inputs).map_err(refused)?;
    Ok("horatio: differential probe observed only the nested marker sentinel".into())
}

fn refused(refusal: Refusal) -> String {
    format!("horatio refused: {refusal}")
}

fn inspect_petri_call_frame(
    input: &Path,
    source: &Path,
    emit_lean: bool,
) -> Result<String, String> {
    let limit = horatio::petri_call_frame::MAX_LLBC_BYTES;
    let text = read_bounded(input, ArtifactKind::Llbc, limit)?;
    let source = read_bounded(source, ArtifactKind::Llbc, limit)?;
    let context = horatio::petri_call_frame::inspect(
        LlbcDocument::try_from(text.as_str()).map_err(refused)?,
        &source,
    )
    .map_err(|error| format!("Petri call frame refused: {error}"))?;
    if emit_lean {
        context
            .lean_profile()
            .map_err(|error| format!("cannot render Petri call profile: {error}"))
    } else {
        serde_json::to_string_pretty(context.report())
            .map_err(|error| format!("cannot render Petri call frame: {error}"))
    }
}

fn vav_native_contact(
    input: &Path,
    source_root: &Path,
    output: Option<(&Path, horatio::vav_native_contact::Mode)>,
) -> Result<String, String> {
    use horatio::vav_native_contact::{self, SourceBinding};
    let text = read_bounded(
        input,
        ArtifactKind::Llbc,
        vav_native_contact::MAX_LLBC_BYTES,
    )?;
    let root_metadata = std::fs::symlink_metadata(source_root).map_err(|error| {
        format!(
            "cannot inspect source root {}: {error}",
            source_root.display()
        )
    })?;
    if !root_metadata.is_dir() {
        return Err(format!(
            "source root is not a regular directory: {}",
            source_root.display()
        ));
    }
    let mut remaining = vav_native_contact::MAX_LLBC_BYTES;
    let sources = vav_native_contact::SOURCE_PATHS
        .iter()
        .map(|path| {
            let contents = read_bounded(&source_root.join(path), ArtifactKind::Llbc, remaining)?;
            remaining -= contents.len();
            Ok((*path, contents))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let bindings = sources
        .iter()
        .map(|(path, contents)| SourceBinding { path, contents })
        .collect::<Vec<_>>();
    let destination = input.to_str().ok_or("LLBC destination is not UTF-8")?;
    let context = vav_native_contact::inspect(
        LlbcDocument::try_from(text.as_str()).map_err(refused)?,
        &bindings,
        destination,
    )
    .map_err(|error| format!("Vav native contact refused: {error}"))?;
    let Some((output, mode)) = output else {
        return context
            .report_json()
            .map_err(|error| format!("cannot render Vav contact: {error}"));
    };
    let artifacts = context
        .prepare(mode)
        .map_err(|error| format!("cannot prepare Vav contact: {error}"))?;
    // Private construction fixes the flat names and complete bounded bundle.
    let staged = StagedProducerDirectory::create(output)?;
    let mut count = 0;
    for (name, contents) in artifacts.files() {
        staged
            .create_file(name)?
            .write_all(contents.as_bytes())
            .map_err(|error| format!("cannot stage Vav contact {name}: {error}"))?;
        count += 1;
    }
    staged.ready().publish(output)?;
    Ok(format!(
        "horatio: published {count} structural-contact files ({} bytes) in {}",
        artifacts.total_bytes(),
        output.display()
    ))
}

fn read(path: &Path, kind: ArtifactKind) -> Result<String, String> {
    read_bounded(path, kind, kind.byte_limit())
}

fn read_bounded(path: &Path, kind: ArtifactKind, limit: usize) -> Result<String, String> {
    let file = open_input(path)?;
    let limit = limit.min(kind.byte_limit());
    let too_large = || {
        if limit == kind.byte_limit() {
            refused(Refusal::ArtifactTooLarge(kind))
        } else {
            format!("input exceeds {limit}-byte bound: {}", path.display())
        }
    };
    let metadata = file
        .metadata()
        .map_err(|error| format!("cannot inspect {}: {error}", path.display()))?;
    if !metadata.is_file() {
        return Err(format!("input is not a regular file: {}", path.display()));
    }
    if metadata.len() > limit as u64 {
        return Err(too_large());
    }
    let mut bytes = Vec::new();
    file.take((limit + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    if bytes.len() > limit {
        return Err(too_large());
    }
    String::from_utf8(bytes)
        .map_err(|error| format!("cannot read {} as UTF-8: {error}", path.display()))
}

#[cfg(any(target_vendor = "apple", target_os = "android", target_os = "linux"))]
fn open_input(path: &Path) -> Result<File, String> {
    use rustix::fs::{Mode, OFlags, open};
    open(
        path,
        OFlags::RDONLY | OFlags::NONBLOCK | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .map(File::from)
    .map_err(|error| format!("cannot read {}: {error}", path.display()))
}

#[cfg(not(any(target_vendor = "apple", target_os = "android", target_os = "linux")))]
fn open_input(_path: &Path) -> Result<File, String> {
    Err("artifact input requires nonblocking no-follow file opens on this platform".into())
}

struct GeneratedFiles {
    types: String,
    functions: String,
    types_external: String,
    functions_external: String,
}

impl GeneratedFiles {
    fn read(directory: &Path) -> Result<Self, String> {
        Ok(Self {
            types: read(&directory.join("Types.lean"), ArtifactKind::LeanTypes)?,
            functions: read(&directory.join("Funs.lean"), ArtifactKind::LeanFunctions)?,
            types_external: read(
                &directory.join("TypesExternal_Template.lean"),
                ArtifactKind::LeanTypesExternal,
            )?,
            functions_external: read(
                &directory.join("FunsExternal_Template.lean"),
                ArtifactKind::LeanFunctionsExternal,
            )?,
        })
    }

    fn view(&self) -> UncheckedLeanFiles<'_> {
        UncheckedLeanFiles {
            types: &self.types,
            functions: &self.functions,
            types_external: &self.types_external,
            functions_external: &self.functions_external,
        }
    }
}
