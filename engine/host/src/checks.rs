//! `lupum ci-audit` for several files and whole folders, so that it can guard a release.

use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};
use std::error::Error;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io::{self, BufWriter, Read, Write};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use beowulf::{bound_redacted_diagnostic, mask_sensitive_text};
use maximus::{
    CiArtifactKind, CiAuditFinding, CiAuditPolicy, CiAuditRequest, CiFindingSeverity, CiVerdict,
    MAX_CI_AUDIT_BYTES, run_ci_audit,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

const USAGE: &str = "\
lupum ci-audit - copyleft licenses, unsafe Rust, holes in Lean proofs, secrets and exploits

USAGE:
  lupum ci-audit <file>               Print the report of one file
  lupum ci-audit <path>... [OPTIONS]  Print one report of all files and folders

OPTIONS:
  --fail-on-error           Exit with 3 if there is a blocker, but still with 1 if no file could be read
  --baseline <report.json>  Suppress findings in an earlier JSON report (up to 64 MiB, 20,000 findings); only new ones count
  --forbid-em-dashes        Block Unicode em dashes (U+2014)
  --format <fmt>            Output format: json (default), or summary with a line for each finding
  --                        Take all that comes after it for paths
  -h, --help                Show this help message, if there is no other argument

In a folder it reads *.rs, *.lean, *Cargo.toml and *package.json, also through a link. It skips
.git, .lake, node_modules, and any non-symlink target folder with a regular CACHEDIR.TAG file
starting with the 43-byte standard cache-directory signature (trusted regardless of creator), and
lists skipped folders in JSON. Naming an excluded folder directly still audits it. What it cannot
read is a blocker: a file of more than 512 KiB or not in UTF-8, an empty package.json, a link to a
folder that is not one of the paths, and a link to a file that is in none of them. With
--forbid-em-dashes, folder scans also check *.md, *.markdown, *.adoc and *.asciidoc for em dashes
only.

It lists up to 10,000 blockers and as many warnings, and says how many more there are. A file counts
once for each of the paths that lead to it.

A baseline matches a finding when rule, severity, path, and evidence digest match; supply it from a
trusted base revision rather than from the untrusted candidate being audited. Findings without
evidence (redacted/sanitized/non-UTF-8 paths, unreadable tree entries, or files larger than 1 GiB)
are always new. Baseline files over 64 MiB or 20,000 findings are refused; prefix a baseline
filename starting with '-' as './-file'.
";

/// How the command exits if it is a gate and there is a blocker. 1 says that it could not check.
const REFUSED: u8 = 3;

/// How many entries the folders can have. Each is kept until all are known.
const MOST_ENTRIES: usize = 1_000_000;

/// How many blockers, warnings and folders are listed. All of them count.
const MOST_LISTED: usize = 10_000;

/// How many bytes of a path are shown. Those of most systems are shorter.
const MOST_SHOWN: usize = 8 * 1024;

/// Standard 43-byte prefix of a `CACHEDIR.TAG` cache-directory marker.
const CACHE_TAG: &[u8; 43] = b"Signature: 8a477f597d28d172789f06886806bc55";

/// Maximum total file bytes hashed for an oversized (> 512 KiB) file (1 GiB).
const MOST_HASHED_BYTES: u64 = 1 << 30;

/// Maximum bytes read from an earlier baseline JSON report (64 MiB).
const MOST_BASELINE: u64 = 64 << 20;

/// Maximum findings accepted from an earlier baseline JSON report (`MOST_LISTED` blockers plus
/// `MOST_LISTED` warnings).
const MOST_BASELINE_FINDINGS: usize = 2 * MOST_LISTED;

/// Whether `args` ask for the report of one file, which is that of [`run_ci_audit`].
pub(crate) fn is_one_file(args: &[OsString]) -> bool {
    let is_option = |arg: &OsString| arg.to_string_lossy().starts_with('-');
    matches!(args, [path] if !is_option(path) && !Path::new(path).is_dir())
}

/// Runs the command, and says how it is to exit.
pub(crate) fn run(args: &[OsString]) -> Result<ExitCode, Box<dyn Error>> {
    let mut out = BufWriter::new(io::stdout().lock());
    // Among others it may be the name of a file that a shell filled in, and then nothing would be checked.
    if matches!(args, [arg] if matches!(arg.to_str(), Some("-h" | "--help"))) {
        out.write_all(USAGE.as_bytes())?;
        out.flush()?;
        return Ok(ExitCode::SUCCESS);
    }
    let options = Options::parse(args)?;
    let baseline = options.baseline.as_deref().map(Baseline::read);
    let baseline = baseline.transpose()?.unwrap_or_default();
    let report = Report::of(
        Tree::of(&options.paths, options.forbid_em_dashes)?,
        options.forbid_em_dashes,
        baseline,
        options.is_summary,
    );
    let is_checked = report.checked_files > 0;
    if !is_checked && report.blocker_count == 0 {
        let message = if report.known_findings == 0 {
            "there is no file to audit"
        } else {
            "no file could be audited"
        };
        return Err(message.into());
    }
    if options.is_summary {
        report.write_summary(&mut out)?;
    } else {
        serde_json::to_writer_pretty(&mut out, &report)?;
        out.write_all(b"\n")?;
    }
    out.flush()?;
    if !is_checked {
        return Err("no file could be audited".into());
    }
    let is_refused = options.fail_on_error && report.blocker_count > 0;
    Ok(ExitCode::from(if is_refused { REFUSED } else { 0 }))
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Options {
    paths: Vec<PathBuf>,
    baseline: Option<PathBuf>,
    forbid_em_dashes: bool,
    fail_on_error: bool,
    is_summary: bool,
}

/// Emits line-level `text.em_dash` blockers when enabled.
fn find_em_dashes(enabled: bool, content: &str) -> impl Iterator<Item = CiAuditFinding> + '_ {
    enabled
        .then(|| {
            content
                .lines()
                .zip(1..)
                .filter(|(text, _)| text.contains('\u{2014}'))
                .map(|(_, line)| CiAuditFinding {
                    rule_id: "text.em_dash".into(),
                    severity: CiFindingSeverity::Blocker,
                    line: Some(line),
                    message: "an em dash".into(),
                })
        })
        .into_iter()
        .flatten()
}

impl Options {
    fn parse(args: &[OsString]) -> Result<Self, String> {
        let mut options = Self::default();
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            // What is not in UTF-8 is none of these.
            match &*arg.to_string_lossy() {
                "--fail-on-error" => options.fail_on_error = true,
                "--forbid-em-dashes" => options.forbid_em_dashes = true,
                "--format" => {
                    options.is_summary = match args.next().and_then(|it| it.to_str()) {
                        Some("summary") => true,
                        Some("json") => false,
                        _ => return Err("--format needs json or summary".into()),
                    };
                }
                "--baseline" => match args.next() {
                    Some(path)
                        if !path.is_empty()
                            && !path.to_string_lossy().starts_with('-')
                            && options.baseline.is_none() =>
                    {
                        options.baseline = Some(path.into());
                    }
                    _ => return Err("--baseline needs one earlier report".into()),
                },
                "--" => {
                    for path in args.by_ref() {
                        if path.is_empty() {
                            return Err("a path is empty".into());
                        }
                        options.paths.push(path.into());
                    }
                }
                "" => return Err("a path is empty".into()),
                other if other.starts_with('-') => {
                    let other = shown(Path::new(other));
                    return Err(format!(
                        "unknown option `{other}` (see `lupum ci-audit --help`)"
                    ));
                }
                _ => options.paths.push(arg.into()),
            }
        }
        if options.paths.is_empty() {
            return Err("usage: lupum ci-audit <path>... (see `lupum ci-audit --help`)".into());
        }
        Ok(options)
    }
}

/// What there is to audit, each in the order of its paths.
#[derive(Debug, Default)]
struct Tree {
    /// As they are spelled, since `a.rs/` is the same path as `a.rs` but cannot be read.
    files: BTreeSet<OsString>,
    /// Folder-discovered documentation files checked only for enabled text rules.
    texts: BTreeSet<OsString>,
    /// Unread paths keyed by exact spelling; disjoint from `files` and `texts` so overlapping
    /// inputs never emit duplicate `check.unread` blockers for the same path.
    unread: BTreeMap<OsString, &'static str>,
    left_out: BTreeSet<PathBuf>,
}

impl Tree {
    fn mark_unread(&mut self, path: PathBuf, why: &'static str) {
        let key = path.into_os_string();
        self.files.remove(&key);
        self.texts.remove(&key);
        self.unread.entry(key).or_insert(why);
    }

    /// All that is in `paths`. What is named there itself is audited whatever its name is.
    fn of(paths: &[PathBuf], include_docs: bool) -> Result<Self, Box<dyn Error>> {
        let (mut tree, mut folders, mut entries) = (Self::default(), Vec::new(), 0_usize);
        for path in paths {
            if path.is_dir() {
                folders.push(path.clone());
            } else {
                // If it is not there either, it cannot be read.
                tree.files.insert(path.into());
            }
        }
        let named = paths.iter().filter_map(|it| fs::canonicalize(it).ok());
        let named: BTreeSet<_> = named.collect();
        while let Some(folder) = folders.pop() {
            let Ok(listed) = fs::read_dir(&folder) else {
                tree.mark_unread(folder, "a folder that cannot be listed");
                continue;
            };
            for entry in listed {
                entries += 1;
                if entries > MOST_ENTRIES {
                    return Err(
                        format!("there are more than {MOST_ENTRIES} files and folders").into(),
                    );
                }
                let Ok((path, kind)) = entry.and_then(|it| Ok((it.path(), it.file_type()?))) else {
                    tree.mark_unread(folder.clone(), "a folder that cannot be listed to its end");
                    continue;
                };
                let to = kind.is_symlink().then(|| fs::metadata(&path));
                let is_link = matches!(&to, Some(Ok(to)) if to.is_dir());
                let is_gone = |error: &io::Error| error.kind() == io::ErrorKind::NotFound;
                if !is_link && !kind.is_dir() {
                    let audited = is_audited(&path);
                    let text = !audited && include_docs && is_text(&path);
                    if audited || text {
                        // Whether a release is fine does not depend on what is not in it.
                        let is_inside = |to: PathBuf| to.ancestors().any(|it| named.contains(it));
                        if matches!(to, Some(Err(_))) {
                            tree.mark_unread(path, "a link that cannot be followed");
                        } else if matches!(to, Some(Ok(_)))
                            && !fs::canonicalize(&path).is_ok_and(is_inside)
                        {
                            tree.mark_unread(path, "a link to a file that is in none of the paths");
                        } else if !tree.unread.contains_key(path.as_os_str()) {
                            if audited {
                                tree.files.insert(path.into());
                            } else {
                                tree.texts.insert(path.into());
                            }
                        }
                    } else if matches!(&to, Some(Err(error)) if !is_gone(error)) {
                        // It may be to a folder. If there is nothing, there is nothing to audit.
                        tree.mark_unread(path, "a link that cannot be followed");
                    }
                } else if is_left_out(&path, is_link) {
                    tree.left_out.insert(path);
                } else if !is_link {
                    folders.push(path);
                } else if !fs::canonicalize(&path).is_ok_and(|to| named.contains(&to)) {
                    // It can lead back to where it is, or to what is not in the repository.
                    tree.mark_unread(path, "a link to a folder");
                }
            }
        }
        // Explicitly named documents are audited once in `files` rather than twice.
        tree.texts.retain(|path| !tree.files.contains(path));
        Ok(tree)
    }
}

/// Whether `path` is a documentation file checked for enabled text rules inside folders, including
/// dot-only filenames such as `.md` (matching `.rs` and `.lean` discovery).
fn is_text(path: &Path) -> bool {
    const SUFFIXES: [&str; 4] = [".md", ".markdown", ".adoc", ".asciidoc"];
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let bytes = name.as_bytes();
    SUFFIXES.iter().any(|suffix| {
        bytes.len() >= suffix.len()
            && bytes[bytes.len() - suffix.len()..].eq_ignore_ascii_case(suffix.as_bytes())
    })
}

/// Whether [`run_ci_audit`] knows by the name of a file what it is.
fn is_audited(path: &Path) -> bool {
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    CiArtifactKind::detect(None, Some(&name), "") != CiArtifactKind::Generic
}

/// Whether `folder` matches the skipped-directory rules (by name or standard `CACHEDIR.TAG`
/// signature).
fn is_left_out(folder: &Path, is_link: bool) -> bool {
    match folder.file_name().and_then(OsStr::to_str) {
        Some(".git" | ".lake" | "node_modules") => true,
        // Never trust a linked `target` or a linked `CACHEDIR.TAG`; a regular `CACHEDIR.TAG`
        // starting with the standard 43-byte signature is trusted regardless of who created it.
        Some("target") if !is_link => {
            let mut start = [0; CACHE_TAG.len()];
            let tag = open_regular_no_follow(&folder.join("CACHEDIR.TAG"));
            tag.and_then(|mut tag| tag.read_exact(&mut start)).is_ok() && start == *CACHE_TAG
        }
        _ => false,
    }
}

/// Opens a regular file without following a symlink at `path`.
fn open_regular_no_follow(path: &Path) -> io::Result<File> {
    if !fs::symlink_metadata(path)?.file_type().is_file() {
        return Err(io::Error::other("not a regular file"));
    }
    let mut options = File::options();
    options.read(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::custom_flags(
        &mut options,
        libc::O_NONBLOCK | libc::O_NOFOLLOW,
    );
    let file = options.open(path)?;
    file.metadata()?
        .is_file()
        .then_some(file)
        .ok_or_else(|| io::Error::other("not a file"))
}

/// Opens a regular file to read it, returning both the handle and its metadata.
fn open(path: &Path) -> io::Result<(File, fs::Metadata)> {
    let mut options = File::options();
    options.read(true);
    // Opening a pipe would wait for whoever has its other end. This does nothing to a file.
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::custom_flags(&mut options, libc::O_NONBLOCK);
    let file = options.open(path)?;
    let meta = file.metadata()?;
    meta.is_file()
        .then_some((file, meta))
        .ok_or_else(|| io::Error::other("not a file"))
}

/// Platform target identity for reusing audit results across aliased paths (symlinks, repeated
/// CLI arguments, and on Unix also hard links) without re-scanning the same file bytes.
#[cfg(unix)]
type FileId = (u64, u64);

#[cfg(not(unix))]
type FileId = PathBuf;

#[cfg(unix)]
fn file_id(_path: &Path, meta: &fs::Metadata) -> Option<FileId> {
    use std::os::unix::fs::MetadataExt;
    Some((meta.dev(), meta.ino()))
}

#[cfg(not(unix))]
fn file_id(path: &Path, _meta: &fs::Metadata) -> Option<FileId> {
    fs::canonicalize(path).ok()
}

/// Effective audit parser mode determined by filename, matching `run_ci_audit` (including exact
/// `package.json` JSON parsing vs `*package.json` line-by-line fallback).
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum AuditMode {
    CargoToml,
    RustSource,
    LeanSource,
    PackageJsonStrict,
    PackageJsonLineByLine,
    Generic,
    /// Folder-discovered documentation file checked only for enabled text rules.
    TextOnly,
}

impl AuditMode {
    fn from_filename(trimmed: Option<&str>) -> (CiArtifactKind, Self) {
        let kind = CiArtifactKind::detect(None, trimmed, "");
        let mode = match kind {
            CiArtifactKind::CargoToml => Self::CargoToml,
            CiArtifactKind::RustSource => Self::RustSource,
            CiArtifactKind::LeanSource => Self::LeanSource,
            CiArtifactKind::PackageJson => {
                let is_exact = trimmed
                    .and_then(|name| name.rsplit(['/', '\\']).next())
                    .is_some_and(|name| name.eq_ignore_ascii_case("package.json"));
                if is_exact {
                    Self::PackageJsonStrict
                } else {
                    Self::PackageJsonLineByLine
                }
            }
            CiArtifactKind::Generic => Self::Generic,
        };
        (kind, mode)
    }
}

/// A finding paired with a SHA-256 evidence digest of its declaration or file, when reproducible.
type Found = (CiAuditFinding, Option<String>);

/// `(blocker_count, warning_count)` tracked separately so a warning never suppresses a blocker.
type SeverityCounts = (u64, u64);

/// Per-rule, per-evidence baseline counts for a single shown path.
type RuleEvidenceCounts = BTreeMap<String, BTreeMap<String, SeverityCounts>>;

/// Per-rule, per-evidence maximum counts referenced across baselined aliases of one target.
type TargetBaselineKeys = HashMap<String, HashMap<String, SeverityCounts>>;

/// One `(severity, rule_id, evidence)` bucket referenced by at least one baselined alias of a target.
///
/// Retaining up to `max_baseline_count + remaining_slots` ordered samples lets every baselined
/// alias compute exact baseline suppressions and exact displayed findings in original order without
/// re-auditing. Once the report's display slots for `severity` are full, `samples` is emptied to 0.
struct BaselineGroup {
    rule_id: String,
    evidence: String,
    total: u64,
    max_baseline_count: usize,
    samples: Vec<(usize, CiAuditFinding)>,
}

/// Baseline-only matching structures allocated on demand for targets with pending baselined
/// aliases and freed once the last such alias finishes.
struct BaselineCacheState {
    /// Remaining report capacities already applied to each severity's sample vectors, so
    /// repeat cache hits skip trimming any severity whose capacity has not decreased.
    trimmed_blockers: usize,
    trimmed_warnings: usize,
    /// Findings not referenced by any baselined alias of this target, kept only while
    /// baselined aliases remain and display slots are still open.
    unmatched_blockers: Vec<(usize, Found)>,
    unmatched_warnings: Vec<(usize, Found)>,
    /// Per-`(rule_id, evidence)` blocker buckets referenced by baselined aliases of this target.
    blocker_groups: HashMap<String, HashMap<String, BaselineGroup>>,
    /// Per-`(rule_id, evidence)` warning buckets referenced by baselined aliases of this target.
    warning_groups: HashMap<String, HashMap<String, BaselineGroup>>,
}

/// Compact per-target audit outcome cached across aliases while preserving exact counts,
/// baseline matching, and per-path finding attribution.
///
/// Every `(FileId, AuditMode)` target is audited at most once per run (plus at most one deferred
/// upgrade if an ineligible first alias skipped evidence and a later eligible alias needs it).
/// Baseline matching groups live in an optional boxed [`BaselineCacheState`] allocated only for
/// targets with pending baselined aliases and only for `(rule_id, evidence)` pairs referenced by
/// those aliases, keeping total groups across the cache bounded by `MOST_BASELINE_FINDINGS` and
/// adding only one pointer to unbaselined cache entries.
enum CachedAudit {
    Unread {
        why: &'static str,
        evidence: Option<String>,
        /// False when an ineligible/summary/saturated first alias skipped evidence computation,
        /// allowing a later eligible alias to compute the digest once on demand.
        evidence_computed: bool,
    },
    Audited {
        total_blockers: u64,
        total_warnings: u64,
        /// First `<= remaining` findings in original order for unbaselined aliases.
        all_blockers: Vec<Found>,
        all_warnings: Vec<Found>,
        /// Boxed baseline matching state, present only while baselined aliases remain.
        baseline: Option<Box<BaselineCacheState>>,
        evidence_computed: bool,
    },
}

impl CachedAudit {
    fn from_result(
        result: Result<Vec<Found>, (&'static str, Option<String>)>,
        target_keys: Option<&TargetBaselineKeys>,
        rem_blockers: usize,
        rem_warnings: usize,
        evidence_computed: bool,
    ) -> Self {
        let Ok(raw) = result else {
            let (why, evidence) = result.unwrap_err();
            return Self::Unread {
                why,
                evidence,
                evidence_computed,
            };
        };
        let (mut total_blockers, mut total_warnings) = (0_u64, 0_u64);
        let (mut all_blockers, mut all_warnings) = (Vec::new(), Vec::new());
        let mut baseline_state = target_keys.map(|_| {
            Box::new(BaselineCacheState {
                trimmed_blockers: rem_blockers,
                trimmed_warnings: rem_warnings,
                unmatched_blockers: Vec::new(),
                unmatched_warnings: Vec::new(),
                blocker_groups: HashMap::new(),
                warning_groups: HashMap::new(),
            })
        });
        for (order, (finding, evidence)) in raw.into_iter().enumerate() {
            match finding.severity {
                CiFindingSeverity::Blocker => {
                    total_blockers += 1;
                    if all_blockers.len() < rem_blockers {
                        all_blockers.push((finding.clone(), evidence.clone()));
                    }
                }
                CiFindingSeverity::Warn => {
                    total_warnings += 1;
                    if all_warnings.len() < rem_warnings {
                        all_warnings.push((finding.clone(), evidence.clone()));
                    }
                }
            }
            let (Some(keys), Some(bl)) = (target_keys, baseline_state.as_deref_mut()) else {
                continue;
            };
            let max_baseline = evidence
                .as_deref()
                .and_then(|ev| keys.get(&finding.rule_id)?.get(ev))
                .map_or(0, |&(b, w)| match finding.severity {
                    CiFindingSeverity::Blocker => b,
                    CiFindingSeverity::Warn => w,
                });
            if max_baseline > 0 {
                let ev = evidence.expect("evidence present when max_baseline > 0");
                let (groups_map, rem) = match finding.severity {
                    CiFindingSeverity::Blocker => (&mut bl.blocker_groups, rem_blockers),
                    CiFindingSeverity::Warn => (&mut bl.warning_groups, rem_warnings),
                };
                let max_baseline_count = usize::try_from(max_baseline).unwrap_or(usize::MAX);
                let group = groups_map
                    .entry(finding.rule_id.clone())
                    .or_default()
                    .entry(ev.clone())
                    .or_insert_with(|| BaselineGroup {
                        rule_id: finding.rule_id.clone(),
                        evidence: ev,
                        total: 0,
                        max_baseline_count,
                        samples: Vec::new(),
                    });
                group.total += 1;
                if rem > 0 {
                    let cap = group.max_baseline_count.saturating_add(rem);
                    if group.samples.len() < cap {
                        group.samples.push((order, finding));
                    }
                }
            } else {
                match finding.severity {
                    CiFindingSeverity::Blocker => {
                        if bl.unmatched_blockers.len() < rem_blockers {
                            bl.unmatched_blockers.push((order, (finding, evidence)));
                        }
                    }
                    CiFindingSeverity::Warn => {
                        if bl.unmatched_warnings.len() < rem_warnings {
                            bl.unmatched_warnings.push((order, (finding, evidence)));
                        }
                    }
                }
            }
        }
        Self::Audited {
            total_blockers,
            total_warnings,
            all_blockers,
            all_warnings,
            baseline: baseline_state,
            evidence_computed,
        }
    }

    fn needs_evidence_upgrade(
        &self,
        needs_finding_ev: bool,
        needs_oversized_ev: bool,
        rem_blockers: usize,
        rem_warnings: usize,
    ) -> bool {
        match self {
            Self::Unread {
                evidence_computed, ..
            } => !evidence_computed && needs_oversized_ev,
            Self::Audited {
                all_blockers,
                all_warnings,
                evidence_computed,
                ..
            } => {
                !evidence_computed
                    && needs_finding_ev
                    && ((rem_blockers > 0 && !all_blockers.is_empty())
                        || (rem_warnings > 0 && !all_warnings.is_empty()))
            }
        }
    }

    fn trim_baseline_severity(
        remaining: usize,
        trimmed: &mut usize,
        unmatched: &mut Vec<(usize, Found)>,
        groups: &mut HashMap<String, HashMap<String, BaselineGroup>>,
    ) {
        if remaining >= *trimmed {
            return;
        }
        *trimmed = remaining;
        if unmatched.len() > remaining {
            unmatched.truncate(remaining);
            unmatched.shrink_to_fit();
        }
        for by_ev in groups.values_mut() {
            for group in by_ev.values_mut() {
                let keep = if remaining == 0 {
                    0
                } else {
                    group.max_baseline_count.saturating_add(remaining)
                };
                if group.samples.len() > keep {
                    group.samples.truncate(keep);
                    group.samples.shrink_to_fit();
                }
            }
        }
    }

    fn trim_to_remaining(&mut self, remaining_blockers: usize, remaining_warnings: usize) {
        if let Self::Audited {
            all_blockers,
            all_warnings,
            baseline,
            ..
        } = self
        {
            if all_blockers.len() > remaining_blockers {
                all_blockers.truncate(remaining_blockers);
                all_blockers.shrink_to_fit();
            }
            if all_warnings.len() > remaining_warnings {
                all_warnings.truncate(remaining_warnings);
                all_warnings.shrink_to_fit();
            }
            if let Some(bl) = baseline.as_deref_mut() {
                Self::trim_baseline_severity(
                    remaining_blockers,
                    &mut bl.trimmed_blockers,
                    &mut bl.unmatched_blockers,
                    &mut bl.blocker_groups,
                );
                Self::trim_baseline_severity(
                    remaining_warnings,
                    &mut bl.trimmed_warnings,
                    &mut bl.unmatched_warnings,
                    &mut bl.warning_groups,
                );
            }
        }
    }

    /// Frees baseline-only structures once all baselined aliases of this target are done.
    fn drop_baseline_state(&mut self) {
        if let Self::Audited { baseline, .. } = self {
            *baseline = None;
        }
    }
}

#[derive(Debug, Serialize)]
struct Report {
    verdict: CiVerdict,
    checked_files: usize,
    blocker_count: u64,
    warning_count: u64,
    /// The first blockers, and then the first warnings.
    findings: Vec<Finding>,
    omitted_findings: u64,
    /// Findings suppressed because they matched the baseline report.
    known_findings: u64,
    left_out: Vec<String>,
    omitted_left_out: usize,
}

#[derive(Debug, Serialize)]
struct Finding {
    path: String,
    #[serde(flatten)]
    finding: CiAuditFinding,
    #[serde(skip_serializing_if = "Option::is_none")]
    evidence: Option<String>,
}

/// Counts of known `(shown_path, rule_id, evidence)` tuples loaded from a trusted earlier JSON
/// report, tracked separately as `(blocker_count, warning_count)` so a warning can never suppress
/// a blocker.
///
/// Structural validation enforces UTF-8, size/count caps, object schema, verdict/counts/`left_out`
/// and blockers-before-warnings consistency, per-line rule uniqueness among evidence-bearing
/// findings (findings without evidence may share a displayed path and never suppress current
/// findings), and per-path/per-line SHA-256 digest consistency; the baseline itself is a trusted
/// CI artifact from a base revision.
#[derive(Debug, Default)]
struct Baseline {
    /// Nested as `shown_path -> rule_id -> evidence -> (remaining_blockers, remaining_warnings)`.
    counts: BTreeMap<String, RuleEvidenceCounts>,
}

fn is_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_secret_rule(rule_id: &str) -> bool {
    rule_id.contains("secret")
}

/// Line-bearing rules whose evidence always binds to the whole file rather than a single part.
fn is_whole_file_rule(rule_id: &str) -> bool {
    matches!(
        rule_id,
        "license.unreadable_manifest" | "license.copyleft_detected"
    )
}

/// Expected `line.is_some()` shape for rules emitted by `lupum ci-audit`, or `None` for unknown
/// (e.g. future) rules.
fn expected_rule_has_line(rule_id: &str) -> Option<bool> {
    match rule_id {
        "check.unread"
        | "security.secret_in_artifact"
        | "security.wolfgang_exploit_or_injection" => Some(false),
        "license.copyleft_detected"
        | "license.unreadable_manifest"
        | "lean.sorry_hole"
        | "lean.unreviewed_axiom"
        | "lean.native_decide"
        | "rust.unsafe_code"
        | "rust.unfinished_macro"
        | "supply_chain.wildcard_version"
        | "text.em_dash" => Some(true),
        _ => None,
    }
}

fn next_once<'de, T: Deserialize<'de>, A: serde::de::MapAccess<'de>>(
    slot: &mut Option<T>,
    name: &'static str,
    map: &mut A,
) -> Result<(), A::Error> {
    if slot.is_some() {
        return Err(serde::de::Error::duplicate_field(name));
    }
    *slot = Some(map.next_value()?);
    Ok(())
}

impl Baseline {
    fn read(path: &Path) -> Result<Self, String> {
        let (file, _) = open(path).map_err(|error| format!("{}: {error}", shown(path)))?;
        Self::from_reader(file, path, MOST_BASELINE)
    }

    fn from_reader(reader: impl Read, path: &Path, byte_limit: u64) -> Result<Self, String> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum BaselineVerdict {
            Pass,
            PassWithWarnings,
            Fail,
        }
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum BaselineSeverity {
            Blocker,
            Warn,
        }
        struct BoundedLeftOut(usize);
        impl<'de> Deserialize<'de> for BoundedLeftOut {
            fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                struct LeftOutVisitor;
                impl<'de> serde::de::Visitor<'de> for LeftOutVisitor {
                    type Value = BoundedLeftOut;

                    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                        write!(f, "a JSON array of left-out path strings")
                    }

                    fn visit_seq<A: serde::de::SeqAccess<'de>>(
                        self,
                        mut seq: A,
                    ) -> Result<Self::Value, A::Error> {
                        let mut count = 0usize;
                        while seq.next_element::<String>()?.is_some() {
                            count += 1;
                            if count > MOST_LISTED {
                                return Err(serde::de::Error::custom("too many left_out entries"));
                            }
                        }
                        Ok(BoundedLeftOut(count))
                    }
                }
                deserializer.deserialize_seq(LeftOutVisitor)
            }
        }
        struct Known {
            path: String,
            rule_id: String,
            severity: BaselineSeverity,
            line: Option<NonZeroUsize>,
            evidence: Option<String>,
        }
        impl<'de> Deserialize<'de> for Known {
            fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                struct KnownVisitor;
                impl<'de> serde::de::Visitor<'de> for KnownVisitor {
                    type Value = Known;

                    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                        write!(f, "a JSON object for a baseline finding")
                    }

                    fn visit_map<A: serde::de::MapAccess<'de>>(
                        self,
                        mut map: A,
                    ) -> Result<Self::Value, A::Error> {
                        let mut path: Option<String> = None;
                        let mut rule_id: Option<String> = None;
                        let mut severity: Option<String> = None;
                        let mut line: Option<Option<NonZeroUsize>> = None;
                        let mut message: Option<String> = None;
                        let mut evidence: Option<Option<String>> = None;
                        while let Some(key) = map.next_key::<String>()? {
                            match key.as_str() {
                                "path" => next_once(&mut path, "path", &mut map)?,
                                "rule_id" => next_once(&mut rule_id, "rule_id", &mut map)?,
                                "severity" => next_once(&mut severity, "severity", &mut map)?,
                                "line" => next_once(&mut line, "line", &mut map)?,
                                "message" => next_once(&mut message, "message", &mut map)?,
                                "evidence" => {
                                    next_once(&mut evidence, "evidence", &mut map)?;
                                    if let Some(Some(ref hex)) = evidence
                                        && !is_sha256_hex(hex)
                                    {
                                        return Err(serde::de::Error::custom(
                                            "invalid baseline evidence",
                                        ));
                                    }
                                }
                                _ => {
                                    let _: serde::de::IgnoredAny = map.next_value()?;
                                }
                            }
                        }
                        let path = path.ok_or_else(|| serde::de::Error::missing_field("path"))?;
                        let rule_id =
                            rule_id.ok_or_else(|| serde::de::Error::missing_field("rule_id"))?;
                        let severity_str =
                            severity.ok_or_else(|| serde::de::Error::missing_field("severity"))?;
                        let severity = match severity_str.as_str() {
                            "blocker" => BaselineSeverity::Blocker,
                            "warn" => BaselineSeverity::Warn,
                            _ => return Err(serde::de::Error::custom("invalid baseline severity")),
                        };
                        let line = line.ok_or_else(|| serde::de::Error::missing_field("line"))?;
                        if message.is_none() {
                            return Err(serde::de::Error::missing_field("message"));
                        }
                        if path.is_empty() || rule_id.is_empty() {
                            return Err(serde::de::Error::custom("empty baseline finding field"));
                        }
                        if let Some(expect_line) = expected_rule_has_line(&rule_id)
                            && line.is_some() != expect_line
                        {
                            return Err(serde::de::Error::custom(
                                "inconsistent baseline finding line",
                            ));
                        }
                        Ok(Known {
                            path,
                            rule_id,
                            severity,
                            line,
                            evidence: evidence.flatten(),
                        })
                    }
                }
                deserializer.deserialize_map(KnownVisitor)
            }
        }
        struct BoundedKnown(Vec<Known>);
        impl<'de> Deserialize<'de> for BoundedKnown {
            fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                struct BoundedVisitor;
                impl<'de> serde::de::Visitor<'de> for BoundedVisitor {
                    type Value = BoundedKnown;

                    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                        write!(f, "a JSON array of baseline findings")
                    }

                    fn visit_seq<A: serde::de::SeqAccess<'de>>(
                        self,
                        mut seq: A,
                    ) -> Result<Self::Value, A::Error> {
                        let mut items = Vec::new();
                        while let Some(item) = seq.next_element::<Known>()? {
                            if items.len() >= MOST_BASELINE_FINDINGS {
                                return Err(serde::de::Error::custom("too many baseline findings"));
                            }
                            items.push(item);
                        }
                        Ok(BoundedKnown(items))
                    }
                }
                deserializer.deserialize_seq(BoundedVisitor)
            }
        }
        struct Earlier {
            findings: BoundedKnown,
        }
        impl<'de> Deserialize<'de> for Earlier {
            fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                struct EarlierVisitor;
                impl<'de> serde::de::Visitor<'de> for EarlierVisitor {
                    type Value = Earlier;

                    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                        write!(f, "a JSON object for a folder ci-audit report")
                    }

                    fn visit_map<A: serde::de::MapAccess<'de>>(
                        self,
                        mut map: A,
                    ) -> Result<Self::Value, A::Error> {
                        let mut verdict: Option<String> = None;
                        let mut checked_files: Option<usize> = None;
                        let mut blocker_count: Option<u64> = None;
                        let mut warning_count: Option<u64> = None;
                        let mut findings: Option<BoundedKnown> = None;
                        let mut omitted_findings: Option<u64> = None;
                        let mut known_findings: Option<u64> = None;
                        let mut left_out: Option<BoundedLeftOut> = None;
                        let mut omitted_left_out: Option<usize> = None;
                        while let Some(key) = map.next_key::<String>()? {
                            match key.as_str() {
                                "verdict" => next_once(&mut verdict, "verdict", &mut map)?,
                                "checked_files" => {
                                    next_once(&mut checked_files, "checked_files", &mut map)?
                                }
                                "blocker_count" => {
                                    next_once(&mut blocker_count, "blocker_count", &mut map)?
                                }
                                "warning_count" => {
                                    next_once(&mut warning_count, "warning_count", &mut map)?
                                }
                                "findings" => next_once(&mut findings, "findings", &mut map)?,
                                "omitted_findings" => {
                                    next_once(&mut omitted_findings, "omitted_findings", &mut map)?
                                }
                                "known_findings" => {
                                    next_once(&mut known_findings, "known_findings", &mut map)?
                                }
                                "left_out" => next_once(&mut left_out, "left_out", &mut map)?,
                                "omitted_left_out" => {
                                    next_once(&mut omitted_left_out, "omitted_left_out", &mut map)?
                                }
                                _ => {
                                    let _: serde::de::IgnoredAny = map.next_value()?;
                                }
                            }
                        }
                        let verdict_str =
                            verdict.ok_or_else(|| serde::de::Error::missing_field("verdict"))?;
                        let verdict = match verdict_str.as_str() {
                            "pass" => BaselineVerdict::Pass,
                            "pass_with_warnings" => BaselineVerdict::PassWithWarnings,
                            "fail" => BaselineVerdict::Fail,
                            _ => return Err(serde::de::Error::custom("invalid baseline verdict")),
                        };
                        let checked_files = checked_files
                            .ok_or_else(|| serde::de::Error::missing_field("checked_files"))?;
                        let blocker_count = blocker_count
                            .ok_or_else(|| serde::de::Error::missing_field("blocker_count"))?;
                        let warning_count = warning_count
                            .ok_or_else(|| serde::de::Error::missing_field("warning_count"))?;
                        let findings =
                            findings.ok_or_else(|| serde::de::Error::missing_field("findings"))?;
                        let omitted_findings = omitted_findings
                            .ok_or_else(|| serde::de::Error::missing_field("omitted_findings"))?;
                        let left_out =
                            left_out.ok_or_else(|| serde::de::Error::missing_field("left_out"))?;
                        let omitted_left_out = omitted_left_out
                            .ok_or_else(|| serde::de::Error::missing_field("omitted_left_out"))?;
                        // Verify distinct audited paths, verdict, severity counts, omitted counts,
                        // and left_out consistency so contradictory reports fail closed.
                        let audited_paths: HashSet<&str> = findings
                            .0
                            .iter()
                            .filter(|it| it.rule_id != "check.unread")
                            .map(|it| it.path.as_str())
                            .collect();
                        if audited_paths.len() > checked_files
                            || (checked_files == 0 && blocker_count == 0)
                        {
                            return Err(serde::de::Error::custom(
                                "inconsistent baseline checked_files",
                            ));
                        }
                        // Exact paths are either unread or audited, and every rule emits at most
                        // one finding per `(path, rule_id, line)`; altered paths omit evidence.
                        let mut ev_unread_paths: HashSet<&str> = HashSet::new();
                        let mut ev_audited_paths: HashSet<&str> = HashSet::new();
                        let mut seen_ev_occurrences: HashSet<(&str, &str, Option<NonZeroUsize>)> =
                            HashSet::new();
                        let mut ev_rule_has_line: HashMap<(&str, &str), bool> = HashMap::new();
                        let mut whole_file_ev: HashMap<&str, &str> = HashMap::new();
                        let mut secret_ev: HashMap<&str, &str> = HashMap::new();
                        let mut decl_line_ev: HashMap<(&str, NonZeroUsize), &str> = HashMap::new();
                        for item in &findings.0 {
                            if let Some(ev) = item.evidence.as_deref() {
                                let has_line = item.line.is_some();
                                let prev_shape = *ev_rule_has_line
                                    .entry((item.path.as_str(), item.rule_id.as_str()))
                                    .or_insert(has_line);
                                if prev_shape != has_line {
                                    return Err(serde::de::Error::custom(
                                        "inconsistent baseline finding line",
                                    ));
                                }
                                if !seen_ev_occurrences.insert((
                                    item.path.as_str(),
                                    item.rule_id.as_str(),
                                    item.line,
                                )) {
                                    return Err(serde::de::Error::custom(
                                        "duplicate baseline finding occurrence",
                                    ));
                                }
                                let is_secret = is_secret_rule(&item.rule_id);
                                if !has_line || is_whole_file_rule(&item.rule_id) || is_secret {
                                    let expected =
                                        *whole_file_ev.entry(item.path.as_str()).or_insert(ev);
                                    if expected != ev {
                                        return Err(serde::de::Error::custom(
                                            "inconsistent baseline whole-file evidence",
                                        ));
                                    }
                                    if is_secret {
                                        secret_ev.insert(item.path.as_str(), ev);
                                    }
                                } else if let Some(line) = item.line {
                                    let expected = *decl_line_ev
                                        .entry((item.path.as_str(), line))
                                        .or_insert(ev);
                                    if expected != ev {
                                        return Err(serde::de::Error::custom(
                                            "inconsistent baseline declaration evidence",
                                        ));
                                    }
                                }
                                if item.rule_id == "check.unread" {
                                    if !ev_unread_paths.insert(item.path.as_str())
                                        || ev_audited_paths.contains(item.path.as_str())
                                    {
                                        return Err(serde::de::Error::custom(
                                            "contradictory baseline unread path",
                                        ));
                                    }
                                } else {
                                    ev_audited_paths.insert(item.path.as_str());
                                    if ev_unread_paths.contains(item.path.as_str()) {
                                        return Err(serde::de::Error::custom(
                                            "contradictory baseline unread path",
                                        ));
                                    }
                                }
                            }
                        }
                        if !secret_ev.is_empty() {
                            for item in &findings.0 {
                                if let Some(ev) = item.evidence.as_deref()
                                    && let Some(&expected) = secret_ev.get(item.path.as_str())
                                    && ev != expected
                                {
                                    return Err(serde::de::Error::custom(
                                        "inconsistent baseline secret-file evidence",
                                    ));
                                }
                            }
                        }
                        let expected_verdict = match (blocker_count, warning_count) {
                            (0, 0) => BaselineVerdict::Pass,
                            (0, _) => BaselineVerdict::PassWithWarnings,
                            _ => BaselineVerdict::Fail,
                        };
                        if verdict != expected_verdict {
                            return Err(serde::de::Error::custom("inconsistent baseline verdict"));
                        }
                        let (mut listed_blockers, mut listed_warnings) = (0_u64, 0_u64);
                        for item in &findings.0 {
                            match item.severity {
                                BaselineSeverity::Blocker => {
                                    if listed_warnings > 0 {
                                        return Err(serde::de::Error::custom(
                                            "inconsistent baseline finding order",
                                        ));
                                    }
                                    listed_blockers += 1;
                                }
                                BaselineSeverity::Warn => listed_warnings += 1,
                            }
                        }
                        let cap = MOST_LISTED as u64;
                        if listed_blockers != blocker_count.min(cap)
                            || listed_warnings != warning_count.min(cap)
                        {
                            return Err(serde::de::Error::custom("inconsistent baseline counts"));
                        }
                        let expected_omitted = (blocker_count - listed_blockers)
                            .checked_add(warning_count - listed_warnings);
                        if expected_omitted != Some(omitted_findings) {
                            return Err(serde::de::Error::custom(
                                "inconsistent baseline omitted_findings",
                            ));
                        }
                        if omitted_left_out > 0 && left_out.0 != MOST_LISTED {
                            return Err(serde::de::Error::custom(
                                "inconsistent baseline omitted_left_out",
                            ));
                        }
                        if left_out
                            .0
                            .checked_add(omitted_left_out)
                            .is_none_or(|total| total > MOST_ENTRIES)
                        {
                            return Err(serde::de::Error::custom(
                                "inconsistent baseline left_out total",
                            ));
                        }
                        if known_findings.is_some_and(|k| k > MOST_BASELINE_FINDINGS as u64) {
                            return Err(serde::de::Error::custom(
                                "inconsistent baseline known_findings",
                            ));
                        }
                        Ok(Earlier { findings })
                    }
                }
                deserializer.deserialize_map(EarlierVisitor)
            }
        }
        let mut bytes = Vec::new();
        reader
            .take(byte_limit.saturating_add(1))
            .read_to_end(&mut bytes)
            .map_err(|error| format!("{}: {error}", shown(path)))?;
        if bytes.len() as u64 > byte_limit {
            return Err(format!("{}: more than 64 MiB", shown(path)));
        }
        // Validate UTF-8 before deserializing so `IgnoredAny` cannot skip raw invalid bytes.
        let text =
            std::str::from_utf8(&bytes).map_err(|_| format!("{}: not valid UTF-8", shown(path)))?;
        // Avoid leaking baseline contents through serde error strings.
        let earlier: Earlier = serde_json::from_str(text).map_err(|error| {
            let (line, path) = (error.line(), shown(path));
            format!(
                "{path}:{line}: not a report of `lupum ci-audit` in JSON for a folder or with options"
            )
        })?;
        let mut counts: BTreeMap<String, RuleEvidenceCounts> = BTreeMap::new();
        for it in earlier.findings.0 {
            if let Some(evidence) = it.evidence {
                let slot = counts
                    .entry(it.path)
                    .or_default()
                    .entry(it.rule_id)
                    .or_default()
                    .entry(evidence)
                    .or_default();
                match it.severity {
                    BaselineSeverity::Blocker => slot.0 += 1,
                    BaselineSeverity::Warn => slot.1 += 1,
                }
            }
        }
        Ok(Self { counts })
    }

    fn is_empty(&self) -> bool {
        self.counts.is_empty()
    }

    fn entries_for_path(&self, shown_path: &str) -> Option<&RuleEvidenceCounts> {
        self.counts.get(shown_path)
    }

    fn has_unread_blocker(&self, shown_path: &str) -> bool {
        self.counts
            .get(shown_path)
            .and_then(|by_rule| by_rule.get("check.unread"))
            .is_some_and(|by_ev| by_ev.values().any(|&(b, _)| b > 0))
    }

    fn take_path(&mut self, shown_path: &str) -> Option<RuleEvidenceCounts> {
        self.counts.remove(shown_path)
    }

    /// Consumes up to `wanted` matching baseline entries for `(shown_path, severity, rule_id, evidence)`.
    fn take_up_to(
        &mut self,
        shown_path: &str,
        severity: CiFindingSeverity,
        rule_id: &str,
        evidence: &str,
        wanted: u64,
    ) -> u64 {
        if wanted == 0 {
            return 0;
        }
        let Some(by_rule) = self.counts.get_mut(shown_path) else {
            return 0;
        };
        let Some(by_ev) = by_rule.get_mut(rule_id) else {
            return 0;
        };
        let Some(pair) = by_ev.get_mut(evidence) else {
            return 0;
        };
        let avail = match severity {
            CiFindingSeverity::Blocker => &mut pair.0,
            CiFindingSeverity::Warn => &mut pair.1,
        };
        let taken = (*avail).min(wanted);
        *avail -= taken;
        if *pair == (0, 0) {
            by_ev.remove(evidence);
            if by_ev.is_empty() {
                by_rule.remove(rule_id);
                if by_rule.is_empty() {
                    self.counts.remove(shown_path);
                }
            }
        }
        taken
    }
}

#[derive(Default)]
struct ReportBuilder {
    blockers: Vec<Finding>,
    warnings: Vec<Finding>,
    blocker_count: u64,
    warning_count: u64,
    omitted_findings: u64,
    known_findings: u64,
    checked_files: usize,
}

impl ReportBuilder {
    fn add_with_shown(
        &mut self,
        path: &Path,
        shown_path: &str,
        (finding, evidence): Found,
        baseline: &mut Baseline,
    ) {
        // Redacted, sanitized, or non-UTF-8 paths can collide under `shown`, so omit evidence.
        let evidence = evidence.filter(|_| path.to_str() == Some(shown_path));
        if let Some(ev) = evidence.as_deref()
            && baseline.take_up_to(shown_path, finding.severity, &finding.rule_id, ev, 1) == 1
        {
            self.known_findings += 1;
            return;
        }
        let (count, list) = match finding.severity {
            CiFindingSeverity::Blocker => (&mut self.blocker_count, &mut self.blockers),
            CiFindingSeverity::Warn => (&mut self.warning_count, &mut self.warnings),
        };
        *count += 1;
        if list.len() < MOST_LISTED {
            list.push(Finding {
                path: shown_path.to_owned(),
                finding,
                evidence,
            });
        } else {
            self.omitted_findings += 1;
        }
    }

    fn apply_cached(
        &mut self,
        path: &Path,
        shown_path: &str,
        outcome: &CachedAudit,
        baseline: &mut Baseline,
    ) {
        match outcome {
            CachedAudit::Unread { why, evidence, .. } => {
                self.add_with_shown(path, shown_path, (unread(why), evidence.clone()), baseline);
            }
            CachedAudit::Audited {
                total_blockers,
                total_warnings,
                all_blockers,
                all_warnings,
                baseline: cache_baseline,
                ..
            } => {
                self.checked_files += 1;
                let keep_evidence = path.to_str() == Some(shown_path);
                let path_entries = keep_evidence
                    .then(|| baseline.take_path(shown_path))
                    .flatten();
                let Some((path_entries, bl)) = path_entries.zip(cache_baseline.as_deref()) else {
                    self.apply_unbaselined_severity(
                        shown_path,
                        keep_evidence,
                        CiFindingSeverity::Blocker,
                        all_blockers,
                        *total_blockers,
                    );
                    self.apply_unbaselined_severity(
                        shown_path,
                        keep_evidence,
                        CiFindingSeverity::Warn,
                        all_warnings,
                        *total_warnings,
                    );
                    return;
                };
                // Compute exact suppressions by looking up only the entries referenced by this path.
                let (mut taken_blockers, mut taken_warnings) = (0_u64, 0_u64);
                let mut taken_by_blocker: HashMap<(&str, &str), u64> = HashMap::new();
                let mut taken_by_warning: HashMap<(&str, &str), u64> = HashMap::new();
                for (rule_id, by_ev) in &path_entries {
                    let b_by_ev = bl.blocker_groups.get(rule_id.as_str());
                    let w_by_ev = bl.warning_groups.get(rule_id.as_str());
                    if b_by_ev.is_none() && w_by_ev.is_none() {
                        continue;
                    }
                    for (evidence, &(wanted_blockers, wanted_warnings)) in by_ev {
                        if wanted_blockers > 0
                            && let Some(group) = b_by_ev.and_then(|m| m.get(evidence.as_str()))
                        {
                            let taken = wanted_blockers.min(group.total);
                            if taken > 0 {
                                taken_blockers += taken;
                                *taken_by_blocker
                                    .entry((rule_id.as_str(), evidence.as_str()))
                                    .or_default() += taken;
                            }
                        }
                        if wanted_warnings > 0
                            && let Some(group) = w_by_ev.and_then(|m| m.get(evidence.as_str()))
                        {
                            let taken = wanted_warnings.min(group.total);
                            if taken > 0 {
                                taken_warnings += taken;
                                *taken_by_warning
                                    .entry((rule_id.as_str(), evidence.as_str()))
                                    .or_default() += taken;
                            }
                        }
                    }
                }
                self.known_findings += taken_blockers + taken_warnings;
                self.apply_baselined_severity(
                    shown_path,
                    CiFindingSeverity::Blocker,
                    *total_blockers - taken_blockers,
                    &bl.unmatched_blockers,
                    &bl.blocker_groups,
                    &taken_by_blocker,
                );
                self.apply_baselined_severity(
                    shown_path,
                    CiFindingSeverity::Warn,
                    *total_warnings - taken_warnings,
                    &bl.unmatched_warnings,
                    &bl.warning_groups,
                    &taken_by_warning,
                );
            }
        }
    }

    fn apply_unbaselined_severity(
        &mut self,
        shown_path: &str,
        keep_evidence: bool,
        severity: CiFindingSeverity,
        all: &[Found],
        total: u64,
    ) {
        let (count, list) = match severity {
            CiFindingSeverity::Blocker => (&mut self.blocker_count, &mut self.blockers),
            CiFindingSeverity::Warn => (&mut self.warning_count, &mut self.warnings),
        };
        let rem = MOST_LISTED - list.len();
        let take = rem.min(all.len());
        for (finding, evidence) in &all[..take] {
            list.push(Finding {
                path: shown_path.to_owned(),
                finding: finding.clone(),
                evidence: keep_evidence.then(|| evidence.clone()).flatten(),
            });
        }
        *count += total;
        self.omitted_findings += total - take as u64;
    }

    fn apply_baselined_severity(
        &mut self,
        shown_path: &str,
        severity: CiFindingSeverity,
        new_total: u64,
        unmatched: &[(usize, Found)],
        groups: &HashMap<String, HashMap<String, BaselineGroup>>,
        taken_by_key: &HashMap<(&str, &str), u64>,
    ) {
        if new_total == 0 {
            return;
        }
        let (count, list) = match severity {
            CiFindingSeverity::Blocker => (&mut self.blocker_count, &mut self.blockers),
            CiFindingSeverity::Warn => (&mut self.warning_count, &mut self.warnings),
        };
        let rem = MOST_LISTED - list.len();
        if rem == 0 {
            *count += new_total;
            self.omitted_findings += new_total;
            return;
        }
        struct Candidate<'a> {
            order: usize,
            finding: &'a CiAuditFinding,
            evidence: Option<&'a str>,
        }
        impl PartialEq for Candidate<'_> {
            fn eq(&self, other: &Self) -> bool {
                self.order == other.order
            }
        }
        impl Eq for Candidate<'_> {}
        impl PartialOrd for Candidate<'_> {
            fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
                Some(self.cmp(other))
            }
        }
        impl Ord for Candidate<'_> {
            fn cmp(&self, other: &Self) -> std::cmp::Ordering {
                self.order.cmp(&other.order)
            }
        }
        // Keep a bounded max-heap of at most `rem` borrowed candidates so multi-group targets
        // never amplify allocations or clone strings for findings that will be discarded.
        let mut top: BinaryHeap<Candidate<'_>> = BinaryHeap::new();
        for (order, (finding, evidence)) in unmatched.iter().take(rem) {
            top.push(Candidate {
                order: *order,
                finding,
                evidence: evidence.as_deref(),
            });
        }
        for by_ev in groups.values() {
            for group in by_ev.values() {
                let taken = taken_by_key
                    .get(&(group.rule_id.as_str(), group.evidence.as_str()))
                    .copied()
                    .unwrap_or(0);
                let new_in_group = group.total - taken;
                if new_in_group > 0 {
                    let skip = usize::try_from(taken).unwrap_or(usize::MAX);
                    let want = usize::try_from(new_in_group).unwrap_or(usize::MAX).min(rem);
                    for (order, finding) in group.samples.iter().skip(skip).take(want) {
                        if top.len() == rem && top.peek().is_some_and(|max| *order >= max.order) {
                            break;
                        }
                        if top.len() == rem {
                            top.pop();
                        }
                        top.push(Candidate {
                            order: *order,
                            finding,
                            evidence: Some(group.evidence.as_str()),
                        });
                    }
                }
            }
        }
        let mut selected = top.into_vec();
        selected.sort_unstable_by_key(|c| c.order);
        let take = selected.len();
        list.extend(selected.into_iter().map(|c| Finding {
            path: shown_path.to_owned(),
            finding: c.finding.clone(),
            evidence: c.evidence.map(str::to_owned),
        }));
        *count += new_total;
        self.omitted_findings += new_total - take as u64;
    }

    fn remaining_blockers(&self) -> usize {
        MOST_LISTED - self.blockers.len()
    }

    fn remaining_warnings(&self) -> usize {
        MOST_LISTED - self.warnings.len()
    }

    fn finish(mut self, left_out_paths: BTreeSet<PathBuf>) -> Report {
        self.blockers.append(&mut self.warnings);
        let left_out = left_out_paths.iter().take(MOST_LISTED);
        Report {
            verdict: match (self.blocker_count, self.warning_count) {
                (0, 0) => CiVerdict::Pass,
                (0, _) => CiVerdict::PassWithWarnings,
                _ => CiVerdict::Fail,
            },
            checked_files: self.checked_files,
            blocker_count: self.blocker_count,
            warning_count: self.warning_count,
            findings: self.blockers,
            omitted_findings: self.omitted_findings,
            known_findings: self.known_findings,
            left_out: left_out.map(|path| shown(path)).collect(),
            omitted_left_out: left_out_paths.len().saturating_sub(MOST_LISTED),
        }
    }
}

impl Report {
    fn of(tree: Tree, forbid_em_dashes: bool, mut baseline: Baseline, is_summary: bool) -> Self {
        let mut builder = ReportBuilder::default();
        let mut cache: HashMap<(FileId, AuditMode), CachedAudit> = HashMap::new();
        // Pre-index which `(FileId, AuditMode)` targets actually have baselined aliases and which
        // `(rule_id, evidence)` pairs those aliases reference. Unbaselined targets retain zero
        // baseline groups, and total groups across the cache stay bounded by `MOST_BASELINE_FINDINGS`.
        struct TargetBaseline {
            remaining_aliases: usize,
            unread_blocker_aliases: usize,
            keys: TargetBaselineKeys,
        }
        let mut target_baselines: HashMap<(FileId, AuditMode), TargetBaseline> = HashMap::new();
        if !baseline.is_empty() {
            let all_paths = tree
                .files
                .iter()
                .map(|p| (p, true))
                .chain(tree.texts.iter().map(|p| (p, false)));
            for (raw_path, is_audited) in all_paths {
                let path = Path::new(raw_path);
                let Some(raw) = path.to_str() else {
                    continue;
                };
                let Some(by_rule) = baseline.entries_for_path(raw) else {
                    continue;
                };
                if shown(path) != raw {
                    continue;
                }
                let Ok(meta) = fs::metadata(path) else {
                    continue;
                };
                let mode = if is_audited {
                    let filename: Option<String> =
                        path.file_name().map(|name| name.to_string_lossy().into());
                    let trimmed = filename.as_deref().map(str::trim).filter(|s| !s.is_empty());
                    AuditMode::from_filename(trimmed).1
                } else {
                    AuditMode::TextOnly
                };
                let Some(id) = file_id(path, &meta) else {
                    continue;
                };
                let has_unread = by_rule
                    .get("check.unread")
                    .is_some_and(|by_ev| by_ev.values().any(|&(b, _)| b > 0));
                let entry = target_baselines
                    .entry((id, mode))
                    .or_insert_with(|| TargetBaseline {
                        remaining_aliases: 0,
                        unread_blocker_aliases: 0,
                        keys: HashMap::new(),
                    });
                entry.remaining_aliases += 1;
                if has_unread {
                    entry.unread_blocker_aliases += 1;
                }
                for (rule_id, by_ev) in by_rule {
                    let target_ev = entry.keys.entry(rule_id.clone()).or_default();
                    for (evidence, &(b_count, w_count)) in by_ev {
                        let slot = target_ev.entry(evidence.clone()).or_default();
                        slot.0 = slot.0.max(b_count);
                        slot.1 = slot.1.max(w_count);
                    }
                }
            }
        }
        for (path, why) in tree.unread {
            let path = Path::new(&path);
            let shown_path = shown(path);
            builder.add_with_shown(path, &shown_path, (unread(why), None), &mut baseline);
        }
        let all_files = tree
            .files
            .into_iter()
            .map(|p| (p, true))
            .chain(tree.texts.into_iter().map(|p| (p, false)));
        for (path, is_audited) in all_files {
            let path = Path::new(&path);
            let shown_path = shown(path);
            let Ok((file, meta)) = open(path) else {
                builder.add_with_shown(
                    path,
                    &shown_path,
                    (unread("not a file that can be read"), None),
                    &mut baseline,
                );
                continue;
            };
            let filename: Option<String> =
                path.file_name().map(|name| name.to_string_lossy().into());
            let trimmed = filename.as_deref().map(str::trim).filter(|s| !s.is_empty());
            let (detected, mode) = if is_audited {
                AuditMode::from_filename(trimmed)
            } else {
                (CiArtifactKind::Generic, AuditMode::TextOnly)
            };
            let path_eligible = path.to_str() == Some(&shown_path);
            let is_baselined_path =
                path_eligible && baseline.entries_for_path(&shown_path).is_some();
            let path_has_unread_baseline =
                is_baselined_path && baseline.has_unread_blocker(&shown_path);
            let key = file_id(path, &meta).map(|id| (id, mode));
            let has_indexed_baseline = key
                .as_ref()
                .is_some_and(|k| target_baselines.contains_key(k));
            let target_has_unread_baseline = key
                .as_ref()
                .and_then(|k| target_baselines.get(k))
                .is_some_and(|tb| tb.unread_blocker_aliases > 0);
            let needs_finding_evidence = is_baselined_path
                || has_indexed_baseline
                || (!is_summary
                    && path_eligible
                    && (builder.remaining_blockers() > 0 || builder.remaining_warnings() > 0));
            let needs_oversized_ev = needs_oversized_evidence(
                is_summary,
                path_eligible,
                builder.remaining_blockers(),
                path_has_unread_baseline || target_has_unread_baseline,
            );
            if let Some(key) = key.as_ref()
                && (!is_baselined_path || has_indexed_baseline)
                && let Some(cached) = cache.get_mut(key)
                && !cached.needs_evidence_upgrade(
                    needs_finding_evidence,
                    needs_oversized_ev,
                    builder.remaining_blockers(),
                    builder.remaining_warnings(),
                )
            {
                builder.apply_cached(path, &shown_path, cached, &mut baseline);
                cached
                    .trim_to_remaining(builder.remaining_blockers(), builder.remaining_warnings());
                if is_baselined_path && let Some(tb) = target_baselines.get_mut(key) {
                    tb.remaining_aliases = tb.remaining_aliases.saturating_sub(1);
                    if path_has_unread_baseline {
                        tb.unread_blocker_aliases = tb.unread_blocker_aliases.saturating_sub(1);
                    }
                    if tb.remaining_aliases == 0 {
                        cached.drop_baseline_state();
                        target_baselines.remove(key);
                    }
                }
                continue;
            }
            let raw = audit_open(
                file,
                &meta,
                filename,
                detected,
                AuditFlags {
                    is_audited,
                    forbid_em_dashes,
                    needs_finding_evidence,
                    needs_oversized_evidence: needs_oversized_ev,
                },
            );
            // If a baselined path's target was not pre-indexed (e.g. non-Unix without FileId or
            // concurrent swap), apply findings directly so no baseline entry is missed.
            if is_baselined_path && !has_indexed_baseline {
                match raw {
                    Ok(found) => {
                        builder.checked_files += 1;
                        for it in found {
                            builder.add_with_shown(path, &shown_path, it, &mut baseline);
                        }
                    }
                    Err((why, evidence)) => {
                        builder.add_with_shown(
                            path,
                            &shown_path,
                            (unread(why), evidence),
                            &mut baseline,
                        );
                    }
                }
                continue;
            }
            let evidence_computed = match &raw {
                Ok(_) => needs_finding_evidence,
                Err(_) => needs_oversized_ev,
            };
            let target_keys = key
                .as_ref()
                .and_then(|k| target_baselines.get(k).map(|tb| &tb.keys));
            let mut outcome = CachedAudit::from_result(
                raw,
                target_keys,
                builder.remaining_blockers(),
                builder.remaining_warnings(),
                evidence_computed,
            );
            builder.apply_cached(path, &shown_path, &outcome, &mut baseline);
            if let Some(key) = key {
                outcome
                    .trim_to_remaining(builder.remaining_blockers(), builder.remaining_warnings());
                if is_baselined_path && let Some(tb) = target_baselines.get_mut(&key) {
                    tb.remaining_aliases = tb.remaining_aliases.saturating_sub(1);
                    if path_has_unread_baseline {
                        tb.unread_blocker_aliases = tb.unread_blocker_aliases.saturating_sub(1);
                    }
                    if tb.remaining_aliases == 0 {
                        outcome.drop_baseline_state();
                        target_baselines.remove(&key);
                    }
                }
                cache.insert(key, outcome);
            }
        }
        builder.finish(tree.left_out)
    }

    fn write_summary(&self, out: &mut impl Write) -> io::Result<()> {
        for Finding { path, finding, .. } in &self.findings {
            let severity = match finding.severity {
                CiFindingSeverity::Blocker => "blocker",
                CiFindingSeverity::Warn => "warning",
            };
            let line = finding
                .line
                .map_or_else(String::new, |line| format!(":{line}"));
            let CiAuditFinding {
                rule_id, message, ..
            } = finding;
            writeln!(out, "{severity}: {path}{line}: {rule_id}: {message}")?;
        }
        if self.omitted_findings > 0 {
            writeln!(out, "and {} more", self.omitted_findings)?;
        }
        if self.known_findings > 0 {
            writeln!(out, "{} more are in the baseline", self.known_findings)?;
        }
        writeln!(
            out,
            "{} files checked, {} blockers, {} warnings, {} folders left out",
            self.checked_files,
            self.blocker_count,
            self.warning_count,
            self.left_out.len() + self.omitted_left_out,
        )
    }
}

/// Whether an oversized (> 512 KiB) file needs its whole-file SHA-256 evidence computed.
const fn needs_oversized_evidence(
    is_summary: bool,
    path_eligible: bool,
    remaining_blockers: usize,
    has_unread_baseline: bool,
) -> bool {
    has_unread_baseline || (!is_summary && path_eligible && remaining_blockers > 0)
}

#[derive(Clone, Copy)]
struct AuditFlags {
    is_audited: bool,
    forbid_em_dashes: bool,
    needs_finding_evidence: bool,
    needs_oversized_evidence: bool,
}

/// What is wrong with an opened file, or why nobody knows.
fn audit_open(
    file: File,
    meta: &fs::Metadata,
    filename: Option<String>,
    detected: CiArtifactKind,
    flags: AuditFlags,
) -> Result<Vec<Found>, (&'static str, Option<String>)> {
    let known_len = meta.is_file().then_some(meta.len());
    audit_reader(file, known_len, filename, detected, flags)
}

fn audit_reader(
    mut reader: impl Read,
    known_len: Option<u64>,
    filename: Option<String>,
    detected: CiArtifactKind,
    flags: AuditFlags,
) -> Result<Vec<Found>, (&'static str, Option<String>)> {
    let most = u64::try_from(MAX_CI_AUDIT_BYTES).map_or(u64::MAX, |most| most + 1);
    let cannot_be_read = |_| ("not a file that can be read", None);
    let mut bytes = Vec::new();
    (&mut reader)
        .take(most)
        .read_to_end(&mut bytes)
        .map_err(cannot_be_read)?;
    if bytes.len() > MAX_CI_AUDIT_BYTES {
        if !flags.needs_oversized_evidence {
            return Err(("a file of more than 512 KiB", None));
        }
        let evidence = hash_oversized_with_limit(&bytes, reader, known_len, MOST_HASHED_BYTES)
            .map_err(cannot_be_read)?;
        return Err(("a file of more than 512 KiB", evidence));
    }
    let content = match String::from_utf8(bytes) {
        Ok(content) => content,
        Err(err) => {
            let evidence = flags
                .needs_oversized_evidence
                .then(|| format!("{:x}", Sha256::digest(err.as_bytes())));
            return Err(("a file that is not in UTF-8", evidence));
        }
    };
    if content.trim().is_empty() {
        // All others may be empty, but this is no JSON then.
        return if flags.is_audited && detected == CiArtifactKind::PackageJson {
            let evidence = flags
                .needs_oversized_evidence
                .then(|| format!("{:x}", Sha256::digest(&content)));
            Err(("an empty package.json", evidence))
        } else {
            Ok(Vec::new())
        };
    }
    let mut findings: Vec<_> = find_em_dashes(flags.forbid_em_dashes, &content).collect();
    if flags.is_audited {
        let report = run_ci_audit(&CiAuditRequest {
            filename,
            kind: None,
            content: content.clone(),
            policy: CiAuditPolicy::default(),
        });
        let report = report.map_err(|_| ("a file that cannot be audited", None))?;
        findings.extend(report.findings);
    }
    if findings.is_empty() || !flags.needs_finding_evidence {
        return Ok(findings
            .into_iter()
            .map(|finding| (finding, None))
            .collect());
    }
    // From the hash of a few lines, a short secret in them could be guessed. For text-only docs
    // where `run_ci_audit` did not run, still mask-check the content before hashing any part.
    let has_secret = findings.iter().any(|it| is_secret_rule(&it.rule_id))
        || (!flags.is_audited && mask_sensitive_text(&content, false).redacted_text != content);
    let needs_parts = !has_secret
        && findings
            .iter()
            .any(|it| it.line.is_some() && !is_whole_file_rule(&it.rule_id));
    let parts = needs_parts.then(|| parts(&content));
    let whole = format!("{:x}", Sha256::digest(content.as_bytes()));
    let with_evidence = findings.into_iter().map(|finding| {
        let part = finding
            .line
            .filter(|_| !has_secret && !is_whole_file_rule(&finding.rule_id))
            .and_then(|line| {
                let parts = parts.as_deref()?;
                let idx = parts.partition_point(|(last, _)| *last < line);
                parts.get(idx).map(|(_, hash)| hash.clone())
            });
        (finding, Some(part.unwrap_or_else(|| whole.clone())))
    });
    Ok(with_evidence.collect())
}

/// Hashes `prefix` followed by `rest` if the total file length is at most `limit` bytes.
///
/// Skips reading immediately when `known_len` from regular-file metadata already exceeds `limit`.
fn hash_oversized_with_limit(
    prefix: &[u8],
    rest: impl Read,
    known_len: Option<u64>,
    limit: u64,
) -> io::Result<Option<String>> {
    let prefix_len = prefix.len() as u64;
    if prefix_len > limit || known_len.is_some_and(|len| len > limit) {
        return Ok(None);
    }
    let remaining = limit - prefix_len;
    let mut hash = Sha256::new_with_prefix(prefix);
    let copied = io::copy(&mut rest.take(remaining.saturating_add(1)), &mut hash)?;
    Ok((copied <= remaining).then(|| format!("{:x}", hash.finalize())))
}

/// The last line of each part of `content`, and a SHA-256 hash of the part's LF-normalized lines.
///
/// A new part begins at any non-empty, non-indented line preceded by a blank line (even if that
/// line occurs inside a multiline literal). Leading and trailing separator blank lines between
/// parts are excluded, while internal blank lines and trailing horizontal whitespace inside a part
/// are preserved.
fn parts(content: &str) -> Vec<(usize, String)> {
    let lines: Vec<&str> = content.lines().collect();
    if lines.is_empty() {
        return vec![(0, format!("{:x}", Sha256::digest(b"")))];
    }
    let mut starts = vec![0usize];
    for idx in 1..lines.len() {
        let prev_empty = lines[idx - 1].trim().is_empty();
        let curr = lines[idx];
        if prev_empty && !curr.trim().is_empty() && !curr.starts_with(char::is_whitespace) {
            starts.push(idx);
        }
    }
    let mut result = Vec::with_capacity(starts.len());
    for (i, &start) in starts.iter().enumerate() {
        let end = starts.get(i + 1).copied().unwrap_or(lines.len());
        let slice = &lines[start..end];
        let first = slice.iter().position(|l| !l.trim().is_empty());
        let last = slice.iter().rposition(|l| !l.trim().is_empty());
        let mut hash = Sha256::new();
        if let (Some(first), Some(last)) = (first, last) {
            for line in &slice[first..=last] {
                hash.update(line.as_bytes());
                hash.update(b"\n");
            }
        }
        result.push((end, format!("{:x}", hash.finalize())));
    }
    result
}

fn unread(why: &str) -> CiAuditFinding {
    CiAuditFinding {
        rule_id: "check.unread".into(),
        severity: CiFindingSeverity::Blocker,
        line: None,
        message: format!("{why}, so it is not audited"),
    }
}

/// `path` without the secrets in it, and on one line.
fn shown(path: &Path) -> String {
    bound_redacted_diagnostic(&path.to_string_lossy(), MOST_SHOWN)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn whatever_a_shell_fills_in_does_not_turn_the_check_off() {
        let parse = |args: &[&str]| {
            let args: Vec<_> = args.iter().map(OsString::from).collect();
            Options::parse(&args)
        };
        let options = |paths: &[&str], fail_on_error, is_summary| Options {
            paths: paths.iter().map(PathBuf::from).collect(),
            baseline: None,
            forbid_em_dashes: false,
            fail_on_error,
            is_summary,
        };
        for (args, expected) in [
            (
                &["a", "--fail-on-error", "b"][..],
                options(&["a", "b"], true, false),
            ),
            (&["--format", "summary", "a"], options(&["a"], false, true)),
            (
                &["--fail-on-error", "--", "--help", "--format", "-"],
                options(&["--help", "--format", "-"], true, false),
            ),
        ] {
            assert_eq!(parse(args), Ok(expected), "{args:?}");
        }
        for args in [
            &["a", "--help"][..],
            &["a", "-h"],
            &["-", "a"],
            &["a", "--fail-on-eror"],
            &["a", "--format"],
            &["a", "--format", "table"],
            &["a", "--baseline"],
            &["a", "--baseline", ""],
            &["a", "--baseline", "--fail-on-error"],
            &["a", "--baseline", "-known.json"],
            &["a", "--baseline", "b", "--baseline", "c"],
            &["--fail-on-error"],
            &["a", ""],
            &["--"],
            &["--", ""],
            &["--", "a", ""],
        ] {
            assert!(parse(args).is_err(), "{args:?}");
        }
        assert_eq!(
            parse(&["a", "--baseline", "./--fail-on-error", "--fail-on-error"]),
            Ok(Options {
                paths: vec![PathBuf::from("a")],
                baseline: Some(PathBuf::from("./--fail-on-error")),
                forbid_em_dashes: false,
                fail_on_error: true,
                is_summary: false,
            })
        );
        assert_eq!(
            parse(&["a", "--forbid-em-dashes"]),
            Ok(Options {
                paths: vec![PathBuf::from("a")],
                baseline: None,
                forbid_em_dashes: true,
                fail_on_error: false,
                is_summary: false,
            })
        );
    }

    #[test]
    fn a_path_is_shown_on_one_line_and_without_secrets() {
        for (path, expected) in [("a/b c.rs", "a/b c.rs"), ("a\nb\u{1b}[1m.rs", "a b [1m.rs")] {
            assert_eq!(shown(Path::new(path)), expected);
        }
        let key = "AKIAIOSFODNN7EXAMPLE";
        for path in [
            format!("a/{key}.rs"),
            format!("{key}/a.rs"),
            format!("a\n{key}.rs"),
        ] {
            assert!(!shown(Path::new(&path)).contains(key), "{path}");
        }
        // A control character can be a part of one.
        let token = "abcdefghijklmnopqrstuvwxyz0123456789";
        for path in [format!("Bearer\t{token}"), format!("Bearer {token}")] {
            assert!(!shown(Path::new(&path)).contains(token), "{path}");
        }
    }

    #[test]
    fn a_part_has_all_of_a_declaration() {
        let first = "theorem a : True := by\n\n  sorry\n";
        let second = "\n/-- b -/\ntheorem b :\n    True := by\n\n\n  sorry";
        let content = format!("{first}{second}\n");
        let of = |content: &str| parts(content);
        let both = of(&content);
        assert_eq!(both.iter().map(|it| it.0).collect::<Vec<_>>(), [4, 10]);
        assert_eq!(both[0].1, of(first)[0].1);
        // Whatever is before or after them, but not whatever is in them.
        let moved = of(&format!(
            "def c := 1\n\n{}\r\n \r\ndef d := 1",
            second.trim()
        ));
        assert_eq!(moved[1].1, both[1].1);
        assert_ne!(of(&second.trim().replace("b :", "c :"))[0].1, both[1].1);
        // Internal blank lines and trailing whitespace inside a declaration must change its digest.
        assert_ne!(
            of("fn a() {\n    let s = \"x\n\n  y\";\n    unsafe {}\n}")[0].1,
            of("fn a() {\n    let s = \"x\n\n\n  y\";\n    unsafe {}\n}")[0].1
        );
        assert_ne!(
            of("fn a() {\n    let s = \"x \n  y\";\n    unsafe {}\n}")[0].1,
            of("fn a() {\n    let s = \"x\n  y\";\n    unsafe {}\n}")[0].1
        );
        assert_eq!(
            of(""),
            of("\n\n")
                .iter()
                .map(|it| (0, it.1.clone()))
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn oversized_hash_respects_total_limit_and_metadata_shortcut() {
        let prefix = b"abcd";
        let rest = b"efghij";
        let full = b"abcdefghij";
        let expected = format!("{:x}", Sha256::digest(full));

        assert_eq!(
            hash_oversized_with_limit(prefix, &rest[..], Some(10), 10).unwrap(),
            Some(expected)
        );
        let over = b"efghijk";
        assert_eq!(
            hash_oversized_with_limit(prefix, &over[..], None, 10).unwrap(),
            None
        );
        struct FailRead;
        impl Read for FailRead {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                panic!("metadata shortcut must not read from stream");
            }
        }
        assert_eq!(
            hash_oversized_with_limit(prefix, FailRead, Some(11), 10).unwrap(),
            None
        );
    }

    #[test]
    fn summary_or_saturated_runs_stop_reading_oversized_files_at_audit_limit() {
        struct BoundedStream {
            read: usize,
            max_allowed: usize,
        }
        impl Read for BoundedStream {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                assert!(
                    self.read < self.max_allowed,
                    "read past audit limit ({} >= {})",
                    self.read,
                    self.max_allowed
                );
                let n = buf.len().min(self.max_allowed - self.read);
                buf[..n].fill(b'a');
                self.read += n;
                Ok(n)
            }
        }
        let mut stream = BoundedStream {
            read: 0,
            max_allowed: MAX_CI_AUDIT_BYTES + 1,
        };
        let err = audit_reader(
            &mut stream,
            Some((MAX_CI_AUDIT_BYTES + 10_000) as u64),
            Some("big.rs".into()),
            CiArtifactKind::RustSource,
            AuditFlags {
                is_audited: true,
                forbid_em_dashes: false,
                needs_finding_evidence: false,
                needs_oversized_evidence: false,
            },
        )
        .unwrap_err();
        assert_eq!(err, ("a file of more than 512 KiB", None));
        assert_eq!(stream.read, MAX_CI_AUDIT_BYTES + 1);

        // An unrelated baseline rule (e.g. a Rust warning, not a `check.unread` blocker) must not
        // force oversized hashing in summary mode or once blocker output slots are full.
        let valid_ev = "b".repeat(64);
        let unrelated_report = format!(
            "{{\"verdict\":\"pass_with_warnings\",\"checked_files\":1,\"blocker_count\":0,\"warning_count\":1,\"findings\":[{{\"path\":\"./big.rs\",\"rule_id\":\"rust.unfinished_macro\",\"severity\":\"warn\",\"line\":1,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}}],\"omitted_findings\":0,\"left_out\":[],\"omitted_left_out\":0}}"
        );
        let unrelated = Baseline::from_reader(
            unrelated_report.as_bytes(),
            Path::new("k.json"),
            MOST_BASELINE,
        )
        .unwrap();
        assert!(!unrelated.has_unread_blocker("./big.rs"));
        let needs_ev = needs_oversized_evidence(
            true,
            true,
            MOST_LISTED,
            unrelated.has_unread_blocker("./big.rs"),
        );
        assert!(!needs_ev);
        assert!(!needs_oversized_evidence(
            false,
            true,
            0,
            unrelated.has_unread_blocker("./big.rs")
        ));
        let mut stream2 = BoundedStream {
            read: 0,
            max_allowed: MAX_CI_AUDIT_BYTES + 1,
        };
        let err = audit_reader(
            &mut stream2,
            Some((MAX_CI_AUDIT_BYTES + 10_000) as u64),
            Some("big.rs".into()),
            CiArtifactKind::RustSource,
            AuditFlags {
                is_audited: true,
                forbid_em_dashes: false,
                needs_finding_evidence: true,
                needs_oversized_evidence: needs_ev,
            },
        )
        .unwrap_err();
        assert_eq!(err, ("a file of more than 512 KiB", None));
        assert_eq!(stream2.read, MAX_CI_AUDIT_BYTES + 1);
    }

    #[test]
    fn baselined_multi_group_selection_keeps_exact_order_within_remaining_slots() {
        let mut builder = ReportBuilder::default();
        // Leave exactly 4 blocker slots open so combined new findings across groups exceed `rem`.
        for i in 0..(MOST_LISTED - 4) {
            builder.blockers.push(Finding {
                path: "./pre.rs".into(),
                finding: CiAuditFinding {
                    rule_id: "rust.unsafe_code".into(),
                    severity: CiFindingSeverity::Blocker,
                    line: Some(i + 1),
                    message: "pre".into(),
                },
                evidence: None,
            });
            builder.blocker_count += 1;
        }
        let mk_group = |ev: &str, lines: &[usize]| -> BaselineGroup {
            BaselineGroup {
                rule_id: "rust.unsafe_code".into(),
                evidence: ev.into(),
                total: lines.len() as u64,
                max_baseline_count: 1,
                samples: lines
                    .iter()
                    .map(|&line| {
                        (
                            line,
                            CiAuditFinding {
                                rule_id: "rust.unsafe_code".into(),
                                severity: CiFindingSeverity::Blocker,
                                line: Some(line),
                                message: format!("line {line}"),
                            },
                        )
                    })
                    .collect(),
            }
        };
        let mut groups: HashMap<String, HashMap<String, BaselineGroup>> = HashMap::new();
        let by_ev = groups.entry("rust.unsafe_code".into()).or_default();
        // Group A: order 1 baselined, new at 4, 8, 12.
        by_ev.insert("a".repeat(64), mk_group(&"a".repeat(64), &[1, 4, 8, 12]));
        // Group B: order 2 baselined, new at 3, 7, 11.
        by_ev.insert("b".repeat(64), mk_group(&"b".repeat(64), &[2, 3, 7, 11]));
        // Unmatched new at 5, 9.
        let unmatched = vec![
            (
                5usize,
                (
                    CiAuditFinding {
                        rule_id: "rust.unsafe_code".into(),
                        severity: CiFindingSeverity::Blocker,
                        line: Some(5),
                        message: "line 5".into(),
                    },
                    Some("c".repeat(64)),
                ),
            ),
            (
                9usize,
                (
                    CiAuditFinding {
                        rule_id: "rust.unsafe_code".into(),
                        severity: CiFindingSeverity::Blocker,
                        line: Some(9),
                        message: "line 9".into(),
                    },
                    Some("c".repeat(64)),
                ),
            ),
        ];
        let a_ev = "a".repeat(64);
        let b_ev = "b".repeat(64);
        let taken: HashMap<(&str, &str), u64> = HashMap::from([
            (("rust.unsafe_code", a_ev.as_str()), 1),
            (("rust.unsafe_code", b_ev.as_str()), 1),
        ]);
        // Combined new findings: 3 (group A) + 3 (group B) + 2 (unmatched) = 8; only 4 slots open.
        builder.apply_baselined_severity(
            "./target.rs",
            CiFindingSeverity::Blocker,
            8,
            &unmatched,
            &groups,
            &taken,
        );
        assert_eq!(builder.blockers.len(), MOST_LISTED);
        assert_eq!(builder.omitted_findings, 4);
        let selected_lines: Vec<Option<usize>> = builder.blockers[MOST_LISTED - 4..]
            .iter()
            .map(|f| f.finding.line)
            .collect();
        assert_eq!(selected_lines, vec![Some(3), Some(4), Some(5), Some(7)]);
    }

    #[test]
    fn baseline_reader_enforces_schema_size_count_and_digest_bounds() {
        let valid_ev = "a".repeat(64);
        let report_with = |verdict: &str,
                           checked_files: usize,
                           blockers: u64,
                           warnings: u64,
                           omitted: u64,
                           findings_json: &str| {
            format!(
                "{{\"verdict\":{verdict},\"checked_files\":{checked_files},\"blocker_count\":{blockers},\"warning_count\":{warnings},\"findings\":[{findings_json}],\"omitted_findings\":{omitted},\"left_out\":[],\"omitted_left_out\":0}}"
            )
        };
        let path = Path::new("known.json");
        let empty_report = report_with("\"pass\"", 1, 0, 0, 0, "");
        let exact = empty_report.len() as u64;
        assert!(Baseline::from_reader(empty_report.as_bytes(), path, exact).is_ok());
        let err = Baseline::from_reader(empty_report.as_bytes(), path, exact - 1).unwrap_err();
        assert!(err.contains("more than 64 MiB"), "{err}");

        // Legacy folder reports without `evidence` or `known_findings` are accepted cleanly.
        let legacy = report_with(
            "\"fail\"",
            1,
            1,
            0,
            0,
            "{\"path\":\"./a.rs\",\"rule_id\":\"rust.unsafe_code\",\"severity\":\"blocker\",\"line\":1,\"message\":\"m\"}",
        );
        let legacy_bl = Baseline::from_reader(legacy.as_bytes(), path, MOST_BASELINE).unwrap();
        assert!(legacy_bl.is_empty());

        let valid_finding = format!(
            "{{\"path\":\"./a.rs\",\"rule_id\":\"rust.unsafe_code\",\"severity\":\"blocker\",\"line\":1,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}}"
        );
        let second_file_finding = valid_finding.replace("./a.rs", "./b.rs");
        let valid_warning = format!(
            "{{\"path\":\"./a.rs\",\"rule_id\":\"rust.unfinished_macro\",\"severity\":\"warn\",\"line\":2,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}}"
        );
        for malformed in [
            format!("[\"fail\",1,1,0,[{valid_finding}],0,[],0]"),
            report_with(
                "\"fail\"",
                1,
                1,
                0,
                0,
                &format!("[\"./a.rs\",\"rust.unsafe_code\",\"blocker\",1,\"m\",\"{valid_ev}\"]"),
            ),
            report_with("\"bogus\"", 1, 1, 0, 0, &valid_finding),
            // Externally-tagged enum objects must be rejected for verdict and severity.
            report_with("{\"fail\":null}", 1, 1, 0, 0, &valid_finding),
            report_with(
                "\"fail\"",
                1,
                1,
                0,
                0,
                &valid_finding.replace("\"blocker\"", "{\"blocker\":null}"),
            ),
            // Zero line number is invalid (findings use 1-based line numbers or null).
            report_with(
                "\"fail\"",
                1,
                1,
                0,
                0,
                &valid_finding.replace("\"line\":1", "\"line\":0"),
            ),
            report_with("\"pass\"", 1, 1, 0, 0, &valid_finding),
            report_with("\"pass\"", 1, 0, 0, 0, &valid_finding),
            report_with("\"fail\"", 1, 1, 0, 1, &valid_finding),
            report_with(
                "\"fail\"",
                1,
                1,
                0,
                0,
                &valid_finding.replace("\"blocker\"", "\"critical\""),
            ),
            report_with("\"fail\"", 1, 1, 0, 0, &valid_finding)
                .replace("\"blocker_count\":1", "\"blocker_count\":\"1\""),
            format!(
                "{{\"verdict\":\"fail\",\"checked_files\":1,\"blocker_count\":1,\"warning_count\":0,\"findings\":[{valid_finding}],\"omitted_findings\":0,\"omitted_left_out\":0}}"
            ),
            report_with(
                "\"fail\"",
                1,
                1,
                0,
                0,
                &format!(
                    "{{\"path\":\"./a.rs\",\"rule_id\":\"rust.unsafe_code\",\"severity\":\"blocker\",\"message\":\"m\",\"evidence\":\"{valid_ev}\"}}"
                ),
            ),
            report_with("\"fail\"", 0, 1, 0, 0, &valid_finding),
            // Producer never emits a report with `checked_files == 0` and `blocker_count == 0`.
            report_with("\"pass\"", 0, 0, 0, 0, ""),
            // Two distinct audited paths cannot exist when `checked_files` is 1.
            report_with(
                "\"fail\"",
                1,
                2,
                0,
                0,
                &format!("{valid_finding},{second_file_finding}"),
            ),
            report_with(
                "\"fail\"",
                1,
                1,
                0,
                0,
                &valid_finding.replace(&valid_ev, "not-a-sha256"),
            ),
            // `known_findings` above `MOST_BASELINE_FINDINGS` is impossible and fails closed.
            format!(
                "{{\"verdict\":\"fail\",\"checked_files\":1,\"blocker_count\":1,\"warning_count\":0,\"findings\":[{valid_finding}],\"omitted_findings\":0,\"known_findings\":20001,\"left_out\":[],\"omitted_left_out\":0}}"
            ),
            // Contradictory evidence-bearing `check.unread` + audited finding on the same path.
            report_with(
                "\"fail\"",
                1,
                2,
                0,
                0,
                &format!(
                    "{{\"path\":\"./a.rs\",\"rule_id\":\"check.unread\",\"severity\":\"blocker\",\"line\":null,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}},{valid_finding}"
                ),
            ),
            // Duplicate evidence-bearing finding on the exact same `(path, rule_id, line)`.
            report_with(
                "\"fail\"",
                1,
                2,
                0,
                0,
                &format!("{valid_finding},{valid_finding}"),
            ),
            // Line-based rule (`rust.unsafe_code`) with `line: null` fails closed.
            report_with(
                "\"fail\"",
                1,
                2,
                0,
                0,
                &format!(
                    "{valid_finding},{}",
                    valid_finding.replace("\"line\":1", "\"line\":null")
                ),
            ),
            // File-level rule (`check.unread`) with a non-null line fails closed.
            report_with(
                "\"fail\"",
                0,
                1,
                0,
                0,
                &format!(
                    "{{\"path\":\"./a.rs\",\"rule_id\":\"check.unread\",\"severity\":\"blocker\",\"line\":1,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}}"
                ),
            ),
            // Unknown/future rule mixing `line: 1` and `line: null` on the same `(path, rule_id)`.
            report_with(
                "\"fail\"",
                1,
                2,
                0,
                0,
                &format!(
                    "{{\"path\":\"./a.rs\",\"rule_id\":\"custom.rule\",\"severity\":\"blocker\",\"line\":1,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}},{{\"path\":\"./a.rs\",\"rule_id\":\"custom.rule\",\"severity\":\"blocker\",\"line\":null,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}}"
                ),
            ),
            // Secret-bearing path with conflicting digests across findings (either order).
            report_with(
                "\"fail\"",
                1,
                2,
                0,
                0,
                &format!(
                    "{{\"path\":\"./a.rs\",\"rule_id\":\"security.secret_in_artifact\",\"severity\":\"blocker\",\"line\":null,\"message\":\"m\",\"evidence\":\"{}\"}},{valid_finding}",
                    "b".repeat(64)
                ),
            ),
            report_with(
                "\"fail\"",
                1,
                2,
                0,
                0,
                &format!(
                    "{valid_finding},{{\"path\":\"./a.rs\",\"rule_id\":\"security.secret_in_artifact\",\"severity\":\"blocker\",\"line\":null,\"message\":\"m\",\"evidence\":\"{}\"}}",
                    "b".repeat(64)
                ),
            ),
            // Whole-file rules on the same path with conflicting digests fail closed.
            report_with(
                "\"fail\"",
                1,
                2,
                0,
                0,
                &format!(
                    "{{\"path\":\"./Cargo.toml\",\"rule_id\":\"license.copyleft_detected\",\"severity\":\"blocker\",\"line\":3,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}},{{\"path\":\"./Cargo.toml\",\"rule_id\":\"security.wolfgang_exploit_or_injection\",\"severity\":\"blocker\",\"line\":null,\"message\":\"m\",\"evidence\":\"{}\"}}",
                    "b".repeat(64)
                ),
            ),
            // Conflicting declaration digests for two rules on the same `(path, line)`.
            report_with(
                "\"fail\"",
                1,
                1,
                1,
                0,
                &format!(
                    "{valid_finding},{}",
                    valid_warning
                        .replace("\"line\":2", "\"line\":1")
                        .replace(&valid_ev, &"b".repeat(64))
                ),
            ),
            // Warning appearing before a blocker violates `Report::finish` ordering.
            report_with(
                "\"fail\"",
                1,
                1,
                1,
                0,
                &format!("{valid_warning},{valid_finding}"),
            ),
            // Duplicate evidence-bearing `check.unread` on the same path.
            report_with(
                "\"fail\"",
                0,
                2,
                0,
                0,
                &format!(
                    "{{\"path\":\"./a.rs\",\"rule_id\":\"check.unread\",\"severity\":\"blocker\",\"line\":null,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}},{{\"path\":\"./a.rs\",\"rule_id\":\"check.unread\",\"severity\":\"blocker\",\"line\":null,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}}"
                ),
            ),
        ] {
            assert!(
                Baseline::from_reader(malformed.as_bytes(), path, MOST_BASELINE).is_err(),
                "expected rejection for {malformed}"
            );
        }

        // Exact maximum report (10,000 blockers + 10,000 warnings on distinct lines) succeeds;
        // 20,001 entries fails closed.
        let mut at_limit = String::from(
            "{\"verdict\":\"fail\",\"checked_files\":1,\"blocker_count\":10000,\"warning_count\":10000,\"findings\":[",
        );
        for i in 0..MOST_LISTED {
            if i > 0 {
                at_limit.push(',');
            }
            at_limit.push_str(&valid_finding.replace("\"line\":1", &format!("\"line\":{}", i + 1)));
        }
        for i in 0..MOST_LISTED {
            at_limit.push(',');
            at_limit.push_str(&valid_warning.replace("\"line\":2", &format!("\"line\":{}", i + 1)));
        }
        let mut over_limit = at_limit.clone();
        at_limit.push_str("],\"omitted_findings\":0,\"left_out\":[],\"omitted_left_out\":0}");
        over_limit.push(',');
        over_limit.push_str(&valid_finding.replace("\"line\":1", "\"line\":10001"));
        over_limit.push_str("],\"omitted_findings\":0,\"left_out\":[],\"omitted_left_out\":0}");
        assert!(Baseline::from_reader(at_limit.as_bytes(), path, MOST_BASELINE).is_ok());
        assert!(Baseline::from_reader(over_limit.as_bytes(), path, MOST_BASELINE).is_err());

        // Raw invalid UTF-8 inside an unknown/ignored field must fail closed.
        let mut bad_utf8 = format!(
            "{{\"verdict\":\"fail\",\"checked_files\":1,\"blocker_count\":1,\"warning_count\":0,\"findings\":[{valid_finding}],\"omitted_findings\":0,\"left_out\":[],\"omitted_left_out\":0,\"extra\":\""
        )
        .into_bytes();
        bad_utf8.push(0xff);
        bad_utf8.extend_from_slice(b"\"}");
        assert!(Baseline::from_reader(&bad_utf8[..], path, MOST_BASELINE).is_err());

        // Listed + omitted `left_out` total cannot exceed `MOST_ENTRIES` or overflow `usize`.
        let mut full_left_out = String::from(
            "{\"verdict\":\"pass\",\"checked_files\":1,\"blocker_count\":0,\"warning_count\":0,\"findings\":[],\"omitted_findings\":0,\"left_out\":[",
        );
        for i in 0..MOST_LISTED {
            if i > 0 {
                full_left_out.push(',');
            }
            full_left_out.push_str("\"a\"");
        }
        let max_omitted = MOST_ENTRIES - MOST_LISTED;
        let ok_left = format!("{full_left_out}],\"omitted_left_out\":{max_omitted}}}");
        let over_left = format!(
            "{full_left_out}],\"omitted_left_out\":{}}}",
            max_omitted + 1
        );
        let overflow_left = format!("{full_left_out}],\"omitted_left_out\":{}}}", usize::MAX);
        assert!(Baseline::from_reader(ok_left.as_bytes(), path, MOST_BASELINE).is_ok());
        assert!(Baseline::from_reader(over_left.as_bytes(), path, MOST_BASELINE).is_err());
        assert!(Baseline::from_reader(overflow_left.as_bytes(), path, MOST_BASELINE).is_err());

        // A zero-checked report carrying a `check.unread` blocker is valid and accepted.
        let unread_zero = report_with(
            "\"fail\"",
            0,
            1,
            0,
            0,
            &format!(
                "{{\"path\":\"./odd.rs\",\"rule_id\":\"check.unread\",\"severity\":\"blocker\",\"line\":null,\"message\":\"m\",\"evidence\":\"{valid_ev}\"}}"
            ),
        );
        assert!(Baseline::from_reader(unread_zero.as_bytes(), path, MOST_BASELINE).is_ok());

        // Legitimate sanitized-path collisions without evidence stay accepted.
        let sanitized_collision = report_with(
            "\"fail\"",
            1,
            2,
            0,
            0,
            "{\"path\":\"./[REDACTED].rs\",\"rule_id\":\"check.unread\",\"severity\":\"blocker\",\"line\":null,\"message\":\"m\"},{\"path\":\"./[REDACTED].rs\",\"rule_id\":\"rust.unsafe_code\",\"severity\":\"blocker\",\"line\":1,\"message\":\"m\"}",
        );
        assert!(Baseline::from_reader(sanitized_collision.as_bytes(), path, MOST_BASELINE).is_ok());

        // `CachedAudit` stays compact because baseline structures are boxed only when needed.
        assert!(std::mem::size_of::<CachedAudit>() <= 96);
    }
}
