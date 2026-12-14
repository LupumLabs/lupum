//! Audit real parent edges, retaining target history and checking source replay.

use super::{LEDGER, Path, Value, Watch, admission, chain_findings, fs, law_level};
use merci::audit::reconcile::{Entry, Relocation, plan_replay};
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;
use std::sync::Arc;

fn query(git: &str, root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let output = Command::new(git)
        .arg("-C")
        .arg(root)
        .env("GIT_OPTIONAL_LOCKS", "0")
        .args(args)
        .output()
        .map_err(|error| format!("git is unavailable for the ancestry walk: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "git {} refuses the ancestry walk: {}",
            args.first().unwrap_or(&""),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(output.stdout)
}

fn text(git: &str, root: &Path, args: &[&str]) -> Result<String, String> {
    String::from_utf8(query(git, root, args)?)
        .map_err(|error| format!("git ancestry metadata is not UTF-8: {error}"))
}

fn ordinary_history(git: &str, root: &Path) -> Result<(), String> {
    if text(git, root, &["rev-parse", "--is-shallow-repository"])?.trim() != "false" {
        return Err("the repository is shallow; the committed ancestry is incomplete".to_owned());
    }
    if !text(git, root, &["replace", "--list"])?.trim().is_empty() {
        return Err("replacement objects conceal the committed ancestry".to_owned());
    }
    let grafts = match std::env::var_os("GIT_GRAFT_FILE") {
        Some(path) => std::path::PathBuf::from(path),
        None => std::path::PathBuf::from(
            text(
                git,
                root,
                &[
                    "rev-parse",
                    "--path-format=absolute",
                    "--git-path",
                    "info/grafts",
                ],
            )?
            .trim(),
        ),
    };
    let grafts = if grafts.is_absolute() {
        grafts
    } else {
        root.join(grafts)
    };
    match fs::symlink_metadata(grafts) {
        Ok(_) => Err("grafts conceal the committed ancestry".to_owned()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(format!("the ancestry graft inspection failed: {error}")),
    }
}

const ARCHIVE: &str = "ledger/archive.pin";
const ARCHIVED_CLAIMS: &str = "proofs/MinervaExtract/claims.json";
const ARCHIVED_CHECKPOINT: &str = "proofs/MinervaExtract/history.pin";

fn verify_archive(root: &Path) -> Result<(), String> {
    let git = "git";
    ordinary_history(git, root)?;
    let head = text(git, root, &["rev-parse", "--verify", "HEAD"])?;
    let head = head.trim();
    let pin = fs::read_to_string(root.join(ARCHIVE)).map_err(|error| error.to_string())?;
    let fields = pin
        .strip_suffix('\n')
        .unwrap_or(&pin)
        .split('\t')
        .collect::<Vec<_>>();
    let [parent, claims_blob, checkpoint_blob] = fields.as_slice() else {
        return Err("archive.pin needs a parent and two original blob IDs".to_owned());
    };
    for oid in [parent, claims_blob, checkpoint_blob] {
        if oid.len() != head.len()
            || !oid
                .bytes()
                .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err("archive.pin contains an invalid Git object ID".to_owned());
        }
    }

    let additions = text(
        git,
        root,
        &[
            "log",
            "--full-history",
            "--no-renames",
            "--diff-filter=A",
            "--format=%H",
            head,
            "--",
            ARCHIVE,
        ],
    )?;
    match additions.lines().collect::<Vec<_>>().as_slice() {
        // A staged cut is checked with HEAD still at its intended parent.
        [] if head == *parent => (),
        [cut] => {
            let parents = text(git, root, &["show", "-s", "--format=%P", cut])?;
            if parents.trim() != *parent {
                return Err("the archive does not name the cut's only parent".to_owned());
            }
            for commit in [*cut, head] {
                if text(git, root, &["show", &format!("{commit}:{ARCHIVE}")])? != pin {
                    return Err("the original archive pointer changed".to_owned());
                }
            }
        }
        _ => return Err("the archive must originate at one cut commit".to_owned()),
    }
    for (file, expected) in [
        (ARCHIVED_CLAIMS, *claims_blob),
        (ARCHIVED_CHECKPOINT, *checkpoint_blob),
    ] {
        let archived = text(
            git,
            root,
            &["rev-parse", "--verify", &format!("{parent}:{file}")],
        )?;
        if archived.trim() != expected {
            return Err(format!("the archived blob identity of {file} changed"));
        }
        match fs::symlink_metadata(root.join(file)) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => (),
            _ => {
                return Err(format!(
                    "the retired ledger path {file} is present or unreadable"
                ));
            }
        }
    }
    Ok(())
}

#[test]
fn ledger_archive_binds_the_original_parent_and_blobs() {
    let root = super::repo("");
    if root.join(".git").exists() {
        verify_archive(&root).unwrap_or_else(|error| panic!("ledger archive: {error}"));
    }
}

#[derive(Clone)]
struct Snapshot {
    blob: Option<String>,
    ledger: Arc<Value>,
}

impl Snapshot {
    fn absent() -> Self {
        Self {
            blob: None,
            ledger: Arc::new(Value::Null),
        }
    }
}

fn snapshot(
    git: &str,
    root: &Path,
    commit: &str,
    parents: &[Snapshot],
) -> Result<Snapshot, String> {
    let tree = text(git, root, &["ls-tree", commit, "--", LEDGER])?;
    if tree.is_empty() {
        return Ok(Snapshot::absent());
    }
    let mut fields = tree.split_whitespace();
    let _mode = fields.next();
    if fields.next() != Some("blob") {
        return Err(format!("committed {LEDGER} at {commit} is not a blob"));
    }
    let blob = fields
        .next()
        .ok_or("Git omitted the ledger blob identity")?;
    if let Some(parent) = parents
        .iter()
        .find(|parent| parent.blob.as_deref() == Some(blob))
    {
        return Ok(parent.clone());
    }
    let ledger = admission::parse(&query(git, root, &["cat-file", "blob", blob])?)
        .map_err(|error| format!("committed ledger at {commit} refuses admission: {error}"))?;
    Ok(Snapshot {
        blob: Some(blob.to_owned()),
        ledger: Arc::new(ledger),
    })
}

fn record(watches: &mut Vec<Watch>, edge: &str, findings: Vec<(String, String)>) {
    for (label, finding) in findings {
        let mut watch = Watch::over(&label);
        watch.incoherent(format!("{edge}: {finding}"));
        watches.push(watch);
    }
}

/// The unsimplified DAG supplies actual parents. The full-history path query
/// only identifies changed single-parent snapshots; every merge is read even
/// when Git's path simplification would omit a treesame merge. Unchanged commits
/// inherit their actual first parent's snapshot. Retire snapshots after their
/// last child, so historical ledger size does not multiply by commit count.
pub(super) fn committed_findings(
    git: &str,
    root: &Path,
    working: &Value,
) -> Result<Vec<Watch>, String> {
    ordinary_history(git, root)?;
    let head = text(git, root, &["rev-parse", "--verify", "HEAD"])?;
    let head = head.trim();
    let graph = text(
        git,
        root,
        &["rev-list", "--parents", "--topo-order", "--reverse", head],
    )?;
    let changed = text(
        git,
        root,
        &[
            "log",
            "--full-history",
            "--no-merges",
            "--format=%H",
            head,
            "--",
            LEDGER,
        ],
    )?;
    let changed = changed.lines().collect::<BTreeSet<_>>();
    let commits = graph
        .lines()
        .map(|line| line.split_whitespace().collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let ancestry = commits
        .iter()
        .map(|commit| (commit[0], commit[1..].to_vec()))
        .collect::<BTreeMap<_, _>>();
    let mut children = BTreeMap::<&str, usize>::new();
    for commit in &commits {
        for parent in &commit[1..] {
            *children.entry(parent).or_default() += 1;
        }
    }
    let mut retained = BTreeMap::<&str, Snapshot>::new();
    let mut watches = Vec::new();
    for commit in commits {
        let id = commit[0];
        let parents = commit[1..]
            .iter()
            .map(|parent| {
                retained
                    .get(parent)
                    .cloned()
                    .ok_or_else(|| format!("committed parent {parent} of {id} is unavailable"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let current = if changed.contains(id) || parents.len() > 1 {
            snapshot(git, root, id, &parents)?
        } else {
            parents.first().cloned().unwrap_or_else(Snapshot::absent)
        };
        if let Some(target) = parents.first()
            && target.blob != current.blob
        {
            record(
                &mut watches,
                &format!("{} -> {id}", commit[1]),
                chain_findings(&target.ledger, &current.ledger),
            );
        }
        for (source_id, source) in commit.iter().skip(2).zip(parents.iter().skip(1)) {
            if source.blob != current.blob {
                record(
                    &mut watches,
                    &format!("{source_id} -> {id} (source)"),
                    source_findings(
                        git,
                        root,
                        &ancestry,
                        source_id,
                        &source.ledger,
                        &current.ledger,
                    ),
                );
            }
        }
        retained.insert(id, current);
        for parent in &commit[1..] {
            let remaining = children.get_mut(parent).expect("counted parent");
            *remaining -= 1;
            if *remaining == 0 {
                retained.remove(parent);
            }
        }
    }
    let newest = retained
        .get(head)
        .ok_or("the committed HEAD snapshot is unavailable")?;
    record(
        &mut watches,
        &format!("{head} -> working"),
        chain_findings(&newest.ledger, working),
    );
    Ok(watches)
}

// Same complete-row encoding and positional contract as reconcile::retained_base.
fn fingerprint(row: &Value) -> String {
    super::sha256_hex(&serde_json::to_vec(row).expect("JSON value serializes"))
}

fn ordered_reviews(ledger: &Value) -> Result<Vec<(&str, &Value)>, String> {
    let claims = ledger["claims"].as_array().ok_or("ledger lacks claims")?;
    let mut ids = BTreeSet::new();
    let mut ordered = Vec::new();
    for claim in claims {
        let id = claim["id"]
            .as_str()
            .filter(|id| !id.is_empty())
            .ok_or("claim lacks id")?;
        if !ids.insert(id) {
            return Err(format!("duplicate claim {id}"));
        }
        let rows = claim["review_history"]
            .as_array()
            .ok_or("claim lacks history")?;
        let mut previous = None;
        for row in rows {
            let sequence = row["review_seq"].as_u64().ok_or("review lacks sequence")?;
            if previous.is_some_and(|p| sequence <= p) {
                return Err(format!("{id}: review sequence does not increase"));
            }
            previous = Some(sequence);
            ordered.push((id, row));
        }
    }
    ordered.sort_by_key(|(_, row)| row["review_seq"].as_u64().expect("checked sequence"));
    if ordered
        .iter()
        .enumerate()
        .any(|(i, (_, row))| row["review_seq"].as_u64() != Some(i as u64))
    {
        return Err("review sequences are not the exact range 0..rows".to_owned());
    }
    Ok(ordered)
}

fn replayed(original: &Value, retained: &Value, source_commit: &str, source_seq: usize) -> bool {
    let (Some(rationale), Some(original_date), Some(now), Some(date)) = (
        original["rationale"].as_str(),
        original["date"].as_str(),
        retained["rationale"].as_str(),
        retained["date"].as_str(),
    ) else {
        return false;
    };
    if !super::is_date(date)
        || date < original_date
        || !now.starts_with(&format!(
            "{rationale} Reconciled from {source_commit} review {source_seq} on {date}. "
        ))
    {
        return false;
    }
    // reconcile() permits precisely these three fields to change on replay.
    let mut restored = retained.clone();
    restored["review_seq"] = original["review_seq"].clone();
    restored["date"] = original["date"].clone();
    restored["rationale"] = original["rationale"].clone();
    restored == *original
}

fn encode(rows: &[(&str, &Value)]) -> Vec<Entry<String>> {
    rows.iter()
        .map(|(id, row)| Entry {
            group: (*id).to_owned(),
            value: fingerprint(row),
        })
        .collect()
}

fn source_retained(
    source_commit: &str,
    source: &Value,
    candidate: &Value,
    mut origin_matches: impl FnMut(&str, usize, &Entry<String>) -> Result<bool, String>,
) -> Result<(), String> {
    let source_rows = ordered_reviews(source)?;
    let target_rows = ordered_reviews(candidate)?;
    for claim in source["claims"].as_array().expect("checked claims") {
        if !candidate["claims"]
            .as_array()
            .expect("checked claims")
            .iter()
            .any(|retained| retained["id"] == claim["id"])
        {
            return Err(format!("source claim {} is gone", claim["id"]));
        }
    }
    let (s, t) = (encode(&source_rows), encode(&target_rows));
    let relocated = s
        .iter()
        .enumerate()
        .filter(|(i, row)| t.get(*i) != Some(*row))
        .map(|(i, _)| i)
        .collect::<BTreeSet<_>>();
    // Index actual annotation boundaries by source sequence. Original rationale
    // prefixes may themselves contain earlier replay annotations; only the exact
    // original prefix and permitted three-field transformation establish a match.
    let mut matches = BTreeMap::<usize, Vec<(usize, &str)>>::new();
    const MARKER: &str = " Reconciled from ";
    for (target_position, (group, retained)) in target_rows.iter().enumerate() {
        let Some(rationale) = retained["rationale"].as_str() else {
            continue;
        };
        for (offset, _) in rationale.match_indices(MARKER) {
            let mut parts = rationale[offset + MARKER.len()..].splitn(4, ' ');
            let (Some(origin), Some("review"), Some(sequence), _) =
                (parts.next(), parts.next(), parts.next(), parts.next())
            else {
                continue;
            };
            let Ok(position) = sequence.parse::<usize>() else {
                continue;
            };
            if !relocated.contains(&position) {
                continue;
            }
            let (id, original) = source_rows[position];
            if group == &id
                && original["rationale"]
                    .as_str()
                    .is_some_and(|text| text.len() == offset)
                && replayed(original, retained, origin, position)
            {
                matches
                    .entry(position)
                    .or_default()
                    .push((target_position, origin));
            }
        }
    }
    let mut mappings = Vec::new();
    for position in relocated {
        let [(target_position, origin)] = matches.get(&position).map_or(&[][..], Vec::as_slice)
        else {
            let id = source_rows[position].0;
            return Err(format!(
                "{id} source review {position} lacks a unique exact replay with provenance from {source_commit}"
            ));
        };
        if !origin_matches(origin, position, &s[position])? {
            return Err(format!(
                "provenance from {origin} does not bind authoritative source review {position} of {source_commit}"
            ));
        }
        mappings.push(Relocation {
            source_position: position,
            target_position: *target_position,
            source_entry: s[position].clone(),
            target_entry: t[*target_position].clone(),
        });
    }
    // Treat the entire source as the retained base: every source event must have
    // an exact literal or explicit relocated representative, in source order.
    plan_replay(&s, &t, &s, &mappings, 1_000_000)
        .map_err(|error| format!("invalid merged source retention: {error}"))?;
    Ok(())
}

fn source_findings(
    git: &str,
    root: &Path,
    ancestry: &BTreeMap<&str, Vec<&str>>,
    source_commit: &str,
    source: &Value,
    candidate: &Value,
) -> Vec<(String, String)> {
    let findings = chain_findings(source, candidate);
    if findings.is_empty() || law_level(source) != 2 || law_level(candidate) != 2 {
        return findings;
    }
    let mut ancestors = None;
    let mut origins = BTreeMap::<String, Vec<Entry<String>>>::new();
    match source_retained(source_commit, source, candidate, |origin, position, row| {
        if origin == source_commit {
            return Ok(true);
        }
        // retained_base accepts exact prior relocations, not a transitive
        // equivalence of rewritten rows. Reconstruct that same relation only
        // from an actual source ancestor and its complete authoritative row.
        let ancestors = ancestors.get_or_insert_with(|| {
            let mut found = BTreeSet::new();
            let mut pending = vec![source_commit];
            while let Some(commit) = pending.pop() {
                if found.insert(commit.to_owned())
                    && let Some(parents) = ancestry.get(commit)
                {
                    pending.extend(parents.iter().copied());
                }
            }
            found
        });
        if !ancestors.contains(origin) {
            return Ok(false);
        }
        if !origins.contains_key(origin) {
            let original = snapshot(git, root, origin, &[])?;
            origins.insert(
                origin.to_owned(),
                encode(&ordered_reviews(&original.ledger)?),
            );
        }
        Ok(origins[origin].get(position) == Some(row))
    }) {
        Ok(()) => Vec::new(),
        Err(error) => vec![("ledger".to_owned(), error)],
    }
}

/// Print-only enrollment of this newly split guard for the existing sentry
/// claims. The ordinary renewal emitter continues to refuse structural edits.
#[test]
#[ignore = "one-time guard enrollment maintenance, run before adopting enrollment"]
fn emit_ancestry_guard_enrollment() {
    const SENTRY: &str = "proofs/native/tests/marcellus.rs";
    const HELPER: &str = "proofs/native/tests/ledger/history.rs";
    const ID: &str = "ledger-history-ancestry-audit";
    const NEEDLE: &str = "pub(super) fn committed_findings(";
    let ledger = super::ledger();
    super::stand(super::audit_ledger(&ledger));
    let claims = super::claims(&ledger);
    assert!(
        claims.iter().all(|(_, claim)| claim["touchpoints"]
            .as_array()
            .unwrap()
            .iter()
            .all(|tp| tp["file"] != HELPER && tp["id"] != ID)),
        "guard is already enrolled or its id is occupied"
    );
    let selected = claims
        .iter()
        .filter(|(_, claim)| {
            claim["touchpoints"]
                .as_array()
                .unwrap()
                .iter()
                .any(|tp| tp["file"] == SENTRY)
        })
        .collect::<Vec<_>>();
    assert_eq!(
        selected.len(),
        16,
        "the existing sentry claim boundary changed"
    );
    let mut watch = Watch::over("ledger");
    let size = super::history_leaves(&ledger, &mut watch)
        .expect("lawful current sequence")
        .len();
    assert_eq!(
        ledger["history_commitment"]["tree_size"].as_u64(),
        Some(size as u64)
    );
    let helper_bytes = fs::read(super::repo(HELPER)).expect("read history guard");
    assert!(String::from_utf8_lossy(&helper_bytes).contains(NEEDLE));
    let enrollment = serde_json::json!({"id": ID, "kind": "rust-test", "file": HELPER, "needle": NEEDLE, "sha256": super::sha256_hex(&helper_bytes)});
    let date = super::utc_date(std::time::SystemTime::now()).expect("current UTC date");
    for (offset, (label, claim)) in selected.iter().enumerate() {
        let sentries = claim["touchpoints"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|tp| tp["file"] == SENTRY)
            .collect::<Vec<_>>();
        assert_eq!(
            sentries.len(),
            1,
            "{label}: unexpected sentry touchpoint shape"
        );
        assert_eq!(sentries[0]["kind"], "rust-test");
        let renewal = super::renewal(&super::repo(""), claim)
            .unwrap_or_else(|error| panic!("{label}: {error}"))
            .expect("the changed sentry must require renewal");
        assert_eq!(
            renewal.drifted.len(),
            1,
            "{label}: unexpected changed-source set"
        );
        assert_eq!(
            renewal.drifted[0].file, SENTRY,
            "{label}: only sentry bytes may drift"
        );
        let mut touchpoints = renewal.touchpoints;
        touchpoints.push(enrollment.clone());
        let seq = u64::try_from(size.checked_add(offset).expect("sequence fits usize"))
            .expect("sequence fits u64");
        let row = super::renewal_row(claim, seq, &date, &touchpoints)
            .unwrap_or_else(|error| panic!("{label}: {error}"));
        println!("claim\t{label}");
        for drift in renewal.drifted {
            println!(
                "touchpoint\t{}\t{}\t{}\t{}",
                drift.id, drift.file, drift.recorded, drift.actual
            );
        }
        println!("enroll\t{}", serde_json::to_string(&enrollment).unwrap());
        println!("row\t{}", serde_json::to_string(&row).unwrap());
    }
    println!(
        "tree_size\t{}",
        size.checked_add(selected.len()).expect("size fits usize")
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    struct Repository {
        root: PathBuf,
        clock: Cell<u64>,
    }

    impl Repository {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let root = std::env::temp_dir().join(format!(
                "minerva-ledger-ancestry-{}-{}-{}",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos(),
                NEXT.fetch_add(1, Ordering::Relaxed),
            ));
            fs::create_dir_all(root.join(LEDGER).parent().unwrap()).unwrap();
            let repo = Self {
                root,
                clock: Cell::new(1_760_000_000),
            };
            repo.git(&["init", "--quiet", "--initial-branch=main"]);
            repo
        }

        fn git(&self, args: &[&str]) -> String {
            let clock = format!("{} +0000", self.clock.get());
            let output = Command::new("git")
                .arg("-C")
                .arg(&self.root)
                .args([
                    "-c",
                    "user.name=Fixture",
                    "-c",
                    "user.email=fixture@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "-c",
                    "core.hooksPath=/dev/null",
                ])
                .env("GIT_AUTHOR_DATE", &clock)
                .env("GIT_COMMITTER_DATE", clock)
                .args(args)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "git {args:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            String::from_utf8(output.stdout).unwrap().trim().to_owned()
        }

        fn commit(&self, ledger: Option<&Value>, parents: &[&str]) -> String {
            match ledger {
                Some(value) => {
                    fs::write(self.root.join(LEDGER), serde_json::to_vec(value).unwrap()).unwrap()
                }
                None => {
                    let _ = fs::remove_file(self.root.join(LEDGER));
                }
            }
            self.git(&["add", "-A"]);
            let tree = self.git(&["write-tree"]);
            let mut args = vec!["commit-tree", &tree, "-m", "fixture"];
            for parent in parents {
                args.extend(["-p", parent]);
            }
            let commit = self.git(&args);
            self.git(&["update-ref", "refs/heads/main", &commit]);
            self.clock.set(self.clock.get() + 60);
            commit
        }

        fn report(&self, working: &Value) -> Vec<String> {
            committed_findings("git", &self.root, working)
                .unwrap()
                .iter()
                .flat_map(|watch| &watch.verdicts)
                .map(ToString::to_string)
                .collect()
        }
    }

    impl Drop for Repository {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    fn base() -> Value {
        serde_json::json!({"schema": 3, "history_law": "append-only-v2", "claims": [{"id": "A", "review_history": [{
            "review_seq": 0, "date": "2026-10-12", "decision": "established", "rationale": "original review",
            "touchpoint_set_sha256": "0".repeat(64), "evidence_reviewed": ["proof"]
        }]}]})
    }

    fn append(prior: &Value, rationale: &str) -> Value {
        let mut next = prior.clone();
        let rows = next["claims"][0]["review_history"].as_array_mut().unwrap();
        rows.push(serde_json::json!({"review_seq": rows.len(), "date": "2026-10-13", "decision": "renewed", "rationale": rationale,
            "touchpoint_set_sha256": "1".repeat(64), "evidence_reviewed": ["proof"]}));
        next
    }

    fn integrate(target: &Value, source: &Value, commit: &str) -> Value {
        integrate_from(target, source, commit, 1)
    }

    fn integrate_from(target: &Value, source: &Value, commit: &str, start: usize) -> Value {
        let mut candidate = target.clone();
        let rows = candidate["claims"][0]["review_history"]
            .as_array_mut()
            .unwrap();
        for original in source["claims"][0]["review_history"]
            .as_array()
            .unwrap()
            .iter()
            .skip(start)
        {
            let mut replay = original.clone();
            replay["review_seq"] = Value::from(rows.len());
            replay["date"] = Value::from("2026-10-14");
            replay["rationale"] = Value::from(format!(
                "{} Reconciled from {commit} review {} on 2026-10-14. Reviewed integration.",
                original["rationale"].as_str().unwrap(),
                original["review_seq"]
            ));
            rows.push(replay);
        }
        candidate
    }

    #[test]
    fn interleaved_nonancestor_commits_are_not_history_transitions() {
        let repo = Repository::new();
        let base = base();
        let initial = repo.commit(Some(&base), &[]);
        let source1 = append(&base, "source first");
        let s1 = repo.commit(Some(&source1), &[&initial]);
        let target1 = append(&base, "target first");
        let t1 = repo.commit(Some(&target1), &[&initial]);
        fs::write(repo.root.join("unrelated.txt"), "no ledger change").unwrap();
        let source_gap = repo.commit(Some(&source1), &[&s1]);
        let source2 = append(&source1, "source second");
        let s2 = repo.commit(Some(&source2), &[&source_gap]);
        let target2 = append(&target1, "target second");
        let t2 = repo.commit(Some(&target2), &[&t1]);
        let candidate = integrate(&target2, &source2, &s2);
        repo.commit(Some(&candidate), &[&t2, &s2]);
        let old_order = repo.git(&["log", "--reverse", "--format=%H", "--", LEDGER]);
        let versions = old_order
            .lines()
            .map(|id| {
                admission::parse(repo.git(&["show", &format!("{id}:{LEDGER}")]).as_bytes()).unwrap()
            })
            .collect::<Vec<_>>();
        assert!(
            versions
                .windows(2)
                .any(|pair| !chain_findings(&pair[0], &pair[1]).is_empty()),
            "fixture must expose flattened-log refusals"
        );
        assert!(
            repo.report(&candidate).is_empty(),
            "{:?}",
            repo.report(&candidate)
        );
    }

    #[test]
    fn source_branch_rewrite_is_refused_even_when_repaired_before_merge() {
        let repo = Repository::new();
        let base = base();
        let initial = repo.commit(Some(&base), &[]);
        let source = append(&base, "source first");
        let s1 = repo.commit(Some(&source), &[&initial]);
        let mut rewritten = source.clone();
        rewritten["claims"][0]["review_history"][0]["rationale"] =
            Value::from("erased original review");
        let bad = repo.commit(Some(&rewritten), &[&s1]);
        let repaired = append(&source, "source second");
        let s2 = repo.commit(Some(&repaired), &[&bad]);
        let target = append(&base, "target review");
        let t1 = repo.commit(Some(&target), &[&initial]);
        let candidate = integrate(&target, &repaired, &s2);
        repo.commit(Some(&candidate), &[&t1, &s2]);
        let report = repo.report(&candidate);
        assert!(
            report
                .iter()
                .any(|finding| finding.contains(&format!("{s1} -> {bad}"))
                    && finding.contains("rewrites")),
            "{report:?}"
        );
    }

    #[test]
    fn merge_retains_target_and_accepts_exact_source_replay() {
        let repo = Repository::new();
        let base = base();
        let initial = repo.commit(Some(&base), &[]);
        let source = append(&base, "source review");
        let source_id = repo.commit(Some(&source), &[&initial]);
        let target = append(&base, "target review");
        let target_id = repo.commit(Some(&target), &[&initial]);
        let candidate = integrate(&target, &source, &source_id);
        repo.commit(Some(&candidate), &[&target_id, &source_id]);
        assert!(repo.report(&candidate).is_empty());
        let mut rewritten = candidate;
        rewritten["claims"][0]["review_history"][1]["rationale"] =
            Value::from("rewritten target review");
        let merge = repo.commit(Some(&rewritten), &[&target_id, &source_id]);
        let report = repo.report(&rewritten);
        assert!(
            report.iter().any(
                |finding| finding.contains(&format!("{target_id} -> {merge}"))
                    && finding.contains("rewrites")
            ),
            "{report:?}"
        );
    }

    #[test]
    fn merge_refuses_missing_or_forged_source_provenance_and_content() {
        let repo = Repository::new();
        let base = base();
        let initial = repo.commit(Some(&base), &[]);
        let source = append(&base, "source review");
        let source_id = repo.commit(Some(&source), &[&initial]);
        let target = append(&base, "target review");
        let target_id = repo.commit(Some(&target), &[&initial]);
        let candidate = integrate(&target, &source, &source_id);
        let mut wrong = Vec::new();
        wrong.push(("missing source review", target.clone()));
        for (reason, field, value) in [
            (
                "missing provenance",
                "rationale",
                Value::from("source review"),
            ),
            (
                "wrong source commit",
                "rationale",
                Value::from(format!(
                    "source review Reconciled from {target_id} review 1 on 2026-10-14. Reviewed integration."
                )),
            ),
            (
                "wrong source sequence",
                "rationale",
                Value::from(format!(
                    "source review Reconciled from {source_id} review 0 on 2026-10-14. Reviewed integration."
                )),
            ),
            (
                "rewritten original rationale",
                "rationale",
                Value::from(format!(
                    "forged review Reconciled from {source_id} review 1 on 2026-10-14. Reviewed integration."
                )),
            ),
            (
                "unbound integration date",
                "date",
                Value::from("2026-10-15"),
            ),
            (
                "backdated source replay",
                "rationale",
                Value::from(format!(
                    "source review Reconciled from {source_id} review 1 on 2026-10-12. Reviewed integration."
                )),
            ),
            (
                "changed source decision",
                "decision",
                Value::from("withdrawn"),
            ),
            (
                "changed source digest",
                "touchpoint_set_sha256",
                Value::from("2".repeat(64)),
            ),
            (
                "changed source evidence",
                "evidence_reviewed",
                serde_json::json!(["other"]),
            ),
        ] {
            let mut forged = candidate.clone();
            forged["claims"][0]["review_history"][2][field] = value;
            if reason == "backdated source replay" {
                forged["claims"][0]["review_history"][2]["date"] = Value::from("2026-10-12");
            }
            wrong.push((reason, forged));
        }
        for (reason, forged) in wrong {
            let merge = repo.commit(Some(&forged), &[&target_id, &source_id]);
            if reason == "missing source review" {
                let old_log = repo.git(&["log", "--format=%H", "--", LEDGER]);
                assert!(
                    !old_log.lines().any(|id| id == merge),
                    "the old path log omits a target-treesame merge"
                );
            }
            assert!(!repo.report(&forged).is_empty(), "{reason} must refuse");
        }
    }

    #[test]
    fn replay_mappings_must_be_unique_and_preserve_source_order() {
        let source = append(&append(&base(), "source first"), "source second");
        let target = append(&base(), "target review");
        let candidate = integrate(&target, &source, "source-commit");
        let check = |candidate: &Value| {
            source_retained("source-commit", &source, candidate, |origin, _, _| {
                Ok(origin == "source-commit")
            })
        };
        assert!(check(&candidate).is_ok());
        let mut duplicate = candidate.clone();
        let rows = duplicate["claims"][0]["review_history"]
            .as_array_mut()
            .unwrap();
        let mut repeated = rows[2].clone();
        repeated["review_seq"] = Value::from(rows.len());
        rows.push(repeated);
        assert!(check(&duplicate).unwrap_err().contains("unique"));
        let mut reordered = candidate;
        let rows = reordered["claims"][0]["review_history"]
            .as_array_mut()
            .unwrap();
        rows.swap(2, 3);
        rows[2]["review_seq"] = Value::from(2);
        rows[3]["review_seq"] = Value::from(3);
        assert!(check(&reordered).is_err());
    }

    #[test]
    fn free_form_replay_rationale_may_repeat_provenance_text() {
        let source = append(&base(), "source review");
        let target = append(&base(), "target review");
        let mut candidate = integrate(&target, &source, "source-commit");
        let rationale = candidate["claims"][0]["review_history"][2]["rationale"]
            .as_str()
            .unwrap();
        candidate["claims"][0]["review_history"][2]["rationale"] = Value::from(format!(
            "{rationale} Reconciled from source-commit review 1 on 2026-10-14. This repeated text is part of the integration explanation."
        ));
        assert!(
            source_retained("source-commit", &source, &candidate, |origin, _, _| Ok(
                origin == "source-commit"
            ))
            .is_ok()
        );
    }

    #[test]
    fn sequential_merge_retains_exact_prior_relocations_from_source_ancestors() {
        let repo = Repository::new();
        let base = base();
        let initial = repo.commit(Some(&base), &[]);
        let source1 = append(&base, "source first");
        let s1 = repo.commit(Some(&source1), &[&initial]);
        let target = append(&base, "target review");
        let t1 = repo.commit(Some(&target), &[&initial]);
        let first = integrate(&target, &source1, &s1);
        let merge1 = repo.commit(Some(&first), &[&t1, &s1]);
        let source2 = append(&source1, "source second");
        let s2 = repo.commit(Some(&source2), &[&s1]);
        let next = integrate_from(&first, &source2, &s2, 2);
        repo.commit(Some(&next), &[&merge1, &s2]);
        assert!(repo.report(&next).is_empty(), "{:?}", repo.report(&next));

        let unrelated = repo.commit(Some(&source1), &[&initial]);
        let mut wrong_branch = next.clone();
        wrong_branch["claims"][0]["review_history"][2]["rationale"] = Value::from(format!(
            "source first Reconciled from {unrelated} review 1 on 2026-10-14. Reviewed integration."
        ));
        // Preserve the first-parent target literally while adding the unrelated
        // annotation, so source provenance rather than target rewriting refuses.
        let mut unrelated_target = first.clone();
        unrelated_target["claims"][0]["review_history"][2]["rationale"] =
            wrong_branch["claims"][0]["review_history"][2]["rationale"].clone();
        let unrelated_target_id = repo.commit(Some(&unrelated_target), &[&t1, &unrelated]);
        repo.commit(Some(&wrong_branch), &[&unrelated_target_id, &s2]);
        assert!(
            repo.report(&wrong_branch)
                .iter()
                .any(|finding| finding.contains("does not bind authoritative source review"))
        );

        let mut rewritten_source = source2.clone();
        rewritten_source["claims"][0]["review_history"][1]["rationale"] =
            Value::from("rewritten source first");
        let rewritten = repo.commit(Some(&rewritten_source), &[&s1]);
        let mut forged = integrate(&first, &rewritten_source, &rewritten);
        forged["claims"][0]["review_history"][3]["rationale"] = Value::from(format!(
            "rewritten source first Reconciled from {s1} review 1 on 2026-10-14. Reviewed integration."
        ));
        repo.commit(Some(&forged), &[&merge1, &rewritten]);
        let report = repo.report(&forged);
        assert!(
            report
                .iter()
                .any(|finding| finding.contains("does not bind authoritative source review")),
            "an actual ancestor cannot attest a different row: {report:?}"
        );
    }

    #[test]
    fn ledger_bootstrap_is_allowed_but_committed_deletion_is_refused() {
        let repo = Repository::new();
        let no_ledger = repo.commit(None, &[]);
        let ledger = base();
        let initial = repo.commit(Some(&ledger), &[&no_ledger]);
        assert!(repo.report(&ledger).is_empty());
        let deletion = repo.commit(None, &[&initial]);
        let report = repo.report(&Value::Null);
        assert!(
            report
                .iter()
                .any(|finding| finding.contains(&deletion) && finding.contains("gone")),
            "{report:?}"
        );
        assert!(
            report.iter().any(|finding| finding.contains("repealed")),
            "{report:?}"
        );
    }

    #[test]
    fn merge_cannot_erase_or_rename_a_source_claim() {
        let repo = Repository::new();
        let base = base();
        let initial = repo.commit(Some(&base), &[]);
        let mut source = base.clone();
        let review = append(&base, "new source claim")["claims"][0]["review_history"][1].clone();
        source["claims"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({"id": "B", "review_history": [review]}));
        let source_id = repo.commit(Some(&source), &[&initial]);
        let target = append(&base, "target review");
        let target_id = repo.commit(Some(&target), &[&initial]);
        repo.commit(Some(&target), &[&target_id, &source_id]);
        assert!(!repo.report(&target).is_empty());
        let mut renamed = target.clone();
        let mut row = source["claims"][1]["review_history"][0].clone();
        row["review_seq"] = Value::from(2);
        row["date"] = Value::from("2026-10-14");
        row["rationale"] = Value::from(format!(
            "new source claim Reconciled from {source_id} review 1 on 2026-10-14. Reviewed integration."
        ));
        renamed["claims"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({"id": "C", "review_history": [row]}));
        repo.commit(Some(&renamed), &[&target_id, &source_id]);
        assert!(!repo.report(&renamed).is_empty());
    }

    #[test]
    fn source_epoch_cannot_be_downgraded_by_a_target_treesame_merge() {
        let repo = Repository::new();
        let minted = base();
        let mut legacy = minted.clone();
        legacy["history_law"] = Value::from("append-only-v1");
        legacy["claims"][0]["review_history"][0]
            .as_object_mut()
            .unwrap()
            .remove("review_seq");
        let initial = repo.commit(Some(&legacy), &[]);
        let source = repo.commit(Some(&minted), &[&initial]);
        repo.commit(Some(&minted), &[&initial, &source]);
        assert!(
            repo.report(&minted).is_empty(),
            "minting on the target adoption edge is lawful"
        );
        repo.commit(Some(&legacy), &[&initial, &source]);
        assert!(
            repo.report(&legacy)
                .iter()
                .any(|finding| finding.contains("downgraded"))
        );
    }

    #[test]
    fn ancestry_refuses_replacement_objects_and_grafts() {
        let repo = Repository::new();
        let base = base();
        let first = repo.commit(Some(&base), &[]);
        let next = append(&base, "next review");
        let second = repo.commit(Some(&next), &[&first]);
        repo.git(&["replace", &second, &first]);
        assert!(
            committed_findings("git", &repo.root, &next)
                .err()
                .unwrap()
                .contains("replacement")
        );
        repo.git(&["replace", "-d", &second]);
        fs::write(repo.root.join(".git/info/grafts"), format!("{second}\n")).unwrap();
        assert!(
            committed_findings("git", &repo.root, &next)
                .err()
                .unwrap()
                .contains("grafts")
        );
    }
}
