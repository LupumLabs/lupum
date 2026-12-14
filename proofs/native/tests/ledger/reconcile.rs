//! Candidate construction and explicit installation. No evidence endorsement.

use super::{CHECKPOINT, LEDGER, Value, Watch, fs, repo};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

mod explanation;
mod intent;
mod planning;
mod session;

const PLACEHOLDER: &str = "RECONCILIATION RATIONALE";

type Result<T> = std::result::Result<T, String>;

fn encoded(value: &Value) -> String {
    serde_json::to_string(value).expect("JSON value serializes")
}

fn fingerprint(value: &Value) -> String {
    super::sha256_hex(encoded(value).as_bytes())
}

fn reviews(claim: &Value) -> &[Value] {
    claim["review_history"]
        .as_array()
        .expect("validated history")
}

fn claim_map(ledger: &Value) -> BTreeMap<&str, &Value> {
    ledger["claims"]
        .as_array()
        .expect("validated claims")
        .iter()
        .map(|claim| (claim["id"].as_str().expect("validated id"), claim))
        .collect()
}

fn leaves(ledger: &Value) -> Result<Vec<super::LeafHash>> {
    let mut watch = Watch::over("reconciliation");
    super::history_leaves(ledger, &mut watch).ok_or_else(|| {
        watch
            .verdicts
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("; ")
    })
}

fn validate(ledger: &Value) -> Result<()> {
    let mut watches = super::audit_ledger(ledger);
    let mut domain = Watch::over("reconciliation");
    super::domain_findings(ledger, "ledger", &mut domain);
    watches.push(domain);
    let errors = watches
        .iter()
        .flat_map(|w| &w.verdicts)
        .map(ToString::to_string)
        .collect::<Vec<_>>();
    if !errors.is_empty() {
        return Err(errors.join("; "));
    }
    for (id, claim) in claim_map(ledger) {
        if reviews(claim).last().map(|r| &r["touchpoint_set_sha256"])
            != Some(&Value::String(super::touchpoint_set_digest(
                claim["touchpoints"].as_array().unwrap(),
            )))
        {
            return Err(format!("{id}: input touchpoints lack a matching review"));
        }
    }
    Ok(())
}

struct ValidatedLedger<'a>(&'a Value);

impl<'a> ValidatedLedger<'a> {
    fn new(value: &'a Value) -> Result<Self> {
        validate(value)?;
        Ok(Self(value))
    }
}

// Minerva identifies derived digests; Marcellus owns structural reconciliation.
fn merge(
    base: Option<&Value>,
    target: Option<&Value>,
    source: Option<&Value>,
    path: &str,
) -> Result<Option<Value>> {
    use merci::audit::reconcile::{Error, JsonLimits, merge_json};
    merge_json(
        base,
        target,
        source,
        JsonLimits {
            depth: 64,
            nodes: 1_000_000,
        },
        &|parts| {
            parts.iter().any(|p| p == "touchpoints") && parts.last().is_some_and(|p| p == "sha256")
        },
    )
    .map_err(|error| match error {
        Error::Conflict(parts) => format!(
            "semantic conflict at {path}/{}; resolve the source/target metadata explicitly",
            parts.join("/")
        ),
        other => format!("{path}: {other}"),
    })
}

fn metadata(claim: &Value) -> Value {
    let mut value = claim.clone();
    value.as_object_mut().unwrap().remove("review_history");
    value
}

fn all_reviews(ledger: &Value) -> BTreeMap<u64, (&str, &Value)> {
    claim_map(ledger)
        .into_iter()
        .flat_map(|(id, c)| {
            reviews(c)
                .iter()
                .map(move |r| (r["review_seq"].as_u64().unwrap(), (id, r)))
        })
        .collect()
}

// Relocated rows must match both source and retained target hashes.
fn retained_base(
    base: &ValidatedLedger<'_>,
    target: &ValidatedLedger<'_>,
    source: &ValidatedLedger<'_>,
    prior: Option<&Value>,
) -> Result<Vec<Value>> {
    use merci::audit::reconcile::{Entry, Relocation, plan_replay};
    let (base, target, source) = (base.0, target.0, source.0);
    if let Some(prior) = prior {
        if prior["schema"] != 1 || prior["source_ledger_sha256"] != fingerprint(base) {
            return Err("prior report does not describe this source base".to_owned());
        }
        let n = prior["candidate_history_commitment"]["tree_size"]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("invalid prior history size")?;
        let current = leaves(target)?;
        if n > current.len()
            || prior["candidate_history_commitment"]["root_hash"]
                != super::hex(titania::tree::tree_head(&current[..n]).root())
        {
            return Err("target does not retain the prior candidate history".to_owned());
        }
    }
    let encoded_rows = |ledger: &Value| {
        all_reviews(ledger)
            .into_values()
            .map(|(group, row)| Entry {
                group: group.to_owned(),
                value: fingerprint(row),
            })
            .collect::<Vec<_>>()
    };
    let (b, t, s) = (
        encoded_rows(base),
        encoded_rows(target),
        encoded_rows(source),
    );
    let mappings = match prior {
        Some(p) => p["replayed_reviews"]
            .as_array()
            .ok_or("prior report lacks replay mappings")?
            .clone(),
        None => Vec::new(),
    };
    let relocations = mappings
        .iter()
        .map(|m| {
            let group = m["claim"]
                .as_str()
                .ok_or("relocation lacks a claim")?
                .to_owned();
            let position = |key| {
                m[key]
                    .as_u64()
                    .and_then(|n| usize::try_from(n).ok())
                    .ok_or("invalid relocation position")
            };
            Ok(Relocation {
                source_position: position("source_seq")?,
                target_position: position("target_seq")?,
                source_entry: Entry {
                    group: group.clone(),
                    value: m["source_row_sha256"]
                        .as_str()
                        .ok_or("missing source row digest")?
                        .to_owned(),
                },
                target_entry: Entry {
                    group,
                    value: m["target_row_sha256"]
                        .as_str()
                        .ok_or("missing target row digest")?
                        .to_owned(),
                },
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let _plan = plan_replay(&b, &t, &s, &relocations, 1_000_000).map_err(|error| {
        format!("{error}; supply the preceding reconciliation report for a sequential replay")
    })?;
    for id in claim_map(base).keys() {
        if !claim_map(target).contains_key(id) {
            return Err(format!("target removed base claim {id}"));
        }
    }
    Ok(mappings)
}

struct Inputs<'a> {
    repository: &'a Path,
    base: &'a Value,
    target: &'a Value,
    source: &'a Value,
    target_pin: &'a str,
    prior: Option<&'a Value>,
    source_commit: &'a str,
    date: &'a str,
    rationale: &'a str,
}

struct Candidate {
    ledger: Value,
    pin: String,
    report: Value,
}

fn reconcile(input: &Inputs<'_>) -> Result<Candidate> {
    let Inputs {
        repository,
        base,
        target,
        source,
        target_pin,
        prior,
        source_commit,
        date,
        rationale,
    } = *input;
    let checked_base = ValidatedLedger::new(base).map_err(|e| format!("base: {e}"))?;
    let checked_target = ValidatedLedger::new(target).map_err(|e| format!("target: {e}"))?;
    let checked_source = ValidatedLedger::new(source).map_err(|e| format!("source: {e}"))?;
    for (name, value) in [("base", base), ("target", target), ("source", source)] {
        for (_, claim) in claim_map(value) {
            if reviews(claim).last().unwrap()["date"].as_str().unwrap() > date {
                return Err(format!("reconciliation date precedes {name} history"));
            }
        }
    }
    if !super::is_date(date) || rationale.trim().is_empty() {
        return Err("a date and nonempty reconciliation rationale are required".to_owned());
    }
    let violations = super::chain_findings(base, source);
    if !violations.is_empty() {
        return Err(format!("source must append to its base: {violations:?}"));
    }
    let mut mappings = retained_base(&checked_base, &checked_target, &checked_source, prior)?;
    let (bm, tm, sm) = (claim_map(base), claim_map(target), claim_map(source));
    let mut merged = Vec::new();
    let mut events = Vec::new();
    let mut semantic_changes = Vec::new();
    let mut ids = target["claims"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["id"].as_str().unwrap())
        .collect::<Vec<_>>();
    ids.extend(source["claims"].as_array().unwrap().iter().filter_map(|c| {
        let id = c["id"].as_str().unwrap();
        (!tm.contains_key(id)).then_some(id)
    }));
    for id in ids {
        let (b, t, s) = (
            bm.get(id).copied(),
            tm.get(id).copied(),
            sm.get(id).copied(),
        );
        if let (Some(b), Some(s)) = (b, s)
            && metadata(b) != metadata(s)
            && reviews(b).len() == reviews(s).len()
        {
            return Err(format!(
                "{id}: source metadata changed without an appended review"
            ));
        }
        if b.is_none() && t.is_some() && s.is_some() {
            return Err(format!(
                "both branches added claim {id}; reconcile its identity explicitly"
            ));
        }
        let (bmeta, tmeta, smeta) = (b.map(metadata), t.map(metadata), s.map(metadata));
        let mut c = merge(bmeta.as_ref(), tmeta.as_ref(), smeta.as_ref(), id)?
            .ok_or_else(|| format!("claim deletion is forbidden: {id}"))?;
        if tmeta.as_ref() != Some(&c) {
            semantic_changes
                .push(serde_json::json!({"claim": id, "target": tmeta, "candidate": c}));
        }
        c["review_history"] =
            t.map_or_else(|| Value::Array(Vec::new()), |c| c["review_history"].clone());
        if let Some(s) = s {
            let n = b.map_or(0, |c| reviews(c).len());
            for row in &reviews(s)[n..] {
                events.push((
                    row["review_seq"].as_u64().unwrap(),
                    merged.len(),
                    row.clone(),
                ));
            }
        }
        merged.push(c);
    }
    let mut seq = target["history_commitment"]["tree_size"].as_u64().unwrap();
    events.sort_by_key(|e| e.0);
    for (original_seq, index, original) in events {
        let c = &mut merged[index];
        let mut row = original.clone();
        row["review_seq"] = Value::from(seq);
        row["date"] = Value::from(date);
        row["rationale"] = Value::from(format!(
            "{} Reconciled from {source_commit} review {original_seq} on {date}. {rationale}",
            original["rationale"].as_str().unwrap()
        ));
        mappings.push(
            serde_json::json!({"claim": c["id"], "source_seq": original_seq, "target_seq": seq,
            "source_row_sha256": fingerprint(&original), "target_row_sha256": fingerprint(&row)}),
        );
        c["review_history"].as_array_mut().unwrap().push(row);
        seq = seq.checked_add(1).ok_or("review sequence exhausted")?;
    }
    let root = fs::canonicalize(repository).map_err(|e| e.to_string())?;
    let mut anchors = Vec::new();
    let mut renewals = Vec::new();
    let mut bytes_by_path = BTreeMap::new();
    for c in &mut merged {
        let id = c["id"].clone();
        for tp in c["touchpoints"].as_array_mut().unwrap().iter_mut() {
            let file = tp["file"].as_str().unwrap().to_owned();
            if !super::is_safe_path(&file) {
                return Err(format!("unsafe touchpoint path: {file}"));
            }
            let path = fs::canonicalize(root.join(&file)).map_err(|e| format!("{file}: {e}"))?;
            if !path.starts_with(&root) {
                return Err(format!(
                    "touchpoint resolves outside the repository: {file}"
                ));
            }
            let bytes = fs::read(&path).map_err(|e| format!("{file}: {e}"))?;
            if !String::from_utf8_lossy(&bytes).contains(tp["needle"].as_str().unwrap()) {
                return Err(format!("{}: anchor {} is missing in {file}", id, tp["id"]));
            }
            let actual = super::sha256_hex(&bytes);
            if tp["sha256"] != actual {
                anchors.push(serde_json::json!({"claim": id, "touchpoint": tp["id"], "file": file, "recorded": tp["sha256"], "actual": actual}));
                tp["sha256"] = Value::from(actual);
            }
            if bytes_by_path
                .insert(file, (path.clone(), bytes.clone()))
                .is_some_and(|previous| previous != (path, bytes))
            {
                return Err("anchor changed while reading; retry with a stable worktree".to_owned());
            }
        }
        let digest = super::touchpoint_set_digest(c["touchpoints"].as_array().unwrap());
        if reviews(c)
            .last()
            .is_none_or(|r| r["touchpoint_set_sha256"] != digest)
        {
            let mut row = super::renewal_row(c, seq, date, c["touchpoints"].as_array().unwrap())?;
            row["rationale"] = Value::from(format!(
                "{rationale} Reconciles the combined source and target touchpoints; artifact identity does not establish evidence adequacy."
            ));
            renewals.push(serde_json::json!({"claim": id, "review_seq": seq, "required_evidence": c["evidence_policy"]["required"]}));
            c["review_history"].as_array_mut().unwrap().push(row);
            seq = seq.checked_add(1).ok_or("review sequence exhausted")?;
        }
    }
    for (file, (path, bytes)) in bytes_by_path {
        if fs::canonicalize(root.join(file)).map_err(|e| e.to_string())? != path
            || fs::read(&path).map_err(|e| e.to_string())? != bytes
        {
            return Err(format!(
                "anchor changed during reconciliation: {}",
                path.display()
            ));
        }
    }
    let mut ledger = (*target).clone();
    ledger["claims"] = Value::Array(merged);
    let rows = leaves(&ledger)?;
    ledger["history_commitment"] = serde_json::json!({"canonicalization": super::CANONICALIZATION,
        "tree_size": rows.len(), "root_hash": super::hex(titania::tree::tree_head(&rows).root())});
    validate(&ledger)?;
    if !super::chain_findings(target, &ledger).is_empty() || !rows.starts_with(&leaves(target)?) {
        return Err("candidate does not preserve the complete target history".to_owned());
    }
    let pin = checkpoint(target, &ledger, target_pin)?;
    let report = serde_json::json!({"schema": 1, "source_commit": source_commit,
        "base_ledger_sha256": fingerprint(base), "target_ledger_sha256": fingerprint(target), "source_ledger_sha256": fingerprint(source),
        "candidate_history_commitment": ledger["history_commitment"], "replayed_reviews": mappings,
        "changed_metadata": semantic_changes, "changed_anchors": anchors, "renewals": renewals,
        "review_required": true, "placeholder_rationale": rationale == PLACEHOLDER,
        "notice": "Candidate only. No evidence was executed or endorsed; no Git state or tracked file was modified."});
    Ok(Candidate {
        ledger,
        pin,
        report,
    })
}

fn checkpoint(target: &Value, candidate: &Value, pin: &str) -> Result<String> {
    let (n, root, proof) = super::parse_checkpoint(pin).ok_or("target checkpoint is malformed")?;
    let target_rows = leaves(target)?;
    if n > target_rows.len() {
        return Err("target checkpoint exceeds its history".to_owned());
    }
    let prefix = titania::tree::tree_head(&target_rows[..n]);
    if super::hex(prefix.root()) != root
        || !super::checkpoint_extends(prefix, titania::tree::tree_head(&target_rows), &proof)
    {
        return Err("target checkpoint or consistency proof is invalid".to_owned());
    }
    let candidate_rows = leaves(candidate)?;
    let proof = if n == 0 || candidate_rows.len() == n {
        None
    } else {
        let size = super::NonZeroU64::new(n as u64).unwrap();
        Some(
            titania::tree::consistency_proof(&candidate_rows, size)
                .map_err(|e| format!("consistency proof: {e:?}"))?,
        )
    };
    let later = titania::tree::tree_head(&candidate_rows);
    if super::HeadExtension::try_new(prefix, later, proof.as_ref()).is_err() {
        return Err("candidate consistency proof failed verification".to_owned());
    }
    let mut out = pin
        .lines()
        .filter(|line| !line.starts_with("proof\t"))
        .collect::<Vec<_>>()
        .join("\n");
    out.push('\n');
    for node in proof.iter().flat_map(super::ConsistencyProof::nodes) {
        out.push_str(&format!("proof\t{}\n", super::hex(*node)));
    }
    Ok(out)
}

// A lossless layout index over validated JSON.
// Unchanged values retain their exact bytes, including mixed historic formatting.
struct Layout {
    start: usize,
    end: usize,
    children: Vec<(String, Self)>,
}

impl Layout {
    fn read(bytes: &[u8], cursor: &mut usize) -> Self {
        fn space(bytes: &[u8], i: &mut usize) {
            while bytes.get(*i).is_some_and(u8::is_ascii_whitespace) {
                *i += 1;
            }
        }
        fn string(bytes: &[u8], i: &mut usize) {
            *i += 1;
            while bytes[*i] != b'"' {
                if bytes[*i] == b'\\' {
                    *i += 1;
                }
                *i += 1;
            }
            *i += 1;
        }
        space(bytes, cursor);
        let start = *cursor;
        let mut children = Vec::new();
        match bytes[*cursor] {
            b'{' | b'[' => {
                let object = bytes[*cursor] == b'{';
                let close = if object { b'}' } else { b']' };
                *cursor += 1;
                loop {
                    space(bytes, cursor);
                    if bytes[*cursor] == close {
                        *cursor += 1;
                        break;
                    }
                    let key = if object {
                        let key_start = *cursor;
                        string(bytes, cursor);
                        let key: String =
                            serde_json::from_slice(&bytes[key_start..*cursor]).unwrap();
                        space(bytes, cursor);
                        *cursor += 1; // colon
                        key
                    } else {
                        children.len().to_string()
                    };
                    children.push((key, Self::read(bytes, cursor)));
                    space(bytes, cursor);
                    if bytes[*cursor] == b',' {
                        *cursor += 1;
                    }
                }
            }
            b'"' => string(bytes, cursor),
            _ => {
                while bytes
                    .get(*cursor)
                    .is_some_and(|b| !b.is_ascii_whitespace() && !b",]}".contains(b))
                {
                    *cursor += 1;
                }
            }
        }
        Self {
            start,
            end: *cursor,
            children,
        }
    }

    fn render(&self, raw: &str, before: &Value, after: &Value) -> String {
        if before == after {
            return raw[self.start..self.end].to_owned();
        }
        let mut replacements = Vec::new();
        match (before, after) {
            (Value::Object(b), Value::Object(a)) if b.keys().eq(a.keys()) => {
                for (key, child) in &self.children {
                    replacements.push((
                        child.start,
                        child.end,
                        child.render(raw, &b[key], &a[key]),
                    ));
                }
            }
            (Value::Array(b), Value::Array(a)) if a.len() >= b.len() => {
                for (index, (_, child)) in self.children.iter().enumerate() {
                    replacements.push((
                        child.start,
                        child.end,
                        child.render(raw, &b[index], &a[index]),
                    ));
                }
                if a.len() > b.len() {
                    let at = self
                        .children
                        .last()
                        .map_or(self.start + 1, |(_, child)| child.end);
                    let mut extra = String::new();
                    for (index, value) in a[b.len()..].iter().enumerate() {
                        if !b.is_empty() || index > 0 {
                            extra.push(',');
                        }
                        extra.push_str("\n        ");
                        extra.push_str(&encoded(value));
                    }
                    replacements.push((at, at, extra));
                }
            }
            _ => return encoded(after),
        }
        let mut rendered = String::new();
        let mut cursor = self.start;
        for (start, end, replacement) in replacements {
            rendered.push_str(&raw[cursor..start]);
            rendered.push_str(&replacement);
            cursor = end;
        }
        rendered.push_str(&raw[cursor..self.end]);
        rendered
    }
}

fn render(raw: &str, value: &Value) -> Result<String> {
    let before = super::admission::parse(raw.as_bytes()).map_err(|e| e.to_string())?;
    let layout = Layout::read(raw.as_bytes(), &mut 0);
    let text = format!(
        "{}{}{}",
        &raw[..layout.start],
        layout.render(raw, &before, value),
        &raw[layout.end..]
    );
    if super::admission::parse(text.as_bytes()).map_err(|e| e.to_string())? != *value {
        return Err("lossless renderer changed the candidate".to_owned());
    }
    Ok(text)
}

fn git(root: &Path, args: &[&str]) -> Result<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .env("GIT_OPTIONAL_LOCKS", "0")
        .args(["-c", "diff.autoRefreshIndex=false"])
        .args(args)
        .output()
        .map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "git {}: {}",
            args.first().unwrap_or(&""),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    String::from_utf8(output.stdout).map_err(|e| e.to_string())
}

fn revision(root: &Path, name: &str) -> Result<String> {
    git(
        root,
        &[
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{name}^{{commit}}"),
        ],
    )
    .map(|s| s.trim().to_owned())
}

fn snapshot(root: &Path, commit: &str, path: &str) -> Result<String> {
    git(root, &["show", &format!("{commit}:{path}")])
}

fn write_bundle(output: &Path, files: &[(&str, String)]) -> Result<()> {
    // Fresh directory only: neither existing candidates nor a repository file
    // can be overwritten. Failure removes only files from this invocation.
    fs::create_dir(output)
        .map_err(|e| format!("create new output directory {}: {e}", output.display()))?;
    let mut created = Vec::new();
    for (name, text) in files {
        let path = output.join(name);
        let result = (|| -> std::io::Result<()> {
            use std::io::Write as _;
            let mut file = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path)?;
            created.push(path);
            file.write_all(text.as_bytes())?;
            file.sync_all()
        })();
        if let Err(error) = result {
            for path in &created {
                let _ = fs::remove_file(path);
            }
            let _ = fs::remove_dir(output);
            return Err(error.to_string());
        }
    }
    Ok(())
}

fn run() -> Result<()> {
    let required = |name| {
        std::env::var(name).map_err(|_| format!("set {name}; see reconcile-ledger.sh --help"))
    };
    if let Some(path) = std::env::var_os("MINERVA_RECONCILE_EXPLAIN") {
        for option in [
            "BASE",
            "SOURCE",
            "TARGET",
            "PRIOR",
            "OUT",
            "SESSION",
            "RATIONALE",
            "ADOPT",
            "STAGE",
        ] {
            if std::env::var_os(format!("MINERVA_RECONCILE_{option}")).is_some() {
                return Err(format!("--explain cannot be combined with {option}"));
            }
        }
        let account = session::explain(Path::new(&path))?;
        if let Some(output) = std::env::var_os("MINERVA_RECONCILE_EXPLAIN_OUTPUT") {
            use std::io::Write as _;
            // The shell owns this fresh scratch path and publishes only after success.
            let mut file = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(output)
                .map_err(|error| format!("create private explanation output: {error}"))?;
            file.write_all(account.as_bytes())
                .map_err(|error| format!("write private explanation output: {error}"))?;
        } else {
            print!("{account}");
        }
        return Ok(());
    }
    let root = repo("");
    if let Some(path) = std::env::var_os("MINERVA_RECONCILE_STAGE") {
        for option in [
            "BASE",
            "SOURCE",
            "TARGET",
            "PRIOR",
            "OUT",
            "SESSION",
            "RATIONALE",
            "ADOPT",
        ] {
            if std::env::var_os(format!("MINERVA_RECONCILE_{option}")).is_some() {
                return Err(format!("--stage cannot be combined with {option}"));
            }
        }
        let tree = session::staging::stage(&root, Path::new(&path))?;
        println!(
            "Candidate staged as tree {tree}. The ledger sentry passed. Evidence review remains the caller's responsibility; Git has not continued."
        );
        return Ok(());
    }
    if let Some(path) = std::env::var_os("MINERVA_RECONCILE_ADOPT") {
        for option in [
            "BASE",
            "SOURCE",
            "TARGET",
            "PRIOR",
            "OUT",
            "SESSION",
            "RATIONALE",
        ] {
            if std::env::var_os(format!("MINERVA_RECONCILE_{option}")).is_some() {
                return Err(format!("--adopt cannot be combined with {option}"));
            }
        }
        session::adopt(&root, Path::new(&path))?;
        println!(
            "Candidate installed. Run the ledger sentry before staging or continuing Git. Evidence review remains the caller's responsibility."
        );
        return Ok(());
    }
    let rationale =
        std::env::var("MINERVA_RECONCILE_RATIONALE").unwrap_or_else(|_| PLACEHOLDER.to_owned());
    if let Some(path) = std::env::var_os("MINERVA_RECONCILE_SESSION") {
        for option in ["BASE", "SOURCE", "TARGET", "PRIOR", "OUT"] {
            if std::env::var_os(format!("MINERVA_RECONCILE_{option}")).is_some() {
                return Err(format!("--session cannot be combined with {option}"));
            }
        }
        let output = session::prepare(&root, Path::new(&path), &rationale)?;
        print_candidate(&output, &rationale);
        return Ok(());
    }
    let optional_revision = |name| match std::env::var(name) {
        Ok(value) => Ok(Some(value)),
        Err(std::env::VarError::NotPresent) => Ok(None),
        Err(std::env::VarError::NotUnicode(_)) => Err(format!(
            "invalid {name}: supplied revision is not Unicode; refusing to infer an alternative"
        )),
    };
    let base = optional_revision("MINERVA_RECONCILE_BASE")?;
    let target =
        optional_revision("MINERVA_RECONCILE_TARGET")?.unwrap_or_else(|| "HEAD".to_owned());
    let selection = intent::Selection::capture(
        &root,
        base.as_deref(),
        &required("MINERVA_RECONCILE_SOURCE")?,
        &target,
    )
    .map_err(|error| error.to_string())?;
    let output = std::path::PathBuf::from(required("MINERVA_RECONCILE_OUT")?);
    external_directory(&root, &output)?;
    let prior = std::env::var_os("MINERVA_RECONCILE_PRIOR")
        .map(|path| {
            fs::read_to_string(path)
                .map_err(|e| e.to_string())
                .and_then(|s| super::admission::parse(s.as_bytes()).map_err(|e| e.to_string()))
        })
        .transpose()?;
    let mut files = prepare_bundle(
        &root,
        selection.base(),
        selection.source(),
        selection.target(),
        prior.as_ref(),
        &rationale,
    )?;
    let plan = planning::augment(&mut files, &selection).map_err(|error| error.to_string())?;
    selection
        .recheck(&root)
        .map_err(|error| error.to_string())?;
    write_bundle(&output, &files)?;
    print!("{}", planning::summary(&plan));
    print_candidate(&output, &rationale);
    Ok(())
}

fn external_directory(root: &Path, output: &Path) -> Result<()> {
    if !output.is_absolute() || output.file_name().is_none() {
        return Err("output directory must be an absolute named path".to_owned());
    }
    let parent = fs::canonicalize(output.parent().ok_or("output has no parent directory")?)
        .map_err(|e| e.to_string())?;
    let git_dir = git(
        root,
        &["rev-parse", "--path-format=absolute", "--git-common-dir"],
    )?;
    let worktree = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let common = fs::canonicalize(git_dir.trim()).map_err(|e| e.to_string())?;
    let existing = output
        .try_exists()
        .map_err(|e| e.to_string())?
        .then(|| fs::canonicalize(output).map_err(|e| e.to_string()))
        .transpose()?;
    if parent.starts_with(&worktree)
        || parent.starts_with(&common)
        || existing.is_some_and(|p| p.starts_with(&worktree) || p.starts_with(&common))
    {
        return Err("output must be outside the worktree and its shared Git directory".to_owned());
    }
    Ok(())
}

fn prepare_bundle(
    root: &Path,
    base: &str,
    source: &str,
    target: &str,
    prior: Option<&Value>,
    rationale: &str,
) -> Result<Vec<(&'static str, String)>> {
    let date = super::utc_date(std::time::SystemTime::now())?;
    prepare_bundle_at(root, base, source, target, prior, rationale, &date)
}

fn prepare_bundle_at(
    root: &Path,
    base: &str,
    source: &str,
    target: &str,
    prior: Option<&Value>,
    rationale: &str,
    date: &str,
) -> Result<Vec<(&'static str, String)>> {
    if target != revision(root, "HEAD")? {
        return Err(
            "target must be HEAD of the worktree whose merged anchors are being read".to_owned(),
        );
    }
    for path in git(root, &["diff", "--name-only", "--diff-filter=U"])?.lines() {
        if path != LEDGER && path != CHECKPOINT {
            return Err(format!("resolve the non-ledger conflict first: {path}"));
        }
    }
    let (braw, traw, sraw) = (
        snapshot(root, base, LEDGER)?,
        snapshot(root, target, LEDGER)?,
        snapshot(root, source, LEDGER)?,
    );
    let parse = |s: &str| super::admission::parse(s.as_bytes()).map_err(|e| e.to_string());
    let (b, t, s) = (parse(&braw)?, parse(&traw)?, parse(&sraw)?);
    let pin = snapshot(root, target, CHECKPOINT)?;
    let mut candidate = reconcile(&Inputs {
        repository: root,
        base: &b,
        target: &t,
        source: &s,
        target_pin: &pin,
        prior,
        source_commit: source,
        date,
        rationale,
    })?;
    candidate.report["base_commit"] = Value::from(base);
    candidate.report["target_commit"] = Value::from(target);
    if revision(root, "HEAD")? != target {
        return Err("HEAD moved during reconciliation; retry".to_owned());
    }
    Ok(vec![
        ("claims.json", render(&traw, &candidate.ledger)?),
        ("history.pin", candidate.pin),
        (
            "report.json",
            serde_json::to_string_pretty(&candidate.report).unwrap() + "\n",
        ),
        ("base-claims.json", braw),
        ("target-claims.json", traw),
        ("source-claims.json", sraw),
        ("target-history.pin", pin),
    ])
}

fn print_candidate(output: &Path, rationale: &str) {
    println!(
        "Candidate written to {}. Review report.json and the evidence before adoption.",
        output.display()
    );
    if rationale == PLACEHOLDER {
        println!(
            "Draft rationale only. Regenerate with --rationale before adoption; keep report.json for the next replay."
        );
    }
}

#[test]
#[ignore = "branch reconciliation maintenance tool, run on demand"]
fn emit_candidate() {
    run().unwrap_or_else(|error| panic!("reconciliation refused: {error}"));
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    mod explanation;
    mod sessions;

    pub(super) struct Fixture {
        pub(super) root: PathBuf,
        pub(super) base: Value,
        pub(super) pin: String,
    }
    impl Fixture {
        pub(super) fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let root = std::env::temp_dir().join(format!(
                "minerva-reconcile-{}-{}-{}",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&root).unwrap();
            let mut c = super::super::fixture_claim();
            c["id"] = Value::from("FIXTURE");
            for (i, tp) in c["touchpoints"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .enumerate()
            {
                let path = format!("anchor-{i}.txt");
                fs::write(root.join(&path), "anchor base").unwrap();
                tp["file"] = Value::from(path);
                tp["needle"] = Value::from("anchor");
                tp["sha256"] = Value::from(super::super::sha256_hex(b"anchor base"));
            }
            c["review_history"] = serde_json::json!([{
                "review_seq": 0, "date": "2026-09-10", "decision": "established", "rationale": "fixture original review",
                "evidence_reviewed": c["evidence_policy"]["required"],
                "touchpoint_set_sha256": super::super::touchpoint_set_digest(c["touchpoints"].as_array().unwrap())
            }]);
            let mut base =
                serde_json::json!({"schema": 3, "history_law": "append-only-v2", "claims": [c]});
            commit(&mut base);
            validate(&base).unwrap();
            let pin = format!(
                "# retained checkpoint\n1\t{}\n",
                base["history_commitment"]["root_hash"].as_str().unwrap()
            );
            Self { root, base, pin }
        }
        pub(super) fn candidate(
            &self,
            base: &Value,
            target: &Value,
            source: &Value,
            prior: Option<&Value>,
        ) -> Result<Candidate> {
            let pin = checkpoint(&self.base, target, &self.pin)?;
            reconcile(&Inputs {
                repository: &self.root,
                base,
                target,
                source,
                target_pin: &pin,
                prior,
                source_commit: "0123456789abcdef0123456789abcdef01234567",
                date: "2026-09-12",
                rationale: PLACEHOLDER,
            })
        }
        pub(super) fn changed(&self, anchor: usize, bytes: &str, date: &str) -> Value {
            let mut ledger = self.base.clone();
            let tp = &mut ledger["claims"][0]["touchpoints"][anchor];
            fs::write(self.root.join(tp["file"].as_str().unwrap()), bytes).unwrap();
            tp["sha256"] = Value::from(super::super::sha256_hex(bytes.as_bytes()));
            append(&mut ledger, 0, date);
            ledger
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }
    fn commit(ledger: &mut Value) {
        let rows = leaves(ledger).unwrap();
        ledger["history_commitment"] = serde_json::json!({"canonicalization": super::super::CANONICALIZATION,
            "tree_size": rows.len(), "root_hash": super::super::hex(titania::tree::tree_head(&rows).root())});
    }
    pub(super) fn append(ledger: &mut Value, claim: usize, date: &str) {
        let seq = leaves(ledger).unwrap().len();
        let c = &mut ledger["claims"][claim];
        let row = serde_json::json!({"review_seq": seq, "date": date, "decision": "renewed", "rationale": "reviewed fixture change",
            "evidence_reviewed": c["evidence_policy"]["required"],
            "touchpoint_set_sha256": super::super::touchpoint_set_digest(c["touchpoints"].as_array().unwrap())});
        c["review_history"].as_array_mut().unwrap().push(row);
        commit(ledger);
    }

    #[test]
    fn combines_disjoint_anchors_without_rewriting_target_history() {
        let f = Fixture::new();
        let target = f.changed(0, "anchor target", "2026-09-11");
        let source = f.changed(1, "anchor source", "2026-09-10");
        let before = (f.base.clone(), target.clone(), source.clone());
        let c = f.candidate(&f.base, &target, &source, None).unwrap();
        assert_eq!(
            (&f.base, &target, &source),
            (&before.0, &before.1, &before.2)
        );
        assert_eq!(
            &reviews(&c.ledger["claims"][0])[..2],
            reviews(&target["claims"][0])
        );
        assert_eq!(
            c.ledger["claims"][0]["touchpoints"][0],
            target["claims"][0]["touchpoints"][0]
        );
        assert_eq!(
            c.ledger["claims"][0]["touchpoints"][1],
            source["claims"][0]["touchpoints"][1]
        );
        assert_eq!(c.ledger["history_commitment"]["tree_size"], 4);
        assert_eq!(c.report["replayed_reviews"][0]["source_seq"], 1);
        assert_eq!(c.report["replayed_reviews"][0]["target_seq"], 2);
        assert_eq!(c.report["renewals"].as_array().unwrap().len(), 1);
        assert_eq!(
            c.ledger["claims"][0]["review_history"][2]["date"],
            "2026-09-12"
        );
        assert!(c.pin.starts_with("# retained checkpoint\n1\t"));
        checkpoint(&c.ledger, &c.ledger, &c.pin).unwrap();
    }

    #[test]
    fn receipt_allows_the_next_commit_or_stash_and_rejects_wrong_mappings() {
        let f = Fixture::new();
        let target = f.changed(0, "anchor target", "2026-09-11");
        let source = f.changed(1, "anchor source", "2026-09-10");
        let first = f.candidate(&f.base, &target, &source, None).unwrap();
        let mut next = source.clone();
        next["claims"][0]["scope"]["operations"]
            .as_array_mut()
            .unwrap()
            .push(Value::from("another operation"));
        append(&mut next, 0, "2026-09-11");
        assert!(
            f.candidate(&source, &first.ledger, &next, None)
                .err()
                .unwrap()
                .contains("preceding reconciliation report")
        );
        let second = f
            .candidate(&source, &first.ledger, &next, Some(&first.report))
            .unwrap();
        assert!(
            leaves(&second.ledger)
                .unwrap()
                .starts_with(&leaves(&first.ledger).unwrap())
        );
        assert_eq!(
            second.report["replayed_reviews"].as_array().unwrap().len(),
            2
        );
        let mut broken = first.report.clone();
        broken["replayed_reviews"][0]["target_seq"] = Value::from(0);
        assert!(
            f.candidate(&source, &first.ledger, &next, Some(&broken))
                .is_err()
        );
        broken = first.report.clone();
        broken["source_ledger_sha256"] = Value::from("unrelated base");
        assert!(
            f.candidate(&source, &first.ledger, &next, Some(&broken))
                .is_err()
        );
        let mut rewritten = first.ledger.clone();
        rewritten["claims"][0]["review_history"][1]["rationale"] = Value::from("rewritten target");
        commit(&mut rewritten);
        assert!(
            f.candidate(&source, &rewritten, &next, Some(&first.report))
                .is_err()
        );
    }

    #[test]
    fn refuses_rewritten_source_history_and_input_digest_corruption() {
        let f = Fixture::new();
        let mut source = f.base.clone();
        source["claims"][0]["review_history"][0]["rationale"] = Value::from("rewritten source");
        commit(&mut source);
        assert!(
            f.candidate(&f.base, &f.base, &source, None)
                .err()
                .unwrap()
                .contains("source must append")
        );
        source = f.base.clone();
        source["claims"][0]["touchpoints"][0]["sha256"] = Value::from("a".repeat(64));
        assert!(
            f.candidate(&f.base, &f.base, &source, None)
                .err()
                .unwrap()
                .contains("matching review")
        );
        source = f.base.clone();
        source["history_commitment"]["root_hash"] = Value::from("a".repeat(64));
        assert!(f.candidate(&f.base, &f.base, &source, None).is_err());
    }

    #[test]
    fn refuses_competing_semantics_with_the_claim_and_field() {
        let f = Fixture::new();
        let mut target = f.base.clone();
        target["claims"][0]["contract"]["declaration"] = Value::from("target declaration");
        append(&mut target, 0, "2026-09-11");
        let mut source = f.base.clone();
        source["claims"][0]["contract"]["declaration"] = Value::from("source declaration");
        append(&mut source, 0, "2026-09-11");
        assert!(
            f.candidate(&f.base, &target, &source, None)
                .err()
                .unwrap()
                .contains("FIXTURE/contract/declaration")
        );
        let b = serde_json::json!(["first"]);
        let t = serde_json::json!(["first", "target"]);
        let s = serde_json::json!(["first", "source"]);
        assert!(merge(Some(&b), Some(&t), Some(&s), "scope/operations").is_err());
    }

    #[test]
    fn refuses_unreviewed_semantic_changes_even_when_hashes_are_unchanged() {
        let f = Fixture::new();
        let mut source = f.base.clone();
        source["claims"][0]["contract"]["declaration"] = Value::from("unreviewed declaration");
        assert!(
            f.candidate(&f.base, &f.base, &source, None)
                .err()
                .unwrap()
                .contains("without an appended review")
        );
    }

    #[test]
    fn keyed_arrays_merge_additions_and_refuse_delete_edit_conflicts() {
        let b = serde_json::json!([{"id":"a","value":1}]);
        let t = serde_json::json!([{"id":"a","value":2},{"id":"b","value":3}]);
        let s = serde_json::json!([{"id":"a","value":1},{"id":"c","value":4}]);
        let expected =
            serde_json::json!([{"id":"a","value":2},{"id":"b","value":3},{"id":"c","value":4}]);
        assert_eq!(
            merge(Some(&b), Some(&t), Some(&s), "clauses").unwrap(),
            Some(expected)
        );
        assert!(merge(Some(&b), Some(&t), Some(&serde_json::json!([])), "clauses").is_err());
    }

    #[test]
    fn adds_claims_and_rejects_colliding_claim_identity() {
        let f = Fixture::new();
        let mut source = f.base.clone();
        let mut new = source["claims"][0].clone();
        new["id"] = Value::from("NEW");
        new["review_history"][0]["review_seq"] = Value::from(1);
        source["claims"].as_array_mut().unwrap().push(new);
        commit(&mut source);
        let c = f.candidate(&f.base, &f.base, &source, None).unwrap();
        assert_eq!(c.ledger["claims"].as_array().unwrap().len(), 2);
        assert_eq!(c.ledger["claims"][0], f.base["claims"][0]);
        assert!(
            f.candidate(&f.base, &source, &source, None)
                .err()
                .unwrap()
                .contains("both branches added claim NEW")
        );
    }

    #[test]
    fn refuses_bad_checkpoints_and_missing_or_escaped_anchors() {
        let mut f = Fixture::new();
        f.pin = format!("1\t{}\n", "a".repeat(64));
        assert!(f.candidate(&f.base, &f.base, &f.base, None).is_err());
        let f = Fixture::new();
        fs::write(f.root.join("anchor-0.txt"), "missing needle").unwrap();
        assert!(
            f.candidate(&f.base, &f.base, &f.base, None)
                .err()
                .unwrap()
                .contains("anchor")
        );
        let f = Fixture::new();
        let mut bad = f.base.clone();
        bad["claims"][0]["touchpoints"][0]["file"] = Value::from("../outside");
        append(&mut bad, 0, "2026-09-11");
        assert!(f.candidate(&f.base, &f.base, &bad, None).is_err());
    }

    #[test]
    #[cfg(unix)]
    fn refuses_symlink_anchors_outside_the_repository() {
        let f = Fixture::new();
        fs::remove_file(f.root.join("anchor-0.txt")).unwrap();
        std::os::unix::fs::symlink(repo("Cargo.toml"), f.root.join("anchor-0.txt")).unwrap();
        assert!(
            f.candidate(&f.base, &f.base, &f.base, None)
                .err()
                .unwrap()
                .contains("outside the repository")
        );
    }

    #[test]
    fn noop_is_byte_exact_and_new_reviews_preserve_historical_formatting() {
        let f = Fixture::new();
        let raw = serde_json::to_string_pretty(&f.base).unwrap() + "\n";
        let c = f.candidate(&f.base, &f.base, &f.base, None).unwrap();
        assert_eq!(render(&raw, &c.ledger).unwrap(), raw);
        assert_eq!(c.pin, f.pin);
        let source = f.changed(0, "anchor source", "2026-09-11");
        let c = f.candidate(&f.base, &f.base, &source, None).unwrap();
        let formatted = render(&raw, &c.ledger).unwrap();
        let prefix = raw
            .split("\"review_history\": [")
            .nth(1)
            .unwrap()
            .split("\n      ]")
            .next()
            .unwrap();
        assert!(formatted.contains(prefix));
        let unusual = " \n{ \"escaped\": \"x\\\"\\\\y\", \"array\":[], \"nested\": {\"flag\":true}, \"n\":null }\n";
        let mut value: Value = serde_json::from_str(unusual).unwrap();
        assert_eq!(render(unusual, &value).unwrap(), unusual);
        value["array"] = serde_json::json!([{}, 7]);
        value["nested"]["flag"] = Value::Bool(false);
        let output = render(unusual, &value).unwrap();
        assert!(output.contains("\"escaped\": \"x\\\"\\\\y\""));
    }

    #[test]
    fn bundle_never_overwrites_an_existing_destination() {
        let f = Fixture::new();
        let out = f.root.join("candidate");
        let files = [("claims.json", "first\n".to_owned())];
        write_bundle(&out, &files).unwrap();
        assert!(write_bundle(&out, &[("claims.json", "second".to_owned())]).is_err());
        assert_eq!(
            fs::read_to_string(out.join("claims.json")).unwrap(),
            "first\n"
        );
        assert!(write_bundle(&out.join("claims.json"), &files).is_err());
    }

    #[test]
    fn git_revisions_are_read_only_and_option_safe() {
        let f = Fixture::new();
        git(&f.root, &["init", "--quiet"]).unwrap();
        fs::write(f.root.join("tracked"), "original").unwrap();
        git(&f.root, &["add", "tracked"]).unwrap();
        git(
            &f.root,
            &[
                "-c",
                "user.name=Fixture",
                "-c",
                "user.email=fixture@example.invalid",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "--quiet",
                "-m",
                "fixture",
            ],
        )
        .unwrap();
        let before = git(&f.root, &["status", "--porcelain=v1"]).unwrap();
        let head = revision(&f.root, "HEAD").unwrap();
        assert_eq!(snapshot(&f.root, &head, "tracked").unwrap(), "original");
        assert!(revision(&f.root, "--help").is_err());
        assert!(revision(&f.root, "no-such-ref").is_err());
        assert_eq!(git(&f.root, &["status", "--porcelain=v1"]).unwrap(), before);
        assert_eq!(revision(&f.root, "HEAD").unwrap(), head);
    }
}
