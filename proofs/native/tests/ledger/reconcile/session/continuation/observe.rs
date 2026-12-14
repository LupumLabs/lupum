use super::super::{
    Path, PathBuf, Replay, Result, Session, Value, directory, fs, git, regular_text, staging,
};
use super::state::{
    Commit, CommitId, Identity, Intent, Observation, Pause, Progress, SelectedSource, TreeId,
};

const MAX_STEPS: usize = 512;

pub(in crate::ledger::reconcile) struct Continuation {
    root: PathBuf,
    git_directory: PathBuf,
    intent: Intent,
}

impl Continuation {
    pub(in crate::ledger::reconcile) fn capture(root: &Path, candidate: &Path) -> Result<Self> {
        normal_index()?;
        let root = fs::canonicalize(root).map_err(|error| error.to_string())?;
        ordinary_history(&root)?;
        let git_directory = git_directory(&root)?;
        let continuation = Self {
            intent: capture(&root, candidate)?,
            root,
            git_directory,
        };
        if continuation.observe()? != Progress::Pending {
            return Err(
                "continuation preparation requires the checked step to remain pending".to_owned(),
            );
        }
        Ok(continuation)
    }

    pub(in crate::ledger::reconcile) fn observe(&self) -> Result<Progress> {
        normal_index()?;
        if git_directory(&self.root)? != self.git_directory {
            return Err("continuation Git directory changed".to_owned());
        }
        let observed = read(&self.root, &self.intent)?;
        if observed != read(&self.root, &self.intent)? {
            return Err(
                "Git state changed during continuation observation; retry observation".to_owned(),
            );
        }
        self.intent
            .classify(&observed)
            .map_err(|error| error.to_string())
    }
}

fn normal_index() -> Result<()> {
    if std::env::var_os("GIT_INDEX_FILE").is_some() {
        return Err("continuation observation requires the worktree's normal Git index".to_owned());
    }
    Ok(())
}

fn ordinary_history(root: &Path) -> Result<()> {
    if !git(root, &["replace", "--list"])?.is_empty() {
        return Err("continuation observation requires history without replacement objects; replacements were preserved".to_owned());
    }
    let grafts = git(
        root,
        &[
            "rev-parse",
            "--path-format=absolute",
            "--git-path",
            "info/grafts",
        ],
    )?;
    if Path::new(grafts.trim())
        .try_exists()
        .map_err(|error| error.to_string())?
    {
        return Err(
            "continuation observation requires history without grafts; grafts were preserved"
                .to_owned(),
        );
    }
    if git(root, &["rev-parse", "--is-shallow-repository"])?.trim() != "false" {
        return Err("continuation observation requires complete Git history".to_owned());
    }
    Ok(())
}

fn commit(root: &Path, raw: &str) -> Result<CommitId> {
    let id = CommitId::parse(raw).map_err(|error| error.to_string())?;
    let actual = super::super::revision(root, id.as_str())?;
    if actual != id.as_str() {
        return Err("continuation commit ID resolves to a different object".to_owned());
    }
    Ok(id)
}

fn tree(root: &Path, id: &CommitId) -> Result<TreeId> {
    let raw = git(
        root,
        &[
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{}^{{tree}}", id.as_str()),
        ],
    )?;
    TreeId::parse(raw.trim()).map_err(|error| error.to_string())
}

fn lines(text: &str) -> impl Iterator<Item = &str> {
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
}

fn parse_plan(done: &str, todo: &str) -> Result<(Vec<CommitId>, usize, String)> {
    let position = lines(done).take(MAX_STEPS + 1).count();
    let combined = lines(done)
        .chain(lines(todo))
        .take(MAX_STEPS + 1)
        .collect::<Vec<_>>();
    if combined.is_empty() || combined.len() > MAX_STEPS || position == 0 {
        return Err("continuation requires a nonempty replay plan of at most 512 steps".to_owned());
    }
    let mut sources = Vec::with_capacity(combined.len());
    for line in &combined {
        let mut fields = line.split_ascii_whitespace();
        if fields.next() != Some("pick") {
            return Err(
                "continuation observation currently requires a linear pick-only rebase plan"
                    .to_owned(),
            );
        }
        let source = fields.next().ok_or("rebase pick lacks its source")?;
        sources.push(CommitId::parse(source).map_err(|error| error.to_string())?);
    }
    Ok((
        sources,
        position,
        super::super::super::fingerprint(&serde_json::json!(combined)),
    ))
}

fn plan(root: &Path, git_directory: &Path) -> Result<(Vec<CommitId>, usize, String)> {
    let rebase = git_directory.join("rebase-merge");
    directory(&rebase)?;
    let (sources, position, hash) = parse_plan(
        &regular_text(&rebase.join("done"))?,
        &regular_text(&rebase.join("git-rebase-todo"))?,
    )?;
    let mut args = vec![
        "log",
        "--no-walk=unsorted",
        "--no-show-signature",
        "--no-notes",
        "--no-color",
        "--format=%H",
    ];
    args.extend(sources.iter().map(CommitId::as_str));
    args.push("--");
    let objects = git(root, &args)?;
    let actual = objects.lines().collect::<std::collections::BTreeSet<_>>();
    let expected = sources
        .iter()
        .map(CommitId::as_str)
        .collect::<std::collections::BTreeSet<_>>();
    if actual != expected {
        return Err("rebase plan does not name exact commit objects".to_owned());
    }
    Ok((sources, position, hash))
}

fn identity(root: &Path, git_directory: &Path, plan: String) -> Result<Identity> {
    let rebase = git_directory.join("rebase-merge");
    Ok(Identity {
        branch: regular_text(&rebase.join("head-name"))?.trim().to_owned(),
        original: commit(root, regular_text(&rebase.join("orig-head"))?.trim())?,
        onto: commit(root, regular_text(&rebase.join("onto"))?.trim())?,
        plan,
    })
}

fn git_directory(root: &Path) -> Result<PathBuf> {
    let path =
        PathBuf::from(git(root, &["rev-parse", "--path-format=absolute", "--git-dir"])?.trim());
    fs::canonicalize(path).map_err(|error| error.to_string())
}

fn capture(root: &Path, candidate: &Path) -> Result<Intent> {
    let candidate = fs::canonicalize(candidate).map_err(|error| error.to_string())?;
    let bundle = Session::read_bundle(&candidate)?;
    let stage = staging::recorded(root, &candidate, &bundle)?;
    let replay = Replay::read(root)?;
    let mut expected = bundle.context["replay"].clone();
    expected["index_sha256"] = Value::from(stage.index.clone());
    if replay.context() != expected {
        return Err("rebase inputs differ from the checked staging record".to_owned());
    }
    let (sources, position, hash) = plan(root, &replay.git_directory)?;
    let identity = identity(root, &replay.git_directory, hash)?;
    let source = commit(root, &replay.source)?;
    let selection = SelectedSource::new(sources, position).map_err(|error| error.to_string())?;
    if selection.source() != &source || identity.plan != replay.plan {
        return Err("rebase cursor differs from its selected source".to_owned());
    }
    let parent = commit(root, &replay.target)?;
    Ok(Intent {
        identity,
        selection,
        parent_tree: tree(root, &parent)?,
        parent,
        tree: TreeId::parse(&stage.tree).map_err(|error| error.to_string())?,
        index: stage.index,
    })
}

fn read(root: &Path, intent: &Intent) -> Result<Observation> {
    ordinary_history(root)?;
    let directory = git_directory(root)?;
    let head = commit(root, git(root, &["rev-parse", "--verify", "HEAD"])?.trim())?;
    let branch_tip = commit(
        root,
        git(
            root,
            &[
                "rev-parse",
                "--verify",
                "--end-of-options",
                &intent.identity.branch,
            ],
        )?
        .trim(),
    )?;
    let symbolic = git(root, &["rev-parse", "--symbolic-full-name", "HEAD"])?;
    let symbolic_head = (symbolic.trim() != "HEAD").then(|| symbolic.trim().to_owned());
    let pause = if directory
        .join("rebase-merge")
        .try_exists()
        .map_err(|error| error.to_string())?
    {
        let (_, position, hash) = plan(root, &directory)?;
        let identity = identity(root, &directory, hash)?;
        let source = if directory
            .join("REBASE_HEAD")
            .try_exists()
            .map_err(|error| error.to_string())?
        {
            Some(commit(
                root,
                git(root, &["rev-parse", "--verify", "REBASE_HEAD"])?.trim(),
            )?)
        } else {
            None
        };
        Some(Pause {
            identity,
            source,
            position,
        })
    } else {
        None
    };
    let flags = git(root, &["ls-files", "-v", "-z"])?;
    if flags
        .split('\0')
        .filter(|entry| !entry.is_empty())
        .any(|entry| {
            entry
                .as_bytes()
                .first()
                .is_some_and(|flag| flag.is_ascii_lowercase() || *flag == b'S')
        })
    {
        return Err("continuation observation requires tracked entries without assume-unchanged or skip-worktree flags; flags were preserved".to_owned());
    }
    let index = super::super::super::fingerprint(&serde_json::json!([
        git(root, &["ls-files", "--stage", "-z"])?,
        flags,
    ]));
    let index_matches_head = git(
        root,
        &[
            "diff",
            "--cached",
            "--name-only",
            "--no-ext-diff",
            "--no-textconv",
            "--ignore-submodules=none",
            "HEAD",
            "--",
        ],
    )?
    .is_empty();
    // Name-only output can retain stat-only changes when index refresh is disabled.
    let worktree_clean = git(
        root,
        &[
            "diff",
            "--numstat",
            "--no-ext-diff",
            "--no-textconv",
            "--ignore-submodules=none",
            "--",
        ],
    )?
    .is_empty();
    let history = git(
        root,
        &[
            "log",
            "--no-show-signature",
            "--no-notes",
            "--no-color",
            "--format=%H%x00%P%x00%T",
            "--first-parent",
            "--reverse",
            "--max-count=513",
            &format!("{}..{}", intent.parent, head),
            "--",
        ],
    )?;
    let mut commits = Vec::new();
    for record in history.lines() {
        if commits.len() == MAX_STEPS {
            return Err("continuation observation exceeds 512 replayed commits".to_owned());
        }
        let mut fields = record.split('\0');
        let id = fields.next().ok_or("missing observed commit ID")?;
        let parents = fields.next().ok_or("missing observed commit parents")?;
        let tree = fields.next().ok_or("missing observed commit tree")?;
        if fields.next().is_some() {
            return Err("unexpected observed commit fields".to_owned());
        }
        let id = CommitId::parse(id).map_err(|error| error.to_string())?;
        let parents = parents
            .split_ascii_whitespace()
            .map(|parent| CommitId::parse(parent).map_err(|error| error.to_string()))
            .collect::<Result<Vec<_>>>()?;
        commits.push(Commit {
            tree: TreeId::parse(tree).map_err(|error| error.to_string())?,
            id,
            parents,
        });
    }
    Ok(Observation {
        head,
        branch_tip,
        symbolic_head,
        pause,
        index,
        index_matches_head,
        worktree_clean,
        commits,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plan_bounds_cover_both_sides_of_the_cursor() {
        let step = format!("pick {:040x} source\n", 1);
        let (sources, position, _) = parse_plan(&step, &step.repeat(MAX_STEPS - 1)).unwrap();
        assert_eq!((sources.len(), position), (MAX_STEPS, 1));
        assert!(parse_plan(&step, &step.repeat(MAX_STEPS)).is_err());
        assert!(parse_plan(&step.repeat(MAX_STEPS + 1), "").is_err());
        assert!(parse_plan("", &step).is_err());
    }

    #[test]
    fn normalized_plan_identity_survives_cursor_advance() {
        let first = format!("pick {:040x} first\n", 1);
        let second = format!("pick {:040x} second\n", 2);
        let (sources, first_position, hash) = parse_plan(&first, &second).unwrap();
        let (advanced, second_position, advanced_hash) = parse_plan(
            &format!("# Git progress\n\n{first} {second}"),
            "# complete\n",
        )
        .unwrap();
        assert_eq!((first_position, second_position), (1, 2));
        assert_eq!(sources, advanced);
        assert_eq!(hash, advanced_hash);
        assert!(parse_plan(&first, "exec arbitrary-helper\n").is_err());
        assert!(parse_plan("pick HEAD source\n", "").is_err());
    }
}
