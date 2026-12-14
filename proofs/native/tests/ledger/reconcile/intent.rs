//! Resolve declared integration inputs without changing Git or choosing an ambiguous base.

use super::{Path, Value, fs};
use std::io::Read;
use std::process::{Command, ExitStatus, Stdio};

const MAX_QUERY_BYTES: u64 = 4096;

#[derive(Clone, Debug, PartialEq, Eq)]
struct CommitId(String);

impl CommitId {
    fn parse(raw: &str) -> Result<Self, Refusal> {
        if !matches!(raw.len(), 40 | 64)
            || !raw
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
        {
            return Err(Refusal::InvalidCommitId);
        }
        Ok(Self(raw.to_owned()))
    }

    fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub(super) enum Refusal {
    #[error("Git did not return a full lowercase commit ID")]
    InvalidCommitId,
    #[error("Git {operation} query failed: {detail}")]
    Query { operation: String, detail: String },
    #[error("Git {0} query exceeded the 4096-byte output bound")]
    QueryLimit(String),
    #[error(
        "automatic base selection requires complete Git history; supply --base for an explicitly reviewed replay"
    )]
    IncompleteHistory,
    #[error("automatic base selection requires history without replacement objects")]
    ReplacementHistory,
    #[error("automatic base selection requires history without grafts")]
    GraftedHistory,
    #[error(
        "source and target have no common ancestor; supply --base only for an explicitly reviewed replay"
    )]
    NoCommonAncestor,
    #[error(
        "source and target have {0} merge bases; review the history and select --base explicitly"
    )]
    AmbiguousBase(usize),
    #[error("target must be HEAD of the worktree whose merged anchors are being read")]
    TargetIsNotHead,
    #[error("HEAD moved during reconciliation; retry")]
    HeadMoved,
}

#[derive(Debug)]
struct Query {
    status: ExitStatus,
    stdout: String,
    stderr: String,
}

// Read both pipes concurrently up to the bound, then close each immediately.
// Oversized output may stop Git through a broken pipe; it remains a limit refusal.
fn query(root: &Path, args: &[&str]) -> Result<Query, Refusal> {
    let operation = args.first().copied().unwrap_or("").to_owned();
    let failure = |detail: String| Refusal::Query {
        operation: operation.clone(),
        detail,
    };
    let mut child = Command::new("git")
        .arg("-C")
        .arg(root)
        .env("GIT_OPTIONAL_LOCKS", "0")
        .args(["-c", "diff.autoRefreshIndex=false"])
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| failure(error.to_string()))?;
    let stdout = child.stdout.take().expect("piped Git stdout");
    let stderr = child.stderr.take().expect("piped Git stderr");
    let read = |pipe: &mut dyn Read| {
        let mut bytes = Vec::new();
        pipe.take(MAX_QUERY_BYTES + 1).read_to_end(&mut bytes)?;
        Ok::<_, std::io::Error>(bytes)
    };
    let (stdout, stderr) = std::thread::scope(|scope| {
        let stderr = scope.spawn(|| read(&mut { stderr }));
        // End the stdout temporary's lifetime before waiting for stderr EOF.
        let stdout = read(&mut { stdout });
        (stdout, stderr.join())
    });
    let status = child.wait().map_err(|error| failure(error.to_string()))?;
    let stdout = stdout.map_err(|error| failure(error.to_string()))?;
    let stderr = stderr
        .map_err(|_| failure("stderr reader panicked".to_owned()))?
        .map_err(|error| failure(error.to_string()))?;
    if stdout.len() as u64 > MAX_QUERY_BYTES || stderr.len() as u64 > MAX_QUERY_BYTES {
        return Err(Refusal::QueryLimit(operation));
    }
    Ok(Query {
        status,
        stdout: String::from_utf8(stdout).map_err(|error| failure(error.to_string()))?,
        stderr: String::from_utf8_lossy(&stderr).trim().to_owned(),
    })
}

fn checked_query(root: &Path, args: &[&str]) -> Result<String, Refusal> {
    let output = query(root, args)?;
    if !output.status.success() {
        return Err(Refusal::Query {
            operation: args[0].to_owned(),
            detail: output.stderr,
        });
    }
    Ok(output.stdout)
}

fn revision(root: &Path, name: &str) -> Result<CommitId, Refusal> {
    CommitId::parse(
        checked_query(
            root,
            &[
                "rev-parse",
                "--verify",
                "--end-of-options",
                &format!("{name}^{{commit}}"),
            ],
        )?
        .trim(),
    )
}

fn ordinary_history(root: &Path) -> Result<(), Refusal> {
    if checked_query(root, &["rev-parse", "--is-shallow-repository"])?.trim() != "false" {
        return Err(Refusal::IncompleteHistory);
    }
    if !checked_query(root, &["replace", "--list"])?.is_empty() {
        return Err(Refusal::ReplacementHistory);
    }
    let grafts = match std::env::var_os("GIT_GRAFT_FILE") {
        Some(path) => std::path::PathBuf::from(path),
        None => std::path::PathBuf::from(
            checked_query(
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
    // Git's -C makes relative environment paths relative to this repository.
    let grafts = if grafts.is_absolute() {
        grafts
    } else {
        root.join(grafts)
    };
    match fs::symlink_metadata(&grafts) {
        Ok(_) => Err(Refusal::GraftedHistory),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(Refusal::Query {
            operation: "graft inspection".to_owned(),
            detail: error.to_string(),
        }),
    }
}

fn unique_base(raw: &str) -> Result<CommitId, Refusal> {
    let bases = raw
        .lines()
        .map(CommitId::parse)
        .collect::<Result<Vec<_>, _>>()?;
    match bases.as_slice() {
        [] => Err(Refusal::NoCommonAncestor),
        [base] => Ok(base.clone()),
        _ => Err(Refusal::AmbiguousBase(bases.len())),
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Selection {
    declared_source: String,
    declared_target: String,
    declared_base: Option<String>,
    source: CommitId,
    target: CommitId,
    base: CommitId,
}

impl Selection {
    pub(super) fn capture(
        root: &Path,
        base: Option<&str>,
        source: &str,
        target: &str,
    ) -> Result<Self, Refusal> {
        // Explicit-base replay intentionally retains its existing semantics,
        // including relocated histories admitted by a preceding receipt.
        if base.is_none() {
            ordinary_history(root)?;
        }
        let (source_id, target_id) = (revision(root, source)?, revision(root, target)?);
        if target_id != revision(root, "HEAD")? {
            return Err(Refusal::TargetIsNotHead);
        }
        let base_id = match base {
            Some(base) => revision(root, base)?,
            None => {
                let output = query(
                    root,
                    &[
                        "merge-base",
                        "--all",
                        source_id.as_str(),
                        target_id.as_str(),
                    ],
                )?;
                if !output.status.success()
                    && !(output.status.code() == Some(1) && output.stdout.is_empty())
                {
                    return Err(Refusal::Query {
                        operation: "merge-base".to_owned(),
                        detail: output.stderr,
                    });
                }
                unique_base(&output.stdout)?
            }
        };
        let selection = Self {
            declared_source: source.to_owned(),
            declared_target: target.to_owned(),
            declared_base: base.map(str::to_owned),
            source: source_id,
            target: target_id,
            base: base_id,
        };
        selection.recheck(root)?;
        Ok(selection)
    }

    pub(super) fn base(&self) -> &str {
        self.base.as_str()
    }

    pub(super) fn source(&self) -> &str {
        self.source.as_str()
    }

    pub(super) fn target(&self) -> &str {
        self.target.as_str()
    }

    pub(super) fn recheck(&self, root: &Path) -> Result<(), Refusal> {
        if self.declared_base.is_none() {
            ordinary_history(root)?;
        }
        if revision(root, "HEAD")? != self.target {
            return Err(Refusal::HeadMoved);
        }
        Ok(())
    }

    pub(super) fn provenance(&self) -> Value {
        serde_json::json!({
            "schema": 1,
            "declared_refs": {
                "source": self.declared_source, "target": self.declared_target,
                "base": self.declared_base,
            },
            "resolved_commits": {
                "source": self.source(), "target": self.target(), "base": self.base(),
            },
            "base_selection": if self.declared_base.is_some() {
                "explicit"
            } else {
                "unique_git_merge_base"
            },
            "anchor_snapshot": "resolved target HEAD with live combined worktree anchors",
        })
    }
}

#[cfg(test)]
#[path = "tests/intent.rs"]
mod tests;
