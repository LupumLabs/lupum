use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
struct ObjectId(String);

impl ObjectId {
    fn parse(raw: &str) -> Result<Self, Refusal> {
        if !matches!(raw.len(), 40 | 64)
            || !raw
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
        {
            return Err(Refusal::InvalidObjectId);
        }
        Ok(Self(raw.to_owned()))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::ledger::reconcile) struct CommitId(ObjectId);

impl CommitId {
    pub(super) fn parse(raw: &str) -> Result<Self, Refusal> {
        ObjectId::parse(raw).map(Self)
    }

    pub(in crate::ledger::reconcile) fn as_str(&self) -> &str {
        &self.0.0
    }
}

impl fmt::Display for CommitId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.as_str())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct TreeId(ObjectId);

impl TreeId {
    pub(super) fn parse(raw: &str) -> Result<Self, Refusal> {
        ObjectId::parse(raw).map(Self)
    }

    pub(super) fn as_str(&self) -> &str {
        &self.0.0
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Identity {
    pub(super) branch: String,
    pub(super) original: CommitId,
    pub(super) onto: CommitId,
    pub(super) plan: String,
}

#[derive(Clone, Debug)]
pub(super) struct SelectedSource {
    sources: Vec<CommitId>,
    selected: usize,
}

impl SelectedSource {
    pub(super) fn new(sources: Vec<CommitId>, position: usize) -> Result<Self, Refusal> {
        let selected = position.checked_sub(1).ok_or(Refusal::ChangedCursor)?;
        if selected >= sources.len() {
            return Err(Refusal::ChangedCursor);
        }
        Ok(Self { sources, selected })
    }

    pub(super) fn source(&self) -> &CommitId {
        &self.sources[self.selected]
    }

    fn position(&self) -> usize {
        self.selected + 1
    }

    fn accepts(&self, position: usize, source: &CommitId) -> bool {
        position
            .checked_sub(1)
            .is_some_and(|index| index >= self.selected && self.sources.get(index) == Some(source))
    }
}

#[derive(Clone, Debug)]
pub(super) struct Intent {
    pub(super) identity: Identity,
    pub(super) selection: SelectedSource,
    pub(super) parent: CommitId,
    pub(super) parent_tree: TreeId,
    pub(super) tree: TreeId,
    pub(super) index: String,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Commit {
    pub(super) id: CommitId,
    pub(super) parents: Vec<CommitId>,
    pub(super) tree: TreeId,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Pause {
    pub(super) identity: Identity,
    pub(super) source: Option<CommitId>,
    pub(super) position: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Observation {
    pub(super) head: CommitId,
    pub(super) branch_tip: CommitId,
    pub(super) symbolic_head: Option<String>,
    pub(super) pause: Option<Pause>,
    pub(super) index: String,
    pub(super) index_matches_head: bool,
    pub(super) worktree_clean: bool,
    // The complete first-parent path from the recorded parent, oldest first.
    pub(super) commits: Vec<Commit>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::ledger::reconcile) enum Applied {
    Commit(CommitId),
    Unchanged(CommitId),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::ledger::reconcile) enum Progress {
    Pending,
    Applied(Applied),
    Paused { applied: Applied, source: CommitId },
    Finished { applied: Applied, tip: CommitId },
}

#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub(super) enum Refusal {
    #[error("expected a full lowercase Git object ID")]
    InvalidObjectId,
    #[error("the current rebase differs from the recorded continuation")]
    ChangedRebase,
    #[error("the source branch moved outside the recorded continuation")]
    ChangedBranch,
    #[error("HEAD does not have the recorded parent on its first-parent path")]
    UnrelatedHead,
    #[error("a merge commit appeared in the recorded linear replay")]
    NonlinearHistory,
    #[error("observed commit count exceeds the recorded replay progress")]
    UnexpectedCommitCount,
    #[error("the first replayed commit does not contain the checked tree")]
    DifferentTree,
    #[error("the pending index differs from the checked staging record")]
    ChangedIndex,
    #[error("staged changes remain after the checked step was committed")]
    StagedChanges,
    #[error("tracked worktree edits prevent continuation classification")]
    ChangedWorktree,
    #[error("Git is paused without an identifiable source commit")]
    UnidentifiedPause,
    #[error("the rebase cursor does not agree with the recorded source order")]
    ChangedCursor,
}

impl Intent {
    pub(super) fn classify(&self, observed: &Observation) -> Result<Progress, Refusal> {
        let mut parent = &self.parent;
        for commit in &observed.commits {
            if commit.parents.len() != 1 {
                return Err(Refusal::NonlinearHistory);
            }
            if commit.parents.first() != Some(parent) {
                return Err(Refusal::UnrelatedHead);
            }
            parent = &commit.id;
        }
        if *parent != observed.head {
            return Err(Refusal::UnrelatedHead);
        }
        if let Some(pause) = &observed.pause {
            if pause.identity != self.identity {
                return Err(Refusal::ChangedRebase);
            }
            if observed.branch_tip != self.identity.original || observed.symbolic_head.is_some() {
                return Err(Refusal::ChangedBranch);
            }
            let source = pause.source.as_ref().ok_or(Refusal::UnidentifiedPause)?;
            if !self.selection.accepts(pause.position, source) {
                return Err(Refusal::ChangedCursor);
            }
            if pause.position == self.selection.position() && observed.head == self.parent {
                if observed.index != self.index {
                    return Err(Refusal::ChangedIndex);
                }
                if !observed.worktree_clean {
                    return Err(Refusal::ChangedWorktree);
                }
                return Ok(Progress::Pending);
            }
        } else if observed.branch_tip != observed.head
            || observed.symbolic_head.as_deref() != Some(&self.identity.branch)
        {
            return Err(Refusal::ChangedBranch);
        }

        let last_position = observed
            .pause
            .as_ref()
            .map_or(self.selection.sources.len(), |pause| pause.position);
        let available = last_position
            .checked_sub(self.selection.selected)
            .ok_or(Refusal::ChangedCursor)?;
        if observed.commits.len() > available {
            return Err(Refusal::UnexpectedCommitCount);
        }

        let applied = match observed.commits.first() {
            Some(first) if first.tree == self.tree => Applied::Commit(first.id.clone()),
            _ if self.tree == self.parent_tree
                && observed
                    .pause
                    .as_ref()
                    .is_none_or(|pause| pause.position != self.selection.position()) =>
            {
                Applied::Unchanged(self.parent.clone())
            }
            _ => return Err(Refusal::DifferentTree),
        };
        if matches!(applied, Applied::Unchanged(_)) && observed.commits.len() >= available {
            return Err(Refusal::UnexpectedCommitCount);
        }
        match &observed.pause {
            Some(pause) => {
                let source = pause.source.as_ref().ok_or(Refusal::UnidentifiedPause)?;
                if pause.position == self.selection.position() {
                    if observed.index != self.index {
                        return Err(Refusal::ChangedIndex);
                    }
                    if !observed.index_matches_head {
                        return Err(Refusal::StagedChanges);
                    }
                    if !observed.worktree_clean {
                        return Err(Refusal::ChangedWorktree);
                    }
                    if observed.commits.len() != 1 {
                        return Err(Refusal::UnrelatedHead);
                    }
                    Ok(Progress::Applied(applied))
                } else {
                    Ok(Progress::Paused {
                        applied,
                        source: source.clone(),
                    })
                }
            }
            None => {
                if !observed.index_matches_head {
                    return Err(Refusal::StagedChanges);
                }
                if !observed.worktree_clean {
                    return Err(Refusal::ChangedWorktree);
                }
                Ok(Progress::Finished {
                    applied,
                    tip: observed.head.clone(),
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn commit(number: u8) -> CommitId {
        CommitId::parse(&format!("{number:040x}")).unwrap()
    }

    fn tree(number: u8) -> TreeId {
        TreeId::parse(&format!("{number:040x}")).unwrap()
    }

    fn fixture() -> (Intent, Observation) {
        let identity = Identity {
            branch: "refs/heads/source".to_owned(),
            original: commit(4),
            onto: commit(1),
            plan: "recorded plan".to_owned(),
        };
        let intent = Intent {
            identity: identity.clone(),
            selection: SelectedSource::new(vec![commit(3), commit(4)], 1).unwrap(),
            parent: commit(1),
            parent_tree: tree(1),
            tree: tree(2),
            index: "checked index".to_owned(),
        };
        let observed = Observation {
            head: commit(1),
            branch_tip: commit(4),
            symbolic_head: None,
            pause: Some(Pause {
                identity,
                source: Some(commit(3)),
                position: 1,
            }),
            index: intent.index.clone(),
            index_matches_head: false,
            worktree_clean: true,
            commits: Vec::new(),
        };
        (intent, observed)
    }

    fn apply(observed: &mut Observation, id: u8, contents: u8) {
        observed.commits.push(Commit {
            id: commit(id),
            parents: vec![observed.head.clone()],
            tree: tree(contents),
        });
        observed.head = commit(id);
        observed.index_matches_head = true;
    }

    #[test]
    fn progress_comes_from_repository_facts_without_a_process_status_or_rewrite_map() {
        let (intent, mut observed) = fixture();
        assert_eq!(intent.classify(&observed), Ok(Progress::Pending));
        apply(&mut observed, 8, 2);
        assert_eq!(
            intent.classify(&observed),
            Ok(Progress::Applied(Applied::Commit(commit(8))))
        );
        apply(&mut observed, 9, 7);
        observed.pause.as_mut().unwrap().source = Some(commit(4));
        observed.pause.as_mut().unwrap().position = 2;
        observed.worktree_clean = false;
        assert_eq!(
            intent.classify(&observed),
            Ok(Progress::Paused {
                applied: Applied::Commit(commit(8)),
                source: commit(4),
            })
        );
        observed.pause = None;
        observed.branch_tip = observed.head.clone();
        observed.symbolic_head = Some(intent.identity.branch.clone());
        observed.worktree_clean = true;
        assert_eq!(
            intent.classify(&observed),
            Ok(Progress::Finished {
                applied: Applied::Commit(commit(8)),
                tip: commit(9),
            })
        );
    }

    #[test]
    fn input_movement_cannot_be_classified_as_ready() {
        for change in ["index", "worktree", "plan", "branch", "source", "cursor"] {
            let (intent, mut observed) = fixture();
            match change {
                "index" => observed.index.push('!'),
                "worktree" => observed.worktree_clean = false,
                "plan" => observed.pause.as_mut().unwrap().identity.plan.push('!'),
                "branch" => observed.branch_tip = commit(99),
                "source" => observed.pause.as_mut().unwrap().source = None,
                "cursor" => observed.pause.as_mut().unwrap().position = 0,
                _ => unreachable!(),
            }
            assert!(intent.classify(&observed).is_err(), "{change}");
        }
    }

    #[test]
    fn an_empty_resolution_is_distinct_from_a_created_commit() {
        let (mut intent, mut observed) = fixture();
        intent.tree = intent.parent_tree.clone();
        observed.pause.as_mut().unwrap().source = Some(commit(4));
        observed.pause.as_mut().unwrap().position = 2;
        assert_eq!(
            intent.classify(&observed),
            Ok(Progress::Paused {
                applied: Applied::Unchanged(commit(1)),
                source: commit(4),
            })
        );
        apply(&mut observed, 8, 1);
        assert_eq!(
            intent.classify(&observed),
            Ok(Progress::Paused {
                applied: Applied::Commit(commit(8)),
                source: commit(4),
            })
        );
    }

    #[test]
    fn an_empty_resolution_cannot_justify_a_different_commit_at_the_same_cursor() {
        let (mut intent, mut observed) = fixture();
        intent.tree = intent.parent_tree.clone();
        apply(&mut observed, 8, 7);
        assert_eq!(intent.classify(&observed), Err(Refusal::DifferentTree));
    }

    #[test]
    fn completed_commits_do_not_hide_remaining_staged_changes() {
        let (intent, mut observed) = fixture();
        apply(&mut observed, 8, 2);
        observed.index_matches_head = false;
        assert_eq!(intent.classify(&observed), Err(Refusal::StagedChanges));
        observed.pause = None;
        observed.branch_tip = observed.head.clone();
        observed.symbolic_head = Some(intent.identity.branch.clone());
        assert_eq!(intent.classify(&observed), Err(Refusal::StagedChanges));
    }

    #[test]
    fn source_selection_requires_a_real_position_and_distinguishes_repeated_picks() {
        assert!(SelectedSource::new(Vec::new(), 1).is_err());
        assert!(SelectedSource::new(vec![commit(3)], 0).is_err());
        assert!(SelectedSource::new(vec![commit(3)], 2).is_err());
        let (mut intent, mut observed) = fixture();
        intent.selection = SelectedSource::new(vec![commit(3), commit(3)], 1).unwrap();
        apply(&mut observed, 8, 2);
        observed.pause.as_mut().unwrap().position = 2;
        assert_eq!(
            intent.classify(&observed),
            Ok(Progress::Paused {
                applied: Applied::Commit(commit(8)),
                source: commit(3),
            })
        );
    }

    #[test]
    fn later_history_cannot_exceed_the_cursor_or_introduce_a_merge() {
        let (intent, mut observed) = fixture();
        apply(&mut observed, 8, 2);
        apply(&mut observed, 9, 7);
        observed.pause.as_mut().unwrap().source = Some(commit(4));
        observed.pause.as_mut().unwrap().position = 2;
        assert!(matches!(
            intent.classify(&observed),
            Ok(Progress::Paused { .. })
        ));
        observed.commits[1].parents.push(commit(5));
        assert_eq!(intent.classify(&observed), Err(Refusal::NonlinearHistory));
        observed.commits[1].parents.pop();
        apply(&mut observed, 10, 9);
        assert_eq!(
            intent.classify(&observed),
            Err(Refusal::UnexpectedCommitCount)
        );
        observed.pause = None;
        observed.branch_tip = observed.head.clone();
        observed.symbolic_head = Some(intent.identity.branch.clone());
        assert_eq!(
            intent.classify(&observed),
            Err(Refusal::UnexpectedCommitCount)
        );
    }

    #[test]
    fn an_empty_final_resolution_cannot_hide_an_unplanned_child_commit() {
        let (mut intent, mut observed) = fixture();
        intent.tree = intent.parent_tree.clone();
        intent.selection = SelectedSource::new(vec![commit(3)], 1).unwrap();
        observed.pause = None;
        observed.branch_tip = observed.head.clone();
        observed.symbolic_head = Some(intent.identity.branch.clone());
        observed.index_matches_head = true;
        assert_eq!(
            intent.classify(&observed),
            Ok(Progress::Finished {
                applied: Applied::Unchanged(commit(1)),
                tip: commit(1),
            })
        );
        apply(&mut observed, 8, 7);
        observed.branch_tip = observed.head.clone();
        assert_eq!(
            intent.classify(&observed),
            Err(Refusal::UnexpectedCommitCount)
        );
    }

    proptest! {
        #![proptest_config(ProptestConfig {
            failure_persistence: Some(Box::new(proptest::test_runner::FileFailurePersistence::Direct(
                "tests/ledger/reconcile/session/continuation/state.proptest-regressions"
            ))),
            ..ProptestConfig::default()
        })]
        #[test]
        fn a_nonempty_resolution_requires_the_checked_tree_and_parent(contents in 3u8..=255, wrong_parent in 2u8..=255) {
            let (intent, mut observed) = fixture();
            apply(&mut observed, 8, contents);
            prop_assert_eq!(intent.classify(&observed), Err(Refusal::DifferentTree));
            observed.commits[0].tree = intent.tree.clone();
            observed.commits[0].parents = vec![commit(wrong_parent)];
            prop_assert_eq!(intent.classify(&observed), Err(Refusal::UnrelatedHead));
        }

        #[test]
        fn both_git_object_formats_retain_their_complete_identity(sha1 in any::<[u8; 20]>(), sha256 in any::<[u8; 32]>()) {
            for bytes in [sha1.as_slice(), sha256.as_slice()] {
                let encoded = bytes.iter().map(|byte| format!("{byte:02x}")).collect::<String>();
                let commit = CommitId::parse(&encoded).unwrap();
                let tree = TreeId::parse(&encoded).unwrap();
                prop_assert_eq!(commit.as_str(), encoded.as_str());
                prop_assert_eq!(tree.as_str(), encoded.as_str());
            }
        }
    }

    #[test]
    fn object_ids_refuse_revision_expressions_and_abbreviations() {
        for raw in [
            "HEAD",
            "--help",
            "abcd1234",
            "HEAD^{tree}",
            &"A".repeat(40),
            &"a".repeat(39),
            &"a".repeat(65),
        ] {
            assert_eq!(ObjectId::parse(raw), Err(Refusal::InvalidObjectId), "{raw}");
        }
    }
}
