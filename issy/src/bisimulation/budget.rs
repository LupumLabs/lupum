use super::{SPOILER_MAX_STATES, Shape, Spoiler, Steps, Verdict};

/// The pair being queried in the supplied left and right tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SpoilerQuery {
    /// State in the left system.
    pub left: usize,
    /// State in the right system.
    pub right: usize,
}

/// Limits charged before checking a certificate. Smaller limits may refuse
/// every witness of an apart pair; refusal makes no equivalence judgement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SpoilerBudget {
    /// Maximum labels in either system.
    pub labels: usize,
    /// Maximum supplied records, including records unreachable from the root.
    pub records: usize,
    /// Maximum supplied reply indices, including unused indices.
    pub replies: usize,
    /// Maximum claimed depth of any record, verified on acceptance.
    pub depth: usize,
}

impl SpoilerBudget {
    /// A complete envelope for representable systems of these sizes.
    ///
    /// Some certificate of every apart pair fits: at most `n * m` records,
    /// `max(n, m)` replies per record, and depth `n + m - 1`. This does not
    /// promise that an arbitrary explorer's certificate fits. Returns `None`
    /// for an empty alphabet, state counts outside the table format, or a reply
    /// bound that `usize` cannot represent, as on 16-bit targets.
    #[must_use]
    pub const fn for_sizes(labels: usize, left_states: usize, right_states: usize) -> Option<Self> {
        Self::for_sizes_within(labels, left_states, right_states, usize::MAX)
    }

    // `limit` stands for `usize::MAX`, so narrower targets are testable on any host.
    const fn for_sizes_within(
        labels: usize,
        left_states: usize,
        right_states: usize,
        limit: usize,
    ) -> Option<Self> {
        if labels == 0
            || left_states == 0
            || right_states == 0
            || left_states > SPOILER_MAX_STATES
            || right_states > SPOILER_MAX_STATES
        {
            return None;
        }
        let records = left_states * right_states;
        let branching = if left_states > right_states {
            left_states
        } else {
            right_states
        };
        let Some(replies) = records.checked_mul(branching) else {
            return None;
        };
        if replies > limit {
            return None;
        }
        Some(Self {
            labels,
            records,
            replies,
            depth: left_states + right_states - 1,
        })
    }
}

/// The resource whose supplied amount exceeds the caller's limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpoilerResource {
    /// Labels in either system.
    Labels,
    /// Supplied records.
    Records,
    /// Supplied reply indices.
    Replies,
    /// Claimed record depth.
    Depth,
}

/// A query or resource refusal. Neither variant establishes bisimilarity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpoilerRefusal {
    /// The root record describes a different pair from the caller's query.
    Query,
    /// Checking would exceed the caller's envelope.
    Resource {
        /// The exhausted resource.
        resource: SpoilerResource,
        /// Supplied amount, which may be an unverified depth claim.
        supplied: usize,
        /// Caller limit.
        limit: usize,
    },
}

impl Spoiler<'_> {
    /// Binds the root to `query` and checks within the caller's envelope.
    ///
    /// Length limits precede all traversal; depth preflight visits at most
    /// `budget.records` records. The core then uses constant scratch space and
    /// work bounded by the label and record limits: each record reads at most
    /// 65 citations before either completing or refusing a duplicate, invented,
    /// or later reply. Oversized inputs are refused without validating them.
    /// Only `Ok(Verdict::Apart { .. })` proves the queried pair apart.
    ///
    /// # Errors
    ///
    /// Returns [`SpoilerRefusal::Query`] when the root pair differs from the
    /// requested pair, or [`SpoilerRefusal::Resource`] when an input exceeds
    /// its configured limit. Structural certificate failures remain a normal
    /// [`Verdict`] so callers can distinguish bad evidence from exhaustion.
    pub const fn check_with_budget(
        &self,
        left: &[Steps],
        right: &[Steps],
        query: SpoilerQuery,
        budget: SpoilerBudget,
    ) -> Result<Verdict, SpoilerRefusal> {
        let labels = if left.len() > right.len() {
            left.len()
        } else {
            right.len()
        };
        if labels > budget.labels {
            return Err(SpoilerRefusal::Resource {
                resource: SpoilerResource::Labels,
                supplied: labels,
                limit: budget.labels,
            });
        }
        if self.challenges.len() > budget.records {
            return Err(SpoilerRefusal::Resource {
                resource: SpoilerResource::Records,
                supplied: self.challenges.len(),
                limit: budget.records,
            });
        }
        if self.replies.len() > budget.replies {
            return Err(SpoilerRefusal::Resource {
                resource: SpoilerResource::Replies,
                supplied: self.replies.len(),
                limit: budget.replies,
            });
        }
        if self.root >= self.challenges.len() {
            return Ok(Verdict::Malformed(Shape::Root));
        }
        let root = &self.challenges[self.root];
        if root.left != query.left || root.right != query.right {
            return Err(SpoilerRefusal::Query);
        }
        let mut index = 0;
        while index < self.challenges.len() {
            let depth = self.challenges[index].depth;
            if depth > budget.depth {
                return Err(SpoilerRefusal::Resource {
                    resource: SpoilerResource::Depth,
                    supplied: depth,
                    limit: budget.depth,
                });
            }
            index += 1;
        }
        Ok(self.check(left, right))
    }
}

#[cfg(test)]
mod tests {
    extern crate alloc;

    use super::super::Challenge;
    use super::*;

    proptest::proptest! {
        #[test]
        fn arbitrary_machine_words_never_panic(
            words in proptest::collection::vec(proptest::array::uniform8(proptest::num::usize::ANY), 0..12),
            replies in proptest::collection::vec(proptest::num::usize::ANY, 0..32),
            root in proptest::num::usize::ANY,
        ) {
            let records: alloc::vec::Vec<_> = words.into_iter().map(|w| Challenge {
                left: w[0], right: w[1], label: w[2], from_left: w[3] & 1 != 0,
                target: w[4], replies_start: w[5], replies_len: w[6], depth: w[7],
            }).collect();
            let table = [Steps::empty(64).unwrap()];
            // Exercise a valid root too; arbitrary roots almost always fail shape checks.
            for root in [root, 0] {
                let graph = Spoiler { challenges: &records, replies: &replies, root };
                proptest::prop_assert!(!matches!(graph.check(&table, &table), Verdict::Apart { .. }), "empty systems are bisimilar");
                let budget = SpoilerBudget::for_sizes(1, 64, 64).unwrap();
                proptest::prop_assert!(!matches!(graph.check_with_budget(&table, &table, SpoilerQuery { left: 0, right: 0 }, budget), Ok(Verdict::Apart { .. })), "a budget cannot create apartness");
            }
        }
    }

    #[test]
    fn complete_envelope_refuses_a_reply_bound_beyond_a_16_bit_usize() {
        let limit = usize::from(u16::MAX);
        assert_eq!(SpoilerBudget::for_sizes_within(1, 64, 64, limit), None);
        assert_eq!(
            SpoilerBudget::for_sizes_within(1, 40, 40, limit),
            Some(SpoilerBudget {
                labels: 1,
                records: 1600,
                replies: 64_000,
                depth: 79
            })
        );
    }

    #[test]
    fn complete_envelope_is_checked_arithmetic() {
        assert!(SpoilerBudget::for_sizes(0, 1, 1).is_none());
        assert!(SpoilerBudget::for_sizes(1, 0, 1).is_none());
        assert!(SpoilerBudget::for_sizes(1, 1, usize::MAX).is_none());
        assert_eq!(
            SpoilerBudget::for_sizes(2, 64, 64),
            Some(SpoilerBudget {
                labels: 2,
                records: 4096,
                replies: 262_144,
                depth: 127
            })
        );
    }

    #[test]
    fn query_and_each_resource_are_independent_refusals() {
        let mut moving = Steps::empty(1).unwrap();
        assert!(moving.connect(0, 0));
        let left = [moving];
        let right = [Steps::empty(1).unwrap()];
        let records = [Challenge {
            left: 0,
            right: 0,
            label: 0,
            from_left: true,
            target: 0,
            replies_start: 0,
            replies_len: 0,
            depth: 1,
        }];
        let graph = Spoiler {
            challenges: &records,
            replies: &[],
            root: 0,
        };
        let query = SpoilerQuery { left: 0, right: 0 };
        let budget = SpoilerBudget::for_sizes(1, 1, 1).unwrap();
        assert_eq!(
            graph.check_with_budget(&left, &right, query, budget),
            Ok(Verdict::Apart { depth: 1 })
        );
        assert_eq!(
            graph.check_with_budget(&left, &right, SpoilerQuery { left: 1, right: 0 }, budget),
            Err(SpoilerRefusal::Query)
        );
        for (resource, limit) in [
            (
                SpoilerResource::Labels,
                SpoilerBudget {
                    labels: 0,
                    ..budget
                },
            ),
            (
                SpoilerResource::Records,
                SpoilerBudget {
                    records: 0,
                    ..budget
                },
            ),
            (SpoilerResource::Depth, SpoilerBudget { depth: 0, ..budget }),
        ] {
            assert_eq!(
                graph.check_with_budget(&left, &right, query, limit),
                Err(SpoilerRefusal::Resource {
                    resource,
                    supplied: 1,
                    limit: 0
                })
            );
        }
        let padded = Spoiler {
            replies: &[usize::MAX],
            ..graph
        };
        assert_eq!(
            padded.check_with_budget(
                &left,
                &right,
                query,
                SpoilerBudget {
                    replies: 0,
                    ..budget
                }
            ),
            Err(SpoilerRefusal::Resource {
                resource: SpoilerResource::Replies,
                supplied: 1,
                limit: 0
            })
        );
        assert_eq!(
            graph.check_with_budget(&right, &right, query, budget),
            Ok(Verdict::Invalid {
                record: 0,
                fault: super::super::Fault::Target
            })
        );
        let missing = Spoiler {
            root: usize::MAX,
            ..graph
        };
        assert_eq!(
            missing.check_with_budget(&left, &right, query, budget),
            Ok(Verdict::Malformed(Shape::Root))
        );
    }
}
