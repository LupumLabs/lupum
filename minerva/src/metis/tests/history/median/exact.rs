use super::*;

/// One `arity`-ary Boolean operation as a truth table: bit `corner` of
/// `table` is the output at that input corner.
fn corner_output(table: u32, corner: u32) -> bool {
    table & (1 << corner) != 0
}

/// Whether `table` keeps every profile inside its honest hull when any
/// `faults` inputs may lie: at every corner, for every honest set the
/// fault budget allows, the output sits between the honest meet and the
/// honest join.
fn is_hull_valid(table: u32, arity: u32, faults: u32) -> bool {
    let full = (1u32 << arity) - 1;
    (0..=full).all(|corner| {
        let output = corner_output(table, corner);
        (0..=full)
            .filter(|corrupt| corrupt.count_ones() <= faults)
            .all(|corrupt| {
                let honest = full & !corrupt;
                let honest_meet = corner & honest == honest;
                let honest_join = corner & honest != 0;
                (!honest_meet || output) && (honest_join || !output)
            })
    })
}

/// The `threshold`-of-`arity` operation: output 1 exactly when at least
/// `threshold` inputs are 1. The `k`-th smallest order statistic is the
/// `(arity - k + 1)` threshold.
pub(in crate::metis::tests::history) fn threshold_table(arity: u32, threshold: u32) -> u32 {
    let full = (1u32 << arity) - 1;
    let mut table = 0u32;
    for corner in 0..=full {
        if corner.count_ones() >= threshold {
            table |= 1 << corner;
        }
    }
    table
}

/// The Boolean dual: complement the inputs, then the output.
pub(super) fn dual_table(table: u32, arity: u32) -> u32 {
    let full = (1u32 << arity) - 1;
    let mut dual = 0u32;
    for corner in 0..=full {
        if !corner_output(table, full & !corner) {
            dual |= 1 << corner;
        }
    }
    dual
}

/// Whether every pair of `threshold`-sized coalitions of `arity` members
/// intersects: the coterie condition, checked by enumeration.
fn thresholds_intersect(arity: u32, threshold: u32) -> bool {
    let full = (1u32 << arity) - 1;
    (0..=full).all(|left| {
        (0..=full).all(|right| {
            left.count_ones() < threshold || right.count_ones() < threshold || left & right != 0
        })
    })
}

// --- The conflict-boundary model: binary conflict as represented fact. ---

/// A binary-conflict event structure at model grade: conjunctive causes
/// plus a symmetric conflict relation. The S379 exhibits carried single
/// families; this model carries whole configuration families, so the
/// aggregation boundary laws can quantify over profiles.
struct ConflictModel {
    /// Number of events; members are `0..events`.
    events: usize,
    /// Strict causes of each event, conjunctive.
    causes: Vec<Vec<usize>>,
    /// Symmetric conflict pairs.
    conflicts: Vec<(usize, usize)>,
}

impl ConflictModel {
    /// Whether `set` is a configuration: down-closed and conflict-free.
    fn is_configuration(&self, set: &BTreeSet<usize>) -> bool {
        set.iter()
            .all(|&member| self.causes[member].iter().all(|cause| set.contains(cause)))
            && self
                .conflicts
                .iter()
                .all(|&(left, right)| !(set.contains(&left) && set.contains(&right)))
    }

    /// Enumerates every configuration.
    fn configurations(&self) -> Vec<BTreeSet<usize>> {
        (0u32..(1u32 << self.events))
            .filter_map(|choice| {
                let set: BTreeSet<usize> = (0..self.events)
                    .filter(|&event| choice & (1 << event) != 0)
                    .collect();
                self.is_configuration(&set).then_some(set)
            })
            .collect()
    }
}

/// The model catalog the boundary laws quantify over: the S379 conflict
/// pair, conflict beneath dependents, two conflicts crossing a shared
/// cause, and a conflict-free control.
fn conflict_models() -> Vec<ConflictModel> {
    alloc::vec![
        ConflictModel {
            events: 2,
            causes: alloc::vec![alloc::vec![], alloc::vec![]],
            conflicts: alloc::vec![(0, 1)],
        },
        ConflictModel {
            events: 4,
            causes: alloc::vec![alloc::vec![], alloc::vec![], alloc::vec![0], alloc::vec![1]],
            conflicts: alloc::vec![(0, 1)],
        },
        ConflictModel {
            events: 5,
            causes: alloc::vec![
                alloc::vec![],
                alloc::vec![0],
                alloc::vec![0],
                alloc::vec![],
                alloc::vec![]
            ],
            conflicts: alloc::vec![(1, 2), (3, 4)],
        },
        ConflictModel {
            events: 3,
            causes: alloc::vec![alloc::vec![], alloc::vec![0], alloc::vec![0]],
            conflicts: alloc::vec![],
        },
    ]
}

/// The events carried by at least `threshold` members of a profile.
fn threshold_union(profile: &[&BTreeSet<usize>], threshold: usize) -> BTreeSet<usize> {
    let mut counts: BTreeMap<usize, usize> = BTreeMap::new();
    for set in profile {
        for &event in *set {
            *counts.entry(event).or_insert(0) += 1;
        }
    }
    counts
        .into_iter()
        .filter_map(|(event, supporters)| (supporters >= threshold).then_some(event))
        .collect()
}

/// Whether every member of `coalition` is a supporter.
fn is_backed(coalition: u32, supporters: u32) -> bool {
    coalition & supporters == coalition
}

/// The coalition aggregate: the events whose supporter set contains a
/// winning coalition. `winning` holds coalition bitmasks over profile
/// positions; up-closure is not assumed.
fn coalition_union(profile: &[&BTreeSet<usize>], winning: &[u32]) -> BTreeSet<usize> {
    let mut carried: BTreeSet<usize> = BTreeSet::new();
    for set in profile {
        carried.extend(set.iter().copied());
    }
    carried
        .into_iter()
        .filter(|event| {
            let mut supporters = 0u32;
            for (position, set) in profile.iter().enumerate() {
                if set.contains(event) {
                    supporters |= 1 << position;
                }
            }
            winning
                .iter()
                .any(|&coalition| is_backed(coalition, supporters))
        })
        .collect()
}

// --- Exact model exhibits: the envelope trilogy and the boundary. ---

/// The envelope theorem at Boolean-corner grade, exact by enumeration.
/// Below the majority threshold (`n = 2f`) no operation of any kind
/// keeps every profile in its honest hull; at `n = 2f + 1` exactly one
/// of all `2^(2^n)` operations does, and it is the majority, the quorum
/// median's corner data; above it (`n = 2f + 2`) the valid operations
/// are exactly the pointwise envelope between the `(f+1)`-th and
/// `(n-f)`-th smallest statistics. The quorum-median note carries the
/// lattice-level proof this trilogy anchors (ruling R-110).
#[test]
fn test_the_boolean_corner_trilogy_forces_the_quorum_median() {
    // n = 2, f = 1: the two candidate corrupt sets force contradictory
    // outputs, so validity is unsatisfiable.
    assert!((0u32..(1 << 4)).all(|table| !is_hull_valid(table, 2, 1)));

    // n = 3, f = 1: one survivor among all 256 operations, the majority.
    let survivors: Vec<u32> = (0u32..(1 << 8))
        .filter(|&table| is_hull_valid(table, 3, 1))
        .collect();
    assert_eq!(survivors, alloc::vec![threshold_table(3, 2)]);

    // n = 4, f = 1: the survivors are exactly the envelope between the
    // second and third smallest statistics, 2^6 of them (one free choice
    // per two-one corner).
    let least = threshold_table(4, 3);
    let greatest = threshold_table(4, 2);
    let survivors: Vec<u32> = (0u32..(1 << 16))
        .filter(|&table| is_hull_valid(table, 4, 1))
        .collect();
    let envelope: Vec<u32> = (0u32..(1 << 16))
        .filter(|&table| table & least == least && table & greatest == table)
        .collect();
    assert_eq!(survivors.len(), 64);
    assert_eq!(survivors, envelope);
}

/// Boolean duality swaps the `k`-th and `(n - k + 1)`-th smallest
/// statistics, so the odd-profile median is the unique self-dual
/// threshold and even arities have none; and a threshold's coalitions
/// pairwise intersect exactly when it is a strict majority, the coterie
/// condition. The lattice laws above inherit both facts through the
/// corner data.
#[test]
fn test_duality_and_intersection_single_out_the_majorities() {
    for arity in 2u32..=5 {
        for k in 1..=arity {
            let statistic = threshold_table(arity, arity - k + 1);
            assert_eq!(dual_table(statistic, arity), threshold_table(arity, k));
        }
        let self_dual: Vec<u32> = (1..=arity)
            .filter(|&threshold| {
                let table = threshold_table(arity, threshold);
                dual_table(table, arity) == table
            })
            .collect();
        if arity % 2 == 1 {
            assert_eq!(self_dual, alloc::vec![arity.div_ceil(2)]);
        } else {
            assert!(
                self_dual.is_empty(),
                "even arities have no self-dual threshold"
            );
        }
        for threshold in 1..=arity {
            assert_eq!(
                thresholds_intersect(arity, threshold),
                2 * threshold > arity,
                "the intersecting thresholds are the strict majorities"
            );
        }
    }
}

/// Conflict spares the majority: over every model in the catalog and
/// every profile of three configurations, the events a majority carries
/// form a configuration, so the median survives where the S379 union
/// tripwire already failed. The five-member law extends the same claim
/// to the three-of-five quorum on the richest model.
#[test]
fn test_the_majority_of_configurations_is_a_configuration() {
    for model in conflict_models() {
        let configurations = model.configurations();
        for a in &configurations {
            for b in &configurations {
                for c in &configurations {
                    let majority = threshold_union(&[a, b, c], 2);
                    assert!(
                        model.is_configuration(&majority),
                        "a two-of-three majority stays a configuration"
                    );
                }
            }
        }
    }

    let model = &conflict_models()[2];
    let configurations = model.configurations();
    for a in &configurations {
        for b in &configurations {
            for c in &configurations {
                for d in &configurations {
                    for e in &configurations {
                        let majority = threshold_union(&[a, b, c, d, e], 3);
                        assert!(
                            model.is_configuration(&majority),
                            "a three-of-five majority stays a configuration"
                        );
                    }
                }
            }
        }
    }
}

/// The necessity half: at or below half support the aggregate leaks both
/// sides of a conflict. Two disjoint winning coalitions produce an
/// infeasible output on the bare conflict pair, the brief's two-event
/// schedule, and the `k = n/2` threshold is its symmetric instance.
#[test]
fn test_a_minority_threshold_leaks_the_conflict() {
    let model = &conflict_models()[0];
    let left = BTreeSet::from([0]);
    let right = BTreeSet::from([1]);

    let leaked = threshold_union(&[&left, &left, &right, &right], 2);
    assert!(
        !model.is_configuration(&leaked),
        "half support admits both sides of a conflict"
    );

    let joined = threshold_union(&[&left, &right], 1);
    assert!(!model.is_configuration(&joined), "the join leaks at once");

    let disjoint: Vec<u32> = alloc::vec![0b0011, 0b1100];
    let leaked = coalition_union(&[&left, &left, &right, &right], &disjoint);
    assert!(
        !model.is_configuration(&leaked),
        "disjoint winning coalitions leak the conflict"
    );
}

/// The coalition condition is exact, exhaustively over three
/// reporters: every nonempty winning family over `{0, 1, 2}` is
/// classified, a pairwise-intersecting family keeps every profile of
/// configurations inside the family across the whole model catalog,
/// and a family holding two disjoint winning coalitions leaks the bare
/// conflict pair on the constructive profile. Both directions of the
/// characterization at model grade; the general-arity statement is
/// prose-proved in the quorum-median note, and the four-reporter
/// exhibit below carries one larger-arity representative.
#[test]
fn test_intersecting_coalitions_are_exactly_the_safe_families() {
    let conflict = &conflict_models()[0];
    let left = BTreeSet::from([0]);
    let right = BTreeSet::from([1]);
    let empty = BTreeSet::new();

    for encoded in 1u32..(1 << 7) {
        let family: Vec<u32> = (1u32..8)
            .filter(|&coalition| encoded & (1 << (coalition - 1)) != 0)
            .collect();
        let intersecting = family
            .iter()
            .all(|&one| family.iter().all(|&other| one & other != 0));

        if intersecting {
            for model in conflict_models() {
                let configurations = model.configurations();
                for a in &configurations {
                    for b in &configurations {
                        for c in &configurations {
                            let carried = coalition_union(&[a, b, c], &family);
                            assert!(
                                model.is_configuration(&carried),
                                "an intersecting family cannot assemble a conflict"
                            );
                        }
                    }
                }
            }
        } else {
            let (one, other) = family
                .iter()
                .flat_map(|&one| family.iter().map(move |&other| (one, other)))
                .find(|&(one, other)| one & other == 0)
                .expect("a non-intersecting family holds a disjoint pair");
            let profile: Vec<&BTreeSet<usize>> = (0..3)
                .map(|position| {
                    if one & (1 << position) != 0 {
                        &left
                    } else if other & (1 << position) != 0 {
                        &right
                    } else {
                        &empty
                    }
                })
                .collect();
            let leaked = coalition_union(&profile, &family);
            assert!(
                !conflict.is_configuration(&leaked),
                "disjoint winning coalitions leak the conflict"
            );
        }
    }
}

/// The larger-arity representative beyond the exhaustive three-reporter
/// characterization: one four-reporter winning family that is
/// intersecting, not a threshold, and not a dictatorship, checked over
/// every profile of the model catalog.
#[test]
fn test_intersecting_coalitions_keep_configurations() {
    // Every three-of-four coalition plus one privileged pair.
    let winning: Vec<u32> = alloc::vec![0b0111, 0b1011, 0b1101, 0b1110, 0b0011];
    for left in &winning {
        for right in &winning {
            assert!(left & right != 0, "the exhibit family is intersecting");
        }
    }
    for model in conflict_models() {
        let configurations = model.configurations();
        for a in &configurations {
            for b in &configurations {
                for c in &configurations {
                    for d in &configurations {
                        let carried = coalition_union(&[a, b, c, d], &winning);
                        assert!(
                            model.is_configuration(&carried),
                            "an intersecting family cannot assemble a conflict"
                        );
                    }
                }
            }
        }
    }
}

/// The S379 disjunctive-enablement family kills the median too: with
/// "`e` needs `a` *or* `b`", the majority of `{a, e}`, `{b, e}`, and the
/// empty configuration is the bare `{e}`, which no single enabler
/// admits. Conflict spares the median (the exhaustive law above);
/// disjunctive enablement does not, which is the aggregation face of the
/// gate algebra's refused `Or`.
#[test]
fn test_disjunctive_enablement_breaks_the_median() {
    let family: BTreeSet<BTreeSet<u8>> = [
        BTreeSet::new(),
        BTreeSet::from(*b"a"),
        BTreeSet::from(*b"b"),
        BTreeSet::from(*b"ab"),
        BTreeSet::from(*b"ae"),
        BTreeSet::from(*b"be"),
        BTreeSet::from(*b"abe"),
    ]
    .into_iter()
    .collect();

    let left = BTreeSet::from(*b"ae");
    let right = BTreeSet::from(*b"be");
    let bottom = BTreeSet::new();
    let majority: BTreeSet<u8> = &(&(&left & &right) | &(&left & &bottom)) | &(&right & &bottom);

    assert_eq!(majority, BTreeSet::from(*b"e"));
    assert!(
        !family.contains(&majority),
        "the pairwise intersections assemble an unenabled occurrence"
    );
}

/// The hull and closure guarantees are disjoint, and their marriage
/// needs same-history witnesses: a Byzantine profile of merely gap-free
/// reports can have a hull-valid median that omits a cross-station
/// cause. Station 2's event depends on station 1's; the honest reports
/// are the full cut and bottom, the corrupt report speaks station 2
/// alone (per-station gap-free, so a wire decode admits it, the R-97
/// division), and the per-station majority keeps the dependent event
/// while dropping its cause. This is why an eventual aggregation read
/// returns a `Cut` carrying the hull guarantee only, and why
/// `ClosedCut` refuses every door from a bare report (R-95, R-98): the
/// envelope theorem prices lies inside the fault budget, and closure
/// is a separate fact about one shared history that no report profile
/// establishes by itself.
#[test]
fn test_a_hull_valid_median_of_gap_free_reports_need_not_be_closed() {
    let history = build_history(2, &[(0, alloc::vec![]), (1, alloc::vec![0])]);
    let honest_full = Cut::from_witnessed(vv(&[(1, 1), (2, 1)]));
    let honest_bottom = Cut::bottom();
    let corrupt = Cut::from_witnessed(vv(&[(2, 1)]));

    let m = median(&honest_full, &honest_bottom, &corrupt);

    // Inside the honest hull, exactly as the envelope theorem promises.
    assert!(leq(&honest_full.meet(&honest_bottom), &m));
    assert!(leq(&m, &honest_full.merge(&honest_bottom)));

    // Yet not causally closed: the dependent event survives its own
    // per-station majority while its cause loses a different one.
    assert_eq!(m.as_vector(), &vv(&[(2, 1)]));
    assert!(
        !is_causally_closed(m.as_vector(), &history),
        "the hull does not imply closure"
    );
}
