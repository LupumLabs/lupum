use super::*;

proptest! {
    /// The ternary majority term is the coordinatewise median: its two
    /// spellings agree (the distributivity signature), it is symmetric,
    /// it absorbs a repeated argument, and it sits between the meet and
    /// the join. Birkhoff--Kiss (1947) named the operation; the pin
    /// re-derives it over the shipped doors (ruling R-110).
    #[test]
    fn prop_the_median_is_the_coordinatewise_majority(
        a in arb_cut(),
        b in arb_cut(),
        c in arb_cut(),
    ) {
        let m = median(&a, &b, &c);
        prop_assert_eq!(&m, &median_dual(&a, &b, &c));
        prop_assert_eq!(
            &m,
            &statistic_by_coordinate(&[a.clone(), b.clone(), c.clone()], 2)
        );
        prop_assert_eq!(&m, &median(&b, &c, &a));
        prop_assert_eq!(&m, &median(&c, &a, &b));
        prop_assert_eq!(&m, &median(&b, &a, &c));
        prop_assert_eq!(&median(&a, &a, &b), &a);
        let meet = a.meet(&b).meet(&c);
        let join = a.merge(&b).merge(&c);
        prop_assert!(leq(&meet, &m));
        prop_assert!(leq(&m, &join));
    }

    /// Every order statistic is one lattice term: the join-of-meets and
    /// meet-of-joins spellings and the sorted coordinatewise read agree;
    /// the family is monotone in rank and in every argument; and the
    /// extreme ranks are the profile's meet and join. This is
    /// Goodstein's normal form read through the product-of-chains
    /// coordinates the version vector already is.
    #[test]
    fn prop_the_order_statistics_are_lattice_terms(
        profile in prop::collection::vec(arb_cut(), 1..=5),
        extra in arb_cut(),
        which in any::<prop::sample::Index>(),
    ) {
        let n = profile.len();
        let mut previous: Option<Cut> = None;
        for k in 1..=n {
            let statistic = statistic_term(&profile, k);
            prop_assert_eq!(&statistic, &statistic_term_dual(&profile, k));
            prop_assert_eq!(&statistic, &statistic_by_coordinate(&profile, k));
            if let Some(lower) = previous {
                prop_assert!(leq(&lower, &statistic));
            }
            previous = Some(statistic);
        }
        let meet = profile
            .iter()
            .skip(1)
            .fold(profile[0].clone(), |held, cut| held.meet(cut));
        let join = profile
            .iter()
            .skip(1)
            .fold(profile[0].clone(), |held, cut| held.merge(cut));
        prop_assert_eq!(&statistic_term(&profile, 1), &meet);
        prop_assert_eq!(&statistic_term(&profile, n), &join);

        let mut raised = profile.clone();
        let position = which.index(n);
        raised[position] = raised[position].merge(&extra);
        for k in 1..=n {
            prop_assert!(leq(&statistic_term(&profile, k), &statistic_term(&raised, k)));
        }
    }

    /// The honest-hull envelope on the cut lattice: with at most `f`
    /// corrupted members of a profile of `n >= 2f + 1`, the `(f+1)`-th
    /// and `(n-f)`-th smallest statistics sit between the honest meet
    /// and the honest join, whatever the corrupted members say, and at
    /// `n = 2f + 1` the bracket collapses to the quorum median. The
    /// Boolean trilogy pins the same envelope exact and uniquely forced;
    /// the quorum-median note carries the lifting proof.
    #[test]
    fn prop_the_quorum_statistics_stay_in_the_honest_hull(
        all in prop::collection::vec(arb_cut(), 3..=7),
        liars in prop::collection::vec(arb_cut(), 2),
    ) {
        let n = all.len();
        let ceiling = 2usize.min((n - 1) / 2);
        for faults in 1..=ceiling {
            let mut profile = all.clone();
            profile[..faults].clone_from_slice(&liars[..faults]);
            let honest = &all[faults..];
            let honest_meet = honest
                .iter()
                .skip(1)
                .fold(honest[0].clone(), |held, cut| held.meet(cut));
            let honest_join = honest
                .iter()
                .skip(1)
                .fold(honest[0].clone(), |held, cut| held.merge(cut));
            let low = statistic_term(&profile, faults + 1);
            let high = statistic_term(&profile, n - faults);
            prop_assert!(leq(&honest_meet, &low));
            prop_assert!(leq(&low, &high));
            prop_assert!(leq(&high, &honest_join));
            if n == 2 * faults + 1 {
                prop_assert_eq!(&low, &high);
            }
        }
    }

    /// The shipped watermark is the first order statistic of its
    /// family's testimony: the N-of-N meet is the `k = 1` endpoint of
    /// the quorum family, R-83's chosen certification grade. A
    /// quorum-shaped read is a sibling on the same axis, never a
    /// revision of that choice (ruling R-110).
    #[test]
    fn prop_the_watermark_is_the_first_order_statistic(
        vectors in prop::collection::vec(arb_vv(), 1..=5),
    ) {
        let count = u32::try_from(vectors.len()).expect("model families stay small");
        let roster: Vec<u32> = (1..=count).collect();
        let mut stability = Stability::new(roster.iter().copied());
        for (station, vector) in roster.iter().zip(&vectors) {
            stability
                .report(crate::metis::Vouched::trust(*station, vector))
                .expect("the roster names its stations");
        }
        let profile: Vec<Cut> = vectors.iter().cloned().map(Cut::from_witnessed).collect();
        let first = statistic_term(&profile, 1);
        prop_assert_eq!(&stability.watermark(), first.as_vector());
    }

    /// Every order statistic of walked witnesses over one shared history
    /// is causally closed: the statistic is a term in `meet` and
    /// `merge`, the two R-98 doors that preserve closure, so closure
    /// survives the whole quorum family, and the result agrees with the
    /// sorted coordinatewise read. The composition holds exactly here,
    /// over same-history witnesses; the disjointness exhibit above
    /// shows it failing over merely gap-free reports.
    #[test]
    fn prop_every_order_statistic_of_witnesses_is_closed(
        (history, masks) in arb_history_with_profile(),
    ) {
        let witnesses: Vec<ClosedCut> = masks
            .iter()
            .map(|mask| witness_of(&history, mask))
            .collect();
        let profile: Vec<Cut> = witnesses
            .iter()
            .map(|witness| witness.as_cut().clone())
            .collect();
        for k in 1..=witnesses.len() {
            let statistic = closed_statistic_term(&witnesses, k);
            prop_assert!(is_causally_closed(statistic.as_vector(), &history));
            prop_assert_eq!(
                statistic.as_cut(),
                &statistic_by_coordinate(&profile, k)
            );
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// The interval's cover graph is a median graph: graph distance is
    /// the `L1` distance between cut vectors, the majority term of any
    /// three reachable cuts is reachable, and it is the unique member
    /// lying on a geodesic between every pair, with the walked witnesses
    /// computing it in the R-98 constructor set. This is the
    /// Birkhoff--Kiss / Avann correspondence over the shipped type, the
    /// S386 hypercube geometry one floor down.
    #[test]
    fn prop_the_cover_graph_is_a_median_graph(
        history in arb_small_history(),
        picks in prop::collection::vec(any::<prop::sample::Index>(), 3),
    ) {
        let whole = CausalHistory::try_new(ClosedCut::bottom(), &history, BUDGET)
            .expect("a generated history validates above bottom");
        let family = feasible_family(&whole);
        let members: Vec<(&Feasible, &ClosedCut)> = family.iter().collect();
        let sets: Vec<&Feasible> = members.iter().map(|(set, _)| *set).collect();

        let a = picks[0].index(members.len());
        let b = picks[1].index(members.len());
        let c = picks[2].index(members.len());

        // The lattice median of the three witnesses, R-98 doors only,
        // is the walked witness of the event-level majority.
        let m = closed_median(members[a].1, members[b].1, members[c].1);
        let majority = majority_of(members[a].0, members[b].0, members[c].0);
        let witness = family
            .get(&majority)
            .expect("the majority of reachable cuts is reachable");
        prop_assert_eq!(witness, &m);

        // Graph distance is the vector L1 distance.
        let from_a = graph_distances(&sets, a);
        let from_b = graph_distances(&sets, b);
        let from_c = graph_distances(&sets, c);
        prop_assert_eq!(from_a[b], l1_distance(members[a].1, members[b].1));
        prop_assert_eq!(from_b[c], l1_distance(members[b].1, members[c].1));
        prop_assert_eq!(from_c[a], l1_distance(members[c].1, members[a].1));

        // The median is the unique member on a geodesic between every
        // pair: the median-graph condition itself.
        let mut on_all: Vec<usize> = Vec::new();
        for candidate in 0..members.len() {
            let ab = from_a[candidate] + from_b[candidate] == from_a[b];
            let bc = from_b[candidate] + from_c[candidate] == from_b[c];
            let ca = from_c[candidate] + from_a[candidate] == from_c[a];
            if ab && bc && ca {
                on_all.push(candidate);
            }
        }
        prop_assert_eq!(on_all.len(), 1, "one median per triple");
        prop_assert_eq!(members[on_all[0]].0, &majority);
    }
}
