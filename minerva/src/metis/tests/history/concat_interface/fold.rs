use super::*;

/// Builds two concurrent openers followed by two concurrent closers.
fn diamond_events() -> [Event<u32>; 4] {
    [
        event(1, 1, &[(1, 1)], 10),
        event(2, 2, &[(2, 1)], 20),
        event(3, 1, &[(1, 2), (2, 1)], 30),
        event(4, 2, &[(1, 1), (2, 2)], 40),
    ]
}

/// Composite, fragment, and continuation words.
type WordFamilies = (BTreeSet<Vec<u32>>, BTreeSet<Vec<u32>>, BTreeSet<Vec<u32>>);

/// Collects the diamond's composite, fragment, and continuation words.
fn diamond_word_families(events: &[Event<u32>; 4]) -> WordFamilies {
    let composite = CausalHistory::try_new(ClosedCut::bottom(), events, BUDGET)
        .expect("the diamond validates above bottom");
    let fragment = CausalHistory::try_new(ClosedCut::bottom(), [&events[0], &events[1]], BUDGET)
        .expect("the openers validate above bottom");
    let continuation =
        CausalHistory::try_new(fragment.tip().clone(), [&events[2], &events[3]], BUDGET)
            .expect("the closers validate above the witnessed cut");
    (
        schedule_words(&composite),
        schedule_words(&fragment),
        schedule_words(&continuation),
    )
}

/// No single fragment word summarizes a schedule-dependent fold. The
/// composite factors through the middle cut, but either fragment value
/// reconstructs only a strict subset of the raw word behaviors.
#[test]
fn test_a_single_value_cannot_summarize_a_schedule_dependent_fold() {
    let events = diamond_events();
    let (composite_words, fragment_words, continuation_words) = diamond_word_families(&events);
    assert_eq!(composite_words.len(), 4);
    assert_eq!(fragment_words.len(), 2);

    let product: BTreeSet<Vec<u32>> = fragment_words
        .iter()
        .flat_map(|prefix| {
            continuation_words
                .iter()
                .map(move |suffix| joined(prefix, suffix))
        })
        .collect();
    assert_eq!(product, composite_words);

    for value in &fragment_words {
        let summarized: BTreeSet<Vec<u32>> = continuation_words
            .iter()
            .map(|suffix| joined(value, suffix))
            .collect();
        assert!(summarized.is_subset(&composite_words));
        assert!(summarized.len() < composite_words.len());
    }
}

/// Endpoint plus one value is exact if and only if the fold is cut-invariant
/// modulo the observation for each continuation. Sorting makes the two fragment
/// values observationally equal under every fixed continuation, although
/// their raw values differ. Raw cut-invariance remains sufficient, but is
/// not necessary. the per-schedule counterexample does not summarize the
/// hidden fragment. The next test shows why aggregate equality is weaker.
#[test]
fn test_endpoint_plus_value_is_exact_modulo_the_observation() {
    let events = diamond_events();
    let (composite_words, fragment_words, continuation_words) = diamond_word_families(&events);
    assert_eq!(fragment_words.len(), 2);

    let observed = |word: &[u32]| {
        let mut sorted = word.to_vec();
        sorted.sort_unstable();
        sorted
    };
    let composite_observations: BTreeSet<Vec<u32>> =
        composite_words.iter().map(|word| observed(word)).collect();
    assert_eq!(composite_observations.len(), 1);

    for left in &fragment_words {
        for right in &fragment_words {
            for suffix in &continuation_words {
                assert_eq!(
                    observed(&joined(left, suffix)),
                    observed(&joined(right, suffix))
                );
            }
        }
    }
    for value in &fragment_words {
        let summarized: BTreeSet<Vec<u32>> = continuation_words
            .iter()
            .map(|suffix| observed(&joined(value, suffix)))
            .collect();
        assert_eq!(summarized, composite_observations);
    }
}

/// Aggregate equality does not imply context-by-context equality. Either
/// fragment value reproduces the full Boolean result set, but the values
/// disagree under each fixed continuation.
#[test]
fn test_aggregate_exactness_is_weaker_than_the_context_by_context_law() {
    let fragments: [Vec<u32>; 2] = [alloc::vec![0], alloc::vec![1]];
    let continuations: [Vec<u32>; 2] = [alloc::vec![0], alloc::vec![1]];
    let matches = |word: &[u32]| word.first() == word.last();

    let composite: BTreeSet<bool> = fragments
        .iter()
        .flat_map(|fragment| {
            continuations
                .iter()
                .map(move |continuation| matches(&joined(fragment, continuation)))
        })
        .collect();
    assert_eq!(composite.len(), 2);
    for value in &fragments {
        let aggregate: BTreeSet<bool> = continuations
            .iter()
            .map(|continuation| matches(&joined(value, continuation)))
            .collect();
        assert_eq!(aggregate, composite);
    }
    for continuation in &continuations {
        assert_ne!(
            matches(&joined(&fragments[0], continuation)),
            matches(&joined(&fragments[1], continuation))
        );
    }
}

/// Exact count adds one residual class per value. Threshold saturation is
/// a continuation congruence with `cap + 2` classes.
#[test]
fn test_exact_elapsed_count_never_quotients_and_saturation_does() {
    const CAP: u64 = 3;
    let saturate = |value: u64| if value <= CAP { value } else { CAP + 1 };
    let mut exact: BTreeSet<u64> = BTreeSet::new();
    let mut saturated: BTreeSet<u64> = BTreeSet::new();
    for value in 0..=8u64 {
        let _ = exact.insert(value);
        let _ = saturated.insert(saturate(value));
    }
    assert_eq!(exact.len(), 9);
    assert_eq!(saturated.len(), 5);
    for left in 0..=8u64 {
        for right in 0..=8u64 {
            if saturate(left) == saturate(right) {
                for effect in 0..=8u64 {
                    assert_eq!(saturate(left + effect), saturate(right + effect));
                }
            }
        }
    }
}
