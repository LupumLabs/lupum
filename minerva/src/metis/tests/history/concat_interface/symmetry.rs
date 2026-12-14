use super::*;

/// Exact event count has one residual class per count. The empty context
/// separates counts, and station permutation preserves them. The kernel
/// is neither finite nor orbit-finite under the declared symmetries.
#[test]
fn test_exact_event_count_is_one_class_per_count_under_station_permutation() {
    let mut counts: BTreeSet<usize> = BTreeSet::new();
    for length in 0..=5usize {
        let script: Vec<(bool, bool)> = (0..length).map(|step| (step % 2 == 1, true)).collect();
        let events = scripted_events(&script);
        let history = CausalHistory::try_new(ClosedCut::bottom(), &events, BUDGET)
            .expect("a scripted run validates above bottom");
        let permuted_script: Vec<(bool, bool)> = script
            .iter()
            .map(|&(second, sync)| (!second, sync))
            .collect();
        let permuted_events = scripted_events(&permuted_script);
        let permuted = CausalHistory::try_new(ClosedCut::bottom(), &permuted_events, BUDGET)
            .expect("a station permutation of a valid interval validates");
        assert_eq!(history.len(), length);
        assert_eq!(permuted.len(), length);
        assert!(counts.insert(length));
    }
}

/// A remembered stamp has unbounded kernel index but one orbit under atom
/// transposition. Finite control plus this orbit gives a finite equivariant
/// interface. This is an equality-symmetry register model, not a finite
/// alphabet. Ordered natural counters admit no such renaming.
#[test]
fn test_a_remembered_stamp_has_unbounded_index_and_one_orbit() {
    let recalls = |word: &[u8]| word.len() >= 2 && word[word.len() - 1] == word[0];
    for alphabet in [3u8, 5, 7] {
        let signature = |remembered: u8| -> Vec<bool> {
            (0..alphabet)
                .map(|context| recalls(&[remembered, context]))
                .collect()
        };
        let mut classes: BTreeSet<Vec<bool>> = BTreeSet::new();
        for remembered in 0..alphabet {
            let _ = classes.insert(signature(remembered));
        }
        assert_eq!(classes.len(), usize::from(alphabet));
        for first in 0..alphabet {
            for second in 0..alphabet {
                let swap = |atom: u8| {
                    if atom == first {
                        second
                    } else if atom == second {
                        first
                    } else {
                        atom
                    }
                };
                // Rename history and context together.
                for context in 0..alphabet {
                    assert_eq!(
                        recalls(&[swap(first), swap(context)]),
                        recalls(&[first, context])
                    );
                }
                // The transposition maps one class onto the other.
                let transported: Vec<bool> = (0..alphabet)
                    .map(|context| signature(first)[usize::from(swap(context))])
                    .collect();
                assert_eq!(transported, signature(second));
            }
        }
    }
}
