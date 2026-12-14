use super::*;

#[test]
fn completion_requires_every_event_and_retains_the_word() {
    let events = [Selection::Silent, Selection::Silent];
    let tables = Tables {
        outputs: &[],
        inputs: &[],
        events: &events,
        prerequisites: &[],
    };
    let (configuration, _) = tables.check(usize::MAX).unwrap();
    with_registry(configuration, |registry| {
        for word in [&[][..], &[0][..], &[1][..]] {
            let (prefix, _) = registry.replay(word, usize::MAX).unwrap();
            assert_eq!(
                registry.complete(prefix).err(),
                Some(IncompleteExecution {
                    executed: word.len(),
                    events: 2,
                })
            );
        }
        for word in [[0, 1], [1, 0]] {
            let (prefix, remaining) = registry.replay(&word, 3).unwrap();
            assert_eq!(remaining, 0);
            let complete = registry.complete(prefix).unwrap();
            assert_eq!(complete.events(), word);
            assert_eq!(complete.into_prefix().events(), word);
        }
        assert!(registry.replay(&[0, 0], usize::MAX).is_err());
    });
}

#[test]
fn an_empty_registry_has_a_complete_empty_execution() {
    let tables = Tables {
        outputs: &[],
        inputs: &[],
        events: &[],
        prerequisites: &[],
    };
    let (configuration, _) = tables.check(0).unwrap();
    with_registry(configuration, |registry| {
        let (prefix, _) = registry.replay(&[], 0).unwrap();
        assert!(registry.complete(prefix).unwrap().events().is_empty());
    });
}
