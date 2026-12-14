use super::*;

/// Concatenation admits the evidence union at the summed budget and
/// refuses it at either unit budget. The dependent tail makes the whole
/// schedule family equal to the segment concatenations. R-103 owns the
/// independent tail's straddling schedules. Congruence concerns properties
/// of the composite value. The unbounded and residual-graded families
/// discharge R-122; one fixed budget does not.
#[test]
fn test_concatenation_is_admitted_at_the_summed_budget_and_refused_at_one() {
    let tight = HistoryBudget::new(1);
    let opener = event(1, 1, &[(1, 1)], 0);
    let closer = event(2, 2, &[(1, 1), (2, 1)], 0);
    let head = CausalHistory::try_new(ClosedCut::bottom(), [&opener], tight)
        .expect("one event fits the unit budget");
    let tail = CausalHistory::try_new(head.tip().clone(), [&closer], tight)
        .expect("one event fits the unit budget above the witnessed cut");
    assert_eq!(tip_coordinates(&tail), [1, 1]);

    let refused = CausalHistory::try_new(ClosedCut::bottom(), [&opener, &closer], tight);
    assert_eq!(
        refused.err(),
        Some(HistoryError::EvidenceBeyondBudget {
            retained: 2,
            max_events: 1,
        })
    );
    let summed = CausalHistory::try_new(
        ClosedCut::bottom(),
        [&opener, &closer],
        HistoryBudget::new(2),
    )
    .expect("the composite is admitted at the summed budget");
    assert_eq!(tip_coordinates(&summed), tip_coordinates(&tail));

    // Compare schedules, not only tips.
    let mut head_schedules = Vec::new();
    collect_schedules(&head.walk(), &mut Vec::new(), &mut head_schedules);
    let mut tail_schedules = Vec::new();
    collect_schedules(&tail.walk(), &mut Vec::new(), &mut tail_schedules);
    let mut composite_schedules = Vec::new();
    collect_schedules(&summed.walk(), &mut Vec::new(), &mut composite_schedules);
    let concatenations: Vec<Vec<Dot>> = head_schedules
        .iter()
        .flat_map(|prefix| {
            tail_schedules.iter().map(move |suffix| {
                let mut schedule = prefix.clone();
                schedule.extend_from_slice(suffix);
                schedule
            })
        })
        .collect();
    assert_eq!(composite_schedules, concatenations);
}

/// Concatenation requires one shared history. A foreign tail can validate
/// above the tip because the base summarizes its crossing claim. The
/// union revalidates that claim and returns `UndominatedClaim`. The
/// constructor enforces the R-95 caller-declared premise.
#[test]
fn test_a_foreign_tail_validates_above_the_tip_and_not_in_the_union() {
    let first = event(1, 2, &[(2, 1)], 0);
    let second = event(2, 1, &[(1, 1), (2, 1)], 0);
    let head = CausalHistory::try_new(ClosedCut::bottom(), [&first, &second], BUDGET)
        .expect("a dominated two-event head validates above bottom");
    assert_eq!(tip_coordinates(&head), [1, 1]);

    // The base summarizes the crossing claim.
    let foreign = event(3, 3, &[(1, 1), (3, 1)], 0);
    let tail = CausalHistory::try_new(head.tip().clone(), [&foreign], BUDGET)
        .expect("the base satisfies the crossing claim whole");
    assert_eq!(tail.len(), 1);

    // The union revalidates the claim.
    let union = CausalHistory::try_new(ClosedCut::bottom(), [&first, &second, &foreign], BUDGET);
    assert_eq!(
        union.err(),
        Some(HistoryError::UndominatedClaim {
            event: Dot::from_parts(3, 1).expect("a nonzero counter names a dot"),
            claimed: Dot::from_parts(1, 1).expect("a nonzero counter names a dot"),
        })
    );
}

/// Tests the third symbol from the end; short words are false.
fn third_from_end(word: &[bool]) -> bool {
    word.len() >= 3 && word[word.len() - 3]
}

/// Enumerates words through `length`, shortest first.
fn words_up_to(length: usize) -> Vec<Vec<bool>> {
    let mut words = Vec::new();
    for size in 0..=length {
        for mask in 0u32..(1u32 << size) {
            words.push((0..size).map(|bit| mask & (1 << bit) != 0).collect());
        }
    }
    words
}

/// The word model's fixed-budget contextual kernel.
fn budget_equivalent(left: &[bool], right: &[bool], budget: usize) -> bool {
    words_up_to(budget).iter().all(|context| {
        let mut left_word = left.to_vec();
        left_word.extend_from_slice(context);
        let mut right_word = right.to_vec();
        right_word.extend_from_slice(context);
        third_from_end(&left_word) == third_from_end(&right_word)
    })
}

/// One fixed-budget kernel is not a right congruence. The histories agree
/// at budget one. After one shared extension, a unit context separates
/// them. From the original tip, that context costs two.
#[test]
fn test_a_fixed_budget_kernel_breaks_exactly_at_the_budget_boundary() {
    let low = [false];
    let high = [true];
    assert!(budget_equivalent(&low, &high, 1));
    let low_extended = [false, false];
    let high_extended = [true, false];
    assert!(!budget_equivalent(&low_extended, &high_extended, 1));
    assert!(!budget_equivalent(&low, &high, 2));
}

proptest! {
    /// An extension of cost `d` carries budget-`r` equivalence into
    /// equivalence at the residual budget `r - d`.
    #[test]
    fn prop_the_graded_kernel_survives_extension_at_the_residual_budget(
        left in prop::collection::vec(any::<bool>(), 0..=4),
        right in prop::collection::vec(any::<bool>(), 0..=4),
        extension in prop::collection::vec(any::<bool>(), 0..=3),
        budget in 0usize..=3,
    ) {
        prop_assume!(extension.len() <= budget);
        if budget_equivalent(&left, &right, budget) {
            let mut left_extended = left;
            left_extended.extend_from_slice(&extension);
            let mut right_extended = right;
            right_extended.extend_from_slice(&extension);
            prop_assert!(budget_equivalent(
                &left_extended,
                &right_extended,
                budget - extension.len()
            ));
        }
    }
}
