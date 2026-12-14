//! Check a certificate about a missing retry transition and reject a forgery.

use issy::bisimulation::{Challenge, Fault, Spoiler, SpoilerBudget, SpoilerQuery, Steps, Verdict};

fn main() {
    // The caller supplies the reference and proposed workflow tables.
    // In both tables label 0 means retry.
    let mut reference = Steps::empty(1).expect("one state is in range");
    assert!(reference.connect(0, 0));
    let proposed = Steps::empty(1).expect("one state is in range");
    let query = SpoilerQuery { left: 0, right: 0 };
    let budget = SpoilerBudget {
        labels: 1,
        records: 1,
        replies: 0,
        depth: 1,
    };

    // The agent claims the proposed workflow cannot match the reference retry.
    let challenge = Challenge {
        left: 0,
        right: 0,
        label: 0,
        from_left: true,
        target: 0,
        replies_start: 0,
        replies_len: 0,
        depth: 1,
    };
    let challenges = [challenge];
    let certificate = Spoiler {
        challenges: &challenges,
        replies: &[],
        root: 0,
    };
    let verdict = certificate.check_with_budget(&[reference], &[proposed], query, budget);
    assert_eq!(verdict, Ok(Verdict::Apart { depth: 1 }));
    println!("Valid certificate {verdict:?}");

    // The forged certificate claims a retry from the proposed workflow.
    let forged_challenges = [Challenge {
        from_left: false,
        ..challenge
    }];
    let forged = Spoiler {
        challenges: &forged_challenges,
        ..certificate
    };
    let verdict = forged.check_with_budget(&[reference], &[proposed], query, budget);
    assert_eq!(
        verdict,
        Ok(Verdict::Invalid {
            record: 0,
            fault: Fault::Target,
        })
    );
    println!("Forged certificate {verdict:?}");
}
