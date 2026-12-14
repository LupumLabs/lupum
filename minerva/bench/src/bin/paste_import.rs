//! Deterministic paste/import size report.

use minerva::metis::{Dotted, Rhapsody};
use minerva_bench::{churned_state, paste_fixture};

const LENGTHS: [usize; 4] = [0, 1_000, 10_000, 100_000];

fn report_arm(name: &str, base: &Dotted<Rhapsody>) {
    for len in LENGTHS {
        let (_, delta) = paste_fixture(base, 2, len);
        let store = delta.store();
        let profile = store.profile();
        assert_eq!(
            profile.skeleton_dots, len,
            "the paste delta contains exactly the pasted dots"
        );
        assert_eq!(
            profile.explicit_loci,
            len.div_ceil(64),
            "the identity plane retains one explicit locus per 64-dot page"
        );
        let snapshot = store
            .to_snapshot_bytes()
            .expect("bounded rhapsody snapshot encodes");
        let snapshot_runs = u32::from_be_bytes(snapshot[1..5].try_into().expect("fixed header"));
        assert_eq!(
            snapshot_runs,
            u32::from(len != 0),
            "a nonempty TickCounter paste is one wire run"
        );
        let store_bytes = snapshot.len();
        let context_bytes = delta
            .context()
            .encoded_len()
            .expect("the bounded benchmark context is v1-encodable");
        let total_bytes = store_bytes + context_bytes;
        let bytes_per_char = if len == 0 {
            String::from("n/a")
        } else {
            format!("{:.3}", total_bytes as f64 / len as f64)
        };
        println!(
            "| {name} | {len} | {} | {} | {snapshot_runs} | {store_bytes} | {context_bytes} | {total_bytes} | {bytes_per_char}",
            profile.explicit_loci,
            profile.skeleton_dots - profile.explicit_loci,
        );
    }
}

fn main() {
    let fresh = Dotted::<Rhapsody>::new();
    let churned = churned_state(65_536);

    println!("= Paste/import deterministic size report");
    println!(":date: 2026-07-10");
    println!();
    println!("Tick source: `TickCounter`; writer station: 2; churned background: 65,536");
    println!("woven dots at station 1 with every other dot invisible.");
    println!();
    println!("[cols=\"9*1\",options=\"header\"]");
    println!("|===");
    println!(
        "| Background | Pasted chars | Plane explicit loci | Plane inline steps | Snapshot runs | Store snapshot bytes | Context bytes | Exchange bytes | Exchange bytes/char"
    );
    report_arm("fresh", &fresh);
    report_arm("churned", &churned);
    println!("|===");
}
