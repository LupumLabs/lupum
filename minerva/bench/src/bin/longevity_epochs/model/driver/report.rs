use std::process::ExitCode;

use super::*;

#[derive(Clone, Copy)]
enum RequestedArms {
    Both,
    Control,
    Retention,
}

fn requested() -> Result<(usize, usize, RequestedArms), String> {
    let mut args = std::env::args().skip(1);
    let limit = match args.next() {
        None => *CHECKPOINTS.last().expect("checkpoints are nonempty"),
        Some(raw) => {
            let limit = raw
                .parse::<usize>()
                .map_err(|_| format!("invalid event limit `{raw}`"))?;
            if limit == 0 {
                return Err("the event limit must be nonzero".into());
            }
            limit
        }
    };
    let cadence = match args.next() {
        None => DEFAULT_CADENCE,
        Some(raw) => {
            let cadence = raw
                .parse::<usize>()
                .map_err(|_| format!("invalid cadence `{raw}`"))?;
            if cadence == 0 {
                return Err("the declaration cadence must be nonzero".into());
            }
            cadence
        }
    };
    let arms = match args.next().as_deref() {
        None | Some("both") => RequestedArms::Both,
        Some("control") => RequestedArms::Control,
        Some("retention") => RequestedArms::Retention,
        Some(raw) => return Err(format!("unsupported arm `{raw}`")),
    };
    if args.next().is_some() {
        return Err("usage: longevity_epochs [events] [cadence] [both|control|retention]".into());
    }
    Ok((limit, cadence, arms))
}

fn run_arm(limit: usize, cadence: Option<usize>) -> Session {
    let mut session = Session::new(cadence);
    println!("[cols=\"13*1\",options=\"header\"]");
    println!("|===");
    println!(
        "| Events | Seals | Live | Snapshot bytes | Bytes/live | Skeleton | Explicit loci \
         | Fragments | Visible pages | Visible exceptions | Woven exceptions | Testimonies \
         | Generation log"
    );
    let mut due_checkpoint: Option<usize> = None;
    for event in 0..limit {
        session.step(event);
        let completed = event + 1;
        if CHECKPOINTS.contains(&completed) || completed == limit {
            due_checkpoint = Some(completed);
        }
        // A row waits for the window to close: mid-window the old plane is
        // frozen under the shadow and would misreport the retained state.
        if due_checkpoint.is_some() && session.stations[0].transition.is_none() {
            session.report_row(completed);
            due_checkpoint = None;
        }
    }
    let settled = session.settle(limit);
    if due_checkpoint.is_some() {
        session.report_row(settled);
    }
    println!("|===");
    session
}

pub(super) fn run() -> ExitCode {
    let (limit, cadence, arms) = match requested() {
        Ok(requested) => requested,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::from(2);
        }
    };

    println!("= Longevity with the epoch boundary: deterministic closing report");
    println!(":date: 2026-07-17");
    println!();
    println!("Seed: `0x{SEED:016X}`; roster: 1/2/3; {limit} events per requested arm.");
    println!("Mix per 1,000 events: 700 tail weaves in 20-character station runs, 250");
    println!("delete bursts (200 of 3 chars, 50 of 2) alternating tail backspaces with");
    println!("interior punches, 40 line moves, 10 idle ticks. Deltas reach peers after");
    println!("fixed 17 and 113-event delays. The retention arm declares every {cadence}");
    println!("events with the declarer rotating per boundary; movement intents queue");
    println!("during windows and mint after the seal (the deferral duty). A checkpoint");
    println!("row waits for the open window to close, and prints the event it read.");
    println!("Every column is deterministic except `Adopt ms` and `Seal ms`, which are");
    println!("wall time on the run machine.");
    println!();
    if matches!(arms, RequestedArms::Both | RequestedArms::Control) {
        println!("== The epochless control arm: current-plane checkpoints");
        println!();
        run_arm(limit, None);
        println!();
    }
    if matches!(arms, RequestedArms::Control) {
        return ExitCode::SUCCESS;
    }

    println!("== The retention arm: current-plane checkpoints (cadence {cadence})");
    println!();
    let retention = run_arm(limit, Some(cadence));
    println!();
    println!("== Boundaries (retention arm, station 1)");
    println!();
    println!("[cols=\"10*1\",options=\"header\"]");
    println!("|===");
    println!(
        "| Seal | Generation | Declared at | Sealed at | Window deltas | Frozen old skeleton \
         | Base skeleton | Base snapshot bytes | Adopt ms | Seal ms"
    );
    let station = &retention.stations[0];
    for (index, boundary) in station.boundaries.iter().enumerate() {
        let declared = retention
            .declared_events
            .get(index)
            .copied()
            .unwrap_or_default();
        let sealed = retention
            .sealed_events
            .get(index)
            .copied()
            .unwrap_or_default();
        println!(
            "| {} | {} | {declared} | {sealed} | {} | {} | {} | {} | {:.2} | {:.2}",
            index + 1,
            boundary.generation,
            boundary.window_deltas,
            boundary.frozen_skeleton,
            boundary.base_skeleton,
            boundary.base_snapshot_bytes,
            boundary.phases.total_millis,
            boundary.seal_millis,
        );
    }
    println!("|===");
    println!();
    println!("== Adoption phases (retention arm, station 1)");
    println!();
    println!("The declarer rotates per boundary (seal 1 is station 1's declaration).");
    println!("`Dry-run ms` is this station's declarer-side stratum probe accumulated");
    println!("since the previous seal, outside the adoption timer.");
    println!();
    println!("[cols=\"9*1\",options=\"header\"]");
    println!("|===");
    println!(
        "| Seal | Declarer | Residual ms | Staged ms | Stratum ms | Replay ms \
         | Replayed deltas | Adopt ms | Dry-run ms"
    );
    for (index, boundary) in station.boundaries.iter().enumerate() {
        let phases = &boundary.phases;
        println!(
            "| {} | {} | {:.2} | {:.2} | {:.2} | {:.2} | {} | {:.2} | {:.2}",
            index + 1,
            ROSTER[index % ROSTER.len()],
            phases.rebuild_millis,
            phases.staged_millis,
            phases.stratum_millis,
            phases.replay_millis,
            phases.replayed,
            phases.total_millis,
            boundary.dry_run_millis,
        );
    }
    println!("|===");
    println!();
    println!("== Peak retained components before each seal (station 1)");
    println!();
    println!("[cols=\"21*1\",options=\"header\"]");
    println!("|===");
    println!(
        "| Seal | Generation | Frozen text | Opening base | Generation-log text | Shadow text \
         | Shadow decision | Native view | Native-log text | Total text skeleton | Testimonies \
         | Context rows | Context exceptions | Map dots | Map ceiling stations \
         | Map live stations | Projection dots | Projection capacity | Lineage epochs \
         | Lineage protocol dots | Lineage join entries"
    );
    for (index, boundary) in station.boundaries.iter().enumerate() {
        let peak = &boundary.peak;
        println!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {}",
            index + 1,
            boundary.generation,
            peak.frozen.text_skeleton,
            peak.opening_base.text_skeleton,
            peak.generation_log.text_skeleton,
            peak.shadow.text.skeleton_dots,
            peak.shadow.recension.sequence.skeleton_dots,
            peak.native.text_skeleton,
            peak.native_log.text_skeleton,
            peak.total_text_skeleton(),
            peak.total_testimonies(),
            peak.total_context_stations(),
            peak.total_context_exceptions(),
            peak.shadow.mapped_dots,
            peak.shadow.mapped_ceiling_stations,
            peak.shadow.mapped_live_stations,
            peak.shadow.projected_dots,
            peak.shadow.projected_capacity,
            peak.lineage_epochs,
            peak.lineage_protocol_dots,
            peak.lineage_join_entries,
        );
    }
    println!("|===");
    println!();
    println!("== Shadow sequence coordinates before each seal (station 1)");
    println!();
    println!("[cols=\"16*1\",options=\"header\"]");
    println!("|===");
    println!(
        "| Seal | Generation | Shadow skeleton | Shadow explicit loci | Shadow placed slots \
         | Shadow fragments | Shadow visible pages | Shadow visible exceptions \
         | Shadow woven exceptions | Decision skeleton | Decision explicit loci \
         | Decision placed slots | Decision fragments | Decision visible pages \
         | Decision visible exceptions | Decision woven exceptions"
    );
    for (index, boundary) in station.boundaries.iter().enumerate() {
        let shadow = boundary.peak.shadow.text;
        let decision = boundary.peak.shadow.recension.sequence;
        println!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {}",
            index + 1,
            boundary.generation,
            shadow.skeleton_dots,
            shadow.explicit_loci,
            shadow.placed_slots,
            shadow.order_fragments,
            shadow.visible_pages,
            shadow.visible_exceptions,
            shadow.woven_exceptions,
            decision.skeleton_dots,
            decision.explicit_loci,
            decision.placed_slots,
            decision.order_fragments,
            decision.visible_pages,
            decision.visible_exceptions,
            decision.woven_exceptions,
        );
    }
    println!("|===");
    println!();
    println!("== Maintained shadow-decision components before each seal (station 1)");
    println!();
    println!("[cols=\"25*1\",options=\"header\"]");
    println!("|===");
    println!(
        "| Seal | Generation | Refused | Refused capacity | Pending | Pending capacity | Plays \
         | Play capacity | Anchored | Dangling | Folded | Woven-mark rows \
         | Woven-mark exceptions | Visible-mark rows | Visible-mark pages | Ancestry nodes \
         | Node capacity | Address pages | Address-page capacity | Prefix slots \
         | Prefix capacity | Address exception pages | Station fibers | Free nodes \
         | Free-node capacity"
    );
    for (index, boundary) in station.boundaries.iter().enumerate() {
        let decision = boundary.peak.shadow.recension;
        let ancestry = decision
            .ancestry
            .expect("a sealed shadow has an exact ancestry coordinate");
        println!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {}",
            index + 1,
            boundary.generation,
            decision.refused,
            decision.refused_capacity,
            decision.pending,
            decision.pending_capacity,
            decision.plays,
            decision.play_capacity,
            decision.anchored,
            decision.dangling,
            decision.folded,
            decision.woven_mark_stations,
            decision.woven_mark_exceptions,
            decision.visible_mark_stations,
            decision.visible_mark_pages,
            ancestry.resident_nodes,
            ancestry.node_capacity,
            ancestry.address_pages,
            ancestry.address_page_capacity,
            ancestry.address_prefix_slots,
            ancestry.address_prefix_capacity,
            ancestry.address_exception_pages,
            ancestry.station_fibers,
            ancestry.free_nodes,
            ancestry.free_node_capacity,
        );
    }
    println!("|===");
    ExitCode::SUCCESS
}
