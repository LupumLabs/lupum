//! Deterministic retained-state growth report for a simulated editing year.

use std::process::ExitCode;

use minerva::kairos::{Clock, TickCounter};
use minerva::metis::{
    Anchor, Dot, DotSet, Dotted, Locus, Metatheses, Metathesis, Retired, Rhapsody, Scholia,
    Scholion, Verge,
};
use minerva_bench::Typist;

const CHECKPOINTS: [usize; 5] = [10_000, 30_000, 100_000, 300_000, 1_000_000];
const ROSTER: [u32; 3] = [1, 2, 3];
const SEED: u64 = 0x6A09_E667_F3BC_C909;

struct Pending {
    due: usize,
    from: u32,
    to: usize,
    delta: Dotted<Rhapsody>,
}

struct Session {
    replicas: [Typist; 3],
    pending: Vec<Pending>,
    retired: DotSet,
    moves: Metatheses,
    marks: Scholia<u8>,
    move_clocks: [Clock<TickCounter>; 3],
    move_dots: [u64; 3],
    mark_dots: [u64; 3],
    reading: minerva::metis::Recension,
    rng: u64,
}

impl Session {
    fn new() -> Self {
        let moves = Metatheses::new();
        Self {
            replicas: [Typist::new(1), Typist::new(2), Typist::new(3)],
            pending: Vec::new(),
            retired: DotSet::new(),
            marks: Scholia::new(),
            reading: Rhapsody::new().recension(&moves),
            moves,
            move_clocks: [clock(1), clock(2), clock(3)],
            move_dots: [0; 3],
            mark_dots: [0; 3],
            rng: SEED,
        }
    }

    fn next_random(&mut self) -> u64 {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        self.rng
    }

    fn deliver_due(&mut self, event: usize) {
        let mut index = 0;
        while index < self.pending.len() {
            if self.pending[index].due > event {
                index += 1;
                continue;
            }
            let delivery = self.pending.swap_remove(index);
            self.replicas[delivery.to].absorb(delivery.from, &delivery.delta);
        }
    }

    fn exchange(&mut self, event: usize, writer: usize, delta: Dotted<Rhapsody>) {
        for (peer, delay) in [(1usize, 17usize), (2, 113)] {
            self.pending.push(Pending {
                due: event + delay,
                from: ROSTER[writer],
                to: (writer + peer) % self.replicas.len(),
                delta: delta.clone(),
            });
        }
    }

    fn step(&mut self, event: usize) {
        self.deliver_due(event);
        let phase = event % 1_000;
        if phase < 700 {
            self.weave(event);
        } else if phase < 950 {
            self.delete(event, phase - 700);
        } else if phase < 990 {
            self.move_line(event);
        } else {
            self.maintain(event, phase - 990);
        }
    }

    fn weave(&mut self, event: usize) {
        let writer = (event / 20) % self.replicas.len();
        let tail = self.replicas[writer]
            .state()
            .store()
            .order_walk_rev()
            .next();
        let (_, delta) = self.replicas[writer].insert_visual_delta(tail);
        self.exchange(event, writer, delta);
    }

    fn delete(&mut self, event: usize, delete_index: usize) {
        let writer = (event / 10) % self.replicas.len();
        let text = self.replicas[writer].state().store();
        let len = text.order_len();
        if len == 0 {
            return;
        }
        let width = if delete_index.is_multiple_of(5) { 2 } else { 3 };
        let tail_burst = (delete_index / 8).is_multiple_of(2);
        let start = if tail_burst {
            0
        } else {
            self.next_random() as usize % len
        };
        let text = self.replicas[writer].state().store();
        let targets: Vec<Dot> = if tail_burst {
            text.order_walk_rev()
                .filter(|&dot| !self.retired.contains(dot))
                .take(width)
                .collect()
        } else {
            (0..len)
                .filter_map(|step| text.order_at((start + step) % len))
                .filter(|&dot| !self.retired.contains(dot))
                .take(width)
                .collect()
        };
        if targets.is_empty() {
            return;
        }
        let mut superseded = DotSet::new();
        for target in targets {
            let _ = superseded.insert(target);
            let inserted = self.retired.insert(target);
            assert!(inserted, "each churn target retires once globally");
        }
        let delta = self.replicas[writer].retract(superseded);
        self.exchange(event, writer, delta);
    }

    fn move_line(&mut self, event: usize) {
        let writer = (event / 10) % self.replicas.len();
        let text = self.replicas[writer].state().store();
        let len = text.order_len();
        if len < 4 {
            return;
        }
        let target = text
            .order_at(3 * len / 4)
            .expect("the target offset exists");
        let destination = text
            .order_at(len / 4)
            .expect("the destination offset exists");
        self.move_dots[writer] += 1;
        let witness = Dot::from_parts(ROSTER[writer], self.move_dots[writer])
            .expect("move counters are pre-incremented");
        let rank = self.move_clocks[writer].now(1u16);
        let inserted = self.moves.insert(
            witness,
            Metathesis {
                target: target.into(),
                to: Locus {
                    anchor: Anchor::Before(destination.into()),
                    rank,
                },
            },
        );
        assert!(inserted, "move testimony dots are fresh per station");
    }

    fn maintain(&mut self, event: usize, maintenance_index: usize) {
        let text = self.replicas[0].state().store();
        if !maintenance_index.is_multiple_of(2) || text.order_len() < 2 {
            return;
        }
        let writer = (event / 10) % self.replicas.len();
        let start = text.order_at(0).expect("a nonempty order has a head");
        let end = text
            .order_at(text.order_len() - 1)
            .expect("a nonempty order has a tail");
        self.mark_dots[writer] += 1;
        let inserted = self.marks.insert(
            Dot::from_parts(ROSTER[writer], self.mark_dots[writer])
                .expect("mark counters are pre-incremented"),
            Scholion {
                start: Verge::Before(start.into()),
                end: Verge::After(end.into()),
                tag: u8::try_from(maintenance_index).expect("maintenance index is bounded"),
            },
        );
        assert!(inserted, "mark dots are fresh per station");
    }

    fn report(&mut self, events: usize) {
        let text = self.replicas[0].state().store();
        self.reading.collate(text, &self.moves);
        let canonical = text.profile();
        let reading = self.reading.profile();
        let snapshot_bytes = text
            .to_snapshot_bytes()
            .expect("bounded rhapsody snapshot encodes")
            .len();
        let live = text.visible_len();

        let retired = self.retired.dots().count();
        let settled = self.settled_text();
        let pins = self.retirement_pins();
        let pinned_retired = self.retired.intersect(&pins).dots().count();
        let mut claim = DotSet::new();
        for dot in self.retired.difference(&pins) {
            let _ = claim.insert(dot);
        }
        assert!(
            claim.dots().all(|dot| !settled.store().is_visible(dot)),
            "quiescence applies every recorded removal"
        );
        let mut compacted = settled.store().clone();
        let condensable = compacted.condense(&Retired::trust(claim));

        let bytes_per_live = snapshot_bytes as f64 / live.max(1) as f64;
        let explicit_share =
            100.0 * canonical.explicit_loci as f64 / canonical.skeleton_dots.max(1) as f64;
        let fragment_fill =
            reading.sequence.placed_slots as f64 / reading.sequence.order_fragments.max(1) as f64;
        let condensable_share = 100.0 * condensable as f64 / retired.max(1) as f64;
        println!(
            "| {events} | {live} | {snapshot_bytes} | {bytes_per_live:.2} | {} | {} | {explicit_share:.2}% | {} | {} | {fragment_fill:.2} | {} | {} | {} | {} | {} | {retired} | {pinned_retired} | {condensable} | {condensable_share:.2}%",
            canonical.skeleton_dots,
            canonical.explicit_loci,
            canonical.order_fragments,
            reading.sequence.order_fragments,
            canonical.visible_pages,
            canonical.visible_exceptions,
            canonical.woven_exceptions,
            self.moves.len(),
            self.marks.len(),
        );
    }

    /// Delivers every delta emitted before this checkpoint into cloned states.
    /// The live session keeps its delays; this read creates the quiescent basis
    /// required for honest retirement evidence without changing later events.
    fn settled_text(&self) -> Dotted<Rhapsody> {
        let mut settled: Vec<Dotted<Rhapsody>> = self
            .replicas
            .iter()
            .map(|replica| replica.state().clone())
            .collect();
        for delivery in &self.pending {
            settled[delivery.to].merge_from(&delivery.delta);
        }
        assert!(
            settled.windows(2).all(|pair| pair[0] == pair[1]),
            "delivering every in-flight delta converges the fixed roster"
        );
        settled.remove(0)
    }

    /// Text identities still named by the live move and mark records. A
    /// retirement claim must exclude them even when their text is invisible.
    fn retirement_pins(&self) -> DotSet {
        let mut pins = self.marks.anchor_dots();
        for testimony in self.moves.testimonies() {
            // Payload coordinates pin only when they name identities (the
            // payload-to-identity funnel, ruling R-91); every coordinate this
            // bench mints is a real dot, so nothing drops.
            if let Ok(target) = Dot::try_from(testimony.target) {
                let _ = pins.insert(target);
            }
            match testimony.to.anchor {
                Anchor::Origin => {}
                Anchor::After(dot) | Anchor::Before(dot) => {
                    if let Ok(dot) = Dot::try_from(dot) {
                        let _ = pins.insert(dot);
                    }
                }
            }
        }
        pins
    }
}

fn clock(station: u32) -> Clock<TickCounter> {
    Clock::with_default_config(TickCounter::new(), station)
        .expect("the default clock config is valid")
}

fn requested_limit() -> Result<usize, String> {
    let mut args = std::env::args().skip(1);
    let Some(raw) = args.next() else {
        return Ok(*CHECKPOINTS.last().expect("checkpoints are nonempty"));
    };
    if args.next().is_some() {
        return Err("usage: longevity [10000|30000|100000|300000|1000000]".into());
    }
    let limit = raw
        .parse::<usize>()
        .map_err(|_| format!("invalid event limit `{raw}`"))?;
    if !CHECKPOINTS.contains(&limit) {
        return Err(format!("unsupported event limit `{limit}`"));
    }
    Ok(limit)
}

fn main() -> ExitCode {
    let limit = match requested_limit() {
        Ok(limit) => limit,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::from(2);
        }
    };

    println!("= Longevity deterministic checkpoint report");
    println!(":date: 2026-07-10");
    println!();
    println!("Seed: `0x{SEED:016X}`; roster: 1/2/3; simulated year: 1,000,000 events.");
    println!("Mix per 1,000 events: 700 weaves in 20-character station runs, 250 delete");
    println!("bursts (200 of 3 chars, 50 of 2) alternating between backspace and interior");
    println!("punches, 40 moves,");
    println!("10 maintenance ticks and 5 new marks. The reading is collated at each log-spaced");
    println!("checkpoint; text deltas reach peers after fixed 17 and 113-event delays. No state");
    println!("is condensed.");
    println!();
    println!("[cols=\"19*1\",options=\"header\"]");
    println!("|===");
    println!(
        "| Events | Live | Snapshot bytes | Bytes/live | Skeleton | Explicit loci | Explicit share | Canonical fragments | Reading fragments | Reading fill | Visible pages | Visible exceptions | Woven exceptions | Testimonies | Marks | Retired | Record-pinned retired | Condensable after quiescence | Condensable share"
    );

    let mut session = Session::new();
    for event in 0..limit {
        session.step(event);
        let completed = event + 1;
        if CHECKPOINTS.contains(&completed) {
            session.report(completed);
        }
    }
    println!("|===");
    ExitCode::SUCCESS
}
