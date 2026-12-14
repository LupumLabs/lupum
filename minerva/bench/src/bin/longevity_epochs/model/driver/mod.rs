use super::*;

mod report;

struct Pending {
    due: usize,
    to: usize,
    note: Note,
}

/// One arm's session: three stations over a fixed-delay fabric, plus the
/// declaration cadence when retention is on.
struct Session {
    stations: Vec<Station>,
    pending: Vec<Pending>,
    rng: u64,
    cadence: Option<usize>,
    want_declare: bool,
    declared_events: Vec<usize>,
    sealed_events: Vec<usize>,
    validated_boundaries: usize,
    /// Dots deleted somewhere whose removal may still be in flight.
    targeted: Vec<(usize, Dot)>,
}

impl Session {
    fn new(cadence: Option<usize>) -> Self {
        Self {
            stations: ROSTER
                .iter()
                .map(|&id| Station::new(id, &ROSTER, cadence.is_some()))
                .collect(),
            pending: Vec::new(),
            rng: SEED,
            cadence,
            want_declare: false,
            declared_events: Vec::new(),
            sealed_events: Vec::new(),
            validated_boundaries: 0,
            targeted: Vec::new(),
        }
    }

    fn next_random(&mut self) -> u64 {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        self.rng
    }

    /// Queues one station's emissions to both peers under fixed delays.
    fn post(&mut self, event: usize, from: usize, outbox: Vec<Note>) {
        for note in outbox {
            for (offset, delay) in [(1usize, 17usize), (2, 113)] {
                self.pending.push(Pending {
                    due: event + delay,
                    to: (from + offset) % ROSTER.len(),
                    note: note.clone(),
                });
            }
        }
    }

    fn deliver_due(&mut self, event: usize) {
        let mut index = 0;
        while index < self.pending.len() {
            if self.pending[index].due > event {
                index += 1;
                continue;
            }
            let delivery = self.pending.swap_remove(index);
            let mut out = Vec::new();
            self.stations[delivery.to].handle(&delivery.note, &mut out);
            self.post(event, delivery.to, out);
        }
    }

    fn step(&mut self, event: usize) {
        self.deliver_due(event);
        for station in &mut self.stations {
            station.advance_staging(STAGING_CHUNK);
        }
        if let Some(cadence) = self.cadence {
            if event > 0 && event.is_multiple_of(cadence) {
                self.want_declare = true;
            }
            if self.want_declare {
                // A decline is transient while the watermark climbs.
                let declarer = self.declared_events.len() % ROSTER.len();
                let mut out = Vec::new();
                if self.stations[declarer].try_declare(&mut out) {
                    self.declared_events.push(event);
                    self.want_declare = false;
                }
                self.post(event, declarer, out);
            }
        }
        let phase = event % 1_000;
        if phase < 700 {
            let writer = (event / 20) % ROSTER.len();
            let mut out = Vec::new();
            self.stations[writer].insert_tail(&mut out);
            self.post(event, writer, out);
        } else if phase < 950 {
            let delete_index = phase - 700;
            let width = if delete_index.is_multiple_of(5) { 2 } else { 3 };
            let tail_burst = (delete_index / 8).is_multiple_of(2);
            let random =
                usize::try_from(self.next_random() % (1 << 32)).expect("a 32-bit draw fits usize");
            let writer = (event / 10) % ROSTER.len();
            self.targeted.retain(|&(expires, _)| expires > event);
            let excluded: Vec<Dot> = self.targeted.iter().map(|&(_, dot)| dot).collect();
            let mut out = Vec::new();
            let taken =
                self.stations[writer].delete_burst(width, tail_burst, random, &excluded, &mut out);
            for dot in taken {
                self.targeted.push((event + 114, dot));
            }
            self.post(event, writer, out);
        } else if phase < 990 {
            let writer = (event / 10) % ROSTER.len();
            let mut out = Vec::new();
            self.stations[writer].move_line(&mut out);
            self.post(event, writer, out);
        }
        // The final ten ticks idle because this instrument carries no mark
        // plane.
        self.record_seals(event);
    }

    /// Records and validates newly completed boundaries.
    fn record_seals(&mut self, event: usize) {
        while self.sealed_events.len() < self.stations[0].boundaries.len() {
            self.sealed_events.push(event);
        }
        self.validate_boundaries();
    }

    /// Compares each complete per-seal witness, then drops validation copies.
    fn validate_boundaries(&mut self) {
        loop {
            let index = self.validated_boundaries;
            if self
                .stations
                .iter()
                .any(|station| station.boundaries.len() <= index)
            {
                return;
            }
            {
                let expected = self.stations[0].boundaries[index]
                    .witness
                    .as_ref()
                    .expect("an unvalidated boundary retains its witness");
                for station in &self.stations[1..] {
                    let actual = station.boundaries[index]
                        .witness
                        .as_ref()
                        .expect("an unvalidated boundary retains its witness");
                    assert_eq!(
                        expected.sealed,
                        actual.sealed,
                        "stations disagree on sealed epoch {}",
                        index + 1
                    );
                    assert_eq!(
                        expected.projection,
                        actual.projection,
                        "stations disagree on projection {}",
                        index + 1
                    );
                    assert_eq!(
                        expected.base_text,
                        actual.base_text,
                        "stations disagree on complete text base {}",
                        index + 1
                    );
                    assert_eq!(
                        expected.base_moves,
                        actual.base_moves,
                        "stations disagree on complete movement base {}",
                        index + 1
                    );
                }
            }
            for station in &mut self.stations {
                let _ = station.boundaries[index]
                    .witness
                    .take()
                    .expect("the compared boundary retains its witness");
            }
            self.validated_boundaries += 1;
        }
    }

    /// Drains the fabric and asserts final convergence.
    fn settle(&mut self, mut event: usize) -> usize {
        loop {
            let open_window = self
                .stations
                .iter()
                .any(|station| station.transition.is_some());
            if self.pending.is_empty() && !open_window {
                break;
            }
            event += 1;
            self.deliver_due(event);
            for station in &mut self.stations {
                station.advance_staging(STAGING_CHUNK);
            }
            self.record_seals(event);
        }
        let first = &self.stations[0];
        assert_eq!(
            self.validated_boundaries,
            first.boundaries.len(),
            "every sealed boundary is compared across the roster"
        );
        for other in &self.stations[1..] {
            assert_eq!(
                first.generation, other.generation,
                "stations {} and {} disagree on the generation",
                first.id, other.id
            );
            assert_eq!(
                first.text, other.text,
                "stations {} and {} complete text pairs diverged",
                first.id, other.id
            );
            assert_eq!(
                first.moves, other.moves,
                "stations {} and {} movement planes diverged",
                first.id, other.id
            );
            assert_eq!(
                first.base_text, other.base_text,
                "stations {} and {} text bases diverged",
                first.id, other.id
            );
            assert_eq!(
                first.base_moves, other.base_moves,
                "stations {} and {} movement bases diverged",
                first.id, other.id
            );
            assert_eq!(
                first.epochs, other.epochs,
                "stations {} and {} epoch records diverged",
                first.id, other.id
            );
        }
        event
    }

    /// Prints one checkpoint row from the first station's current plane.
    fn report_row(&self, events: usize) {
        let station = &self.stations[0];
        let text = station.text.store();
        let profile = text.profile();
        let live = text.visible_len();
        let snapshot_bytes = text
            .to_snapshot_bytes()
            .expect("bounded rhapsody snapshot encodes")
            .len();
        let bytes_per_live = snapshot_bytes as f64 / live.max(1) as f64;
        println!(
            "| {events} | {} | {live} | {snapshot_bytes} | {bytes_per_live:.2} | {} | {} | {} | {} | {} | {} | {} | {}",
            station.boundaries.len(),
            profile.skeleton_dots,
            profile.explicit_loci,
            profile.order_fragments,
            profile.visible_pages,
            profile.visible_exceptions,
            profile.woven_exceptions,
            station.moves.store().len(),
            station.log.len(),
        );
    }
}

pub(super) fn run() -> std::process::ExitCode {
    report::run()
}
