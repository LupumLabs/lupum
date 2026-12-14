//! Monotone epoch lifecycle from watermark reporting through sealing.

use std::time::Instant;

use minerva::metis::{
    Adopted, Cut, Dot, DotSet, EpochAddress, EpochIdeal, EpochRefusal, EpochStratum, RawDot,
    Stability, Vouched,
};

use super::{
    AdoptPhases, Boundary, BoundaryWitness, Delta, Moves, Note, PairCounts, RetentionPeak, Station,
    Text, Transition, fold_native,
};

impl Station {
    /// Runs every monotone step enabled by current knowledge.
    pub(super) fn poll(&mut self, out: &mut Vec<Note>) {
        loop {
            self.report(out);
            self.confirm_candidates(out);
            self.try_adopt(out);
            self.drain_gate();
            if !self.try_seal() {
                break;
            }
            let deferred = std::mem::take(&mut self.deferred_moves);
            for _ in 0..deferred {
                self.mint_move(out);
            }
        }
    }

    fn report(&mut self, out: &mut Vec<Note>) {
        let floor = self.have.floor();
        if self.reported.as_ref() == Some(&floor) {
            return;
        }
        let cut = Cut::floor_of(&self.have);
        self.stability
            .report_cut(Vouched::trust(self.id, &cut))
            .expect("self is a roster member");
        out.push(Note::Report {
            generation: self.generation,
            station: self.id,
            cut,
        });
        self.reported = Some(floor);
    }

    fn confirm_candidates(&mut self, out: &mut Vec<Note>) {
        let floor = self.have.floor();
        let candidates: Vec<(EpochAddress, Dot)> = self
            .epochs
            .candidates()
            .map(|declaration| (declaration.address(), declaration.dot()))
            .collect();
        for (address, dot) in candidates {
            if !self.confirmed.contains(&address) && floor.get(dot.station()) >= dot.counter() {
                let cut = Cut::floor_of(&self.have);
                self.epochs
                    .confirm(address, &Vouched::trust(self.id, cut.clone()))
                    .expect("a floor covering the declaration confirms it");
                let _ = self.confirmed.insert(address);
                out.push(Note::Confirm {
                    generation: self.generation,
                    epoch: address,
                    station: self.id,
                    cut,
                });
            }
        }
    }

    fn try_adopt(&mut self, out: &mut Vec<Note>) {
        if self.transition.is_some() {
            return;
        }
        match self.epochs.adopt(self.id, self.counter, &self.stability) {
            Ok(adopted) => {
                out.push(Note::Adoption {
                    generation: self.generation,
                    epoch: adopted.address(),
                    station: self.id,
                    counter: self.counter,
                });
                self.open_transition(adopted);
            }
            Err(EpochRefusal::Unconfirmed) => {}
            Err(refusal) => panic!(
                "station {}: adoption refused unexpectedly: {refusal:?}",
                self.id
            ),
        }
    }

    fn open_transition(&mut self, adopted: Adopted) {
        let started = Instant::now();
        let mut phases = AdoptPhases::default();
        let cut = adopted.cut().clone();
        let phase = Instant::now();
        let mut staged_millis = 0.0;
        let mut staged_window = None;
        let prepared = self
            .staging
            .take()
            .filter(|staging| staging.is_for(&adopted))
            .map(|staging| {
                let (preparation, window, background_millis) = staging.into_prepared(&self.log);
                staged_millis = background_millis;
                staged_window = Some(window);
                preparation
            });
        let rebuilt = if prepared.is_none() {
            Some(self.rebuild_at(&cut))
        } else {
            None
        };
        phases.rebuild_millis = phase.elapsed().as_secs_f64() * 1e3;
        phases.staged_millis = staged_millis;

        let phase = Instant::now();
        let stratum = match prepared {
            Some(preparation) => preparation
                .finish(&adopted)
                .expect("the staged log is exactly the sealed stratum"),
            None => {
                let (text, moves) = rebuilt.expect("no staging means the rebuild ran");
                EpochStratum::new(&adopted, text, moves)
                    .expect("the rebuild carries exactly the sealed stratum")
            }
        };
        phases.stratum_millis = phase.elapsed().as_secs_f64() * 1e3;
        let transition = stratum.into_transition();
        let pristine = Text::from_store(transition.native);
        let live = pristine.store().woven().high_water_of(self.id);
        let phase = Instant::now();
        let mut shadow = transition.shadow;
        let vector = cut.as_vector();
        let window: Vec<usize> = staged_window.unwrap_or_else(|| {
            let above_cut =
                |dots: &[RawDot]| dots.iter().any(|raw| raw.counter > vector.get(raw.station));
            self.log
                .iter()
                .enumerate()
                .filter(|(_, (dots, _))| above_cut(dots))
                .map(|(index, _)| index)
                .collect()
        });
        phases.replayed = window.len();
        let window_text = window.iter().filter_map(|&index| match &self.log[index].1 {
            Delta::Text(delta) => Some(delta.as_ref()),
            _ => None,
        });
        shadow
            .deliver_text_batch(window_text)
            .expect("already-delivered window text replays through the shadow");
        let window_moves = window.iter().filter_map(|&index| match &self.log[index].1 {
            Delta::Moves(delta) => Some(delta),
            _ => None,
        });
        shadow
            .deliver_moves_batch(window_moves)
            .expect("already-delivered window movement replays through the shadow");
        phases.replay_millis = phase.elapsed().as_secs_f64() * 1e3;
        let window_mints = self
            .counter
            .checked_sub(vector.get(self.id))
            .expect("the local allocator covers the adopted cut");
        let native_counter = live
            .checked_add(window_mints)
            .expect("the refounded allocator stays below the dot ceiling");
        self.gate
            .adopt_epoch(&adopted)
            .expect("one adoption per transition buffer");
        phases.total_millis = started.elapsed().as_secs_f64() * 1e3;
        self.transition = Some(Transition {
            adopted,
            shadow,
            native_text: pristine,
            native_moves: Moves::new(),
            native_counter,
            native_have: DotSet::new(),
            native_log: Vec::new(),
            phases,
        });
    }

    fn drain_gate(&mut self) {
        if let Some(transition) = self.transition.as_mut() {
            while let Some(released) = self.gate.pop_ready_event() {
                let (dots, delta) = released.into_payload();
                fold_native(transition, &dots, &delta);
            }
        }
    }

    fn retention_peak(&self, transition: &Transition) -> RetentionPeak {
        RetentionPeak {
            frozen: PairCounts::of(&self.text, &self.moves),
            opening_base: PairCounts::of(&self.base_text, &self.base_moves),
            generation_log: PairCounts::of_log(&self.log),
            shadow: transition.shadow.profile(),
            native: PairCounts::of(&transition.native_text, &transition.native_moves),
            native_log: PairCounts::of_log(&transition.native_log),
            lineage_epochs: self.epochs.sealed().count(),
            lineage_protocol_dots: self
                .epochs
                .sealed()
                .map(|sealed| sealed.declaration_dots().count())
                .sum(),
            lineage_join_entries: self
                .epochs
                .sealed()
                .map(|sealed| sealed.sealed_join().iter().count())
                .sum(),
        }
    }

    fn try_seal(&mut self) -> bool {
        let Some(sealed) = self.epochs.try_seal(&self.stability) else {
            return false;
        };
        let sealed = sealed.clone();
        let mut transition = self
            .transition
            .take()
            .expect("a local seal implies local adoption");
        assert_eq!(
            self.gate.pending_len(),
            0,
            "station {}: no native event may be left behind at the seal",
            self.id
        );
        let window_deltas = transition.native_log.len();
        let projection = transition.shadow.projection().clone();
        let peak = self.retention_peak(&transition);
        let started = Instant::now();
        let (consignment, _consigned) =
            transition
                .shadow
                .consign(&sealed)
                .unwrap_or_else(|(_, refusal)| {
                    panic!(
                        "station {}: an honestly sealed window consigns, got {refusal:?}",
                        self.id
                    )
                });
        let (base_text, base_moves, _map) = consignment.into_parts();
        let mut text = base_text.clone();
        let mut moves = base_moves.clone();
        for (_, delta) in &transition.native_log {
            match delta {
                Delta::Text(delta) => text.merge_from(delta),
                Delta::Moves(delta) => moves.merge_from(delta),
            }
        }
        let seal_millis = started.elapsed().as_secs_f64() * 1e3;

        assert_eq!(
            &base_text.store().order()[..],
            projection.order(),
            "station {}: the consignment must open on the sealed projection",
            self.id
        );
        self.boundaries.push(Boundary {
            generation: sealed.declaration().generation(),
            window_deltas,
            frozen_skeleton: peak.frozen.text_skeleton,
            base_skeleton: base_text.store().profile().skeleton_dots,
            base_snapshot_bytes: base_text
                .store()
                .to_snapshot_bytes()
                .expect("bounded rhapsody snapshot encodes")
                .len(),
            phases: transition.phases,
            dry_run_millis: std::mem::take(&mut self.dry_run_millis),
            seal_millis,
            witness: Some(BoundaryWitness {
                sealed,
                projection,
                base_text: base_text.clone(),
                base_moves: base_moves.clone(),
            }),
            peak,
        });

        self.generation += 1;
        self.stability = Stability::new(self.roster.iter().copied());
        self.counter = transition.native_counter;
        self.have = text.context().merge(moves.context());
        self.text = text;
        self.moves = moves;
        self.base_text = base_text;
        self.base_moves = base_moves;
        self.log = std::mem::take(&mut transition.native_log);
        self.reported = None;
        self.confirmed.clear();
        self.gate = EpochIdeal::default();
        self.gated = DotSet::new();
        true
    }
}
