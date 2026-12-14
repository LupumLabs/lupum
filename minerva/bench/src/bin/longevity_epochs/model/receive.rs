//! Inbound station protocol dispatch and retry handling.

use minerva::kairos::Kairos;
use minerva::metis::{Cut, Declaration, EpochAddress, EpochRefusal, Event, RawDot, Vouched};

use super::{Delta, Note, Station, fold_native, identity};

impl Station {
    pub(super) fn handle(&mut self, note: &Note, out: &mut Vec<Note>) {
        self.dispatch(note);
        // Polling can open the generation a parked note was waiting for.
        loop {
            self.poll(out);
            if self.parked.is_empty() {
                break;
            }
            let parked = std::mem::take(&mut self.parked);
            let before = parked.len();
            for note in &parked {
                self.dispatch(note);
            }
            if self.parked.len() == before {
                break;
            }
        }
    }

    fn park(&mut self, note: &Note) {
        if !self.parked.contains(note) {
            self.parked.push(note.clone());
        }
    }

    fn dispatch(&mut self, note: &Note) {
        match note {
            Note::Old {
                generation,
                dots,
                delta,
            } => self.on_old(*generation, dots, delta),
            Note::Native {
                epoch,
                stamp,
                dots,
                delta,
            } => self.on_native(*epoch, *stamp, dots, delta),
            Note::Report {
                generation,
                station,
                cut,
            } => match generation.cmp(&self.generation) {
                std::cmp::Ordering::Equal => self
                    .stability
                    .report_cut(Vouched::trust(*station, cut))
                    .expect("every reporter is a roster member"),
                std::cmp::Ordering::Greater => self.park(note),
                std::cmp::Ordering::Less => {}
            },
            Note::Declare { declaration } => self.on_declare(declaration, note),
            Note::Confirm {
                generation,
                epoch,
                station,
                cut,
            } => self.on_confirm(*generation, *epoch, *station, cut, note),
            Note::Adoption {
                generation,
                epoch,
                station,
                counter,
            } => self.on_adoption(*generation, *epoch, *station, *counter, note),
        }
    }

    fn on_old(&mut self, generation: u64, dots: &[RawDot], delta: &Delta) {
        if generation == self.generation + 1 {
            let transition = self
                .transition
                .as_mut()
                .expect("a peer's post-seal traffic implies local adoption");
            fold_native(transition, dots, delta);
            return;
        }
        assert!(
            generation == self.generation,
            "station {}: the fixed-delay fabric delivers no sealed generation's replay",
            self.id
        );
        let novel = dots.iter().any(|&pair| !self.have.contains(identity(pair)));
        for &pair in dots {
            let _ = self.have.insert(identity(pair));
        }
        if let Some(transition) = self.transition.as_mut() {
            match delta {
                Delta::Text(delta) => transition
                    .shadow
                    .deliver_text(delta)
                    .expect("honest window text folds through the shadow"),
                Delta::Moves(delta) => transition
                    .shadow
                    .deliver_moves(delta)
                    .expect("honest window movement folds through the shadow"),
            }
        } else {
            self.fold_current(delta);
            if novel && self.retain_log {
                self.log.push((dots.to_vec(), delta.clone()));
            }
        }
    }

    fn on_native(&mut self, epoch: EpochAddress, stamp: Kairos, dots: &[RawDot], delta: &Delta) {
        if let Some(transition) = self.transition.as_mut() {
            assert_eq!(
                transition.adopted.address(),
                epoch,
                "station {}: honest native traffic names the one fixed winner",
                self.id
            );
            fold_native(transition, dots, delta);
            return;
        }
        if self
            .epochs
            .sealed()
            .any(|sealed| sealed.declaration() == epoch)
        {
            assert_eq!(
                epoch.generation() + 1,
                self.generation,
                "station {}: no honest sender runs two generations ahead",
                self.id
            );
            let novel = dots.iter().any(|&pair| !self.have.contains(identity(pair)));
            for &pair in dots {
                let _ = self.have.insert(identity(pair));
            }
            self.fold_current(delta);
            if novel && self.retain_log {
                self.log.push((dots.to_vec(), delta.clone()));
            }
            return;
        }
        let novel = dots
            .iter()
            .any(|&pair| !self.gated.contains(identity(pair)));
        if !novel {
            return;
        }
        for &pair in dots {
            let _ = self.gated.insert(identity(pair));
        }
        self.gate.insert(Event {
            stamp,
            deps: epoch,
            payload: (dots.to_vec(), delta.clone()),
        });
    }

    fn on_declare(&mut self, declaration: &Declaration, note: &Note) {
        let generation = declaration.address().generation();
        if generation > self.generation {
            self.park(note);
            return;
        }
        assert!(
            generation == self.generation,
            "station {}: every member confirms before any seals, so a \
             declaration cannot lag a sealed generation on this fabric",
            self.id
        );
        self.epochs
            .deliver(declaration.clone(), &self.stability, &self.base_frontier())
            .expect("an honest declaration enters as a candidate");
        let _ = self.have.insert(declaration.dot());
        self.seed_staging(
            declaration,
            self.base_text.clone(),
            self.base_moves.clone(),
            0,
        );
    }

    fn on_confirm(
        &mut self,
        generation: u64,
        epoch: EpochAddress,
        station: u32,
        cut: &Cut,
        note: &Note,
    ) {
        if generation > self.generation {
            self.park(note);
            return;
        }
        if generation < self.generation {
            return;
        }
        match self
            .epochs
            .confirm(epoch, &Vouched::trust(station, cut.clone()))
        {
            Ok(()) => {}
            Err(EpochRefusal::AddressMiss { .. }) => self.park(note),
            Err(refusal) => panic!(
                "station {}: unexpected confirmation refusal {refusal:?}",
                self.id
            ),
        }
    }

    fn on_adoption(
        &mut self,
        generation: u64,
        epoch: EpochAddress,
        station: u32,
        counter: u64,
        note: &Note,
    ) {
        if generation > self.generation {
            self.park(note);
            return;
        }
        if generation < self.generation {
            return;
        }
        match self
            .epochs
            .adopt_report(epoch, &Vouched::trust(station, counter))
        {
            Ok(()) => {}
            Err(EpochRefusal::AddressMiss { .. }) => self.park(note),
            Err(refusal) => panic!(
                "station {}: unexpected adoption-report refusal {refusal:?}",
                self.id
            ),
        }
    }
}
