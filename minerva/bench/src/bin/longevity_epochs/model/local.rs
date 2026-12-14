//! Station-local editing and message emission.

use minerva::kairos::Kairos;
use minerva::metis::{Anchor, Dot, Dotted, Locus, Metatheses, Metathesis, RawDot};

use super::editing::{burst_targets, removal_delta, tail_weave_delta};
use super::{Delta, Note, Station, fold_native, identity};

impl Station {
    /// Weaves one element at the visual tail of the current editing plane.
    pub(super) fn insert_tail(&mut self, out: &mut Vec<Note>) {
        if let Some(transition) = self.transition.as_mut() {
            transition.native_counter += 1;
            let dot = identity(RawDot::new(self.id, transition.native_counter));
            let (delta, stamp) = tail_weave_delta(transition.native_text.store(), &self.clock, dot);
            let delta = Delta::Text(Box::new(delta));
            let dots = vec![dot.into()];
            fold_native(transition, &dots, &delta);
            out.push(Note::Native {
                epoch: transition.adopted.address(),
                stamp,
                dots,
                delta,
            });
            self.poll(out);
            return;
        }
        let dot = self.next_dot();
        let (delta, _) = tail_weave_delta(self.text.store(), &self.clock, dot);
        self.commit_old(vec![dot.into()], Delta::Text(Box::new(delta)), out);
    }

    /// Deletes at most `width` fresh visible targets from the current plane.
    pub(super) fn delete_burst(
        &mut self,
        width: usize,
        tail_burst: bool,
        random: usize,
        excluded: &[Dot],
        out: &mut Vec<Note>,
    ) -> Vec<Dot> {
        if let Some(transition) = self.transition.as_mut() {
            let targets = burst_targets(
                transition.native_text.store(),
                width,
                tail_burst,
                random,
                excluded,
            );
            if targets.is_empty() {
                return targets;
            }
            let stamp = self.clock.now(0u16);
            transition.native_counter += 1;
            let marker = identity(RawDot::new(self.id, transition.native_counter));
            let delta = Delta::Text(Box::new(removal_delta(marker, &targets)));
            let dots = vec![marker.into()];
            fold_native(transition, &dots, &delta);
            out.push(Note::Native {
                epoch: transition.adopted.address(),
                stamp,
                dots,
                delta,
            });
            self.poll(out);
            return targets;
        }
        let targets = burst_targets(self.text.store(), width, tail_burst, random, excluded);
        if targets.is_empty() {
            return targets;
        }
        let marker = self.next_dot();
        let delta = Delta::Text(Box::new(removal_delta(marker, &targets)));
        self.commit_old(vec![marker.into()], delta, out);
        targets
    }

    /// Mints one fixed-shape line move or defers it until the window closes.
    pub(super) fn move_line(&mut self, out: &mut Vec<Note>) {
        if self.transition.is_some() {
            self.deferred_moves += 1;
            return;
        }
        self.mint_move(out);
    }

    pub(super) fn mint_move(&mut self, out: &mut Vec<Note>) {
        let len = self.text.store().order_len();
        if len < 4 {
            return;
        }
        let target = self
            .text
            .store()
            .order_at(3 * len / 4)
            .expect("the target offset exists");
        let after = self
            .text
            .store()
            .order_at(len / 4)
            .filter(|&dot| dot != target);
        let anchor = after.map_or(Anchor::Origin, |dot| Anchor::After(dot.into()));
        let rank = self.rank_above(anchor);
        let dot = self.next_dot();
        let delta = Dotted::from_store(Metatheses::singleton(
            dot,
            Metathesis {
                target: target.into(),
                to: Locus { anchor, rank },
            },
        ));
        self.commit_old(vec![dot.into()], Delta::Moves(delta), out);
    }

    pub(super) fn fold_current(&mut self, delta: &Delta) {
        match delta {
            Delta::Text(delta) => self.text.merge_from(delta),
            Delta::Moves(delta) => self.moves.merge_from(delta),
        }
    }

    fn next_dot(&mut self) -> Dot {
        self.counter += 1;
        identity(RawDot::new(self.id, self.counter))
    }

    fn rank_above(&self, anchor: Anchor) -> Kairos {
        let top = {
            let store = self.text.store();
            store
                .children_of(anchor)
                .next()
                .and_then(|dot| store.locus(dot))
                .map(|locus| locus.rank)
        };
        if let Some(rank) = top {
            self.clock.observe(rank);
        }
        self.clock.now(0u16)
    }

    fn commit_old(&mut self, dots: Vec<RawDot>, delta: Delta, out: &mut Vec<Note>) {
        for &pair in &dots {
            let _ = self.have.insert(identity(pair));
        }
        self.fold_current(&delta);
        if self.retain_log {
            self.log.push((dots.clone(), delta.clone()));
        }
        out.push(Note::Old {
            generation: self.generation,
            dots,
            delta,
        });
        self.poll(out);
    }
}
