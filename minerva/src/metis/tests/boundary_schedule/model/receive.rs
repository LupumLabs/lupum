//! Inbound generation and declaration-fence transitions.

use proptest::prop_assert;
use proptest::test_runner::TestCaseError;

use super::{Fleet, Message, Payload};

impl Fleet {
    /// Classifies generation before allowing an inbound value to affect state.
    pub(super) fn absorb(
        &mut self,
        to: usize,
        from: usize,
        message: Message,
    ) -> Result<(), TestCaseError> {
        if message.generation < self.generations[to] {
            return Ok(());
        }
        if message.generation > self.generations[to] {
            self.parked[to][from].push_back(message);
            return Ok(());
        }

        match message.payload {
            Payload::Advertisement(advertised) => {
                self.hold(to, from, &advertised, message.counter);
                let position = &mut self.absorbed[to][from];
                *position =
                    Some(position.map_or(message.position, |held| held.max(message.position)));
            }
            Payload::Declaration(declared) => {
                // Duplicate identity wins before the order fence can observe newer traffic.
                if !self.delivered[to][from].insert((message.generation, message.counter)) {
                    return Ok(());
                }
                self.window[to] = true;

                // A declaration's fresh counter strictly follows every honest prior stamp.
                let detected = self.held[to][from]
                    .as_ref()
                    .is_some_and(|(_, held)| *held >= message.counter);
                if detected {
                    self.detections += 1;
                }

                // First delivery fixes eligibility; crash may only revoke it later.
                let verdict = self.eligible[to][from]
                    .insert((message.generation, message.counter), !detected);
                prop_assert!(
                    verdict.is_none(),
                    "a candidate's fast-path verdict is written exactly once",
                );

                let genuine =
                    self.absorbed[to][from].is_some_and(|advertised| advertised > message.position);
                prop_assert!(
                    detected == genuine,
                    "fence verdict {detected} disagrees with emission order {genuine}",
                );

                // Every scoped meet containing the declarer inherits this bound.
                if !detected && let Some((held, _)) = self.held[to][from].as_ref() {
                    let scoped = held <= &declared;
                    prop_assert!(
                        scoped,
                        "the declarer's held join {held:?} overshoots its declared {declared:?}",
                    );
                }

                if !detected && let Some(meet) = self.oath_meet(to) {
                    let bounded = meet <= declared;
                    prop_assert!(
                        bounded,
                        "undetected oath meet {meet:?} overshoots declared {declared:?}",
                    );
                }
            }
        }
        Ok(())
    }
}
