//! Declaration admission, minting, and self-delivery.

use proptest::prop_assert;
use proptest::test_runner::TestCaseError;

use super::{Fleet, MEMBERS, Message, Payload};

impl Fleet {
    /// Emits a declaration only when its window and durable oath permit a fresh dot.
    pub(super) fn declare(&mut self, member: usize) -> Result<(), TestCaseError> {
        if self.window[member] || self.emitted[member] == u64::MAX {
            return Ok(());
        }

        // Pre-declaration advertisements bind admission; later ones bind the fence.
        let would_declare = self.watermark(member);
        let covers_oath = self.advertised_floor[member] <= would_declare;
        if !covers_oath {
            return Ok(());
        }

        // One allocator orders ordinary events, advertisement stamps, and declarations.
        self.emitted[member] += 1;
        let own = u32::try_from(member).expect("members index stations");
        self.floors[member].observe(own, self.emitted[member]);
        let declared = self.watermark(member);
        prop_assert!(
            self.emitted[member] > declared.get(own),
            "a modeled declaration is always fresh above its cut",
        );
        self.window[member] = true;

        if let Some(meet) = self.oath_meet(member) {
            prop_assert!(meet <= declared);
        }
        let message = Message {
            generation: self.generations[member],
            counter: self.emitted[member],
            position: self.history[member].len(),
            payload: Payload::Declaration(declared),
        };

        // Instant self-delivery makes a later network echo an ordinary duplicate.
        let _ = self.delivered[member][member].insert((message.generation, message.counter));
        let _ = self.eligible[member][member].insert((message.generation, message.counter), true);
        self.history[member].push(message.clone());
        for to in (0..MEMBERS).filter(|&to| to != member) {
            self.channels[member][to].push_back(message.clone());
        }
        Ok(())
    }
}
