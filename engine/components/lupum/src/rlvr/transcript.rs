//! Typed framing for replay. No allocation, formatting or native-endian data.

use super::{TelemetryValue, ValidatedName, Verdict, rubric::Checks};
use crate::{StepContext, StepOutcome};
use core::{convert::Infallible, fmt, num::NonZeroU32};
use sha2::{Digest, Sha256};

/// A stable representation for the semantics of one task version.
/// Encode discriminants and all relevant fields in a fixed order. Omit
/// scratch, padding and memory addresses. Keep custom traversal bounded and
/// stop when [`Encoder::failed`] reports a size, work or cancellation failure.
pub trait Canonical {
    /// Emit a sequence of fields. Use [`Encoder::field`] for nested values.
    fn encode(&self, out: &mut Encoder<'_, '_>);
}

/// Maximum nesting depth permitted by [`Encoder::field`].
const MAX_FIELD_DEPTH: u8 = 64;

/// A bounded SHA-256 input. Each scalar has a type tag and a little-endian
/// byte count. Nested values have explicit opening and closing tags.
pub struct Encoder<'a, 'work> {
    hash: Sha256,
    remaining: Option<u32>,
    ctx: &'a mut StepContext<'work>,
    prepaid: usize,
    block: [u8; 64],
    used: usize,
    depth: u8,
}

impl Encoder<'_, '_> {
    /// Encode one nested value, including its boundaries.
    pub fn field<T: Canonical + ?Sized>(&mut self, value: &T) {
        if self.depth >= MAX_FIELD_DEPTH {
            self.remaining = None;
            return;
        }
        if self.write(&[0xfe]) {
            self.depth += 1;
            value.encode(self);
            self.depth -= 1;
            self.write(&[0xff]);
        }
    }

    /// One opaque byte string. Empty strings still occupy a field.
    pub fn bytes(&mut self, bytes: &[u8]) {
        self.scalar(0, bytes);
    }

    /// Stop iterating early after a refused write. The error is sticky.
    pub fn failed(&self) -> bool {
        self.remaining.is_none()
    }

    fn scalar(&mut self, tag: u8, bytes: &[u8]) {
        let Ok(length) = u32::try_from(bytes.len()) else {
            self.remaining = None;
            return;
        };
        self.write(&[tag]);
        self.write(&length.to_le_bytes());
        self.write(bytes);
    }

    /// Equivalent to `values.encode(self)`, including the v1 element tags.
    pub fn f64_slice(&mut self, values: &[f64]) {
        self.numbers(values, 12, f64::to_le_bytes);
    }

    /// Encode a canonical slice of unsigned 64-bit integers.
    pub fn u64_slice(&mut self, values: &[u64]) {
        self.numbers(values, 4, u64::to_le_bytes);
    }

    /// Encode a canonical slice of binary32 values, preserving every bit.
    pub fn f32_slice(&mut self, values: &[f32]) {
        self.numbers(values, 11, f32::to_le_bytes);
    }

    /// Encode a canonical slice of unsigned 32-bit integers.
    pub fn u32_slice(&mut self, values: &[u32]) {
        self.numbers(values, 3, u32::to_le_bytes);
    }

    fn numbers<T: Copy + Canonical, const N: usize>(
        &mut self,
        values: &[T],
        tag: u8,
        encode: impl Fn(T) -> [u8; N],
    ) {
        self.scalar(16, &(values.len() as u64).to_le_bytes());
        if !values.is_empty() && self.depth >= MAX_FIELD_DEPTH {
            self.remaining = None;
            return;
        }
        // A v1 field has two delimiters, a tag and a little-endian u32 length.
        let width = N + 7;
        let mut field = [0; 15];
        field[..3].copy_from_slice(&[0xfe, tag, N as u8]);
        field[width - 1] = 0xff;
        for value in values {
            let Some(left) = self.remaining else { break };
            if self.prepaid < width || left < width as u32 {
                // The scalar path preserves exact charges at either boundary.
                self.field(value);
            } else {
                self.prepaid -= width;
                self.remaining = Some(left - width as u32);
                field[6..6 + N].copy_from_slice(&encode(*value));
                self.stage(&field[..width]);
            }
        }
    }

    // Only prepaid bytes enter the staging buffer. Large aligned spans bypass it.
    fn stage(&mut self, mut bytes: &[u8]) {
        if self.used != 0 {
            let count = bytes.len().min(self.block.len() - self.used);
            self.block[self.used..self.used + count].copy_from_slice(&bytes[..count]);
            self.used += count;
            if self.used < self.block.len() {
                return;
            }
            self.hash.update(self.block);
            self.used = 0;
            bytes = &bytes[count..];
        }
        let (whole, tail) = bytes.split_at(bytes.len() / 64 * 64);
        if !whole.is_empty() {
            self.hash.update(whole);
        }
        self.block[..tail.len()].copy_from_slice(tail);
        self.used = tail.len();
    }

    fn write(&mut self, mut bytes: &[u8]) -> bool {
        self.remaining = self
            .remaining
            .and_then(|n| n.checked_sub(u32::try_from(bytes.len()).ok()?));
        if self.failed() {
            return false;
        }
        while !bytes.is_empty() {
            if self.prepaid == 0 {
                if self.ctx.checkpoint().is_err() || self.ctx.work().charge(1).is_err() {
                    self.remaining = None;
                    return false;
                }
                self.prepaid = 1024;
            }
            let (part, rest) = bytes.split_at(bytes.len().min(self.prepaid));
            self.stage(part);
            self.prepaid -= part.len();
            bytes = rest;
        }
        true
    }
}

macro_rules! number {
    ($ty:ty, $tag:literal) => {
        impl Canonical for $ty {
            fn encode(&self, out: &mut Encoder<'_, '_>) {
                out.scalar($tag, &self.to_le_bytes());
            }
        }
    };
}

number!(u8, 1);
number!(u16, 2);
number!(u32, 3);
number!(u64, 4);
number!(u128, 5);
number!(i8, 6);
number!(i16, 7);
number!(i32, 8);
number!(i64, 9);
number!(i128, 10);
number!(f32, 11);
number!(f64, 12);

impl Canonical for bool {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        out.scalar(13, &[u8::from(*self)]);
    }
}

impl Canonical for () {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        out.scalar(14, &[]);
    }
}

impl Canonical for crate::NoRefusal {
    fn encode(&self, _: &mut Encoder<'_, '_>) {
        match *self {}
    }
}

impl Canonical for Infallible {
    fn encode(&self, _: &mut Encoder<'_, '_>) {
        match *self {}
    }
}

impl Canonical for str {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        out.scalar(15, self.as_bytes());
    }
}

impl<T: Canonical> Canonical for [T] {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        out.scalar(16, &(self.len() as u64).to_le_bytes());
        for item in self {
            if out.failed() {
                break;
            }
            out.field(item);
        }
    }
}

impl<T: Canonical, const N: usize> Canonical for [T; N] {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        self.as_slice().encode(out);
    }
}

/// A constant-space commitment to the task version, seed and ordered records.
/// A verifier sees the current action and outcome before its own verdict.
/// The episode publishes the digest including that verdict.
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct Transcript {
    seed: u64,
    steps: u64,
    digest: [u8; 32],
    gate_mask: u64,
}

impl fmt::Debug for Transcript {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Transcript")
            .field("steps", &self.steps)
            .finish_non_exhaustive()
    }
}

impl Transcript {
    pub(super) fn start(task: &ValidatedName, seed: u64) -> Self {
        let mut hash = Sha256::new();
        hash.update(b"lupum.rlvr.v1/init");
        hash.update(seed.to_le_bytes());
        hash.update(task.as_str().as_bytes());
        Self {
            seed,
            steps: 0,
            gate_mask: 0,
            digest: hash.finalize().into(),
        }
    }

    /// Seed identifying the starting state for this task.
    pub fn seed(&self) -> u64 {
        self.seed
    }

    /// Number of actions, including scorable refusals.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// Passed checks at the last scored step, least significant bit first.
    /// Provisional outcomes and empty rubrics return zero.
    pub fn gate_mask(&self) -> u64 {
        self.gate_mask
    }

    /// SHA-256 digest of the current prefix.
    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }

    pub(super) fn observe<A: Canonical, O: Canonical, C: Canonical, R: Canonical>(
        &self,
        action: &A,
        outcome: &StepOutcome<O, C, R>,
        limit: NonZeroU32,
        ctx: &mut StepContext<'_>,
    ) -> Option<Self> {
        let steps = self.steps.checked_add(1)?;
        let mut hash = Sha256::new();
        hash.update(b"lupum.rlvr.v1/step");
        hash.update(self.digest);
        hash.update(steps.to_le_bytes());
        let mut out = Encoder {
            hash,
            remaining: Some(limit.get()),
            ctx,
            prepaid: 0,
            block: [0; 64],
            used: 0,
            depth: 0,
        };
        out.field(action);
        match outcome {
            StepOutcome::Accepted {
                observation,
                certificate,
                terminal,
                ..
            } => {
                out.field(&true);
                out.field(observation);
                out.field(certificate);
                out.field(terminal);
            }
            StepOutcome::Refused {
                observation,
                reason,
                ..
            } => {
                out.field(&false);
                out.field(observation);
                out.field(reason);
            }
        }
        out.field(&outcome.spent_work());
        out.remaining?;
        out.hash.update(&out.block[..out.used]);
        Some(Self {
            seed: self.seed,
            steps,
            gate_mask: 0,
            digest: out.hash.finalize().into(),
        })
    }

    pub(super) fn score(mut self, verdict: Verdict, gates: &Checks) -> Self {
        let mut hash = Sha256::new();
        if gates.records().is_empty() {
            hash.update(b"lupum.rlvr.v1/verdict");
        } else {
            // Domain separation preserves every rubric-free v1 replay.
            hash.update(b"lupum.rlvr.v2/rubric");
            self.gate_mask = gates.passed;
            hash.update(self.gate_mask.to_le_bytes());
            hash.update([gates.records().len() as u8]);
            for check in gates.records() {
                hash.update([check.id.len() as u8]);
                hash.update(check.id.as_bytes());
                hash.update([check.op as u8, u8::from(check.hard)]);
                for value in [check.measured, check.threshold] {
                    match value {
                        TelemetryValue::Bool(v) => hash.update([0, u8::from(v)]),
                        TelemetryValue::I64(v) => {
                            hash.update([1]);
                            hash.update(v.to_le_bytes());
                        }
                        TelemetryValue::U64(v) => {
                            hash.update([2]);
                            hash.update(v.to_le_bytes());
                        }
                        TelemetryValue::F64(v) => {
                            hash.update([3]);
                            hash.update(v.to_le_bytes());
                        }
                    }
                }
            }
        }
        hash.update(self.digest);
        hash.update([u8::from(verdict.passed)]);
        hash.update(verdict.score_bps.to_le_bytes());
        hash.update(verdict.cost_work.to_le_bytes());
        self.digest = hash.finalize().into();
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CancelSignal, StepError};
    use core::sync::atomic::{AtomicUsize, Ordering};

    struct Packet;
    impl Canonical for Packet {
        fn encode(&self, out: &mut Encoder<'_, '_>) {
            out.bytes(&[0; 3072]);
        }
    }

    fn record(
        action: &impl Canonical,
        credits: &mut u64,
        signal: CancelSignal<'_>,
    ) -> Result<u64, StepError<()>> {
        let start = Transcript::start(&ValidatedName::new("record").unwrap(), 0);
        let outcome: StepOutcome<(), (), ()> = StepOutcome::Refused {
            reason: (),
            observation: (),
            spent_work: 0,
        };
        let (record, spent) = StepContext::run(credits, signal, |ctx| {
            Ok(start.observe(action, &outcome, NonZeroU32::MAX, ctx))
        })?;
        record.ok_or(StepError::Environment(()))?;
        Ok(spent)
    }

    #[test]
    fn direct_blocks_and_partial_tail_preserve_the_v1_digest() {
        struct Pattern;
        impl Canonical for Pattern {
            fn encode(&self, out: &mut Encoder<'_, '_>) {
                let bytes: [u8; 3077] = core::array::from_fn(|i| (13 * i + i / 251) as u8);
                out.bytes(&bytes);
            }
        }
        let start = Transcript::start(&ValidatedName::new("record").unwrap(), 0);
        let outcome: StepOutcome<(), (), ()> = StepOutcome::Refused {
            reason: (),
            observation: (),
            spent_work: 0,
        };
        let (record, spent) = StepContext::run(&mut 4, CancelSignal::NEVER, |ctx| {
            Ok::<_, StepError<()>>(start.observe(&Pattern, &outcome, NonZeroU32::MAX, ctx))
        })
        .unwrap();
        assert_eq!(spent, 4);
        // Independently framed v1 bytes, hashed with OpenSSL.
        assert_eq!(
            record.unwrap().digest(),
            [
                92, 254, 252, 118, 32, 105, 114, 62, 10, 38, 143, 47, 78, 227, 7, 222, 223, 112,
                76, 114, 134, 2, 14, 124, 35, 226, 8, 117, 45, 108, 15, 120,
            ]
        );
    }

    #[test]
    fn a_one_byte_increase_can_start_a_second_kib_of_recording() {
        struct Blob(usize);
        impl Canonical for Blob {
            fn encode(&self, out: &mut Encoder<'_, '_>) {
                out.bytes(&[0; 981][..self.0]);
            }
        }
        // Nested byte string header, refusal tag, two units and work.
        const FRAMING: usize = 7 + 8 + 7 + 7 + 15;
        let full = Blob(1024 - FRAMING);
        let extra = Blob(1025 - FRAMING);
        assert_eq!(record(&full, &mut 1, CancelSignal::NEVER), Ok(1));
        assert_eq!(
            record(&extra, &mut 1, CancelSignal::NEVER),
            Err(StepError::Budget)
        );
        assert_eq!(record(&extra, &mut 2, CancelSignal::NEVER), Ok(2));
    }

    #[test]
    fn chunks_precharge_before_hashing_bytes_or_traversing_zero_sized_values() {
        let huge = [(); 500_000_000];
        for credits in [0, 1, 3] {
            let mut left = credits;
            assert_eq!(
                record(&huge, &mut left, CancelSignal::NEVER),
                Err(StepError::Budget)
            );
            assert_eq!(left, 0);
            assert_eq!(
                record(&Packet, &mut { credits }, CancelSignal::NEVER),
                Err(StepError::Budget)
            );
        }
        // Framing starts a fourth KiB.
        assert_eq!(record(&Packet, &mut 4, CancelSignal::NEVER), Ok(4));
    }

    #[test]
    fn cancellation_during_one_large_field_or_collection_keeps_previous_charges() {
        fn cancel(action: &impl Canonical) {
            let polls = AtomicUsize::new(0);
            let stop = || polls.fetch_add(1, Ordering::Relaxed) >= 2;
            let mut remaining = 10;
            assert_eq!(
                record(action, &mut remaining, CancelSignal::new(&stop)),
                Err(StepError::Cancelled)
            );
            assert_eq!(remaining, 9);
        }
        cancel(&Packet);
        cancel(&[(); 500_000_000]);
    }

    #[test]
    fn encoder_caps_field_nesting_depth_at_64() {
        struct Deep(usize);
        impl Canonical for Deep {
            fn encode(&self, out: &mut Encoder<'_, '_>) {
                if self.0 > 1 {
                    out.field(&Deep(self.0 - 1));
                } else {
                    out.bytes(b"ok");
                }
            }
        }
        struct Wrap<'a, T: ?Sized>(usize, &'a T);
        impl<T: Canonical + ?Sized> Canonical for Wrap<'_, T> {
            fn encode(&self, out: &mut Encoder<'_, '_>) {
                if self.0 > 0 {
                    out.field(&Wrap(self.0 - 1, self.1));
                } else {
                    self.1.encode(out);
                }
            }
        }
        struct Bulk<'a>(&'a [u64]);
        impl Canonical for Bulk<'_> {
            fn encode(&self, out: &mut Encoder<'_, '_>) {
                out.u64_slice(self.0);
            }
        }

        assert!(record(&Deep(64), &mut 16, CancelSignal::NEVER).is_ok());
        assert_eq!(
            record(&Deep(65), &mut 16, CancelSignal::NEVER),
            Err(StepError::Environment(()))
        );
        struct Dyn<'a>(&'a dyn Canonical);
        impl Canonical for Dyn<'_> {
            fn encode(&self, out: &mut Encoder<'_, '_>) {
                self.0.encode(out);
            }
        }
        // At depth 63, bulk and scalar slice encoding produce identical digests and work; at 64, both fail.
        let observe_digest = |action: &dyn Canonical, credits: &mut u64| {
            let start = Transcript::start(&ValidatedName::new("record").unwrap(), 0);
            let outcome: StepOutcome<(), (), ()> = StepOutcome::Refused {
                reason: (),
                observation: (),
                spent_work: 0,
            };
            let (rec, spent) = StepContext::run(credits, CancelSignal::NEVER, |ctx| {
                Ok(start.observe(&Dyn(action), &outcome, NonZeroU32::MAX, ctx))
            })?;
            Ok::<_, StepError<()>>((spent, rec.ok_or(StepError::Environment(()))?.digest()))
        };
        let (mut bulk_w, mut scalar_w) = (16, 16);
        let (bulk_spent, bulk_digest) =
            observe_digest(&Wrap(62, &Bulk(&[1, 2])), &mut bulk_w).unwrap();
        let (scalar_spent, scalar_digest) =
            observe_digest(&Wrap(62, &[1u64, 2][..]), &mut scalar_w).unwrap();
        assert_eq!((bulk_spent, bulk_digest), (scalar_spent, scalar_digest));
        assert_eq!(bulk_w, scalar_w);
        assert_eq!(
            record(&Wrap(63, &Bulk(&[1, 2])), &mut 16, CancelSignal::NEVER),
            Err(StepError::Environment(()))
        );
        assert_eq!(
            record(&Wrap(63, &[1u64, 2][..]), &mut 16, CancelSignal::NEVER),
            Err(StepError::Environment(()))
        );
    }
}

#[cfg(test)]
mod bulk_tests {
    use super::*;
    use crate::{CancelSignal, StepError};
    use alloc::vec::Vec;
    use proptest::prelude::*;

    struct Numbers<'a> {
        wide: &'a [u64],
        narrow: &'a [u32],
        doubles: &'a [f64],
        singles: &'a [f32],
        bulk: bool,
    }

    impl Canonical for Numbers<'_> {
        fn encode(&self, out: &mut Encoder<'_, '_>) {
            if self.bulk {
                out.u64_slice(self.wide);
                out.f32_slice(self.singles);
                out.u32_slice(self.narrow);
                out.f64_slice(self.doubles);
            } else {
                self.wide.encode(out);
                self.singles.encode(out);
                self.narrow.encode(out);
                self.doubles.encode(out);
            }
        }
    }

    fn record(
        numbers: &Numbers<'_>,
        limit: u32,
        budget: u64,
    ) -> (Result<Option<Transcript>, StepError<()>>, u64) {
        let initial = Transcript::start(&ValidatedName::new("bulk").unwrap(), 7);
        let outcome: StepOutcome<(), (), ()> = StepOutcome::Refused {
            reason: (),
            observation: (),
            spent_work: 0,
        };
        let mut credits = budget;
        let mut result = None;
        let count = allocation_counter::measure(|| {
            result = Some(StepContext::run(&mut credits, CancelSignal::NEVER, |ctx| {
                Ok(initial.observe(numbers, &outcome, NonZeroU32::new(limit).unwrap(), ctx))
            }));
        });
        assert_eq!((count.count_total, count.bytes_total), (0, 0));
        (result.unwrap().map(|(record, _)| record), credits)
    }

    proptest! {
        #[test]
        fn bulk_preserves_v1_bytes_and_prepaid_boundaries(
            bits in prop::collection::vec(any::<u64>(), 0..240),
            budget in 0..16u64,
            limit in 1..14000u32,
        ) {
            let doubles: Vec<_> = bits.iter().copied().map(f64::from_bits).collect();
            let narrow: Vec<_> = bits.iter().map(|&x| x as u32).collect();
            let singles: Vec<_> = narrow.iter().copied().map(f32::from_bits).collect();
            let scalar = Numbers { wide: &bits, narrow: &narrow, doubles: &doubles, singles: &singles, bulk: false };
            let bulk = Numbers { bulk: true, ..scalar };
            prop_assert_eq!(record(&scalar, limit, budget), record(&bulk, limit, budget));
            let full = record(&bulk, u32::MAX, u64::MAX);
            prop_assert!(matches!(full.0, Ok(Some(_))));
            prop_assert_eq!(record(&scalar, u32::MAX, u64::MAX), full);
        }
    }
}
