//! Signed dependency envelopes over a bounded station set and the exact
//! fork-freedom decision.
//!
//! A door of a replicated machine writes one coordinate of a global state
//! whose coordinates are finite chains, and every door only raises. Such a
//! network converges to one fixed point from every seed in every firing
//! order when every target is monotone in the other coordinates; when a door
//! may lower another door's target, two schedules can park the machine in
//! two different fixed points. The report refuted every circuit
//! condition proposed for that fork: a fork needs one transient inhibition,
//! not a cycle (`MinervaOrder.SignedEnvelope`, S834 and). What
//! is exact is a law on the *envelope* of dependencies a door set declares.
//!
//! This module ships that envelope as a value. A [`SignedEnvelope`] records,
//! for at most [`ENVELOPE_MAX_STATIONS`] stations, which raises of a tail
//! station may raise a head station's target and which may lower it, one
//! `u64` row per head with one bit per tail. [`SignedEnvelope::admits`]
//! decides the exact universal law: every inflationary network whose raw
//! signed arcs lie inside the envelope is fork-free from every seed, under
//! unit updates and for every choice of positive heights, exactly when no
//! station with an allowed positive self-arc has an allowed negative arc
//! from another station. [`SignedEnvelope::refusal`] names the offending
//! pair, which is the two-station carrier that forks; a refusal says the
//! envelope permits a fork, never that a given realization forks.
//! [`SignedEnvelope::is_monotone`] decides the stricter law the jump
//! discipline needs, where a door writes its whole target at once: no
//! negative arc at all, self-arcs included. On Boolean stations the two
//! disciplines coincide.
//!
//! The law composes. [`SignedEnvelope::inhibited`] is the set of heads with
//! an allowed negative cross arc and [`SignedEnvelope::retaining`] the set
//! of stations with an allowed positive self-arc; the union of two envelopes
//! admits exactly when the union of the inhibited sets misses the union of
//! the retaining sets, so a module's interface obligation is two masks
//! ([`SignedEnvelope::union`]).
//!
//! The station count is bounded so every operation is heap-free scalar
//! arithmetic over fixed row arrays. Minerva does not extract the envelope
//! from a door's code: which arcs a door can show is the caller's
//! declaration, and the decision is exact for that declaration.

/// The largest station count a [`SignedEnvelope`] carries: the width of a row.
pub const ENVELOPE_MAX_STATIONS: usize = 64;

/// A signed envelope of allowed dependencies over `stations` stations.
///
/// `raises[head]` holds bit `tail` exactly when a unit raise of `tail` may
/// raise the target of `head` (a positive arc `tail -> head`); `lowers[head]`
/// holds bit `tail` exactly when such a raise may lower it (a negative arc).
/// Both may hold on one pair. Rows of stations at or beyond `stations`, and
/// bits at or beyond `stations` in any row, are clear.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SignedEnvelope {
    stations: usize,
    raises: [u64; ENVELOPE_MAX_STATIONS],
    lowers: [u64; ENVELOPE_MAX_STATIONS],
}

/// The pair an envelope is refused on.
///
/// A negative arc `tail -> head` whose head may also retain its value through
/// a positive self-arc. The network in which `head` targets its height while
/// `tail` is unset and holds its value once `tail` has risen realizes exactly
/// these two arcs and forks from the state with both unset.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Refusal {
    /// The station whose raise may lower the head's target.
    pub tail: usize,
    /// The station that may retain its value and may be inhibited.
    pub head: usize,
}

impl SignedEnvelope {
    /// The row mask for `stations` stations, or `None` when the count is zero
    /// or exceeds [`ENVELOPE_MAX_STATIONS`].
    const fn mask(stations: usize) -> Option<u64> {
        if stations == 0 || stations > ENVELOPE_MAX_STATIONS {
            None
        } else if stations == ENVELOPE_MAX_STATIONS {
            Some(u64::MAX)
        } else {
            Some((1u64 << stations) - 1)
        }
    }

    /// The empty envelope: no dependency is allowed. Its realizations are the
    /// networks whose every target is constant on the box.
    ///
    /// Returns `None` when `stations` is zero or exceeds
    /// [`ENVELOPE_MAX_STATIONS`].
    #[must_use]
    pub const fn empty(stations: usize) -> Option<Self> {
        if Self::mask(stations).is_none() {
            return None;
        }
        Some(Self {
            stations,
            raises: [0u64; ENVELOPE_MAX_STATIONS],
            lowers: [0u64; ENVELOPE_MAX_STATIONS],
        })
    }

    /// The number of stations the envelope ranges over.
    #[must_use]
    pub const fn stations(&self) -> usize {
        self.stations
    }

    /// Allows a positive arc `tail -> head`, and reports whether both
    /// stations are in range. Out-of-range stations leave the envelope
    /// unchanged.
    #[must_use]
    pub const fn allow_positive(&mut self, tail: usize, head: usize) -> bool {
        if tail < self.stations && head < self.stations {
            self.raises[head] |= 1u64 << tail;
            true
        } else {
            false
        }
    }

    /// Allows a negative arc `tail -> head`, and reports whether both
    /// stations are in range. Out-of-range stations leave the envelope
    /// unchanged.
    #[must_use]
    pub const fn allow_negative(&mut self, tail: usize, head: usize) -> bool {
        if tail < self.stations && head < self.stations {
            self.lowers[head] |= 1u64 << tail;
            true
        } else {
            false
        }
    }

    /// Whether the positive arc `tail -> head` is allowed. Stations out of
    /// range carry no arc.
    #[must_use]
    pub const fn positive(&self, tail: usize, head: usize) -> bool {
        tail < self.stations && head < self.stations && self.raises[head] & (1u64 << tail) != 0
    }

    /// Whether the negative arc `tail -> head` is allowed. Stations out of
    /// range carry no arc.
    #[must_use]
    pub const fn negative(&self, tail: usize, head: usize) -> bool {
        tail < self.stations && head < self.stations && self.lowers[head] & (1u64 << tail) != 0
    }

    /// The union with `other`: an arc is allowed exactly when it is allowed in
    /// either envelope. The declared dependencies of two door sets compose
    /// this way.
    ///
    /// Returns `None` when the station counts differ.
    #[must_use]
    pub const fn union(&self, other: &Self) -> Option<Self> {
        if self.stations != other.stations {
            return None;
        }
        let mut raises = [0u64; ENVELOPE_MAX_STATIONS];
        let mut lowers = [0u64; ENVELOPE_MAX_STATIONS];
        let mut head = 0;
        while head < self.stations {
            raises[head] = self.raises[head] | other.raises[head];
            lowers[head] = self.lowers[head] | other.lowers[head];
            head += 1;
        }
        Some(Self {
            stations: self.stations,
            raises,
            lowers,
        })
    }

    /// The stations with an allowed negative arc from another station, as a
    /// row mask: the heads a declared inhibition may reach.
    #[must_use]
    pub const fn inhibited(&self) -> u64 {
        let mut out = 0u64;
        let mut head = 0;
        while head < self.stations {
            if self.lowers[head] & !(1u64 << head) != 0 {
                out |= 1u64 << head;
            }
            head += 1;
        }
        out
    }

    /// The stations with an allowed positive self-arc, as a row mask: the
    /// stations that may retain a raised value. Every inflationary target
    /// that is not constantly its height has one. Actual incoming arcs require
    /// retention; permissions need no witness. Constant top realizes every envelope.
    #[must_use]
    pub const fn retaining(&self) -> u64 {
        let mut out = 0u64;
        let mut head = 0;
        while head < self.stations {
            if self.raises[head] & (1u64 << head) != 0 {
                out |= 1u64 << head;
            }
            head += 1;
        }
        out
    }

    /// The exact universal law under unit updates: every inflationary
    /// network whose raw signed arcs lie inside this envelope is fork-free
    /// from every seed, for every choice of positive heights, exactly when no
    /// inhibited station retains. Acceptance proves that every such network
    /// reaches the least fixed point above its seed on every fair schedule.
    #[must_use]
    pub const fn admits(&self) -> bool {
        self.inhibited() & self.retaining() == 0
    }

    /// The least station of `mask` below `stations`, or `stations` when the
    /// mask is clear there.
    const fn least_bit(mask: u64, stations: usize) -> usize {
        let mut bit = 0;
        while bit < stations {
            if mask & (1u64 << bit) != 0 {
                return bit;
            }
            bit += 1;
        }
        stations
    }

    /// The least pair the envelope is refused on, or `None` when it admits:
    /// the least retaining head with a negative cross arc, and the least tail
    /// of such an arc.
    #[must_use]
    pub const fn refusal(&self) -> Option<Refusal> {
        let mut head = 0;
        while head < self.stations {
            let cross = self.lowers[head] & !(1u64 << head);
            if self.raises[head] & (1u64 << head) != 0 && cross != 0 {
                return Some(Refusal {
                    tail: Self::least_bit(cross, self.stations),
                    head,
                });
            }
            head += 1;
        }
        None
    }

    /// Whether no negative arc is allowed at all: the rule the jump
    /// discipline needs, where a door writes its whole target at once and a
    /// negative self-arc can overshoot a common fixed point. Every
    /// realization of a monotone envelope reaches the least fixed point above
    /// its seed under either discipline.
    #[must_use]
    pub const fn is_monotone(&self) -> bool {
        let mut head = 0;
        while head < self.stations {
            if self.lowers[head] != 0 {
                return false;
            }
            head += 1;
        }
        true
    }
}

// Private extraction roots for the envelope assurance lane. Each calls the
// shipped operation rather than restating it, and ordinary builds eliminate
// them as unused. Keeping the roots free-standing lets Charon select the
// envelope algebra without translating unrelated code.
#[allow(dead_code)]
pub(super) const fn envelope_empty_extraction_root(stations: usize) -> Option<SignedEnvelope> {
    SignedEnvelope::empty(stations)
}

#[allow(dead_code)]
pub(super) const fn envelope_allow_positive_extraction_root(
    mut envelope: SignedEnvelope,
    tail: usize,
    head: usize,
) -> (SignedEnvelope, bool) {
    let recorded = envelope.allow_positive(tail, head);
    (envelope, recorded)
}

#[allow(dead_code)]
pub(super) const fn envelope_allow_negative_extraction_root(
    mut envelope: SignedEnvelope,
    tail: usize,
    head: usize,
) -> (SignedEnvelope, bool) {
    let recorded = envelope.allow_negative(tail, head);
    (envelope, recorded)
}

#[allow(dead_code)]
pub(super) const fn envelope_positive_extraction_root(
    envelope: &SignedEnvelope,
    tail: usize,
    head: usize,
) -> bool {
    envelope.positive(tail, head)
}

#[allow(dead_code)]
pub(super) const fn envelope_negative_extraction_root(
    envelope: &SignedEnvelope,
    tail: usize,
    head: usize,
) -> bool {
    envelope.negative(tail, head)
}

#[allow(dead_code)]
pub(super) const fn envelope_union_extraction_root(
    left: &SignedEnvelope,
    right: &SignedEnvelope,
) -> Option<SignedEnvelope> {
    left.union(right)
}

#[allow(dead_code)]
pub(super) const fn envelope_inhibited_extraction_root(envelope: &SignedEnvelope) -> u64 {
    envelope.inhibited()
}

#[allow(dead_code)]
pub(super) const fn envelope_retaining_extraction_root(envelope: &SignedEnvelope) -> u64 {
    envelope.retaining()
}

#[allow(dead_code)]
pub(super) const fn envelope_admits_extraction_root(envelope: &SignedEnvelope) -> bool {
    envelope.admits()
}

#[allow(dead_code)]
pub(super) const fn envelope_refusal_extraction_root(envelope: &SignedEnvelope) -> Option<Refusal> {
    envelope.refusal()
}

#[allow(dead_code)]
pub(super) const fn envelope_is_monotone_extraction_root(envelope: &SignedEnvelope) -> bool {
    envelope.is_monotone()
}

#[cfg(test)]
mod tests {
    use super::{ENVELOPE_MAX_STATIONS, Refusal, SignedEnvelope};

    fn envelope(
        stations: usize,
        positive: &[(usize, usize)],
        negative: &[(usize, usize)],
    ) -> SignedEnvelope {
        let mut envelope = SignedEnvelope::empty(stations).expect("in range");
        for &(tail, head) in positive {
            assert!(envelope.allow_positive(tail, head), "arc in range");
        }
        for &(tail, head) in negative {
            assert!(envelope.allow_negative(tail, head), "arc in range");
        }
        envelope
    }

    #[test]
    fn empty_respects_the_bounds_and_allows_nothing() {
        assert!(
            SignedEnvelope::empty(0).is_none(),
            "zero stations is refused"
        );
        assert!(
            SignedEnvelope::empty(ENVELOPE_MAX_STATIONS + 1).is_none(),
            "the row width bounds the station count"
        );
        let mut full = SignedEnvelope::empty(ENVELOPE_MAX_STATIONS).expect("width is in range");
        assert!(full.admits(), "nothing is inhibited");
        assert!(full.is_monotone(), "nothing lowers");
        assert!(!full.positive(63, 63), "no arc is allowed");
        assert!(
            !full.allow_positive(64, 0),
            "an out-of-range tail is refused"
        );
        assert!(
            !full.allow_negative(0, 64),
            "an out-of-range head is refused"
        );
        assert!(
            !full.negative(64, 64),
            "an out-of-range pair carries no arc"
        );
        assert!(full.allow_negative(62, 63) && full.allow_positive(63, 63));
        assert_eq!(full.refusal(), Some(Refusal { tail: 62, head: 63 }));
        assert_eq!(full.inhibited(), 1u64 << 63);
        assert_eq!(full.retaining(), 1u64 << 63);
    }

    #[test]
    fn the_race_and_the_latches_are_refused_on_their_inhibition() {
        // R: F1 = 1, F2 = x2 or not x1. Its only arcs are 1 -neg-> 2 and 2 -pos-> 2.
        let race = envelope(2, &[(1, 1)], &[(0, 1)]);
        assert!(!race.admits(), "the race forks");
        assert_eq!(race.refusal(), Some(Refusal { tail: 0, head: 1 }));
        assert!(!race.is_monotone(), "the race lowers");
        // L: both self-arcs positive, both cross arcs negative.
        let latches = envelope(2, &[(0, 0), (1, 1)], &[(0, 1), (1, 0)]);
        assert!(!latches.admits(), "the latches fork");
        assert_eq!(
            latches.refusal(),
            Some(Refusal { tail: 1, head: 0 }),
            "the least retaining inhibited head, with its least tail"
        );
        assert_eq!(latches.inhibited(), 0b11);
        assert_eq!(latches.retaining(), 0b11);
    }

    #[test]
    fn a_lowered_head_that_cannot_retain_is_admitted() {
        // A negative cross arc into a station with no positive self-arc: no
        // inflationary realization can witness that permission. Realizations
        // still exist: the head must be constant top throughout the box.
        let constant_head = envelope(2, &[(0, 0)], &[(0, 1)]);
        assert!(constant_head.admits(), "station 1 cannot retain");
        assert_eq!(constant_head.refusal(), None);
        assert_eq!(constant_head.inhibited(), 0b10);
        assert_eq!(constant_head.retaining(), 0b01);
        assert!(!constant_head.is_monotone(), "the arc is still negative");
    }

    #[test]
    fn a_negative_self_arc_is_admitted_but_not_monotone() {
        // J: heights (2, 1); the only negative arc is the self-arc at station 0.
        let jump = envelope(2, &[(0, 0), (1, 0)], &[(0, 0)]);
        assert!(
            jump.admits(),
            "no negative cross arc: unit updates converge"
        );
        assert!(
            !jump.is_monotone(),
            "the self-arc breaks the jump discipline"
        );
        assert_eq!(jump.inhibited(), 0, "a self-arc inhibits nothing");
        assert_eq!(jump.retaining(), 0b01);
    }

    #[test]
    fn the_union_composes_the_two_masks() {
        // Module A lowers station 2 from station 0; module B retains station 2.
        let a = envelope(3, &[(0, 0)], &[(0, 2)]);
        let b = envelope(3, &[(2, 2), (1, 1)], &[]);
        assert!(a.admits() && b.admits(), "each module admits alone");
        let joint = a.union(&b).expect("counts agree");
        assert!(!joint.admits(), "the composition permits the fork");
        assert_eq!(joint.refusal(), Some(Refusal { tail: 0, head: 2 }));
        assert_eq!(joint.inhibited(), a.inhibited() | b.inhibited());
        assert_eq!(joint.retaining(), a.retaining() | b.retaining());
        assert!(joint.positive(1, 1) && joint.negative(0, 2) && !joint.negative(2, 0));
        assert!(
            a.union(&envelope(2, &[], &[])).is_none(),
            "different station counts do not compose"
        );
        assert_eq!(
            a.union(&SignedEnvelope::empty(3).expect("in range")),
            Some(a),
            "the empty envelope is the unit"
        );
    }
}
