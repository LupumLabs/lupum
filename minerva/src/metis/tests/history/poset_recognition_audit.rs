//! Poset recognition audit.
//!
//! `proofs/Minerva/Minerva/Order/PosetRecognition.lean` owns the
//! theorems at arbitrary size: saturation avoiding a set returns the
//! greatest reachable set that avoids it, the needs-set of a letter is
//! the intersection of the reachable sets that hold it, and the test
//! (every live letter has a reachable needs-set) holds exactly when the
//! reachable family is closed under intersection, in at most
//! `(2n + 1) n²` gate queries. This suite is the bounded audit over
//! every monotone gate on at most four letters, each guard a monotone
//! Boolean function of the other letters:
//!
//! * the BFS family, the saturation, the needs-sets and the test agree
//!   with the theorems on every gate;
//! * the decided rows: the chain passes, the disjunction fails at `2`,
//!   and the gate of `three` fails at `1`.
//!
//! `proofs/Minerva/Minerva/Order/PosetRecognitionQueries.lean` owns the
//! query bounds at arbitrary size: a schedule of greedy passes that
//! decides the same property in at most `4 n²` gate queries, and the
//! adversary pair that forces `t (b - 1)` queries on `b` free letters
//! and `t` dependent letters. This suite audits both:
//!
//! * the quadratic schedule agrees with intersection closure of the BFS
//!   family on every gate, within `4 n²` queries;
//! * the reference gate and each changed gate differ exactly at the
//!   queries that the lower bound counts, the reference gate is closed
//!   under intersection, and no changed gate is;
//! * on three free and three dependent letters, the gates of the
//!   sharper bound `b (t + 1)` differ from the reference exactly inside
//!   their classes of queries, the classes are pairwise disjoint, no
//!   changed gate is closed under intersection, and both schedules ask
//!   at least twelve queries against the reference.
//!
//! `proofs/Minerva/Minerva/Order/PosetRecognitionCertificates.lean` owns
//! the cover certificate and its recognizer at arbitrary size: the
//! predecessor, dead-letter and cover answers of a poset force its
//! family, and restart scans, one avoidance pass per letter and the
//! verification of the candidate's certificate decide the same property
//! in at most `n² + n + ⌊n² / 4⌋` gate queries. This suite audits both:
//!
//! * the cover recognizer agrees with intersection closure of the BFS
//!   family on every gate, within `n² + n + ⌊n² / 4⌋` queries;
//! * the decided rows: the chain passes with 11 queries, the disjunction
//!   fails with 15 and the gate of `three` with 10, the adversary's
//!   reference gate passes with 11 and its changed gate fails with 9, and
//!   the chain's certificate has five pairs;
//! * the peel recognizer (sweeps, one peel per letter, verification)
//!   agrees with intersection closure of the BFS family on every gate,
//!   within `n (n + 5) / 2 + ⌊n² / 4⌋` queries, and reproduces the decided
//!   rows `peel_rows`: 10, 16, 10, 11 and 10 queries;
//! * on every gate whose family is closed under intersection, the
//!   certificate of the order read off the family is true for the gate,
//!   has `n` plus the number of covers pairs, and every gate that gives
//!   its answers has the same family.
//!
//! The schedules are provided methods of `Oracle` on `u64` sets, so they
//! run unchanged on `PosetGate`, the conjunctive gate of an order on at
//! most 64 letters. On the families intake:
//!
//! * on each of the 1, 3, 19 and 219 strict orders of one to four letters,
//!   the wide gate and its table give the same family, verdicts and counts;
//! * the helper-and-leaf family at `k = 2, 3, 4` (`n = 13, 25, 41`): both
//!   recognizers pass, `peel_recognize` with 142, 477 and 1,236 queries and
//!   `cover_recognize` with 181, 667 and 1,817, within their bounds; on the
//!   sweep word, `Σ (ht − 1) + Σ q + 2c` is 102, 389 and 1,072 against
//!   `n (n − 1) / 2` = 78, 300 and 820, so Q431 fails as posed;
//! * the bottom letter below `⌊n/2⌋` letters below `⌈n/2⌉ − 1`, scanned
//!   from the top, costs `peel_recognize` exactly one less than its bound,
//!   `n (n + 5) / 2 + ⌊n² / 4⌋ − 1` queries, for `n = 1` to `64`; at four
//!   letters it is the layered gate of `peel_layered_row`, with 21;
//! * `base` with its `t` dependent letters scanned first and `b` free ones
//!   costs `n (n + 3) / 2 + t (b + 1)`, which is the intake's count
//!   `n (n + 5) / 2 + ⌊n² / 4⌋ − ⌊n/2⌋` when `t = ⌈n/2⌉`;
//! * `D(3) = 5` by exhaustive minimax over the 216 gates on three letters,
//!   3 of which fail, through 752 mixed states;
//! * the packet's reachable-only tree on four letters decides all 160,000
//!   gates within ten queries, with the depths of its log, and asks every
//!   set after the earlier answers certify it reachable.
//!
//! On the intake, with `batch_recognize` (the report's geometric
//! maximal batches in place of PEEL, T8), the monotone cache `Cached` and
//! T3's stage adversary `Adversary`, all on `Oracle`:
//!
//! * T3 against every schedule here, for `n = 3` to `64`: every set asked is
//!   a prefix of the adversary's word, every answer is its final chain's, all
//!   accept, `peel_recognize` with `n (n + 1) / 2 + 3n − 2` queries and
//!   `batch_recognize` with `n (n + 1) / 2 + 4n − 3`, above T3's
//!   `n (n + 1) / 2 − 4`; on three and four letters both verdicts stay
//!   consistent until its stop, after 2 and 6 queries, and only YES after;
//! * `batch_recognize` agrees with intersection closure of the BFS family on
//!   every gate to four letters, at most 2, 8, 15 and 25 queries, and asks
//!   T8's count on the helper-and-leaf family, 30, 142, 421, 1,006 and 2,058
//!   for `k = 1` to `5`;
//! * on the bottom family, `base` with dependents first and T5's late
//!   isolate, the batches, cached or not, follow closed forms with `⌈log₂⌉`
//!   failed checkpoints per letter; on the late isolate both recognizers ask
//!   at least T5's `n + 2bt`;
//! * the cache keeps every verdict on every gate to four letters, at most 13
//!   and 14 queries for peel and batches, and the cached batches ask at most
//!   21 and 30 on the 5,552 and 159,126 poset boxes of five and six letters,
//!   dead letters included, each query at a down-set;
//! * T4: its `2n − 1` answers leave 9 and 900 gates on three and four
//!   letters, all YES, in four families with two full-support chains.
//!
//! On the exception adversary of a new lower-bound argument, where `b` free
//! letters come first and `t ≥ 2` dependent letters after them, a map sends
//! each free letter to its exception, the one dependent letter it is not
//! below, and `ExceptionGate` is the conjunctive gate of that order with the
//! threshold of two other dependent letters added:
//!
//! * on each of the 94 maps to six letters the family is the down-sets of the
//!   order, closed under intersection, and each of the 430 changed gates, one
//!   per free letter `y` and dependent letter `x` other than its exception, is
//!   not closed and differs from it only at `x` and the free letters but `y`
//!   with the exception of `y`;
//! * `ExceptionAdversary` against every schedule, for `b` to 16 and `t` to 16
//!   and at every split of 64 letters, with θ from 0 to 3 and `⌊√t⌋`: all
//!   accept, every candidate set ends as one letter, every answer is the
//!   final map's, and every count is at least `exception_bound`; no schedule
//!   bets on a candidate that keeps a rival, so θ is idle, and at
//!   `b = t = 32` the batches ask 2,361 queries and peel 3,136, against the
//!   bound's 1,690 at θ = 3, `n²/4` = 1,024 and `n²/2` = 2,048;
//! * the exact game over the exception and changed gates alone has value 2,
//!   3, 5, 4, 6, 6 and 7 at `(b, t)` = (1, 2), (1, 3), (1, 4), (2, 2), (2, 3),
//!   (3, 2) and (1, 5), against best bounds 2, 3, 5, 3, 6, 5 and 6;
//! * in 256 runs per shape to six letters and per θ to `b t`, the first on
//!   that game's optimal tree where it is computed and the others on
//!   pseudo-random splitting queries, which bet on candidates with rivals
//!   once `t ≥ 3`, every run ends YES with one candidate each, every answer
//!   is the final map's, and every count is at least the bound, which some
//!   run meets at (1, 2), (1, 3), (1, 4), (2, 3) and (1, 5).
//!
//! The hybrid gate of a second lower-bound argument, `ExceptionGate` with
//! `hybrid` set, also enables a dependent letter `x` at a set that holds it,
//! or that holds the free letters but some `y` together with a dependent
//! letter other than `x` and the exception of `y`. On each of the 94 maps its
//! family is the exception gate's, and each of its 430 changed gates is not
//! closed and differs from it at one query of the table, which has no self
//! queries. The exact game over these gates has value `2b (t − 1)`, twice the
//! covers: 2, 4, 4, 6, 6, 8 and 8 on the seven shapes of the exception game.
//! `HybridAdversary` keeps the candidates but no bets; at a set that misses
//! one free letter and holds one dependent letter it answers no when the
//! dependent letter is the only candidate of the missed one, and otherwise
//! yes, dropping it as a candidate. Against every schedule, at the shapes of
//! `ExceptionAdversary`, it draws the same counts, each at least
//! `2b (t − 1)`, and every answer is the final map's; at `b = t = 32` the
//! batches ask 2,361 against 1,984. In 256 sampled runs per shape to six
//! letters every count is at least the bound, and some run meets it on every
//! shape.
//!
//! the grouped spoilers, `spoiler_family`, have two sides of `g` groups of
//! `k` core letters, the core of `B` below the core of `T`, and per side and
//! group a spoiler above the core of the earlier groups of its side and three
//! helpers below the core of the group. At seven `(g, k)` to 64 letters every
//! schedule accepts, and the covers, the comparable pairs and the counts of
//! `peel_recognize`, `batch_recognize` and `Cached` follow the intake's closed
//! forms and table. By those forms the family refutes the Lemma L (T10),
//! `c − S ≤ 7m²/32 + Km`, at `g = 16` and `k ≥ 220 + 4K`, and at `g = k` the
//! batches ask `3m²/4 − O(m^(3/2))` queries, cached or not, so their worst
//! case is 3/4 in the limit. At these sizes they sit near `m²/2`, from 0.46
//! to 0.56 `m²` at `g = 2`: the counts corroborate the closed forms at
//! carrier size only.
//!
//! the doubling search with bisection, `doubling_search`, is PEEL's third
//! predecessor search, on `Oracle` as `doubling` and `doubling_recognize` and on
//! `Wide` sets past 64 letters; `grouped` gives the spoilers `q` helpers. On the
//! intake's predictions, each confirmed:
//!
//! * the recognizer agrees with intersection closure on every gate to four
//!   letters, asks only certified sets without their letter (`Certifier`), at
//!   most 2, 7, 13 and 21 queries as peel, and 23 on the prompt's example;
//! * the helpers-first words at `q = 2`, `g = k = s`: E = 88, 247 and 517,
//!   200, 589 and 1,365 queries; the seven shapes, 339 to 2,111 queries;
//! * Theorem D, `E ≤ min(2Q, 8Δ + 16m + 2A_t log₂ (1 + Q/A_t) + 2m (t − 1))`,
//!   proved at each pair by an exact lower bound for the logarithm, with the
//!   integer lemmas of its proof, on every pair of an order and a linear
//!   extension to seven letters (eight, ignored) and on a grouped grid, where
//!   it adds nothing to `E ≤ 2Q`; it says more on two layers of 32;
//! * the excess depends on the word: 15 to 23 over the 1,512 words at `(2, 1,
//!   0)`; on the staircase S(4, 6, 9) `E − Q = 3m − 26` from 10 to 320 letters;
//!   complete layers follow the report's formula on 4,680 tuples.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use super::family_audit::Family;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::cell::{Cell, RefCell};

/// `has` and `atoms` of `family_audit`, widened to the `u64` sets of the
/// recognizers; the `u32` tables and families convert losslessly.
fn has(mask: impl Into<u64>, atom: u32) -> bool {
    mask.into() & (1 << atom) != 0
}

fn atoms(mask: impl Into<u64>) -> impl Iterator<Item = u32> {
    let mut rest = mask.into();
    core::iter::from_fn(move || {
        let atom = (rest != 0).then(|| rest.trailing_zeros());
        rest &= rest.wrapping_sub(1);
        atom
    })
}

/// A gate on letters `0..width`: `guards[x]` is the truth table of the
/// guard of `x`, indexed by the other letters packed in order.
struct Gate {
    width: u32,
    guards: Vec<u32>,
    queries: Cell<u64>,
}

/// The other letters of `x`, packed in order.
fn pack(set: u32, x: u32) -> u32 {
    (set & ((1 << x) - 1)) | ((set >> (x + 1)) << x)
}

/// A gate asked through `PosetRecognitionQueries.oracle`, with a query
/// counter. The schedules are provided methods on `u64` sets, so the
/// tables of `Gate` and the predecessor masks of `PosetGate` run the same
/// code.
trait Oracle {
    /// The letters are `0..width`.
    fn width(&self) -> u32;

    fn queries(&self) -> &Cell<u64>;

    /// The answer of the gate at `x` and `set`, not counted.
    fn oracle(&self, x: u32, set: u64) -> bool;

    fn enabled(&self, x: u32, set: u64) -> bool {
        self.queries().set(self.queries().get() + 1);
        self.oracle(x, set)
    }

    /// Saturation avoiding `avoid`, with `width` rounds, as in `sat`.
    fn sat(&self, avoid: u64) -> u64 {
        let mut set = 0;
        for _ in 0..self.width() {
            let fresh = (0..self.width())
                .filter(|&x| !has(avoid | set, x))
                .filter(|&x| self.enabled(x, set))
                .fold(0, |acc, x| acc | (1 << x));
            if fresh == 0 {
                break;
            }
            set |= fresh;
        }
        set
    }

    /// The ND13 schedule: the live carrier, the needs relation, and the
    /// feasibility test of each live needs-set.
    fn check(&self) -> (bool, u64, Vec<u64>) {
        let full = u64::MAX >> (64 - self.width());
        let live = self.sat(0);
        let without: Vec<u64> = (0..self.width()).map(|e| self.sat(1 << e)).collect();
        let needs: Vec<u64> = (0..self.width())
            .map(|d| {
                (0..self.width())
                    .filter(|&e| !has(without[e as usize], d))
                    .fold(0, |a, e| a | (1 << e))
            })
            .collect();
        let pass = (0..self.width())
            .filter(|&d| has(live, d))
            .all(|d| self.sat(full & !needs[d as usize]) == needs[d as usize]);
        (pass, live, needs)
    }

    /// The greedy pass of `PosetRecognitionQueries.pass` from the executed
    /// set `start`: a letter of the word that is not yet executed is asked
    /// at the executed set and executed when enabled. Returns the executed
    /// set, `start` included, and the letters the pass executed.
    fn pass(&self, start: u64, word: &[u32]) -> (u64, Vec<u32>) {
        let mut set = start;
        let mut done = Vec::new();
        for &x in word {
            if !has(set, x) && self.enabled(x, set) {
                set |= 1 << x;
                done.push(x);
            }
        }
        (set, done)
    }

    /// The quadratic schedule of `PosetRecognitionQueries.recognize`:
    /// `width` sweeps for a legal word of the live letters; for each
    /// letter one pass without it and one fixed-point test; for each
    /// live letter one pass over its needs-set.
    fn recognize(&self) -> bool {
        let letters: Vec<u32> = (0..self.width()).collect();
        let sweeps: Vec<u32> = letters
            .iter()
            .flat_map(|_| letters.iter().copied())
            .collect();
        let (_, word) = self.pass(0, &sweeps);
        let mut quiet = true;
        let without: Vec<u64> = letters
            .iter()
            .map(|&e| {
                let rest: Vec<u32> = word.iter().copied().filter(|&x| x != e).collect();
                let (set, _) = self.pass(0, &rest);
                let enabled_outside = letters
                    .iter()
                    .any(|&x| x != e && !has(set, x) && self.enabled(x, set));
                quiet &= !enabled_outside;
                set
            })
            .collect();
        let mut tests = true;
        for &d in &word {
            let need = letters
                .iter()
                .filter(|&&e| !has(without[e as usize], d))
                .fold(0, |acc, &e| acc | (1 << e));
            let rest: Vec<u32> = word.iter().copied().filter(|&x| has(need, x)).collect();
            let (set, _) = self.pass(0, &rest);
            tests &= need & !set == 0;
        }
        quiet && tests
    }

    /// One scan of `PosetRecognitionCertificates.scan`: the first letter
    /// outside `set`, in list order, that is enabled at `set`. A letter of
    /// `set` is skipped without a query.
    fn scan(&self, set: u64, letters: &[u32]) -> Option<u32> {
        letters
            .iter()
            .copied()
            .filter(|&x| !has(set, x))
            .find(|&x| self.enabled(x, set))
    }

    /// DISCOVER of `discover`: restart scans with one unit of fuel per
    /// letter, each executing the first enabled letter; a scan that finds
    /// none stops, and a word of every letter ends without a final scan.
    /// Returns the executed word, a legal word of the live letters.
    fn discover(&self, letters: &[u32]) -> Vec<u32> {
        let mut set = 0;
        let mut word = Vec::new();
        for _ in 0..letters.len() {
            let Some(x) = self.scan(set, letters) else {
                break;
            };
            set |= 1 << x;
            word.push(x);
        }
        word
    }

    /// CANDIDATE of `avoid`: for each letter `e` of the word, in order, one
    /// pass over the suffix after `e` from the prefix before it. `reach[e]`
    /// is the executed set, prefix included, and empty off the word.
    fn avoid(&self, word: &[u32]) -> Vec<u64> {
        let mut reach = alloc::vec![0; self.width() as usize];
        let mut prefix = 0;
        for (i, &e) in word.iter().enumerate() {
            reach[e as usize] = self.pass(prefix, &word[i + 1..]).0;
            prefix |= 1 << e;
        }
        reach
    }

    /// VERIFY of `verify`: every letter of the word at its strict
    /// predecessors, then, for every cover `y ⋖ x` in `coverList` order,
    /// `x` at the word without the up-set of `y`. Passes when the first
    /// answers are positive and the others negative. As in `allOf`, every
    /// query is asked, even after a failed one.
    fn verify(&self, order: &Order, word: &[u32]) -> bool {
        let positive: Vec<bool> = word
            .iter()
            .map(|&x| self.enabled(x, order.pred(x)))
            .collect();
        let negative: Vec<bool> = order
            .covers(word)
            .into_iter()
            .map(|(y, x)| !self.enabled(x, order.carrier & !order.up(y)))
            .collect();
        positive.into_iter().chain(negative).all(|b| b)
    }

    /// The recognizer of `PosetRecognitionCertificates.coverRecognize` on
    /// the letters in order: DISCOVER, CANDIDATE, a candidate that is not a
    /// strict order rejected without a further query, then VERIFY.
    fn cover_recognize(&self) -> bool {
        let letters: Vec<u32> = (0..self.width()).collect();
        let word = self.discover(&letters);
        let order = Order::candidate(self.width(), &word, &self.avoid(&word));
        order.strict() && self.verify(&order, &word)
    }

    /// SWEEP of `PosetRecognitionCertificates.sweeps`: greedy passes over all the
    /// letters, each from the word executed so far, until a pass executes
    /// nothing or every letter is executed. Returns the executed word.
    fn sweeps(&self, letters: &[u32]) -> Vec<u32> {
        let mut set = 0;
        let mut word = Vec::new();
        while word.len() < letters.len() {
            let (next, executed) = self.pass(set, letters);
            if executed.is_empty() {
                break;
            }
            set = next;
            word.extend(executed);
        }
        word
    }

    /// PEEL of `PosetRecognitionCertificates.peel`: for each letter of the word, in
    /// order, start from the letters before it and ask it at that set without
    /// one maximal letter at a time, in word order from the last; a positive
    /// answer removes the letter, a negative one keeps it for good. What
    /// remains is the candidate's strict predecessors.
    fn peel(&self, word: &[u32]) -> Order {
        let mut below = alloc::vec![0u64; self.width() as usize];
        let mut prefix = 0u64;
        for (j, &x) in word.iter().enumerate() {
            let mut kept = prefix;
            for &y in word[..j].iter().rev() {
                // `y` is maximal in `kept` when no kept letter lies above it.
                let maximal = has(kept, y) && atoms(kept).all(|z| !has(below[z as usize], y));
                if maximal && self.enabled(x, kept & !(1 << y)) {
                    kept &= !(1 << y);
                }
            }
            below[x as usize] = kept;
            prefix |= 1 << x;
        }
        Order {
            carrier: prefix,
            below,
        }
    }

    /// The recognizer of `PosetRecognitionCertificates.peelRecognize`: SWEEP, PEEL,
    /// then VERIFY of the candidate.
    fn peel_recognize(&self) -> bool {
        let letters: Vec<u32> = (0..self.width()).collect();
        let word = self.sweeps(&letters);
        let order = self.peel(&word);
        self.verify(&order, &word)
    }

    /// The geometric maximal batches (report T8, the packet's
    /// `rootwork/recognizers.py`), PEEL's other predecessor search on the
    /// same word. For each letter, start from the letters before it; the open
    /// letters are the maximal kept letters not yet held. At a checkpoint (no
    /// letter or a power of two of them held) that has not failed, ask the
    /// letter without every open letter: a positive answer removes them and
    /// asks again, a negative one spends the checkpoint. After a failure, and
    /// away from an unspent checkpoint, one step of PEEL on the last open
    /// letter in word order: a positive answer removes it, a negative one
    /// holds it for good. What remains is the candidate's strict predecessors.
    fn batch_peel(&self, word: &[u32]) -> Order {
        let mut below = alloc::vec![0u64; self.width() as usize];
        let mut prefix = 0u64;
        for (j, &x) in word.iter().enumerate() {
            // The spent checkpoints, by their count of held letters.
            let (mut kept, mut held, mut spent) = (prefix, 0u64, 0u64);
            loop {
                let covered = atoms(kept).fold(0u64, |acc, z| acc | below[z as usize]);
                let open = kept & !held & !covered;
                if open == 0 {
                    break;
                }
                let count = held.count_ones();
                if (count == 0 || count.is_power_of_two()) && !has(spent, count) {
                    if self.enabled(x, kept & !open) {
                        kept &= !open;
                        continue;
                    }
                    spent |= 1 << count;
                }
                let y = word[..j]
                    .iter()
                    .copied()
                    .rfind(|&y| has(open, y))
                    .expect("the open letters come before the letter");
                if self.enabled(x, kept & !(1 << y)) {
                    kept &= !(1 << y);
                } else {
                    held |= 1 << y;
                }
            }
            below[x as usize] = kept;
            prefix |= 1 << x;
        }
        Order {
            carrier: prefix,
            below,
        }
    }

    /// The batch recognizer: SWEEP, the batches in place of PEEL, then VERIFY
    /// of the candidate, as in `peel_recognize`.
    fn batch_recognize(&self) -> bool {
        let letters: Vec<u32> = (0..self.width()).collect();
        let word = self.sweeps(&letters);
        let order = self.batch_peel(&word);
        self.verify(&order, &word)
    }

    /// The doubling search with bisection, `doubling_search`, PEEL's
    /// third predecessor search on the same word.
    fn doubling(&self, word: &[u32]) -> Order {
        let (below, _) = doubling_search(self.width(), word, |x, set| self.enabled(x, set));
        Order {
            carrier: word.iter().fold(0, |acc, &x| acc | (1 << x)),
            below,
        }
    }

    /// The doubling recognizer: SWEEP, the doubling search in place of PEEL, a
    /// candidate that is not a strict order rejected without a further query,
    /// then VERIFY, as in `peelRecognize`.
    fn doubling_recognize(&self) -> bool {
        let letters: Vec<u32> = (0..self.width()).collect();
        let word = self.sweeps(&letters);
        let order = self.doubling(&word);
        order.strict() && self.verify(&order, &word)
    }
}

impl Gate {
    fn new(width: u32, guards: Vec<u32>) -> Self {
        Self {
            width,
            guards,
            queries: Cell::new(0),
        }
    }

    /// The reachable sets, by breadth-first search from the empty set.
    fn family(&self) -> Family {
        let mut seen = BTreeSet::from([0u32]);
        let mut queue = alloc::vec![0u32];
        while let Some(set) = queue.pop() {
            for x in (0..self.width).filter(|&x| !has(set, x)) {
                if has(self.guards[x as usize], pack(set, x)) && seen.insert(set | (1 << x)) {
                    queue.push(set | (1 << x));
                }
            }
        }
        Family::new(self.width, seen)
    }

    /// The gate gives every answer of the certificate. Read off the tables,
    /// so no query is counted.
    fn gives(&self, certificate: &BTreeSet<Answer>) -> bool {
        certificate
            .iter()
            .all(|&(x, set, answer)| self.oracle(x, set) == answer)
    }
}

impl Oracle for Gate {
    fn width(&self) -> u32 {
        self.width
    }

    fn queries(&self) -> &Cell<u64> {
        &self.queries
    }

    fn oracle(&self, x: u32, set: u64) -> bool {
        let set = u32::try_from(set).expect("a table gate has at most six letters");
        has(self.guards[x as usize], pack(set, x))
    }
}

/// The conjunctive gate of a strict order on `0..width`, at most 64
/// letters: `x` is enabled at a set that holds every strict predecessor
/// of `x`, the canonical lower gate. It needs no BFS check: a
/// legal word adds a letter after its predecessors, and every down-set is
/// executed along a linear extension, so its family is the down-sets of
/// the order by construction, closed under intersection, and every
/// recognizer must accept it. A letter outside `live` is dead, never
/// enabled; the family is then the down-sets of the order on `live`.
struct PosetGate {
    width: u32,
    live: u64,
    below: Vec<u64>,
    queries: Cell<u64>,
}

impl PosetGate {
    /// The gate of the transitive closure of `below`, which must have no
    /// cycle.
    fn new(mut below: Vec<u64>) -> Self {
        let width = u32::try_from(below.len()).expect("at most 64 letters");
        assert!((1..=64).contains(&width));
        // Warshall: after round `k`, a path through letters up to `k` is
        // an edge.
        for k in 0..width {
            for x in 0..width as usize {
                if has(below[x], k) {
                    below[x] |= below[k as usize];
                }
            }
        }
        assert!((0..width).all(|x| !has(below[x as usize], x)));
        Self {
            width,
            live: u64::MAX >> (64 - width),
            below,
            queries: Cell::new(0),
        }
    }

    /// The same gate with the letters outside `live` dead. The predecessors
    /// of a live letter must be live.
    fn on(self, live: u64) -> Self {
        assert!(atoms(live).all(|x| self.below[x as usize] & !live == 0));
        Self { live, ..self }
    }

    /// The order, on the live letters.
    fn order(&self) -> Order {
        Order {
            carrier: self.live,
            below: self.below.clone(),
        }
    }
}

impl Oracle for PosetGate {
    fn width(&self) -> u32 {
        self.width
    }

    fn queries(&self) -> &Cell<u64> {
        &self.queries
    }

    fn oracle(&self, x: u32, set: u64) -> bool {
        has(self.live, x) && self.below[x as usize] & !set == 0
    }
}

/// The stage adversary T3 (packet claim A1), which hides a chain
/// from a recognizer that asks only at sets certified reachable. It keeps a
/// word and the candidates for its next letter. A letter is enabled at a
/// set that holds it. At the set of the word, a candidate is refused and
/// dropped while another remains, and the last one is enabled and appended,
/// the candidates becoming every unplaced letter; a letter that is not a
/// candidate is refused. At any other set it answers as the chain gate of
/// the word: the letter is placed and the set holds every letter before it.
/// Each answer is logged with the length of the word when it was asked.
struct Adversary {
    width: u32,
    word: RefCell<Vec<u32>>,
    candidates: Cell<u64>,
    log: RefCell<Vec<(Answer, usize)>>,
    queries: Cell<u64>,
}

impl Adversary {
    fn new(width: u32) -> Self {
        Self {
            width,
            word: RefCell::new(Vec::new()),
            candidates: Cell::new(u64::MAX >> (64 - width)),
            log: RefCell::new(Vec::new()),
            queries: Cell::new(0),
        }
    }

    /// The letters of the word.
    fn placed(&self) -> u64 {
        self.word.borrow().iter().fold(0, |acc, &y| acc | (1 << y))
    }

    /// The final chain: the word, then the unplaced letters in increasing
    /// order.
    fn chain(&self) -> Vec<u32> {
        let placed = self.placed();
        let mut chain = self.word.borrow().clone();
        chain.extend((0..self.width).filter(|&y| !has(placed, y)));
        chain
    }
}

impl Oracle for Adversary {
    fn width(&self) -> u32 {
        self.width
    }

    fn queries(&self) -> &Cell<u64> {
        &self.queries
    }

    /// T3's answer, which advances the state; the schedules ask it only
    /// through `enabled`, once per query.
    fn oracle(&self, x: u32, set: u64) -> bool {
        let placed = self.placed();
        let mut word = self.word.borrow_mut();
        let asked = word.len();
        let candidates = self.candidates.get();
        let answer = if has(set, x) {
            true
        } else if set != placed {
            word.iter()
                .position(|&y| y == x)
                .is_some_and(|i| word[..i].iter().all(|&y| has(set, y)))
        } else if candidates == 1 << x {
            word.push(x);
            let full = u64::MAX >> (64 - self.width);
            self.candidates.set(full & !placed & !(1 << x));
            true
        } else {
            // A refused letter is no longer a candidate, if it was one.
            self.candidates.set(candidates & !(1 << x));
            false
        };
        self.log.borrow_mut().push(((x, set, answer), asked));
        answer
    }
}

/// A monotone cache in front of a gate, as in the cached columns of
/// a query implied by a stored positive at a subset or a stored
/// negative at a superset is answered without asking the gate, so
/// `queries` counts only the gate's answers. `stored[x]` holds the sets
/// at which `x` was asked, with the answers.
struct Cached<'a, G> {
    gate: &'a G,
    stored: RefCell<Vec<Vec<(u64, bool)>>>,
    queries: Cell<u64>,
}

impl<'a, G: Oracle> Cached<'a, G> {
    fn new(gate: &'a G) -> Self {
        Self {
            gate,
            stored: RefCell::new(alloc::vec![Vec::new(); gate.width() as usize]),
            queries: Cell::new(0),
        }
    }
}

impl<G: Oracle> Oracle for Cached<'_, G> {
    fn width(&self) -> u32 {
        self.gate.width()
    }

    fn queries(&self) -> &Cell<u64> {
        &self.queries
    }

    fn oracle(&self, x: u32, set: u64) -> bool {
        self.gate.oracle(x, set)
    }

    fn enabled(&self, x: u32, set: u64) -> bool {
        let implied = self.stored.borrow()[x as usize]
            .iter()
            .find(|&&(at, answer)| {
                if answer {
                    at & !set == 0
                } else {
                    set & !at == 0
                }
            })
            .map(|&(_, answer)| answer);
        implied.unwrap_or_else(|| {
            self.queries.set(self.queries.get() + 1);
            let answer = self.gate.enabled(x, set);
            self.stored.borrow_mut()[x as usize].push((set, answer));
            answer
        })
    }
}

/// A check in front of a gate, which asks it every query: `stray` counts the
/// queries at a set that holds their letter or is not reachable for the least
/// gate of the earlier positive answers, the gate that enables a letter at the
/// supersets of the sets where it answered one.
struct Certifier<'a, G> {
    gate: &'a G,
    positives: RefCell<Vec<(u32, u64)>>,
    stray: Cell<u64>,
    queries: Cell<u64>,
}

impl<'a, G: Oracle> Certifier<'a, G> {
    fn new(gate: &'a G) -> Self {
        Self {
            gate,
            positives: RefCell::new(Vec::new()),
            stray: Cell::new(0),
            queries: Cell::new(0),
        }
    }

    /// Adding every letter of `set` that the least gate enables at the letters
    /// added so far, until none is left, reaches `set`.
    fn reachable(&self, set: u64) -> bool {
        let mut reached = 0;
        loop {
            let next = self
                .positives
                .borrow()
                .iter()
                .filter(|&&(y, at)| has(set, y) && at & !reached == 0)
                .fold(reached, |acc, &(y, _)| acc | (1 << y));
            if next == reached {
                return reached == set;
            }
            reached = next;
        }
    }
}

impl<G: Oracle> Oracle for Certifier<'_, G> {
    fn width(&self) -> u32 {
        self.gate.width()
    }

    fn queries(&self) -> &Cell<u64> {
        &self.queries
    }

    fn oracle(&self, x: u32, set: u64) -> bool {
        self.gate.oracle(x, set)
    }

    fn enabled(&self, x: u32, set: u64) -> bool {
        if has(set, x) || !self.reachable(set) {
            self.stray.set(self.stray.get() + 1);
        }
        self.queries.set(self.queries.get() + 1);
        let answer = self.gate.enabled(x, set);
        if answer {
            self.positives.borrow_mut().push((x, set));
        }
        answer
    }
}

/// The exception gate of a map from the free letters `0..b` to the dependent
/// letters `b..width`, at least two: its order puts each free letter below
/// every dependent letter but its exception. A free letter is always
/// enabled, and a dependent letter `x` is enabled at a set that holds every
/// free letter whose exception is not `x` (the lower clause) or two
/// dependent letters other than `x` (the threshold clause). The hybrid gate
/// (`hybrid` set) also enables `x` at a set that holds it, or that holds the
/// free letters but some `y` together with a dependent letter other than `x`
/// and the exception of `y` (the needle clause). The changed gate of a free
/// letter `y` and a dependent letter `x` other than its exception also
/// enables `x` at every set that holds the free letters but `y` and holds the
/// exception of `y`.
struct ExceptionGate {
    width: u32,
    exception: Vec<u32>,
    changed: Option<(u32, u32)>,
    hybrid: bool,
    queries: Cell<u64>,
}

impl ExceptionGate {
    fn new(width: u32, exception: Vec<u32>, changed: Option<(u32, u32)>) -> Self {
        Self {
            width,
            exception,
            changed,
            hybrid: false,
            queries: Cell::new(0),
        }
    }

    fn free(&self) -> u32 {
        u32::try_from(self.exception.len()).expect("at most 64 letters")
    }

    /// The table of the gate, on at most six letters.
    fn table(&self) -> Gate {
        gate_of(self.width, |x, s| self.oracle(x, u64::from(s)))
    }

    /// The order of the map: a free letter below every dependent letter but
    /// its exception.
    fn order(&self) -> Order {
        let free = self.free();
        poset_of(self.width, |y, x| {
            y < free && x >= free && x != self.exception[y as usize]
        })
        .order()
    }
}

impl Oracle for ExceptionGate {
    fn width(&self) -> u32 {
        self.width
    }

    fn queries(&self) -> &Cell<u64> {
        &self.queries
    }

    fn oracle(&self, x: u32, set: u64) -> bool {
        let free = self.free();
        let all_free = (1u64 << free) - 1;
        let exception = |y: u32| self.exception[y as usize];
        let lower = (0..free).all(|y| has(set, y) || exception(y) == x);
        let threshold = (set & !all_free & !(1 << x)).count_ones() >= 2;
        let changed = self.changed.is_some_and(|(y, z)| {
            z == x && all_free & !(1 << y) & !set == 0 && has(set, exception(y))
        });
        let needle = (0..free).any(|y| {
            all_free & !(1 << y) & !set == 0
                && atoms(set & !all_free).any(|u| u != x && u != exception(y))
        });
        let hybrid = self.hybrid && (has(set, x) || needle);
        x < free || lower || threshold || changed || hybrid
    }
}

/// The exception adversary with parameter `theta` on the free letters
/// `0..b` and the dependent letters `b..width`, which hides the map of an
/// exception gate. For each free letter `y` it keeps the candidates for the
/// exception of `y`, at first every dependent letter, and for each
/// candidate `v` its bets: the letters other than `v` asked at the free
/// letters but `y` together with `v`. A query ignores its own letter in the
/// set. A free letter is enabled, and so is a dependent letter `x` at a set
/// with two other dependent letters. Otherwise `x` is enabled when `x` is
/// the only candidate of every free letter the set misses. If not, the
/// adversary picks the first missed letter that lacks `x` as a candidate,
/// else the first whose candidates are not `x` alone; the query bets on `u`
/// when that letter is the only one missed and `u` the only other dependent
/// letter of the set. When `x` and the bet are the last two candidates, the
/// answer is yes and `x` the exception. Otherwise the answer is no and `x`
/// no longer a candidate; a bet on a remaining candidate is recorded (when
/// `x` was a candidate, only while the bet keeps a rival), and a candidate
/// that keeps a rival and has more than `theta` bets is dropped. Each
/// answer is logged, and `contested` counts the bets on a candidate that
/// keeps a rival, the only ones that read `theta`.
struct ExceptionAdversary {
    free: u32,
    width: u32,
    theta: u32,
    candidates: RefCell<Vec<u64>>,
    bets: RefCell<Vec<Vec<u64>>>,
    log: RefCell<Vec<Answer>>,
    contested: Cell<u64>,
    queries: Cell<u64>,
}

impl ExceptionAdversary {
    fn new(free: u32, width: u32, theta: u32) -> Self {
        let dependent = (u64::MAX >> (64 - width)) & !((1u64 << free) - 1);
        Self {
            free,
            width,
            theta,
            candidates: RefCell::new(alloc::vec![dependent; free as usize]),
            bets: RefCell::new(alloc::vec![alloc::vec![0; width as usize]; free as usize]),
            log: RefCell::new(Vec::new()),
            contested: Cell::new(0),
            queries: Cell::new(0),
        }
    }

    /// The final map, when each free letter keeps one candidate.
    fn exception(&self) -> Option<Vec<u32>> {
        self.candidates
            .borrow()
            .iter()
            .map(|&c| c.is_power_of_two().then(|| c.trailing_zeros()))
            .collect()
    }

    /// The answer at `x` and `set`, which does not hold `x`, and the change
    /// of the candidates and bets.
    fn answer(&self, x: u32, set: u64) -> bool {
        let all_free = (1u64 << self.free) - 1;
        let others = set & !all_free;
        if x < self.free || others.count_ones() >= 2 {
            return true;
        }
        let missed = all_free & !set;
        let mut candidates = self.candidates.borrow_mut();
        let lacks = atoms(missed).find(|&y| !has(candidates[y as usize], x));
        let open = || atoms(missed).find(|&y| candidates[y as usize] != 1 << x);
        let Some(y) = lacks.or_else(open) else {
            return true;
        };
        let bet = (missed == 1 << y && others.is_power_of_two()).then(|| others.trailing_zeros());
        let held = &mut candidates[y as usize];
        let was = has(*held, x);
        if was && bet.is_some_and(|u| *held == (1 << x) | (1 << u)) {
            *held = 1 << x;
            return true;
        }
        *held &= !(1 << x);
        if let Some(u) = bet.filter(|&u| has(*held, u)) {
            let rival = held.count_ones() >= 2;
            self.contested.set(self.contested.get() + u64::from(rival));
            let mut bets = self.bets.borrow_mut();
            let on = &mut bets[y as usize][u as usize];
            if rival || !was {
                *on |= 1 << x;
            }
            if rival && on.count_ones() > self.theta {
                *held &= !(1 << u);
            }
        }
        false
    }
}

impl Oracle for ExceptionAdversary {
    fn width(&self) -> u32 {
        self.width
    }

    fn queries(&self) -> &Cell<u64> {
        &self.queries
    }

    /// The answer, which advances the state; the schedules ask it only
    /// through `enabled`, once per query.
    fn oracle(&self, x: u32, set: u64) -> bool {
        let answer = self.answer(x, set & !(1 << x));
        self.log.borrow_mut().push((x, set, answer));
        answer
    }
}

/// The adversary of the hybrid gate on the free letters `0..b` and the
/// dependent letters `b..width`, which hides its map with no bets. For each
/// free letter `y` it keeps the candidates for the exception of `y`, at first
/// every dependent letter. A free letter is enabled, and so is a dependent
/// letter `x` at a set that holds it, holds every free letter, or holds two
/// dependent letters. At the needle set of `y` under `u`, which holds the
/// free letters but `y` and of the dependent letters only `u`, the answer is
/// no when `u` is the only candidate of `y`, and otherwise yes, `u` no longer
/// a candidate. At any other set `x` is enabled when it is the only candidate
/// of every free letter the set misses. If not, the adversary picks the first
/// missed letter that lacks `x` as a candidate, else the first whose
/// candidates are not `x` alone, and the answer is no, `x` no longer a
/// candidate of that letter. Each answer is logged.
struct HybridAdversary {
    free: u32,
    width: u32,
    candidates: RefCell<Vec<u64>>,
    log: RefCell<Vec<Answer>>,
    queries: Cell<u64>,
}

impl HybridAdversary {
    fn new(free: u32, width: u32) -> Self {
        let dependent = (u64::MAX >> (64 - width)) & !((1u64 << free) - 1);
        Self {
            free,
            width,
            candidates: RefCell::new(alloc::vec![dependent; free as usize]),
            log: RefCell::new(Vec::new()),
            queries: Cell::new(0),
        }
    }

    /// The final map, when each free letter keeps one candidate.
    fn exception(&self) -> Option<Vec<u32>> {
        self.candidates
            .borrow()
            .iter()
            .map(|&c| c.is_power_of_two().then(|| c.trailing_zeros()))
            .collect()
    }

    /// The answer at `x` and `set`, and the change of the candidates.
    fn answer(&self, x: u32, set: u64) -> bool {
        let all_free = (1u64 << self.free) - 1;
        let (missed, others) = (all_free & !set, set & !all_free);
        if x < self.free || has(set, x) || missed == 0 || others.count_ones() >= 2 {
            return true;
        }
        let mut candidates = self.candidates.borrow_mut();
        if missed.is_power_of_two() && others.is_power_of_two() {
            let held = &mut candidates[missed.trailing_zeros() as usize];
            if *held == others {
                return false;
            }
            *held &= !others;
            return true;
        }
        let lacks = atoms(missed).find(|&y| !has(candidates[y as usize], x));
        let open = || atoms(missed).find(|&y| candidates[y as usize] != 1 << x);
        let Some(y) = lacks.or_else(open) else {
            return true;
        };
        candidates[y as usize] &= !(1 << x);
        false
    }
}

impl Oracle for HybridAdversary {
    fn width(&self) -> u32 {
        self.width
    }

    fn queries(&self) -> &Cell<u64> {
        &self.queries
    }

    /// The answer, which advances the state; the schedules ask it only
    /// through `enabled`, once per query.
    fn oracle(&self, x: u32, set: u64) -> bool {
        let answer = self.answer(x, set);
        self.log.borrow_mut().push((x, set, answer));
        answer
    }
}

/// An answered pair of a certificate: a letter, the set it is asked at,
/// and the answer.
type Answer = (u32, u64, bool);

/// A relation on the letters of `carrier`: `y < x` when `below[x]` holds
/// `y`. As in `StrictOrderOn`, `predSet`, `upSet` and `Covers`, only
/// letters of the carrier are read.
struct Order {
    carrier: u64,
    below: Vec<u64>,
}

impl Order {
    /// The candidate of `cand` on the letters of the word: `e < d` when
    /// `e ≠ d` and the pass that avoids `e` misses `d`.
    fn candidate(width: u32, word: &[u32], reach: &[u64]) -> Self {
        let below = (0..width)
            .map(|d| {
                word.iter()
                    .filter(|&&e| e != d && !has(reach[e as usize], d))
                    .fold(0, |acc, &e| acc | (1 << e))
            })
            .collect();
        Self {
            carrier: word.iter().fold(0, |acc, &x| acc | (1 << x)),
            below,
        }
    }

    /// The order of a family on its carrier: `y < x` when `y ≠ x` and every
    /// member that holds `x` holds `y`. Under intersection closure this is
    /// the strict needs relation.
    fn of_family(family: &Family) -> Self {
        let below = family
            .canonical_predecessors()
            .into_iter()
            .zip(0u32..)
            .map(|(meet, x)| u64::from(meet) & !(1 << x))
            .collect();
        Self {
            carrier: u64::from(family.carrier()),
            below,
        }
    }

    /// `Family::ideals` of the order: its down-sets, on `0..width`.
    fn ideals(&self, width: u32) -> Family {
        let narrow = |set: u64| u32::try_from(set).expect("a family has at most 32 letters");
        let below: Vec<u32> = self.below.iter().map(|&b| narrow(b)).collect();
        Family::ideals(width, narrow(self.carrier), &below)
    }

    fn lt(&self, y: u32, x: u32) -> bool {
        has(self.below[x as usize], y)
    }

    /// `StrictOrderOn`: irreflexive and transitive on the carrier.
    fn strict(&self) -> bool {
        let letters = || atoms(self.carrier);
        let irreflexive = letters().all(|x| !self.lt(x, x));
        let transitive = letters().all(|x| {
            letters().all(|y| letters().all(|z| !self.lt(x, y) || !self.lt(y, z) || self.lt(x, z)))
        });
        irreflexive && transitive
    }

    /// `predSet`: the strict predecessors of `x` in the carrier.
    fn pred(&self, x: u32) -> u64 {
        self.below[x as usize] & self.carrier
    }

    /// `upSet`: `y` and the letters of the carrier above it.
    fn up(&self, y: u32) -> u64 {
        atoms(self.carrier)
            .filter(|&z| z == y || self.lt(y, z))
            .fold(0, |acc, z| acc | (1 << z))
    }

    /// `coverList` over `letters`: the pairs `(y, x)` of `letters × letters`,
    /// in that order, with `y < x` in the carrier and no letter of the
    /// carrier strictly between.
    fn covers(&self, letters: &[u32]) -> Vec<(u32, u32)> {
        letters
            .iter()
            .flat_map(|&y| letters.iter().map(move |&x| (y, x)))
            .filter(|&(y, x)| {
                has(self.carrier, y)
                    && has(self.carrier, x)
                    && self.lt(y, x)
                    && atoms(self.carrier).all(|z| !self.lt(y, z) || !self.lt(z, x))
            })
            .collect()
    }

    /// The answered pairs of `certificate` on `0..width`: each letter of
    /// the carrier enabled at its strict predecessors, each other letter
    /// disabled at the carrier, and for each cover `y ⋖ x`, `x` disabled at
    /// the carrier without the up-set of `y`.
    fn certificate(&self, width: u32) -> BTreeSet<Answer> {
        let letters: Vec<u32> = atoms(self.carrier).collect();
        let positive = letters.iter().map(|&x| (x, self.pred(x), true));
        let dead = (0..width)
            .filter(|&d| !has(self.carrier, d))
            .map(|d| (d, self.carrier, false));
        let covers = self
            .covers(&letters)
            .into_iter()
            .map(|(y, x)| (x, self.carrier & !self.up(y), false));
        positive.chain(dead).chain(covers).collect()
    }
}

/// The sets of `doubling_search`, empty by default: `u64` on `Oracle`, and
/// `Wide` past 64 letters.
trait Letters: Copy + Default + Eq {
    fn has(self, y: u32) -> bool;
    fn with(self, y: u32) -> Self;
    fn or(self, other: Self) -> Self;
    fn minus(self, other: Self) -> Self;
    fn count(self) -> u32;
}

impl Letters for u64 {
    fn has(self, y: u32) -> bool {
        has(self, y)
    }

    fn with(self, y: u32) -> Self {
        self | (1 << y)
    }

    fn or(self, other: Self) -> Self {
        self | other
    }

    fn minus(self, other: Self) -> Self {
        self & !other
    }

    fn count(self) -> u32 {
        self.count_ones()
    }
}

/// A set of letters on `0..320`.
type Wide = [u64; 5];

impl Letters for Wide {
    fn has(self, y: u32) -> bool {
        has(self[(y / 64) as usize], y % 64)
    }

    fn with(mut self, y: u32) -> Self {
        self[(y / 64) as usize] |= 1 << (y % 64);
        self
    }

    fn or(self, other: Self) -> Self {
        core::array::from_fn(|i| self[i] | other[i])
    }

    fn minus(self, other: Self) -> Self {
        core::array::from_fn(|i| self[i] & !other[i])
    }

    fn count(self) -> u32 {
        self.iter().map(|w| w.count_ones()).sum()
    }
}

/// A hold of `doubling_search`: the letter held, the set left when it is held,
/// and in its phase the positive outer batches, the size of the failed batch
/// and the splits.
#[derive(Clone, Copy)]
struct Hold<S> {
    letter: u32,
    left: S,
    run: u64,
    failed: u64,
    split: u64,
}

/// What `doubling_search` did for one letter: `P_x`, the positive outer
/// batches; the short ones among them, smaller than the size; `B_x`, the
/// splits; and the holds.
#[derive(Clone, Default)]
struct Tally<S> {
    positive: u64,
    short: u64,
    split: u64,
    holds: Vec<Hold<S>>,
}

/// The doubling search with bisection (prompt `Q:84-89`), through
/// `ask`. For each letter of the word, from the letters before it and the size
/// `s = 1`: the open letters, maximal in the order found so far and not held,
/// latest first, are recomputed at each outer step, and the letter is asked
/// without the first `s` of them. A positive answer removes them and doubles
/// `s`, at most the length of the word. A negative one bisects the batch: while
/// it has two letters or more, ask without its first half, rounded down; a
/// negative answer makes that half the batch, a positive one removes it. The
/// last letter is held without a query and `s` is 1 again; letters opened by
/// the splits wait for the next outer step. Returns the letters left, the
/// candidate's strict predecessors, and the tallies, both by letter.
fn doubling_search<S: Letters>(
    width: u32,
    word: &[u32],
    mut ask: impl FnMut(u32, S) -> bool,
) -> (Vec<S>, Vec<Tally<S>>) {
    let mut below = alloc::vec![S::default(); width as usize];
    let mut tallies = alloc::vec![Tally::default(); width as usize];
    let set = |batch: &[u32]| batch.iter().fold(S::default(), |acc, &y| acc.with(y));
    let (mut prefix, mut open) = (S::default(), Vec::new());
    for (j, &x) in word.iter().enumerate() {
        let tally = &mut tallies[x as usize];
        let (mut kept, mut held, mut size, mut run) = (prefix, S::default(), 1, 0);
        loop {
            let earlier = || word[..j].iter().copied().filter(|&z| kept.has(z));
            let covered = earlier().fold(S::default(), |acc, z| acc.or(below[z as usize]));
            open.clear();
            open.extend(earlier().rev().filter(|&y| !held.has(y) && !covered.has(y)));
            if open.is_empty() {
                break;
            }
            let mut batch = &open[..open.len().min(size)];
            if ask(x, kept.minus(set(batch))) {
                kept = kept.minus(set(batch));
                tally.positive += 1;
                tally.short += u64::from(batch.len() < size);
                (size, run) = (word.len().min(2 * size), run + 1);
                continue;
            }
            let (failed, mut split) = (batch.len() as u64, 0);
            while batch.len() > 1 {
                let (half, rest) = batch.split_at(batch.len() / 2);
                split += 1;
                if ask(x, kept.minus(set(half))) {
                    kept = kept.minus(set(half));
                    batch = rest;
                } else {
                    batch = half;
                }
            }
            held = held.with(batch[0]);
            tally.split += split;
            tally.holds.push(Hold {
                letter: batch[0],
                left: kept,
                run,
                failed,
                split,
            });
            (size, run) = (1, 0);
        }
        below[x as usize] = kept;
        prefix = prefix.with(x);
    }
    (below, tallies)
}

/// Every monotone truth table on `inputs` variables.
fn monotone_tables(inputs: u32) -> Vec<u32> {
    let points = 1u32 << inputs;
    (0..(1u32 << points))
        .filter(|&t| {
            (0..points).all(|s| (0..points).all(|u| s & !u != 0 || !has(t, s) || has(t, u)))
        })
        .collect()
}

/// Every monotone gate on `width` letters.
fn all_gates(width: u32) -> Vec<Vec<u32>> {
    let tables = monotone_tables(width - 1);
    let mut gates = alloc::vec![Vec::new()];
    for _ in 0..width {
        gates = gates
            .into_iter()
            .flat_map(|g| {
                tables
                    .iter()
                    .map(move |&t| [g.clone(), alloc::vec![t]].concat())
            })
            .collect();
    }
    gates
}

/// The table on the packed other letters of `x` from a guard on sets.
fn table(width: u32, x: u32, guard: impl Fn(u32) -> bool) -> u32 {
    (0..(1u32 << (width - 1)))
        .filter(|&p| guard(((p >> x) << (x + 1)) | (p & ((1 << x) - 1))))
        .fold(0, |acc, p| acc | (1 << p))
}

fn gate_of(width: u32, guard: impl Fn(u32, u32) -> bool) -> Gate {
    Gate::new(
        width,
        (0..width)
            .map(|x| table(width, x, |s| guard(x, s)))
            .collect(),
    )
}

/// The wide gate of the order generated by `lt` on `0..width`.
fn poset_of(width: u32, lt: impl Fn(u32, u32) -> bool) -> PosetGate {
    PosetGate::new(
        (0..width)
            .map(|x| {
                (0..width)
                    .filter(|&y| lt(y, x))
                    .fold(0, |acc, y| acc | (1 << y))
            })
            .collect(),
    )
}

/// The verdict and the query count of `recognize`, `cover_recognize` and
/// `peel_recognize`, each from a fresh counter.
fn runs<G: Oracle>(gate: &G) -> [(bool, u64); 3] {
    let schedules: [fn(&G) -> bool; 3] = [G::recognize, G::cover_recognize, G::peel_recognize];
    schedules.map(|schedule| {
        gate.queries().set(0);
        (schedule(gate), gate.queries().get())
    })
}

/// The helper-and-leaf family (report 10.2), its letters numbered
/// in scan priority: the leaf groups G₂ₖ down to G₁, `k` leaves each in
/// increasing order, then the helpers v₂ₖ down to v₁, then the isolated
/// letter z. The helpers form a chain v₁ < ... < v₂ₖ, vᵢ lies below the
/// leaves of Gᵢ, and every leaf of G₁ to Gₖ below every leaf of Gₖ₊₁ to
/// G₂ₖ.
fn helper_and_leaf(k: u32) -> PosetGate {
    let leaves = 2 * k * k;
    // The group of a leaf and the index of a helper, from 1 to `2k`.
    let group = |l: u32| (l < leaves).then(|| 2 * k - l / k);
    let helper = |l: u32| {
        (leaves..leaves + 2 * k)
            .contains(&l)
            .then(|| leaves + 2 * k - l)
    };
    poset_of(leaves + 2 * k + 1, |y, x| {
        match (helper(y), helper(x), group(y), group(x)) {
            (Some(i), Some(j), _, _) => j == i + 1,
            (Some(i), _, _, Some(g)) => g == i,
            (_, _, Some(a), Some(b)) => a <= k && b > k,
            _ => false,
        }
    })
}

/// The bottom letter `n − 1` below `X` (`⌊n/2⌋` letters) below `Y`
/// (`⌈n/2⌉ − 1`, from `0`), complete between consecutive layers, scanned
/// `Y`, `X`, the bottom. The layers are empty at `n = 1` and `Y` at `n = 2`.
fn bottom_family(n: u32) -> PosetGate {
    let (x, y) = (n / 2, n - 1 - n / 2);
    let layer_x = |a: u32| (y..y + x).contains(&a);
    poset_of(n, |a, b| {
        (a == n - 1 && layer_x(b)) || (layer_x(a) && b < y)
    })
}

/// T5's late isolate: every letter of
/// `B = 0..b` below every letter of `T = b..b + t`, and `z = b + t`
/// isolated, so the scan and the sweep word are `B`, `T`, `z`.
fn late_isolate(b: u32, t: u32) -> PosetGate {
    poset_of(b + t + 1, |y, x| y < b && (b..b + t).contains(&x))
}

/// the grouped spoilers with `q` helpers per group, on `2g (k + q + 1)`
/// letters, at most 64, numbered in the word: the side `B`, then `T`, each in
/// `g` blocks of a spoiler, its helpers and its `k` core letters, or with
/// `front`, the helpers-first word, the helpers of every group of the side
/// first. The core of `B` lies below the core of `T`, the helpers of a group
/// below its core, and the spoiler of a group above the core of the earlier
/// groups of its side.
fn grouped(g: u32, k: u32, q: u32, front: bool) -> PosetGate {
    // Each letter as its side, its group and its place in the block: 0 the
    // spoiler, then the helpers, then the core.
    let mut word = Vec::new();
    for side in 0..2 {
        let helpers = |group: u32| (1..=q).map(move |place| (side, group, place));
        if front {
            word.extend((0..g).flat_map(helpers));
        }
        for group in 0..g {
            word.push((side, group, 0));
            if !front {
                word.extend(helpers(group));
            }
            word.extend((q + 1..=q + k).map(|place| (side, group, place)));
        }
    }
    let width = u32::try_from(word.len()).expect("at most 64 letters");
    poset_of(width, |lower, upper| {
        let [low, high] = [lower, upper].map(|letter| word[letter as usize]);
        let core = |place: u32| place > q;
        if high.2 == 0 {
            low.0 == high.0 && low.1 < high.1 && core(low.2)
        } else if core(high.2) {
            (low.0 == high.0 && low.1 == high.1 && !core(low.2) && low.2 > 0)
                || (low.0 < high.0 && core(low.2))
        } else {
            false
        }
    })
}

/// The prompt's covers and comparable pairs of `grouped` (`Q:171-177`).
fn grouped_counts(g: u32, k: u32, q: u32) -> [u64; 2] {
    let (g, k, q) = (u64::from(g), u64::from(k), u64::from(q));
    let across = g * g * k * k;
    let covers = across + g * (g - 1) * k + 2 * q * g * k;
    [
        covers,
        across + q * g * g * k + 2 * q * g * k + 2 * g * (g - 1) * (k + q),
    ]
}

/// `grouped` with three helpers, in blocks: `2g (k + 4)` letters.
fn spoiler_family(g: u32, k: u32) -> PosetGate {
    grouped(g, k, 3, false)
}

/// A linear extension of the closed order `below`: at each step `pick` chooses
/// among the letters whose predecessors are placed, in increasing order.
fn ready_word(below: &[u64], mut pick: impl FnMut(&[u32]) -> u32) -> Vec<u32> {
    let mut word = Vec::new();
    let mut placed = 0u64;
    for _ in below {
        let ready: Vec<u32> = (0..)
            .zip(below)
            .filter(|&(x, &pred)| !has(placed, x) && pred & !placed == 0)
            .map(|(x, _)| x)
            .collect();
        let x = pick(&ready);
        placed |= 1 << x;
        word.push(x);
    }
    word
}

/// Every linear extension of the closed order `below`, by `visit`.
fn linear_extensions(below: &[u64], word: &mut Vec<u32>, visit: &mut impl FnMut(&[u32])) {
    if word.len() == below.len() {
        visit(word);
        return;
    }
    let placed = word.iter().fold(0u64, |acc, &x| acc | (1 << x));
    for (x, &pred) in (0..).zip(below) {
        if !has(placed, x) && pred & !placed == 0 {
            word.push(x);
            linear_extensions(below, word, visit);
            let _ = word.pop();
        }
    }
}

/// Every naturally labelled strict order on `0..width`, each once, by `visit`
/// as closed predecessor masks: an order on the letters before `last` with a
/// down-set of it as the predecessors of `last`. The word `0..width` is a
/// linear extension of each, so these are the pairs of an order and a linear
/// extension up to relabelling (report `R:482`).
fn natural_orders(below: &mut Vec<u64>, width: u32, visit: &mut impl FnMut(&[u64])) {
    let last = u32::try_from(below.len()).expect("at most 64 letters");
    if last == width {
        visit(below);
        return;
    }
    for down in 0..1u64 << last {
        if atoms(down).all(|y| below[y as usize] & !down == 0) {
            below.push(down);
            natural_orders(below, width, visit);
            let _ = below.pop();
        }
    }
}

/// The ordinal sum of antichains of the sizes of `layers`, numbered layer by
/// layer: each letter above every letter of the earlier layers.
fn layered(layers: &[u32]) -> Vec<u64> {
    let mut below = Vec::new();
    let mut earlier = 0u64;
    for &size in layers {
        below.extend((0..size).map(|_| earlier));
        earlier = u64::MAX >> (64 - below.len());
    }
    below
}

/// The staircase S(4, 6, 9) intake on `m` letters, at most 320:
/// the letter 0 isolated, and each letter `x ≥ 1` above `x − 4`, `x − 6` and
/// `x − 9` where those are at least 1, closed transitively. The labels are a
/// linear extension.
fn staircase(m: u32) -> Vec<Wide> {
    let mut below: Vec<Wide> = Vec::new();
    for x in 0..m {
        let steps = [4, 6, 9].into_iter().filter(|&d| x > d);
        let pred = steps.fold(Wide::default(), |acc, d| {
            acc.or(below[(x - d) as usize]).with(x - d)
        });
        below.push(pred);
    }
    below
}

/// The conjunctive gate of a chain on all its letters, each letter needing
/// the one before it.
fn chain_gate(chain: &[u32]) -> PosetGate {
    let mut below = alloc::vec![0u64; chain.len()];
    for pair in chain.windows(2) {
        below[pair[1] as usize] = 1 << pair[0];
    }
    PosetGate::new(below)
}

/// The verdict and the query count of `schedule`, from a fresh counter.
fn run<G: Oracle>(gate: &G, schedule: fn(&G) -> bool) -> (bool, u64) {
    gate.queries().set(0);
    (schedule(gate), gate.queries().get())
}

/// `⌈log₂ m⌉` for `m ≥ 1`: the failed checkpoints `1, 2, 4, ...` below `m`
/// held letters.
const fn ceil_log2(m: u32) -> u32 {
    m.next_power_of_two().trailing_zeros()
}

/// One when `m − 1` held letters, zero or a power of two, leave one open
/// letter at a checkpoint, for `m ≥ 1`: the failed batch then asks the set
/// of the singleton step that follows, which a cache answers.
fn repeats(m: u32) -> u32 {
    u32::from(m == 1 || (m - 1).is_power_of_two())
}

/// The claimed lower bound against `ExceptionAdversary` with `b` free and
/// `t` dependent letters: `⌈b ((t − 1)(θ + 1) + (θ + 2) max(t − 1 − θ, 0)) /
/// (θ + 2)⌉` queries.
fn exception_bound(free: u32, dependent: u32, theta: u32) -> u64 {
    let (b, t, theta) = (u64::from(free), u64::from(dependent), u64::from(theta));
    let each = (t - 1) * (theta + 1) + (theta + 2) * (t - 1).saturating_sub(theta);
    (b * each).div_ceil(theta + 2)
}

/// The claimed lower bound against `HybridAdversary` with `b` free and `t`
/// dependent letters: `2b (t − 1)` queries, twice the covers of the order.
fn hybrid_bound(free: u32, dependent: u32) -> u64 {
    2 * u64::from(free) * u64::from(dependent - 1)
}

/// The query counts of `recognize`, `cover_recognize`, `peel_recognize` and
/// `batch_recognize` against `ExceptionAdversary`, and against
/// `HybridAdversary`, with `b` free and `t` dependent letters.
fn exception_counts(free: u32, dependent: u32) -> [u64; 4] {
    let (b, t) = (u64::from(free), u64::from(dependent));
    let n = b + t;
    let cover = n * (n + 3) / 2 + b * (t - 1);
    let batches = 3 * n - 1 + (t - 1) * (2 * b + 1 + u64::from(ceil_log2(free)));
    [n * n + n + 2 * b * (t - 1), cover, cover, batches]
}

/// The parameters of the exception adversary at `t` dependent letters: `0`
/// to `3` and `⌊√t⌋`.
fn thetas(dependent: u32) -> BTreeSet<u32> {
    BTreeSet::from([0, 1, 2, 3, dependent.isqrt()])
}

/// Every map of the free letters `0..b` to the dependent letters
/// `b..b + t`, the exception of each free letter.
fn exception_maps(free: u32, dependent: u32) -> Vec<Vec<u32>> {
    (0..dependent.pow(free))
        .map(|code| {
            (0..free)
                .map(|y| free + code / dependent.pow(y) % dependent)
                .collect()
        })
        .collect()
}

/// The table of the exception gate of `exception`, or of its hybrid gate,
/// then the tables of its changed gates, one per free letter `y` and
/// dependent letter `x` other than the exception of `y`, each with its pair.
fn exception_tables(
    width: u32,
    exception: &[u32],
    hybrid: bool,
) -> Vec<(Option<(u32, u32)>, Gate)> {
    let free = u32::try_from(exception.len()).expect("at most six letters");
    let changes = (0..free).flat_map(|y| {
        (free..width)
            .filter(move |&x| x != exception[y as usize])
            .map(move |x| Some((y, x)))
    });
    core::iter::once(None)
        .chain(changes)
        .map(|changed| {
            let gate = ExceptionGate {
                hybrid,
                ..ExceptionGate::new(width, exception.to_vec(), changed)
            };
            (changed, gate.table())
        })
        .collect()
}

/// The gates of `consistent` inside `one`, then those outside it.
const fn parts(consistent: Gates, one: Gates) -> [Gates; 2] {
    [
        [consistent[0] & one[0], consistent[1] & one[1]],
        [consistent[0] & !one[0], consistent[1] & !one[1]],
    ]
}

/// The query game of `minimax` over the exception gates of `b` free and `t`
/// dependent letters, or their hybrid gates, and their changed gates: the
/// tables, the gates that pass, and each query, a letter and a set without
/// it, with the gates that answer it with one.
struct ExceptionGame {
    gates: Vec<Gate>,
    yes: Gates,
    queries: Vec<(u32, u64)>,
    answers: Vec<Gates>,
}

impl ExceptionGame {
    fn new(free: u32, dependent: u32, hybrid: bool) -> Self {
        let width = free + dependent;
        let gates: Vec<Gate> = exception_maps(free, dependent)
            .iter()
            .flat_map(|exception| exception_tables(width, exception, hybrid))
            .map(|(_, gate)| gate)
            .collect();
        let yes = gates_where(&gates, |gate| gate.family().inter_closed());
        let packed: Vec<(u32, u32)> = (0..width)
            .flat_map(|x| (0..1u32 << (width - 1)).map(move |p| (x, p)))
            .collect();
        let answers = packed
            .iter()
            .map(|&(x, p)| gates_where(&gates, |gate| has(gate.guards[x as usize], p)))
            .collect();
        let queries = packed
            .iter()
            .map(|&(x, p)| (x, u64::from(((p >> x) << (x + 1)) | (p & ((1 << x) - 1)))))
            .collect();
        Self {
            gates,
            yes,
            queries,
            answers,
        }
    }

    fn all(&self) -> Gates {
        gates_where(&self.gates, |_| true)
    }

    /// The query of `splitting` whose deeper answer has the least `minimax`
    /// depth: the next query of an optimal tree.
    fn best(
        &self,
        consistent: Gates,
        splitting: &[usize],
        memo: &mut BTreeMap<Gates, u32>,
    ) -> usize {
        let mut worst = |q: usize| {
            parts(consistent, self.answers[q])
                .map(|part| minimax(part, self.yes, &self.answers, memo))
                .into_iter()
                .max()
        };
        let best = splitting.iter().copied().min_by_key(|&q| worst(q));
        best.expect("a mixed set of gates has a splitting query")
    }

    /// Plays `adversary` against a strategy until the consistent gates share
    /// a verdict: `choose` picks one of the queries that split them, by
    /// index. Returns the consistent gates, never none.
    fn play(
        &self,
        adversary: &impl Oracle,
        mut choose: impl FnMut(Gates, &[usize]) -> usize,
    ) -> Gates {
        let mut consistent = self.all();
        while parts(consistent, self.yes)
            .iter()
            .all(|&part| part != [0; 2])
        {
            let splitting: Vec<usize> = (0..self.queries.len())
                .filter(|&q| {
                    parts(consistent, self.answers[q])
                        .iter()
                        .all(|&part| part != [0; 2])
                })
                .collect();
            let q = choose(consistent, &splitting);
            let (x, set) = self.queries[q];
            let [one, zero] = parts(consistent, self.answers[q]);
            consistent = if adversary.enabled(x, set) { one } else { zero };
            assert_ne!(consistent, [0; 2]);
        }
        consistent
    }
}

/// Every strict order on `0..width`, as transitively closed predecessor
/// masks, each once: an order on the letters before `last` extended by the
/// predecessors of `last`, a down-set, and its successors, an up-set of
/// letters above every one of those predecessors.
fn strict_orders(width: u32) -> Vec<Vec<u64>> {
    let mut orders = alloc::vec![Vec::new()];
    for last in 0..width {
        let mut next = Vec::new();
        for below in &orders {
            let down_set = |s: u64| atoms(s).all(|y| below[y as usize] & !s == 0);
            let up_set = |s: u64| (0..last).all(|z| below[z as usize] & s == 0 || has(s, z));
            for down in (0..1u64 << last).filter(|&s| down_set(s)) {
                let room = (0..last)
                    .filter(|&u| !has(down, u) && below[u as usize] & down == down)
                    .fold(0u64, |acc, u| acc | (1 << u));
                for up in (0..=room).filter(|&s| s & !room == 0 && up_set(s)) {
                    let mut order = below.clone();
                    for u in atoms(up) {
                        order[u as usize] |= 1 << last;
                    }
                    order.push(down);
                    next.push(order);
                }
            }
        }
        orders = next;
    }
    orders
}

/// A set of gates, by index below 256.
type Gates = [u128; 2];

/// The gates that satisfy `keep`.
fn gates_where(gates: &[Gate], keep: impl Fn(&Gate) -> bool) -> Gates {
    let mut set = [0; 2];
    for (i, _) in gates.iter().enumerate().filter(|(_, gate)| keep(gate)) {
        set[i / 128] |= 1 << (i % 128);
    }
    set
}

/// The minimax depth of the query game on the gates of `consistent`: zero
/// when they share a verdict (`yes` holds the gates that pass), else one
/// more than the deeper answer to the best query; `answers[q]` holds the
/// gates that answer `q` with one. A query every consistent gate answers
/// alike reveals nothing and costs one, so an optimal tree never asks it.
/// The value depends on the consistent gates alone, the memo key.
fn minimax(
    consistent: Gates,
    yes: Gates,
    answers: &[Gates],
    memo: &mut BTreeMap<Gates, u32>,
) -> u32 {
    let meet = |a: Gates, b: Gates| [a[0] & b[0], a[1] & b[1]];
    let minus = |a: Gates, b: Gates| [a[0] & !b[0], a[1] & !b[1]];
    if meet(consistent, yes) == [0; 2] || minus(consistent, yes) == [0; 2] {
        return 0;
    }
    if let Some(&depth) = memo.get(&consistent) {
        return depth;
    }
    let depth = answers
        .iter()
        .map(|&one| (meet(consistent, one), minus(consistent, one)))
        .filter(|&(one, zero)| one != [0; 2] && zero != [0; 2])
        .map(|(one, zero)| {
            1 + minimax(one, yes, answers, memo).max(minimax(zero, yes, answers, memo))
        })
        .min()
        .expect("gates with different verdicts differ at a query");
    let _ = memo.insert(consistent, depth);
    depth
}

/// The reachable-only optimal tree on four letters
/// (`exact/tree4_reachable.json`), its 249 internal nodes renumbered in
/// file order, four bytes each: the letter, the packed set it is asked at
/// (as in `pack`), and the next node after a zero and after a one answer.
/// A next node of 254 is the verdict false, of 255 the verdict true.
const TREE4: [u8; 996] = [
    0, 0, 1, 127, 1, 0, 2, 53, 2, 0, 3, 16, 3, 0, 255, 4, 0, 4, 5, 9, 1, 4, 255, 6, 0, 5, 255, 7,
    2, 4, 255, 8, 0, 6, 255, 254, 1, 4, 10, 13, 1, 5, 255, 11, 2, 4, 255, 12, 1, 6, 255, 254, 2, 4,
    14, 255, 2, 5, 255, 15, 2, 6, 255, 254, 0, 2, 17, 36, 1, 2, 18, 26, 3, 0, 255, 19, 0, 4, 20,
    23, 0, 6, 255, 21, 1, 4, 255, 22, 0, 5, 255, 254, 1, 4, 24, 255, 1, 5, 255, 25, 1, 6, 255, 254,
    0, 3, 27, 31, 3, 0, 255, 28, 0, 4, 29, 30, 1, 4, 255, 254, 1, 5, 255, 254, 3, 0, 32, 34, 3, 4,
    255, 33, 0, 6, 255, 254, 0, 6, 35, 254, 1, 4, 255, 254, 1, 2, 37, 47, 1, 3, 38, 42, 3, 0, 255,
    39, 1, 4, 40, 41, 0, 4, 255, 254, 0, 5, 255, 254, 3, 0, 43, 45, 3, 4, 255, 44, 1, 6, 255, 254,
    0, 4, 46, 254, 1, 6, 255, 254, 3, 0, 48, 51, 3, 4, 49, 255, 3, 5, 255, 50, 3, 6, 255, 254, 0,
    4, 52, 254, 1, 4, 255, 254, 0, 1, 54, 98, 2, 0, 55, 74, 2, 2, 56, 64, 3, 0, 255, 57, 0, 4, 58,
    61, 0, 5, 255, 59, 2, 4, 255, 60, 0, 6, 255, 254, 2, 4, 62, 255, 2, 5, 255, 63, 2, 6, 255, 254,
    0, 3, 65, 69, 3, 0, 255, 66, 0, 4, 67, 68, 2, 4, 255, 254, 2, 5, 255, 254, 3, 0, 70, 72, 3, 2,
    255, 71, 0, 5, 255, 254, 0, 5, 73, 254, 2, 4, 255, 254, 0, 2, 75, 90, 0, 3, 76, 82, 3, 0, 77,
    79, 3, 2, 255, 78, 3, 4, 255, 254, 0, 4, 80, 255, 0, 5, 255, 81, 0, 6, 255, 254, 3, 0, 83, 88,
    3, 2, 84, 86, 3, 4, 255, 85, 0, 6, 255, 254, 0, 5, 87, 254, 3, 4, 255, 254, 0, 5, 89, 254, 0,
    6, 255, 254, 3, 0, 91, 97, 3, 5, 92, 94, 3, 2, 255, 93, 0, 5, 255, 254, 3, 4, 95, 96, 3, 6,
    255, 254, 3, 2, 255, 254, 0, 5, 255, 254, 2, 0, 99, 116, 2, 2, 100, 110, 2, 3, 101, 105, 3, 0,
    255, 102, 2, 4, 103, 104, 0, 4, 255, 254, 0, 6, 255, 254, 3, 0, 106, 108, 3, 2, 255, 107, 2, 6,
    255, 254, 0, 4, 109, 254, 2, 6, 255, 254, 3, 0, 111, 114, 3, 2, 112, 255, 3, 3, 255, 113, 3, 6,
    255, 254, 0, 4, 115, 254, 2, 4, 255, 254, 3, 2, 117, 123, 3, 3, 118, 121, 3, 4, 119, 120, 0, 2,
    255, 254, 0, 6, 255, 254, 0, 2, 122, 254, 3, 6, 255, 254, 0, 2, 124, 254, 3, 0, 125, 126, 3, 4,
    255, 254, 0, 6, 255, 254, 1, 0, 128, 202, 1, 1, 129, 173, 2, 0, 130, 149, 2, 1, 131, 139, 3, 0,
    255, 132, 1, 4, 133, 136, 1, 5, 255, 134, 2, 4, 255, 135, 1, 6, 255, 254, 2, 4, 137, 255, 2, 5,
    255, 138, 2, 6, 255, 254, 1, 3, 140, 144, 3, 0, 255, 141, 1, 4, 142, 143, 2, 4, 255, 254, 2, 6,
    255, 254, 3, 0, 145, 147, 3, 1, 255, 146, 1, 5, 255, 254, 1, 5, 148, 254, 2, 4, 255, 254, 1, 2,
    150, 165, 1, 3, 151, 157, 3, 0, 152, 154, 3, 1, 255, 153, 3, 4, 255, 254, 1, 4, 155, 255, 1, 5,
    255, 156, 1, 6, 255, 254, 3, 0, 158, 163, 3, 1, 159, 161, 3, 4, 255, 160, 1, 6, 255, 254, 1, 5,
    162, 254, 3, 4, 255, 254, 1, 5, 164, 254, 1, 6, 255, 254, 3, 0, 166, 172, 3, 6, 167, 169, 3, 1,
    255, 168, 1, 5, 255, 254, 3, 4, 170, 171, 3, 5, 255, 254, 3, 1, 255, 254, 1, 5, 255, 254, 2, 0,
    174, 191, 2, 1, 175, 185, 2, 3, 176, 180, 3, 0, 255, 177, 2, 4, 178, 179, 1, 4, 255, 254, 1, 6,
    255, 254, 3, 0, 181, 183, 3, 1, 255, 182, 2, 5, 255, 254, 1, 4, 184, 254, 2, 5, 255, 254, 3, 0,
    186, 189, 3, 1, 187, 255, 3, 3, 255, 188, 3, 5, 255, 254, 1, 4, 190, 254, 2, 4, 255, 254, 3, 1,
    192, 198, 3, 3, 193, 196, 3, 4, 194, 195, 1, 2, 255, 254, 1, 6, 255, 254, 1, 2, 197, 254, 3, 5,
    255, 254, 1, 2, 199, 254, 3, 0, 200, 201, 3, 4, 255, 254, 1, 6, 255, 254, 2, 0, 203, 239, 3, 1,
    204, 218, 2, 1, 205, 212, 2, 2, 206, 209, 2, 3, 255, 207, 3, 2, 255, 208, 2, 6, 255, 254, 3, 2,
    210, 255, 3, 3, 255, 211, 3, 6, 255, 254, 3, 5, 213, 216, 3, 2, 214, 215, 2, 2, 255, 254, 2, 6,
    255, 254, 2, 2, 217, 254, 3, 3, 255, 254, 2, 5, 219, 228, 2, 2, 220, 226, 2, 3, 221, 223, 3, 0,
    222, 255, 3, 2, 255, 254, 3, 0, 224, 225, 3, 2, 255, 254, 2, 6, 255, 254, 3, 0, 227, 255, 3, 6,
    255, 254, 3, 0, 229, 234, 2, 1, 230, 232, 2, 3, 231, 254, 3, 2, 255, 254, 2, 2, 233, 254, 3, 2,
    255, 254, 2, 3, 235, 237, 2, 4, 236, 255, 2, 6, 255, 254, 2, 1, 254, 238, 2, 6, 255, 254, 3, 3,
    240, 243, 3, 4, 241, 255, 3, 5, 255, 242, 3, 6, 255, 254, 3, 5, 244, 246, 3, 2, 245, 255, 3, 6,
    255, 254, 3, 6, 247, 248, 3, 1, 254, 255, 3, 0, 254, 255,
];

#[test]
fn monotone_gate_counts_are_dedekind() {
    let counts: Vec<usize> = (1..=4).map(|w| all_gates(w).len()).collect();
    assert_eq!(counts, [2, 9, 216, 160_000]);
}

#[test]
fn poset_check_is_intersection_closure_on_every_small_monotone_gate() {
    for width in 1..=4 {
        let full = (1u32 << width) - 1;
        let mut passing = 0usize;
        for guards in all_gates(width) {
            let gate = Gate::new(width, guards);
            let family = gate.family();
            for avoid in 0..=full {
                let greatest = family
                    .members
                    .iter()
                    .filter(|&&s| s & avoid == 0)
                    .fold(0, |acc, &s| acc | s);
                assert_eq!(gate.sat(u64::from(avoid)), u64::from(greatest));
            }
            gate.queries.set(0);
            let (pass, live, needs) = gate.check();
            let n = u64::from(width);
            assert!(gate.queries.get() <= (2 * n + 1) * n * n);
            assert_eq!(live, u64::from(family.carrier()));
            for d in (0..width).filter(|&d| has(live, d)) {
                let meet = family
                    .members
                    .iter()
                    .filter(|&&s| has(s, d))
                    .fold(full, |acc, &s| acc & s);
                assert_eq!(needs[d as usize], u64::from(meet));
            }
            assert_eq!(pass, family.inter_closed());
            passing += usize::from(pass);
        }
        assert!(passing > 0);
    }
}

#[test]
fn decided_rows_match_the_lean_exhibits() {
    let chain = gate_of(3, |x, s| x == 0 || has(s, x - 1));
    let (pass, _, needs) = chain.check();
    assert!(pass && needs[2] == 0b111 && chain.family().inter_closed());

    let or = gate_of(4, |x, s| match x {
        2 => has(s, 0) || has(s, 1),
        3 => has(s, 0),
        _ => true,
    });
    let (pass, live, needs) = or.check();
    assert!(!pass && has(live, 2) && needs[2] == 0b0100);
    assert!(!or.family().contains(0b0100) && !or.family().inter_closed());

    let three = gate_of(3, |x, s| x != 1 || has(s, 0) || has(s, 2));
    let family = three.family();
    assert_eq!(family, Family::subsets(3, |s| s != 0b010));
    let (pass, _, needs) = three.check();
    assert!(!pass && needs[1] == 0b010 && !family.inter_closed());
}

#[test]
fn quadratic_schedule_is_intersection_closure_within_four_n_squared() {
    for width in 1..=4 {
        for guards in all_gates(width) {
            let gate = Gate::new(width, guards);
            let closed = gate.family().inter_closed();
            gate.queries.set(0);
            assert_eq!(gate.recognize(), closed);
            let n = u64::from(width);
            assert!(gate.queries.get() <= 4 * n * n);
        }
    }
}

#[test]
fn adversary_gates_differ_exactly_at_the_counted_queries() {
    for free in 2..=4u32 {
        for dependent in 1..=2u32 {
            let width = free + dependent;
            let all_free = (1u32 << free) - 1;
            let misses = |s: u32, i: u32| s & all_free == all_free & !(1 << i);
            let base = gate_of(width, |x, s| x < free || s & all_free == all_free);
            assert!(base.family().inter_closed());
            base.queries.set(0);
            assert!(base.recognize());
            assert!(base.queries.get() >= u64::from(dependent * (free - 1)));
            assert!(base.queries.get() <= 4 * u64::from(width * width));
            for x in free..width {
                for j in 0..free {
                    for i in 0..j {
                        let alt = gate_of(width, |y, s| {
                            if y == x {
                                s & all_free == all_free || misses(s, i) || misses(s, j)
                            } else {
                                y < free || s & all_free == all_free
                            }
                        });
                        assert!(!alt.family().inter_closed());
                        assert!(!alt.recognize());
                        for y in 0..width {
                            for s in (0..(1u32 << width)).filter(|&s| !has(s, y)) {
                                let differs = has(base.guards[y as usize], pack(s, y))
                                    != has(alt.guards[y as usize], pack(s, y));
                                assert_eq!(differs, y == x && (misses(s, i) || misses(s, j)));
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn sharper_adversary_classes_are_disjoint_and_each_is_asked() {
    let (free, dependent) = (3u32, 3u32);
    let width = free + dependent;
    let all_free = (1u32 << free) - 1;
    let full = |s: u32| s & all_free == all_free;
    let reference = |y: u32, s: u32| y < free || full(s);
    let base = gate_of(width, reference);
    assert!(base.family().inter_closed());
    let differs = |alt: &Gate, y: u32, s: u32| {
        has(base.guards[y as usize], pack(s, y)) != has(alt.guards[y as usize], pack(s, y))
    };
    let queries = || {
        (0..width).flat_map(move |y| {
            (0..(1u32 << width))
                .filter(move |&s| !has(s, y))
                .map(move |s| (y, s))
        })
    };

    // `altDep x y z`: `x` also needs `y` or `z`.
    for x in free..width {
        let others: Vec<u32> = (free..width).filter(|&w| w != x).collect();
        let (y, z) = (others[0], others[1]);
        let alt = gate_of(width, |w, s| {
            reference(w, s) && (w != x || has(s, y) || has(s, z))
        });
        assert!(!alt.family().inter_closed() && !alt.recognize() && !alt.cover_recognize());
        for (w, s) in queries() {
            let region = w == x && full(s) && !has(s, y) && !has(s, z);
            assert_eq!(differs(&alt, w, s), region);
        }
    }
    // `altFree i j k`: `i` needs `j` or `k`.
    for i in 0..free {
        let (j, k) = ((i + 1) % free, (i + 2) % free);
        let alt = gate_of(width, |w, s| {
            reference(w, s) && (w != i || has(s, j) || has(s, k))
        });
        assert!(!alt.family().inter_closed() && !alt.recognize() && !alt.cover_recognize());
        for (w, s) in queries() {
            assert_eq!(differs(&alt, w, s), w == i && !has(s, j) && !has(s, k));
        }
    }

    // The classes of `Region`: no query lies in two of them.
    let classes = |w: u32, s: u32| {
        let missing = (0..free)
            .filter(|&i| w >= free && s & all_free == all_free & !(1 << i))
            .count();
        missing + usize::from(w >= free && full(s)) + usize::from(w < free)
    };
    assert!(queries().all(|(w, s)| classes(w, s) <= 1));

    // Both schedules ask at least `b (t + 1)` queries against the reference.
    let bound = u64::from(free * (dependent + 1));
    base.queries.set(0);
    assert!(base.recognize());
    assert!(base.queries.get() >= bound);
    base.queries.set(0);
    assert!(base.cover_recognize());
    assert!(base.queries.get() >= bound);
}

#[test]
fn cover_recognizer_matches_closure_within_five_quarters() {
    let mut worst = Vec::new();
    for width in 1..=4 {
        let n = u64::from(width);
        let mut most = 0;
        for guards in all_gates(width) {
            let gate = Gate::new(width, guards);
            let closed = gate.family().inter_closed();
            gate.queries.set(0);
            assert_eq!(gate.cover_recognize(), closed);
            assert!(gate.queries.get() <= n * n + n + n * n / 4);
            most = most.max(gate.queries.get());
        }
        worst.push(most);
    }
    // The bound is attained up to three letters; on four the worst gate
    // asks 23 of 24.
    assert_eq!(worst, [2, 7, 14, 23]);
}

#[test]
fn peel_recognizer_matches_closure_within_three_quarters() {
    let mut worst = Vec::new();
    for width in 1..=4 {
        let n = u64::from(width);
        let mut most = 0;
        for guards in all_gates(width) {
            let gate = Gate::new(width, guards);
            let closed = gate.family().inter_closed();
            gate.queries.set(0);
            assert_eq!(gate.peel_recognize(), closed);
            assert!(gate.queries.get() <= n * (n + 1) / 2 + 2 * n + n * n / 4);
            most = most.max(gate.queries.get());
        }
        worst.push(most);
    }
    // The bounds are 3, 8, 14 and 22; `cover_recognize` attains 2, 7, 14, 23.
    assert_eq!(worst, [2, 7, 13, 21]);
}

#[test]
fn peel_recognizer_rows_match_lean() {
    // `peel_rows` of `PosetRecognitionCertificates`.
    let row = |gate: &Gate, verdict: bool, queries: u64| {
        gate.queries.set(0);
        assert_eq!(gate.peel_recognize(), verdict);
        assert_eq!(gate.queries.get(), queries);
    };
    row(&gate_of(3, |x, s| x == 0 || has(s, x - 1)), true, 10);
    row(
        &gate_of(4, |x, s| match x {
            2 => has(s, 0) || has(s, 1),
            3 => has(s, 0),
            _ => true,
        }),
        false,
        16,
    );
    row(
        &gate_of(3, |x, s| x != 1 || has(s, 0) || has(s, 2)),
        false,
        10,
    );
    row(&gate_of(3, |x, s| x < 2 || s & 0b011 == 0b011), true, 11);
    row(
        &gate_of(3, |x, s| x < 2 || has(s, 0) || has(s, 1)),
        false,
        10,
    );
}

#[test]
fn cover_recognizer_rows_match_lean() {
    let chain = gate_of(3, |x, s| x == 0 || has(s, x - 1));
    assert!(chain.cover_recognize());
    assert_eq!(chain.queries.get(), 11);
    // `chain_certificate_row`: `0 < 1 < 2` on every letter.
    let order = Order {
        carrier: 0b111,
        below: alloc::vec![0b000, 0b001, 0b011],
    };
    let certificate = order.certificate(3);
    assert_eq!(certificate.len(), 5);
    assert!(chain.gives(&certificate));
    assert_eq!(chain.family(), order.ideals(3));

    let or = gate_of(4, |x, s| match x {
        2 => has(s, 0) || has(s, 1),
        3 => has(s, 0),
        _ => true,
    });
    assert!(!or.cover_recognize());
    assert_eq!(or.queries.get(), 15);

    let three = gate_of(3, |x, s| x != 1 || has(s, 0) || has(s, 2));
    assert!(!three.cover_recognize());
    assert_eq!(three.queries.get(), 10);

    // `adversary_cover_row`: the free letters `0` and `1`, then the
    // dependent letter `2`; `alt 0 0 1` enables it when every free letter
    // but `0`, or every free letter but `1`, is executed.
    let all_free = 0b011;
    let all_but = |s: u32, i: u32| (s | (1 << i)) & all_free == all_free;
    let base = gate_of(3, |x, s| x < 2 || s & all_free == all_free);
    assert!(base.cover_recognize());
    assert_eq!(base.queries.get(), 11);
    let alt = gate_of(3, |x, s| x < 2 || all_but(s, 0) || all_but(s, 1));
    assert!(!alt.cover_recognize());
    assert_eq!(alt.queries.get(), 9);
}

#[test]
fn cover_certificate_forces_the_family() {
    let mut posets = Vec::new();
    for width in 1..=4 {
        let gates: Vec<Gate> = all_gates(width)
            .into_iter()
            .map(|guards| Gate::new(width, guards))
            .collect();
        let families: Vec<Family> = gates.iter().map(Gate::family).collect();
        // The forcing depends on the certificate alone, so each distinct
        // certificate is checked against every gate once.
        let mut forced = BTreeSet::new();
        for (gate, family) in gates.iter().zip(&families) {
            if !family.inter_closed() {
                continue;
            }
            // The hypotheses of `reachable_iff_of_agree`: a strict order
            // whose down-sets are the family.
            let order = Order::of_family(family);
            assert!(order.strict());
            assert_eq!(*family, order.ideals(width));
            let certificate = order.certificate(width);
            assert!(gate.gives(&certificate));
            // The pairs are distinct, so `card_certificate_le` is attained.
            let letters: Vec<u32> = atoms(order.carrier).collect();
            assert_eq!(
                certificate.len(),
                width as usize + order.covers(&letters).len()
            );
            if !forced.insert(certificate.clone()) {
                continue;
            }
            for (other, reached) in gates.iter().zip(&families) {
                if other.gives(&certificate) {
                    assert_eq!(reached, family);
                }
            }
        }
        posets.push(forced.len());
    }
    // One certificate per labelled poset on a subset of the letters:
    // `Σ_k C(n, k) P(k)` with `P = 1, 1, 3, 19, 219`.
    assert_eq!(posets, [2, 6, 32, 318]);
}

#[test]
fn poset_gate_answers_as_its_table() {
    let mut orders = Vec::new();
    for width in 1..=4u32 {
        let mut count = 0;
        // Each letter's predecessors as a packed set of the other letters.
        for code in 0..(1u32 << (width * (width - 1))) {
            let below: Vec<u64> = (0..width)
                .map(|x| {
                    let p = (code >> (x * (width - 1))) & ((1 << (width - 1)) - 1);
                    u64::from(((p >> x) << (x + 1)) | (p & ((1 << x) - 1)))
                })
                .collect();
            let order = Order {
                carrier: u64::MAX >> (64 - width),
                below: below.clone(),
            };
            if !order.strict() {
                continue;
            }
            count += 1;
            let poset = PosetGate::new(below.clone());
            assert_eq!(poset.below, below);
            let table = gate_of(width, |x, s| below[x as usize] & !u64::from(s) == 0);
            assert_eq!(table.family(), order.ideals(width));
            let verdicts = runs(&poset);
            assert!(verdicts.iter().all(|&(pass, _)| pass));
            assert_eq!(verdicts, runs(&table));
        }
        orders.push(count);
    }
    // The labelled posets `P = 1, 3, 19, 219`.
    assert_eq!(orders, [1, 3, 19, 219]);
}

#[test]
fn helper_and_leaf_family_refutes_the_prefix_jump() {
    let mut rows = Vec::new();
    for k in 2..=4u32 {
        let gate = helper_and_leaf(k);
        let order = gate.order();
        let letters: Vec<u32> = (0..gate.width).collect();
        let n = u64::from(gate.width);

        // The sweep word v₁, z, G₁, v₂, G₂, ..., v₂ₖ, G₂ₖ.
        let leaves = 2 * k * k;
        let group = |i: u32| (0..k).map(move |j| (2 * k - i) * k + j);
        let mut expected = alloc::vec![leaves + 2 * k - 1, leaves + 2 * k];
        expected.extend(group(1));
        for i in 2..=2 * k {
            expected.push(leaves + 2 * k - i);
            expected.extend(group(i));
        }
        let word = gate.sweeps(&letters);
        assert_eq!(word, expected);

        // Q431's sum on that word: `ht − 1` is the longest chain strictly
        // below, `q` counts the non-predecessors before the last
        // predecessor, `c` the covers (`k⁴ + 2k² + 2k − 1`, report 10.2).
        let mut chain = alloc::vec![0u64; letters.len()];
        for &x in &word {
            chain[x as usize] = atoms(order.pred(x))
                .map(|y| chain[y as usize] + 1)
                .max()
                .unwrap_or(0);
        }
        let q: usize = word
            .iter()
            .enumerate()
            .map(|(j, &x)| {
                let pred = order.pred(x);
                word[..j]
                    .iter()
                    .rposition(|&y| has(pred, y))
                    .map_or(0, |p| word[..p].iter().filter(|&&y| !has(pred, y)).count())
            })
            .sum();
        let terms = (
            chain.iter().sum::<u64>(),
            q as u64,
            order.covers(&letters).len() as u64,
        );
        assert_eq!(terms.2, u64::from(k.pow(4) + 2 * k * k + 2 * k - 1));
        let sum = terms.0 + terms.1 + 2 * terms.2;
        // Q431 fails as posed, also when `ht` leaves out `x` itself, which
        // takes `n` off the sum (the intake's 89, 364 and 1,031).
        assert!(sum > n * (n - 1) / 2);
        assert!(sum - n > n * (n - 1) / 2);

        gate.queries.set(0);
        assert!(gate.peel_recognize());
        let peel = gate.queries.get();
        assert!(peel <= n * (n + 5) / 2 + n * n / 4);
        gate.queries.set(0);
        assert!(gate.cover_recognize());
        let cover = gate.queries.get();
        assert!(cover <= n * n + n + n * n / 4);
        rows.push((n, terms, sum, peel, cover));
    }
    assert_eq!(
        rows,
        [
            (13, (26, 22, 27), 102, 142, 181),
            (25, (78, 103, 104), 389, 477, 667),
            (41, (172, 310, 295), 1072, 1236, 1817)
        ]
    );
}

#[test]
fn bottom_family_attains_the_peel_bound_less_one() {
    let bottom = bottom_family;
    for n in 1..=64u32 {
        let gate = bottom(n);
        assert!(gate.peel_recognize());
        let n = u64::from(n);
        assert_eq!(gate.queries.get(), n * (n + 5) / 2 + n * n / 4 - 1);
    }
    // At four letters it is the layered gate of `peel_layered_row`: 0
    // needs 1 and 2, which need 3.
    let layered = gate_of(4, |x, s| {
        (x > 2 || has(s, 3)) && (x != 0 || (has(s, 1) && has(s, 2)))
    });
    assert_eq!(runs(&layered), runs(&bottom(4)));
    assert_eq!(runs(&layered)[2], (true, 21));
}

#[test]
fn base_with_dependents_first_costs_t_b_plus_one_over_the_triangle() {
    // `base` with `t` dependent letters `0..t`, scanned first, each needing
    // every free letter of `t..t + b`.
    let peel = |b: u32, t: u32| {
        let gate = poset_of(b + t, |y, x| x < t && y >= t);
        assert!(gate.peel_recognize());
        gate.queries.get()
    };
    for b in 1..=12u32 {
        for t in 1..=12u32 {
            let n = u64::from(b + t);
            assert_eq!(peel(b, t), n * (n + 3) / 2 + u64::from(t * (b + 1)));
        }
    }
    // Balanced with `t = ⌈n/2⌉`, the intake's count; `b = ⌈n/2⌉` asks one
    // less at odd `n`.
    for n in 2..=64u32 {
        let wide = u64::from(n);
        let balanced = wide * (wide + 5) / 2 + wide * wide / 4 - wide / 2;
        assert_eq!(peel(n / 2, n - n / 2), balanced);
        assert_eq!(peel(n - n / 2, n / 2), balanced - u64::from(n % 2));
    }
}

#[test]
fn three_letter_minimax_depth_is_five() {
    // `D(3) = 5` (O97): the game over the 216 gates on three letters. The
    // queries are fresh, a letter at a set of the other two; Lean's `Query`
    // may also ask a letter at a set that holds it, and the self-query
    // elimination (report, `R:59-61`) shows that this never helps.
    let gates: Vec<Gate> = all_gates(3)
        .into_iter()
        .map(|guards| Gate::new(3, guards))
        .collect();
    let all = gates_where(&gates, |_| true);
    let yes = gates_where(&gates, |gate| gate.family().inter_closed());
    let answers: Vec<Gates> = (0..3u32)
        .flat_map(|x| (0..4u32).map(move |p| (x, p)))
        .map(|(x, p)| gates_where(&gates, |gate| has(gate.guards[x as usize], p)))
        .collect();
    assert_eq!(answers.len(), 12);
    let mut memo = BTreeMap::new();
    assert_eq!(minimax(all, yes, &answers, &mut memo), 5);
    // Three gates fail, and the game meets 752 mixed states, as in the
    // packet's `exact/RESULTS.txt`.
    assert_eq!(216 - yes[0].count_ones() - yes[1].count_ones(), 3);
    assert_eq!(memo.len(), 752);
}

#[test]
fn reachable_tree_decides_four_letters_within_ten() {
    let (nodes, rest) = TREE4.as_chunks::<4>();
    assert_eq!(rest, &[] as &[u8]);
    // On every gate the walk ends at the verdict, within ten queries; the
    // depths are those of the packet's `logs/tree4_reachable_check.txt`.
    let mut depths = BTreeMap::new();
    for guards in all_gates(4) {
        let gate = Gate::new(4, guards);
        let (mut at, mut depth) = (0u8, 0u32);
        while at < 254 {
            let [x, p, zero, one] = nodes[usize::from(at)];
            at = if has(gate.guards[usize::from(x)], u32::from(p)) {
                one
            } else {
                zero
            };
            depth += 1;
        }
        assert_eq!(at == 255, gate.family().inter_closed());
        *depths.entry(depth).or_insert(0u32) += 1;
    }
    let histogram = [(4, 130_321), (5, 1), (6, 14_924), (7, 5_253)];
    let tail = [(8, 6_053), (9, 3_298), (10, 150)];
    assert_eq!(depths, histogram.into_iter().chain(tail).collect());

    // Every queried set is reachable in the least gate of the earlier
    // answers, where a positive answer at the packed set `p` enables its
    // letter at every packed superset of `p`.
    let mut stack = alloc::vec![(0u8, alloc::vec![0u32; 4])];
    let mut asked = 0;
    while let Some((at, lower)) = stack.pop() {
        if at >= 254 {
            continue;
        }
        asked += 1;
        let [x, p, zero, one] = nodes[usize::from(at)];
        let (x, p) = (u32::from(x), u32::from(p));
        let set = ((p >> x) << (x + 1)) | (p & ((1 << x) - 1));
        assert!(Gate::new(4, lower.clone()).family().contains(set));
        let mut raised = lower.clone();
        raised[x as usize] |= (0..8u32)
            .filter(|&u| u & p == p)
            .fold(0, |acc, u| acc | (1 << u));
        stack.push((zero, lower));
        stack.push((one, raised));
    }
    // Each internal node is met once, on its own answers.
    assert_eq!(asked, 249);
}

/// The query counts of `peel_recognize` and `batch_recognize` on a gate
/// that every recognizer must accept, plain and behind a fresh cache.
fn accepted_counts(gate: &PosetGate) -> [u64; 4] {
    let runs = [
        run(gate, PosetGate::peel_recognize),
        run(gate, PosetGate::batch_recognize),
        run(&Cached::new(gate), Cached::peel_recognize),
        run(&Cached::new(gate), Cached::batch_recognize),
    ];
    assert!(runs.iter().all(|&(pass, _)| pass));
    runs.map(|(_, queries)| queries)
}

#[test]
fn stage_adversary_runs_are_certified_and_answer_as_its_final_chain() {
    // T3 against every schedule here, for `n = 3` to `64`: each set asked is
    // a prefix of the word when asked, so the run is certified in T3's sense,
    // every answer is the final chain gate's, and every schedule accepts
    // above T3's `n (n + 1) / 2 − 4`. On this adversary `recognize` and
    // `cover_recognize` stay at prefixes too. Each sweep asks every unplaced
    // letter before the last candidate places itself, so SWEEP alone costs
    // `n (n + 1) / 2`; PEEL then asks one query per letter after the first,
    // the batches two (a failed batch and the singleton step at its set),
    // and VERIFY `2n − 1`.
    let schedules: [fn(&Adversary) -> bool; 4] = [
        Adversary::recognize,
        Adversary::cover_recognize,
        Adversary::peel_recognize,
        Adversary::batch_recognize,
    ];
    for n in 3..=64u32 {
        let wide = u64::from(n);
        let triangle = wide * (wide + 1) / 2;
        let counts = schedules.map(|schedule| {
            let adversary = Adversary::new(n);
            let (pass, queries) = run(&adversary, schedule);
            assert!(pass && queries >= triangle - 4);
            let word = adversary.chain();
            assert_eq!(word.len(), n as usize);
            let chain = chain_gate(&word);
            let log = adversary.log.borrow();
            assert_eq!(log.len() as u64, queries);
            for &((x, set, answer), placed) in log.iter() {
                let k = set.count_ones() as usize;
                let prefix = word[..k].iter().fold(0, |acc, &y| acc | (1 << y));
                assert!(k <= placed && set == prefix);
                assert_eq!(chain.oracle(x, set), answer);
            }
            queries
        });
        let expected = [
            wide * (5 * wide - 1) / 2,
            wide * wide + 2 * wide - 1,
            triangle + 3 * wide - 2,
            triangle + 4 * wide - 3,
        ];
        assert_eq!(counts, expected);
    }
}

#[test]
fn stage_adversary_keeps_both_verdicts_until_it_stops() {
    // T3 stops when three letters are unplaced and one candidate remains.
    // Asking the candidates at the word in increasing order gets there after
    // `n (n + 1) / 2 − 4` queries, 2 and 6 here: every shorter transcript
    // leaves a YES and a NO gate among all monotone gates, as T3's chain and
    // fork completions predict, and the full one leaves only YES gates.
    for width in 3..=4u32 {
        let adversary = Adversary::new(width);
        loop {
            let placed = adversary.placed();
            let candidates = adversary.candidates.get();
            // A single candidate.
            if width - placed.count_ones() == 3 && candidates.is_power_of_two() {
                break;
            }
            let _ = adversary.enabled(candidates.trailing_zeros(), placed);
        }
        let log = adversary.log.borrow();
        let n = width as usize;
        assert_eq!(log.len(), n * (n + 1) / 2 - 4);
        let gates: Vec<(Gate, bool)> = all_gates(width)
            .into_iter()
            .map(|guards| {
                let gate = Gate::new(width, guards);
                let closed = gate.family().inter_closed();
                (gate, closed)
            })
            .collect();
        for asked in 0..=log.len() {
            let transcript: BTreeSet<Answer> = log[..asked].iter().map(|&(a, _)| a).collect();
            let verdicts: BTreeSet<bool> = gates
                .iter()
                .filter(|(gate, _)| gate.gives(&transcript))
                .map(|&(_, closed)| closed)
                .collect();
            let open = asked < log.len();
            assert_eq!(verdicts, BTreeSet::from([!open, true]));
        }
    }
}

#[test]
fn batch_recognizer_matches_closure_on_every_small_gate() {
    let mut worst = Vec::new();
    for width in 1..=4 {
        let mut most = 0;
        for guards in all_gates(width) {
            let gate = Gate::new(width, guards);
            let closed = gate.family().inter_closed();
            let (pass, queries) = run(&gate, Gate::batch_recognize);
            assert_eq!(pass, closed);
            most = most.max(queries);
        }
        worst.push(most);
    }
    // `peel_recognize` attains 2, 7, 13 and 21.
    assert_eq!(worst, [2, 8, 15, 25]);
}

#[test]
fn batches_follow_t8_on_the_helper_and_leaf_family() {
    let mut rows = Vec::new();
    for k in 1..=5u32 {
        let counts = accepted_counts(&helper_and_leaf(k));
        // T8: `2k⁴ + 2k³ + (ℓ + 16) k² + 12k − 2`, `ℓ = ⌊log₂ k²⌋`.
        let l = (k * k).ilog2();
        let t8 = 2 * k.pow(4) + 2 * k.pow(3) + (l + 16) * k * k + 12 * k - 2;
        assert_eq!(counts[1], u64::from(t8));
        rows.push(counts);
    }
    // Peel, batches, cached peel, cached batches; the report's table has
    // 142, 142, 108, 103 at `k = 2` and 2,695, 2,058, 2,442, 1,875 at `k = 5`.
    assert_eq!(
        rows,
        [
            [27, 30, 18, 18],
            [142, 142, 108, 103],
            [477, 421, 398, 348],
            [1236, 1006, 1086, 869],
            [2695, 2058, 2442, 1875]
        ]
    );
}

#[test]
fn batches_pay_a_logarithm_per_letter_on_the_bottom_and_base_families() {
    // Closed forms read off the schedule by hand. On the bottom family each
    // letter of `Y` removes the earlier ones in one batch, then holds the
    // `x` letters of `X` one at a time, with one failed batch at each
    // checkpoint below `x`. The cache answers VERIFY, every query that a
    // refusal in SWEEP implies, and a singleton step that repeats a failed
    // batch.
    for n in 3..=64u32 {
        let (x, y) = (n / 2, n - 1 - n / 2);
        let counts = accepted_counts(&bottom_family(n));
        let log = y * ceil_log2(x);
        let batches = 3 * n - 3 + 3 * y + 4 * x + 2 * x * y + log;
        let cached = 2 * n - 3 + x + 2 * y + x * y + log - y * repeats(x);
        assert_eq!([counts[1], counts[3]], [batches, cached].map(u64::from));
    }
    assert_eq!(
        accepted_counts(&bottom_family(64)),
        [3231, 2549, 2111, 1366]
    );
    // `base` with its `t` dependent letters scanned first: each holds the `b`
    // free letters one at a time, and the cache answers what it answers on
    // the bottom family.
    let base = |b: u32, t: u32| poset_of(b + t, |y, x| x < t && y >= t);
    for b in 1..=12u32 {
        for t in 1..=12u32 {
            let n = b + t;
            let counts = accepted_counts(&base(b, t));
            let log = t * ceil_log2(b);
            let batches = 2 * n + b + 3 * t - 2 + 2 * b * t + log;
            let cached = n + b + 2 * t - 2 + b * t + log - t * repeats(b);
            assert_eq!([counts[1], counts[3]], [batches, cached].map(u64::from));
        }
    }
    assert_eq!(accepted_counts(&base(12, 12)), [480, 430, 312, 250]);
}

#[test]
fn late_isolate_costs_both_recognizers_at_least_its_barrier() {
    // T5: on the late isolate a recognizer that identifies the order from
    // sets of earlier letters, on the word `B`, `T`, `z`, asks at least
    // `n + 2bt`. `peel_recognize` and `batch_recognize` are such recognizers.
    for b in 1..=12u32 {
        for t in 1..=12u32 {
            let n = b + t + 1;
            let gate = late_isolate(b, t);
            let letters: Vec<u32> = (0..n).collect();
            assert_eq!(gate.sweeps(&letters), letters);
            let counts = accepted_counts(&gate);
            let barrier = u64::from(n + 2 * b * t);
            assert!(counts[0] >= barrier && counts[1] >= barrier);
            let peel = 3 * n - 1 + b * (b - 1) / 2 + t * (t - 1) / 2 + 2 * b * t;
            let batches = 2 * n + b + 2 * t + 2 * b * t + t * ceil_log2(b);
            // The cache answers only the positives of VERIFY and the
            // singleton steps that repeat a failed batch: every cover zero
            // holds `z`, which no search set does.
            let cached = batches - n - t * repeats(b);
            let expected = [peel, batches, cached].map(u64::from);
            assert_eq!([counts[0], counts[1], counts[3]], expected);
        }
    }
    // The intake's balanced row at 64 letters, with its barrier.
    let (b, t) = (31u32, 32u32);
    assert_eq!(b + t + 1 + 2 * b * t, 2048);
    assert_eq!(
        accepted_counts(&late_isolate(b, t)),
        [3136, 2367, 3072, 2303]
    );
}

#[test]
fn monotone_cache_keeps_every_verdict_on_small_gates() {
    let mut worst = Vec::new();
    for width in 1..=4 {
        let mut most = [0; 2];
        for guards in all_gates(width) {
            let gate = Gate::new(width, guards);
            let closed = gate.family().inter_closed();
            let peel = run(&Cached::new(&gate), Cached::peel_recognize);
            let batches = run(&Cached::new(&gate), Cached::batch_recognize);
            assert_eq!((peel.0, batches.0), (closed, closed));
            most = [most[0].max(peel.1), most[1].max(batches.1)];
        }
        worst.push(most);
    }
    // Cached peel, cached batches; uncached, 2, 7, 13, 21 and 2, 8, 15, 25.
    assert_eq!(worst, [[1, 1], [3, 3], [7, 7], [13, 14]]);
}

#[test]
fn cached_batches_on_every_poset_box_of_five_and_six_letters() {
    // Every family of a strict order on a subset of the letters, the others
    // dead, by its conjunctive gate: `Σ C(n, m) P(m)` boxes. Every query
    // the cache lets through is at a down-set of the order.
    let mut rows = Vec::new();
    for width in 5..=6u32 {
        let orders: Vec<Vec<Vec<u64>>> = (0..=width).map(strict_orders).collect();
        let (mut boxes, mut most) = (0usize, [0u64; 3]);
        for live in 0..1u64 << width {
            let labels: Vec<u32> = atoms(live).collect();
            for order in &orders[labels.len()] {
                let mut below = alloc::vec![0u64; width as usize];
                for (&x, &pred) in labels.iter().zip(order) {
                    below[x as usize] =
                        atoms(pred).fold(0, |acc, i| acc | (1 << labels[i as usize]));
                }
                let gate = PosetGate::new(below).on(live);
                let cache = Cached::new(&gate);
                assert!(cache.batch_recognize());
                for asked in cache.stored.borrow().iter() {
                    for &(set, _) in asked {
                        let down = atoms(set).all(|y| gate.below[y as usize] & !set == 0);
                        assert!(set & !live == 0 && down);
                    }
                }
                let peel = run(&gate, PosetGate::peel_recognize);
                let batches = run(&gate, PosetGate::batch_recognize);
                assert!(peel.0 && batches.0);
                boxes += 1;
                most = [
                    most[0].max(peel.1),
                    most[1].max(batches.1),
                    most[2].max(cache.queries.get()),
                ];
            }
        }
        let posets: Vec<usize> = orders.iter().map(Vec::len).collect();
        rows.push((posets, boxes, most));
    }
    // The labelled posets `P(m)`, the boxes, and the most queries of peel,
    // batches and cached batches; the packet's `upper/h3_check.cpp` has the
    // last two.
    let posets = [1, 1, 3, 19, 219, 4231, 130_023];
    assert_eq!(
        rows,
        [
            (posets[..6].to_vec(), 5552, [30, 36, 21]),
            (posets.to_vec(), 159_126, [41, 49, 30])
        ]
    );
}

#[test]
fn two_next_letters_do_not_keep_a_no_gate_alive() {
    // T4, with `a = 0`, `b = 1` and cᵢ = i + 1: after these `2n − 1`
    // answers every consistent gate passes, though two full-support chains
    // with different first letters remain.
    for (width, consistent) in [(3u32, 9usize), (4, 900)] {
        // g(a, {b}) = g(b, {a}) = 1, g(c₁, {a}) = g(c₁, {b}) = 0, g(c₁, {a, b}) = 1.
        let mut transcript: BTreeSet<Answer> = BTreeSet::from([
            (0, 0b010, true),
            (1, 0b001, true),
            (2, 0b001, false),
            (2, 0b010, false),
            (2, 0b011, true),
        ]);
        // For i ≥ 2, cᵢ is enabled at {a, b, c₁, ..., cᵢ₋₁} and not at
        // {a, b, c₁, ..., cᵢ₋₂}.
        for x in 3..width {
            let _ = transcript.insert((x, (1 << x) - 1, true));
            let _ = transcript.insert((x, (1 << (x - 1)) - 1, false));
        }
        assert_eq!(transcript.len(), 2 * width as usize - 1);
        let families: Vec<Family> = all_gates(width)
            .into_iter()
            .map(|guards| Gate::new(width, guards))
            .filter(|gate| gate.gives(&transcript))
            .map(|gate| gate.family())
            .collect();
        assert_eq!(families.len(), consistent);
        assert!(families.iter().all(Family::inter_closed));
        let distinct: BTreeSet<Vec<u32>> = families
            .iter()
            .map(|family| family.members.iter().copied().collect())
            .collect();
        assert_eq!(distinct.len(), 4);
        // The full-support chains, as the words that add one letter at a
        // time; members are listed in increasing order, so a chain's are
        // nested in that order.
        let full = (1u32 << width) - 1;
        let chains: BTreeSet<Vec<u32>> = distinct
            .iter()
            .filter(|members| members.len() == width as usize + 1 && members.contains(&full))
            .filter(|members| members.windows(2).all(|p| p[0] & !p[1] == 0))
            .map(|members| {
                members
                    .windows(2)
                    .map(|p| (p[1] & !p[0]).trailing_zeros())
                    .collect()
            })
            .collect();
        let a_first: Vec<u32> = (0..width).collect();
        let mut b_first = a_first.clone();
        b_first.swap(0, 1);
        assert_eq!(chains, BTreeSet::from([a_first, b_first]));
    }
}

#[test]
fn exception_gates_are_closed_and_each_change_differs_at_one_query() {
    // Claims 1 to 3 on every map with `b + t` at most six, `t ≥ 2`: the
    // exception gate's family is the down-sets of its order, and each changed
    // gate of `(y, x)` is not closed and differs from it only at `x` and the
    // free letters but `y` with the exception of `y`, the table model having
    // no self queries.
    let (mut maps, mut changes) = (0, 0);
    for width in 3..=6u32 {
        for free in 1..=width - 2 {
            let all_free = (1u32 << free) - 1;
            for exception in exception_maps(free, width - free) {
                let tables = exception_tables(width, &exception, false);
                let (_, base) = &tables[0];
                let family = base.family();
                let order = ExceptionGate::new(width, exception.clone(), None).order();
                assert!(family.inter_closed() && family == order.ideals(width));
                for (changed, alt) in &tables[1..] {
                    let (y, x) = changed.expect("a changed gate");
                    let at = (all_free & !(1 << y)) | (1 << exception[y as usize]);
                    assert!(!alt.family().inter_closed());
                    for w in 0..width {
                        for s in (0..(1u32 << width)).filter(|&s| !has(s, w)) {
                            let differs = has(base.guards[w as usize], pack(s, w))
                                != has(alt.guards[w as usize], pack(s, w));
                            assert_eq!(differs, (w, s) == (x, at));
                        }
                    }
                }
                maps += 1;
                changes += tables.len() - 1;
            }
        }
    }
    // `Σ tᵇ` maps and `Σ b (t − 1) tᵇ` changed gates over the ten shapes.
    assert_eq!((maps, changes), (94, 430));
}

#[test]
fn exception_adversary_answers_as_its_final_gate_above_the_bound() {
    // Against every schedule, for `b` from 1 to 16 and `t` from 2 to 16 and
    // at every split of 64 letters, with θ from `thetas`: each schedule
    // accepts, each free letter keeps one candidate, every answer is the
    // exception gate's of the final map, and the count is at least
    // `exception_bound`. No schedule bets on a candidate that keeps a rival
    // (`contested` stays zero), so θ changes no answer: the bets are the
    // fixed-point tests of `recognize` and the cover zeros of VERIFY, asked
    // after the candidates are down to one; the sampled strategies below
    // exercise θ. Each free letter's candidates fall in word order, so every
    // exception is the last dependent letter. The counts, read off the
    // schedules by hand: `recognize` asks `n² + n + 2b (t − 1)`,
    // `cover_recognize` and `peel_recognize` `n (n + 3) / 2 + b (t − 1)`
    // each, and `batch_recognize` `3n − 1 + (t − 1)(2b + 1 + ⌈log₂ b⌉)`.
    let schedules: [fn(&ExceptionAdversary) -> bool; 4] = [
        ExceptionAdversary::recognize,
        ExceptionAdversary::cover_recognize,
        ExceptionAdversary::peel_recognize,
        ExceptionAdversary::batch_recognize,
    ];
    let counts = |free: u32, dependent: u32, theta: u32| {
        let width = free + dependent;
        schedules.map(|schedule| {
            let adversary = ExceptionAdversary::new(free, width, theta);
            let (pass, queries) = run(&adversary, schedule);
            let exception = adversary.exception().expect("one candidate each");
            assert!(exception.iter().all(|&v| v == width - 1));
            let gate = ExceptionGate::new(width, exception, None);
            let log = adversary.log.borrow();
            assert!(pass && log.len() as u64 == queries && adversary.contested.get() == 0);
            assert!(
                log.iter()
                    .all(|&(x, set, answer)| gate.oracle(x, set) == answer)
            );
            assert!(queries >= exception_bound(free, dependent, theta));
            queries
        })
    };
    let shapes = (1..=16u32).flat_map(|b| (2..=16u32).map(move |t| (b, t)));
    for (free, dependent) in shapes.chain((1..=62).map(|b| (b, 64 - b))) {
        for theta in thetas(dependent) {
            assert_eq!(
                counts(free, dependent, theta),
                exception_counts(free, dependent)
            );
        }
    }
    // At `b = t = 8, 16, 32`: the bound at θ = 0 and at θ = ⌊√t⌋, the counts
    // of `recognize`, `cover_recognize`, `peel_recognize` and
    // `batch_recognize`, and `n²/4`, `n²/2`. Each bound lies between `n²/4`
    // and `n²/2`; the best θ at 32 is 3, with 1,690.
    let rows = [8u32, 16, 32].map(|k| {
        let n = u64::from(2 * k);
        let bounds = [0, k.isqrt()].map(|theta| exception_bound(k, k, theta));
        (bounds, counts(k, k, 0), [n * n / 4, n * n / 2])
    });
    assert_eq!(
        rows,
        [
            ([84, 82], [384, 208, 208, 187], [64, 128]),
            ([360, 376], [1536, 800, 800, 650], [256, 512]),
            ([1488, 1683], [6144, 3136, 3136, 2361], [1024, 2048])
        ]
    );
    assert_eq!(exception_bound(32, 32, 3), 1690);
}

#[test]
fn exception_game_meets_the_bound_to_six_letters() {
    // The exact game over the exception gates and their changed gates alone,
    // decided by closure under intersection, against the best bound over θ.
    // Every θ from `0` to `b t` covers every value: from `t − 1` on the bound
    // rises with θ to `b (t − 1)`, the forced cover zeros, and stays there
    // from `b (t − 1) − 1`. The bound is attained on four of the seven shapes
    // here. The six-letter shapes `(2, 4)`, `(3, 3)` and `(4, 2)` give 10, 9
    // and 8 against 9, 9 and 6, in 82,496, 255,798 and 52,657 mixed states;
    // they are left out for time.
    let mut rows = Vec::new();
    for (free, dependent) in [(1u32, 2u32), (1, 3), (1, 4), (2, 2), (2, 3), (3, 2), (1, 5)] {
        let game = ExceptionGame::new(free, dependent, false);
        let depth = minimax(game.all(), game.yes, &game.answers, &mut BTreeMap::new());
        let best = (0..=free * dependent)
            .map(|theta| exception_bound(free, dependent, theta))
            .max()
            .expect("some θ");
        assert!(u64::from(depth) >= best);
        rows.push((free, dependent, game.gates.len(), depth, best));
    }
    // `(b, t)`, the gates, the game's value and the best bound.
    assert_eq!(
        rows,
        [
            (1, 2, 4, 2, 2),
            (1, 3, 9, 3, 3),
            (1, 4, 16, 5, 5),
            (2, 2, 12, 4, 3),
            (2, 3, 45, 6, 6),
            (3, 2, 32, 6, 5),
            (1, 5, 25, 7, 6)
        ]
    );
}

#[test]
fn exception_adversary_holds_against_sampled_strategies_on_the_family() {
    // The schedules leave θ idle, so these strategies drive
    // `ExceptionAdversary` instead: on every shape to six letters and every θ
    // from `0` to `b t`, 256 runs, each until the consistent gates share a
    // verdict. The first follows the optimal tree of the game above where it
    // is computed (to five letters and at `(1, 5)`); the others ask
    // pseudo-random queries that split the consistent gates. In every run a
    // gate stays consistent, the verdict is YES, each free letter keeps one
    // candidate, every answer is the final map's, and the count is at least
    // `exception_bound`.
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut rows = Vec::new();
    for width in 3..=6u32 {
        for free in 1..=width - 2 {
            let dependent = width - free;
            let game = ExceptionGame::new(free, dependent, false);
            let mut memo = BTreeMap::new();
            let (mut margin, mut contested) = (u64::MAX, 0);
            for theta in 0..=free * dependent {
                for trial in 0..256 {
                    let adversary = ExceptionAdversary::new(free, width, theta);
                    let consistent = if trial == 0 && (width <= 5 || free == 1) {
                        game.play(&adversary, |consistent, splitting| {
                            game.best(consistent, splitting, &mut memo)
                        })
                    } else {
                        game.play(&adversary, |_, splitting| {
                            let i = next() % splitting.len() as u64;
                            splitting[usize::try_from(i).expect("an index")]
                        })
                    };
                    assert_ne!(parts(consistent, game.yes)[0], [0; 2]);
                    let exception = adversary.exception().expect("one candidate each");
                    let reference = ExceptionGate::new(width, exception, None);
                    let log = adversary.log.borrow();
                    assert!(
                        log.iter()
                            .all(|&(x, set, answer)| reference.oracle(x, set) == answer)
                    );
                    let bound = exception_bound(free, dependent, theta);
                    let queries = adversary.queries.get();
                    assert!(queries >= bound);
                    margin = margin.min(queries - bound);
                    contested += adversary.contested.get();
                }
            }
            rows.push((free, dependent, margin, contested > 0));
        }
    }
    // `(b, t)`, the least count over the bound, and whether a bet met a
    // rival, which needs a third dependent letter.
    assert_eq!(
        rows,
        [
            (1, 2, 0, false),
            (1, 3, 0, true),
            (2, 2, 1, false),
            (1, 4, 0, true),
            (2, 3, 0, true),
            (3, 2, 1, false),
            (1, 5, 0, true),
            (2, 4, 2, true),
            (3, 3, 2, true),
            (4, 2, 2, false)
        ]
    );
}

#[test]
fn hybrid_gates_keep_the_exception_family_and_each_change_differs_at_one_query() {
    // On every map with `b + t` at most six, `t ≥ 2`, the table model having
    // no self queries: the hybrid gate's family is the exception gate's, the
    // down-sets of the order, and each changed hybrid gate's is the changed
    // exception gate's. Each changed hybrid gate of `(y, x)` is not closed
    // and differs from the hybrid gate only at `x` and the needle set of `y`
    // under its exception, the free letters but `y` with the exception of
    // `y`. The hybrid gate differs from the exception gate only at `x` and a
    // needle set of `y` under `u` where neither `x` nor `u` is the exception
    // of `y`, which needs `t ≥ 3`.
    let (mut maps, mut changes, mut added) = (0, 0, 0);
    for width in 3..=6u32 {
        for free in 1..=width - 2 {
            let all_free = (1u32 << free) - 1;
            let needle = |y: u32, u: u32| (all_free & !(1 << y)) | (1 << u);
            for exception in exception_maps(free, width - free) {
                let tables = exception_tables(width, &exception, true);
                let lower = exception_tables(width, &exception, false);
                let ((_, base), (_, reference)) = (&tables[0], &lower[0]);
                let family = base.family();
                let order = ExceptionGate::new(width, exception.clone(), None).order();
                assert!(family.inter_closed() && family == reference.family());
                assert_eq!(family, order.ideals(width));
                // A set without `w` that holds `u` has `u ≠ w`.
                let extra = |w: u32, s: u32| {
                    w >= free
                        && (0..free).any(|y| {
                            let f = exception[y as usize];
                            f != w && (free..width).any(|u| u != f && s == needle(y, u))
                        })
                };
                for w in 0..width {
                    for s in (0..(1u32 << width)).filter(|&s| !has(s, w)) {
                        let differs = has(base.guards[w as usize], pack(s, w))
                            != has(reference.guards[w as usize], pack(s, w));
                        assert_eq!(differs, extra(w, s));
                        added += usize::from(differs);
                    }
                }
                for ((changed, alt), (_, lower_alt)) in tables[1..].iter().zip(&lower[1..]) {
                    let (y, x) = changed.expect("a changed gate");
                    let at = needle(y, exception[y as usize]);
                    let alt_family = alt.family();
                    assert!(!alt_family.inter_closed() && alt_family == lower_alt.family());
                    for w in 0..width {
                        for s in (0..(1u32 << width)).filter(|&s| !has(s, w)) {
                            let differs = has(base.guards[w as usize], pack(s, w))
                                != has(alt.guards[w as usize], pack(s, w));
                            assert_eq!(differs, (w, s) == (x, at));
                        }
                    }
                }
                maps += 1;
                changes += tables.len() - 1;
            }
        }
    }
    // `Σ tᵇ` maps, `Σ b (t − 1) tᵇ` changed gates and `Σ b (t − 1)(t − 2) tᵇ`
    // queries where the hybrid gate adds to the exception gate.
    assert_eq!((maps, changes, added), (94, 430, 480));
}

#[test]
fn hybrid_adversary_answers_as_its_final_gate_above_twice_the_covers() {
    // Against every schedule, for `b` from 1 to 16 and `t` from 2 to 16 and
    // at every split of 64 letters: each schedule accepts, each free letter
    // keeps one candidate, no query holds its own letter, every answer is the
    // hybrid gate's of the final map, and the count is at least
    // `hybrid_bound`. The counts are those of `ExceptionAdversary`, and every
    // exception is again the last dependent letter.
    let schedules: [fn(&HybridAdversary) -> bool; 4] = [
        HybridAdversary::recognize,
        HybridAdversary::cover_recognize,
        HybridAdversary::peel_recognize,
        HybridAdversary::batch_recognize,
    ];
    let counts = |free: u32, dependent: u32| {
        let width = free + dependent;
        schedules.map(|schedule| {
            let adversary = HybridAdversary::new(free, width);
            let (pass, queries) = run(&adversary, schedule);
            let exception = adversary.exception().expect("one candidate each");
            assert!(exception.iter().all(|&v| v == width - 1));
            let gate = ExceptionGate {
                hybrid: true,
                ..ExceptionGate::new(width, exception, None)
            };
            let log = adversary.log.borrow();
            assert!(pass && log.len() as u64 == queries);
            assert!(
                log.iter()
                    .all(|&(x, set, answer)| !has(set, x) && gate.oracle(x, set) == answer)
            );
            assert!(queries >= hybrid_bound(free, dependent));
            queries
        })
    };
    let shapes = (1..=16u32).flat_map(|b| (2..=16u32).map(move |t| (b, t)));
    for (free, dependent) in shapes.chain((1..=62).map(|b| (b, 64 - b))) {
        assert_eq!(counts(free, dependent), exception_counts(free, dependent));
    }
    // At `b = t = 8, 16, 32`: the counts of `recognize`, `cover_recognize`,
    // `peel_recognize` and `batch_recognize`, then the bound `2b (t − 1)`,
    // `n²/4` and `n²/2`. The bound lies between `n²/4` and `n²/2`, at 32 above
    // the exception bound's 1,690, and the batches ask 75, 170 and 377 more.
    let rows = [8u32, 16, 32].map(|k| {
        let n = u64::from(2 * k);
        (counts(k, k), [hybrid_bound(k, k), n * n / 4, n * n / 2])
    });
    assert_eq!(
        rows,
        [
            ([384, 208, 208, 187], [112, 64, 128]),
            ([1536, 800, 800, 650], [480, 256, 512]),
            ([6144, 3136, 3136, 2361], [1984, 1024, 2048])
        ]
    );
}

#[test]
fn hybrid_game_value_is_twice_the_covers() {
    // The exact game over the hybrid gates and their changed gates alone,
    // decided by closure under intersection, has value `hybrid_bound` on the
    // seven shapes of the exception game, which has 2, 3, 4, 5, 6, 6 and 7 on
    // them in this order; at `t = 2` the two games are one. The six-letter
    // shapes `(4, 2)`, `(2, 4)` and `(3, 3)` give 8, 12 and 12, the bound, in
    // 52,657, 392,934 and 1,067,988 mixed states; they are left out for time.
    let mut rows = Vec::new();
    for (free, dependent) in [(1u32, 2u32), (1, 3), (2, 2), (1, 4), (3, 2), (2, 3), (1, 5)] {
        let game = ExceptionGame::new(free, dependent, true);
        let depth = minimax(game.all(), game.yes, &game.answers, &mut BTreeMap::new());
        assert_eq!(u64::from(depth), hybrid_bound(free, dependent));
        rows.push((free, dependent, game.gates.len(), depth));
    }
    // `(b, t)`, the gates and the game's value.
    assert_eq!(
        rows,
        [
            (1, 2, 4, 2),
            (1, 3, 9, 4),
            (2, 2, 12, 4),
            (1, 4, 16, 6),
            (3, 2, 32, 6),
            (2, 3, 45, 8),
            (1, 5, 25, 8)
        ]
    );
}

#[test]
fn hybrid_adversary_holds_against_sampled_strategies_on_the_family() {
    // As for `ExceptionAdversary`, with no θ: on every shape to six letters,
    // 256 runs of `HybridAdversary` on the hybrid game, each until the
    // consistent gates share a verdict. The first follows the optimal tree of
    // that game where it is computed (to five letters and at `(1, 5)`); the
    // others ask pseudo-random queries that split the consistent gates. In
    // every run a gate stays consistent, the verdict is YES, each free letter
    // keeps one candidate, every answer is the hybrid gate's of the final
    // map, and the count is at least `hybrid_bound`. The optimal tree meets
    // the bound, and so does some run on every shape.
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut rows = Vec::new();
    for width in 3..=6u32 {
        for free in 1..=width - 2 {
            let dependent = width - free;
            let game = ExceptionGame::new(free, dependent, true);
            let bound = hybrid_bound(free, dependent);
            let mut memo = BTreeMap::new();
            let (mut margin, mut widest) = (u64::MAX, 0);
            for trial in 0..256 {
                let adversary = HybridAdversary::new(free, width);
                let optimal = trial == 0 && (width <= 5 || free == 1);
                let consistent = if optimal {
                    game.play(&adversary, |consistent, splitting| {
                        game.best(consistent, splitting, &mut memo)
                    })
                } else {
                    game.play(&adversary, |_, splitting| {
                        let i = next() % splitting.len() as u64;
                        splitting[usize::try_from(i).expect("an index")]
                    })
                };
                assert_ne!(parts(consistent, game.yes)[0], [0; 2]);
                let exception = adversary.exception().expect("one candidate each");
                let reference = ExceptionGate {
                    hybrid: true,
                    ..ExceptionGate::new(width, exception, None)
                };
                let log = adversary.log.borrow();
                assert!(
                    log.iter()
                        .all(|&(x, set, answer)| reference.oracle(x, set) == answer)
                );
                let queries = adversary.queries.get();
                assert!(queries >= bound && (!optimal || queries == bound));
                margin = margin.min(queries - bound);
                widest = widest.max(queries - bound);
            }
            rows.push((free, dependent, margin, widest));
        }
    }
    // `(b, t)`, then the least and the greatest count over the bound.
    assert_eq!(
        rows,
        [
            (1, 2, 0, 1),
            (1, 3, 0, 2),
            (2, 2, 0, 3),
            (1, 4, 0, 3),
            (2, 3, 0, 6),
            (3, 2, 0, 5),
            (1, 5, 0, 4),
            (2, 4, 0, 8),
            (3, 3, 0, 11),
            (4, 2, 0, 7)
        ]
    );
}

#[test]
fn grouped_spoilers_cost_the_batches_three_quarters() {
    // the closed forms, with `S` the batches' savings over PEEL for
    // `3 | k`, as at every case here, and `F` their failed checkpoints. PEEL
    // asks each earlier non-predecessor and each cover, so `peel_recognize`
    // asks `2m + C(m, 2) − comp + 2c`, and `batch_recognize` `S − F` fewer.
    // The counts measure `S − F` only; `S` and `F` are the closed forms.
    let mut rows = Vec::new();
    for (g, k) in [(2, 3), (3, 3), (2, 6), (4, 3), (2, 9), (3, 6), (2, 12)] {
        let gate = spoiler_family(g, k);
        let letters: Vec<u32> = (0..gate.width).collect();
        // Full support, and one sweep pass executes the word in order.
        assert_eq!(gate.sweeps(&letters), letters);
        assert!(runs(&gate).iter().all(|&(pass, _)| pass));
        let counts = accepted_counts(&gate);
        // Every query the cache lets through is at a down-set of the order.
        let down = |set: u64| atoms(set).all(|y| gate.below[y as usize] & !set == 0);
        for schedule in [Cached::peel_recognize, Cached::batch_recognize] {
            let cache = Cached::new(&gate);
            assert!(schedule(&cache));
            let stored = cache.stored.borrow();
            assert!(stored.iter().flatten().all(|&(set, _)| down(set)));
        }
        let order = gate.order();
        let covers = order.covers(&letters).len() as u64;
        let comparable: u64 = letters
            .iter()
            .map(|&x| u64::from(order.pred(x).count_ones()))
            .sum();
        let log = |i: u32| u64::from(ceil_log2(i));
        let top = log(g * k + 3);
        let failed =
            u64::from(g * k) * (4 + top) + (1..g).map(|i| 2 * (1 + log(i * k))).sum::<u64>();
        let (m, g, k) = (u64::from(gate.width), u64::from(g), u64::from(k));
        assert_eq!(m, 2 * g * (k + 4));
        assert_eq!(covers, g * g * k * k + g * g * k + 5 * g * k);
        let pairs = g * g * k * k + 5 * g * g * k + 4 * g * k + 6 * g * g - 6 * g;
        assert_eq!(comparable, pairs);
        let savings = g * k * k + 8 * g * g * k + 22 * g * g + 6 - 4 * g * k - 16 * g;
        let peel = 2 * m + m * (m - 1) / 2 + 2 * covers - comparable;
        let batches = peel + failed - savings;
        let square = (3 * g * g - g) * k * k + (5 * g * g + 13 * g) * k;
        assert_eq!(batches, square + 4 * g * g + 34 * g - 6 + failed);
        assert_eq!([counts[0], counts[1]], [peel, batches]);
        // The cache spares `m + k + 2` batch queries, and four more at
        // `(2, 3)`, the only case here with `gk + 2` a power of two.
        let spared = m + k + 2 + if (g * k + 2).is_power_of_two() { 4 } else { 0 };
        assert_eq!(counts[3] + spared, batches);
        // The three classes of unimplied queries.
        assert!(counts[3] + g * k * (1 + top) >= (3 * g * g - 2 * g) * k * k);
        rows.push((g, k, m, covers, comparable, savings, failed, counts));
    }
    // `(g, k)`, `m`, `c`, comp, `S`, `F`, then peel, batches, cached peel and
    // cached batches, as in the intake's table.
    assert_eq!(
        rows,
        [
            (2, 3, 28, 78, 132, 152, 54, [458, 360, 421, 323]),
            (3, 3, 42, 153, 288, 363, 86, [963, 686, 912, 639]),
            (2, 6, 40, 228, 324, 278, 104, [992, 818, 934, 770]),
            (4, 3, 56, 252, 504, 666, 120, [1652, 1106, 1587, 1045]),
            (2, 9, 52, 450, 588, 440, 172, [1742, 1474, 1663, 1411]),
            (3, 6, 60, 468, 702, 624, 180, [2124, 1680, 2046, 1612]),
            (2, 12, 64, 744, 924, 638, 226, [2708, 2296, 2608, 2218])
        ]
    );
    // At `g = 2` the batches over `m²` rise: 360, 818, 1,474 and 2,296 queries
    // are 0.459, 0.511, 0.545 and 0.561 m², against `m²/2` = 392, 800, 1,352
    // and 2,048 and `3m²/4` = 588, 1,200, 2,028 and 3,072.
    let ratios = [0, 2, 4, 6].map(|i| (rows[i].7[1], rows[i].2 * rows[i].2));
    assert!(ratios.windows(2).all(|p| p[0].0 * p[1].1 < p[1].0 * p[0].1));
    assert_eq!(ratios[3], (2296, 64 * 64));
    assert!(2 * ratios[3].0 > ratios[3].1);
}

/// The letters on a longest chain inside `within` of the closed order
/// `below`, along `word`, a linear extension.
fn longest(below: &[u64], word: &[u32], within: u64) -> u64 {
    let mut ends = alloc::vec![0u64; below.len()];
    for &y in word.iter().filter(|&&y| has(within, y)) {
        let deepest = atoms(below[y as usize] & within)
            .map(|z| ends[z as usize])
            .max();
        ends[y as usize] = 1 + deepest.unwrap_or(0);
    }
    ends.into_iter().max().unwrap_or(0)
}

/// the counts at a pair of an order and a linear extension: the letters
/// `m`, the covers `c`, the incomparable pairs `Q`, `P` and `B` of the
/// doubling search, the slack `Γ` of A4, and the verdicts of `theorem_d`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Pair {
    letters: u64,
    covers: u64,
    incomparable: u64,
    positive: u64,
    split: u64,
    slack: u64,
    dense: [bool; 2],
}

impl Pair {
    /// The search excess `E = P + B`: the search queries less the covers.
    const fn excess(&self) -> u64 {
        self.positive + self.split
    }

    /// `c − N = c + E − Q` (A2), `E − Γ` (A4) and `E − Q`, the final debt.
    fn objectives(&self) -> [i64; 3] {
        let signed = |a: u64, b: u64| {
            i64::try_from(a).expect("a small count") - i64::try_from(b).expect("a small count")
        };
        let e = self.excess();
        [
            signed(self.covers + e, self.incomparable),
            signed(e, self.slack),
            signed(e, self.incomparable),
        ]
    }
}

/// Theorem D (`R:152-156`) at a pair with `m ≥ 1` letters, `c`
/// covers, `Q` incomparable pairs and excess `E`. Asserts `E ≤ 2Q` and, at
/// every `t` from 1 to `m + 1`, `E ≤ L_t`, where the bound is `8Δ + 16m +
/// 2A_t log₂ y + 2m (t − 1)` with `Δ = m²/4 − c`, `A_t = m + mΔ/t`, `y = 1 +
/// Q/A_t`, and `L_t` puts `k + y/2^k − 1` for `log₂ y`, `k = ⌊log₂ y⌋`. As
/// `log₂ (1 + u) ≥ u` on `[0, 1]`, `L_t` is at most the bound: a pass proves
/// the real inequality at the pair, and a failure would not refute it. In
/// integers, with `δ = 4Δ`, `D = m (4t + δ) = 4t A_t` and `N = D + 4tQ = yD`,
/// `k` is the greatest with `2^k D ≤ N`, and `2t 2^k L_t` is the sum of `2t
/// 2^k (2δ + 16m + 2m (t − 1))`, `2^k D k` and `N − 2^k D`. Returns whether
/// the bound is proved to say nothing beyond `E ≤ 2Q`, `L_t ≥ 2Q` at every
/// `t`, and whether it is proved to say more, below `2Q` at some `t` with `k +
/// 1 > log₂ y` in place of `log₂ y`.
fn theorem_d(m: u64, covers: u64, pairs: u64, excess: u64) -> [bool; 2] {
    assert!(excess <= 2 * pairs);
    let delta = u128::from(m * m - 4 * covers);
    let (m, pairs, excess) = (u128::from(m), u128::from(pairs), u128::from(excess));
    let (mut vacuous, mut content) = (true, false);
    for t in 1..=m + 1 {
        let den = m * (4 * t + delta);
        let num = den + 4 * t * pairs;
        let mut k = 0;
        while den << (k + 1) <= num {
            k += 1;
        }
        let scale = (2 * t) << k;
        let base = scale * (2 * delta + 16 * m + 2 * m * (t - 1));
        let lower = base + (den << k) * k + num - (den << k);
        assert!(scale * excess <= lower);
        vacuous &= lower >= scale * 2 * pairs;
        content |= base + (den << k) * (k + 1) <= scale * 2 * pairs;
    }
    [vacuous, content]
}

/// The letter checks of `dense_pair` on the search along `word`, with what it
/// left and its tallies; returns `Σ e_x` and `Σ h_x`.
fn dense_letters(order: &Order, word: &[u32], left: &[u64], tallies: &[Tally<u64>]) -> [u64; 2] {
    let covers = order.covers(word);
    let (mut prefix, mut sums) = (0u64, [0; 2]);
    for &x in word {
        let (pred, tally) = (order.pred(x), &tallies[x as usize]);
        // The earlier non-predecessors, `q_x` of them.
        let rest = prefix & !pred;
        let lower = covers
            .iter()
            .filter(|&&(_, z)| z == x)
            .fold(0u64, |acc, &(y, _)| acc | (1 << y));
        let held = tally
            .holds
            .iter()
            .fold(0u64, |acc, h| acc | (1 << h.letter));
        assert_eq!((left[x as usize], held), (pred, lower));
        assert!(tally.split <= tally.positive && tally.positive <= u64::from(rest.count_ones()));
        let apart = |y: u32| rest & !order.below[y as usize] & !order.up(y);
        let exposure: u64 = atoms(lower).map(|y| u64::from(apart(y).count_ones())).sum();
        let chain = longest(&order.below, word, rest);
        assert!(tally.short <= chain);
        let mut charged = 0;
        for hold in &tally.holds {
            assert!(hold.failed <= 1 << hold.run && hold.split <= hold.run);
            let remaining = hold.left & !pred;
            assert_eq!(remaining & !apart(hold.letter), 0);
            charged += u64::from(remaining.count_ones());
        }
        assert!(charged <= exposure);
        sums = [sums[0] + exposure, sums[1] + chain];
        prefix |= 1 << x;
    }
    sums
}

/// Runs `doubling_search` on the conjunctive gate of the closed order `below`
/// along `word`, a linear extension, and checks the integer lemmas of Theorem
/// D's proof (`R:195-289`). For each letter: what is left is its predecessors,
/// the held letters are its covers, `B_x ≤ P_x ≤ q_x` (K7), the short
/// positives are at most `h_x` (Lemma P), a phase with `j` positives fails at
/// most `2^j` letters and splits at most `j` times (`B ≤ P`), and each held
/// letter is incomparable with every earlier non-predecessor left at its hold,
/// those left summing to at most `e_x` (Lemma E1, which gives `t d_x(t) ≤ e_x`
/// for every `t`). For the order: `Σ e_x ≤ mc − Σ d(v)²`, `m (mc − Σ d(v)²) ≤
/// 4cΔ` and `4c ≤ m²` (Lemma E2), `4c ≤ (m − H)² + 8 (m − H) + 4H − 4` and `Σ
/// h_x ≤ mH ≤ 4Δ + 8m` (Lemma H), `Σ ht + 2c ≤ m (m + 3)/2 − 2` (K5), and that
/// the search asks `c + P + B`. Then `theorem_d`.
fn dense_pair(below: &[u64], word: &[u32]) -> Pair {
    let width = u32::try_from(below.len()).expect("at most 64 letters");
    let mut asked = 0;
    let (left, tallies) = doubling_search(width, word, |x, set: u64| {
        asked += 1;
        below[x as usize] & !set == 0
    });
    let carrier = word.iter().fold(0, |acc, &x| acc | (1 << x));
    let order = Order {
        carrier,
        below: below.to_vec(),
    };
    let [exposure, chains] = dense_letters(&order, word, &left, &tallies);
    let covers = order.covers(word);
    let (m, c) = (word.len() as u64, covers.len() as u64);
    let delta = m * m - 4 * c;
    let degree = |v: u32| covers.iter().filter(|&&(y, x)| v == y || v == x).count() as u64;
    let apart = m * c - word.iter().map(|&v| degree(v).pow(2)).sum::<u64>();
    assert!(exposure <= apart && m * apart <= c * delta);
    let tallest = longest(below, word, carrier);
    let off = m - tallest;
    assert!(4 * c + 4 <= off * off + 8 * off + 4 * tallest);
    assert!(chains <= m * tallest && m * tallest <= delta + 8 * m);
    let positive = tallies.iter().map(|t| t.positive).sum();
    let split = tallies.iter().map(|t| t.split).sum();
    assert_eq!(asked, c + positive + split);
    let heights: u64 = word
        .iter()
        .map(|&x| longest(below, word, below[x as usize]))
        .sum();
    let comparable: u64 = word
        .iter()
        .map(|&x| u64::from(below[x as usize].count_ones()))
        .sum();
    let incomparable = m * (m - 1) / 2 - comparable;
    Pair {
        letters: m,
        covers: c,
        incomparable,
        positive,
        split,
        slack: m * (m + 3) / 2 - 2 - heights - 2 * c,
        dense: theorem_d(m, c, incomparable, positive + split),
    }
}

/// The pairs, then per objective of `Pair::objectives` its maximum with the
/// pairs that attain it, and the first 32 of them as predecessor masks.
type Extremes = (u32, [(i64, u32); 3], [Vec<Vec<u64>>; 3]);

/// The `Extremes` of every pair with `m` letters, by `natural_orders`.
fn extremes(m: u32) -> Extremes {
    let word: Vec<u32> = (0..m).collect();
    let (mut pairs, mut most) = (0, [(i64::MIN, 0); 3]);
    let mut examples: [Vec<Vec<u64>>; 3] = Default::default();
    natural_orders(&mut Vec::new(), m, &mut |below| {
        let pair = dense_pair(below, &word);
        // At most 16 letters `16m > m (m − 1) ≥ 2Q`: the bound adds nothing.
        assert_eq!(pair.dense, [true, false]);
        pairs += 1;
        for ((best, list), value) in most.iter_mut().zip(&mut examples).zip(pair.objectives()) {
            if value > best.0 {
                *best = (value, 0);
                list.clear();
            }
            if value == best.0 {
                best.1 += 1;
                if list.len() < 32 {
                    list.push(below.to_vec());
                }
            }
        }
    });
    (pairs, most, examples)
}

#[test]
fn doubling_recognizer_matches_closure_at_certified_sets_on_every_small_gate() {
    // On every gate, NO gates included, each query leaves out its letter and
    // is at a set reachable for the least gate of the earlier positive
    // answers, and `Certifier` asks the gate each query it counts.
    let mut worst = Vec::new();
    for width in 1..=4 {
        let mut most = 0;
        for guards in all_gates(width) {
            let gate = Gate::new(width, guards);
            let closed = gate.family().inter_closed();
            let certifier = Certifier::new(&gate);
            let (pass, queries) = run(&certifier, Certifier::doubling_recognize);
            assert_eq!((pass, certifier.stray.get()), (closed, 0));
            assert_eq!(gate.queries.get(), queries);
            most = most.max(queries);
        }
        worst.push(most);
    }
    // As `peel_recognize`.
    assert_eq!(worst, [2, 7, 13, 21]);
}

#[test]
fn doubling_rows_match_the_prompt_and_the_report() {
    // The prompt's worked example (`Q:105-126`): `a < c`, `b < c`, `b < d`,
    // `e` isolated, scanned in order. The search asks 10 queries, with P = 6
    // and B = 1, and the recognizer 23, as PEEL.
    let gate = poset_of(5, |y, x| matches!((y, x), (0 | 1, 2) | (1, 3)));
    assert_eq!(run(&gate, PosetGate::doubling_recognize), (true, 23));
    let word = [0, 1, 2, 3, 4];
    gate.queries.set(0);
    assert_eq!(gate.doubling(&word).below, gate.below);
    assert_eq!(gate.queries.get(), 10);
    let pair = dense_pair(&gate.below, &word);
    let counts = (pair.covers, pair.incomparable, pair.positive, pair.split);
    assert_eq!(counts, (3, 7, 6, 1));
    // `R:466-476`: the antichain 0, 1, 2 and the letter 3 above one of them.
    // Splitting to the latest half gives E = 5 when it is 0 and 6 when it is
    // 1; the oldest half would give 6 and 5.
    let half = |y: u32| dense_pair(&poset_of(4, |a, b| (a, b) == (y, 3)).below, &word[..4]);
    assert_eq!([half(0).excess(), half(1).excess()], [5, 6]);
}

#[test]
fn doubling_reproduces_the_grouped_rows() {
    // One sweep pass executes each word, so the recognizer asks `2m + 2c + E`.
    // the helpers-first words at `q = 2`, `g = k = s` (prompt N3): E = 88,
    // 247 and 517, and 200, 589 and 1,365 queries, at `s = 2, 3, 4`.
    let row = |gate: PosetGate| {
        let letters: Vec<u32> = (0..gate.width).collect();
        assert_eq!(gate.sweeps(&letters), letters);
        let pair = dense_pair(&gate.below, &letters);
        let (pass, total) = run(&gate, PosetGate::doubling_recognize);
        assert!(pass && total == 2 * pair.letters + 2 * pair.covers + pair.excess());
        (pair, total)
    };
    let front = [2, 3, 4].map(|s| {
        let (pair, total) = row(grouped(s, s, 2, true));
        (pair.letters, pair.covers, pair.excess(), total)
    });
    let expected = [(20, 36, 88, 200), (36, 135, 247, 589), (56, 368, 517, 1365)];
    assert_eq!(front, expected);
    // the seven shapes, `q = 3` in blocks: the intake's E and totals,
    // against the batches' 360 to 2,296 and peel's 458 to 2,708.
    let shapes = [(2, 3), (3, 3), (2, 6), (4, 3), (2, 9), (3, 6), (2, 12)].map(|(g, k)| {
        let (pair, total) = row(spoiler_family(g, k));
        (pair.excess(), total)
    });
    assert_eq!(
        shapes[..4],
        [(127, 339), (233, 623), (243, 779), (362, 978)]
    );
    assert_eq!(shapes[4..], [(369, 1373), (458, 1514), (495, 2111)]);
    // The report's rows `(2, 4, q)` at `q = 0, 4, 8` (`R:452-454`): `m`, `c`, P,
    // B and the total.
    let rows = [0, 4, 8].map(|q| {
        let (pair, total) = row(grouped(2, 4, q, false));
        (pair.letters, pair.covers, pair.positive, pair.split, total)
    });
    let expected = [
        (20, 72, 61, 23, 268),
        (36, 136, 146, 39, 529),
        (52, 200, 238, 39, 781),
    ];
    assert_eq!(rows, expected);
}

#[test]
fn doubling_meets_theorem_d_and_its_lemmas_on_every_pair_to_seven_letters() {
    // `dense_pair` on every naturally labelled order with the word of its
    // labels, so on every pair of an order and a linear extension to seven
    // letters up to relabelling. Asserted, exactly: what each search leaves
    // and holds, its count `c + P + B`, the integer lemmas E1, E2, H, K5 and
    // K7, the short positives of Lemma P and `B ≤ P` by phase, `E ≤ 2Q`, and
    // at every `t` from 1 to `m + 1` the lower bound `L_t` of `theorem_d`,
    // which proves the real inequality of Theorem D there. At these sizes `L_t
    // ≥ 2Q`, so Theorem D adds nothing to `E ≤ 2Q`; the lemmas carry the
    // content. Not asserted: the cut of Lemma P and the concavity steps, which
    // need the logarithm, any `t > m + 1`, and any larger pair.
    let rows = (1..=7).map(|m| {
        let (pairs, most, _) = extremes(m);
        (pairs, most)
    });
    // The pairs, then the maxima of `c − N`, `E − Γ` and `E − Q` with the pairs
    // that attain them: the report's table (`R:492-503`) and the intake's
    // `E − Q` maxima.
    let expected = [
        (1, [(0, 1), (0, 1), (0, 1)]),
        (2, [(1, 1), (0, 1), (0, 2)]),
        (7, [(2, 3), (0, 2), (0, 7)]),
        (40, [(5, 1), (1, 2), (1, 8)]),
        (357, [(8, 1), (3, 2), (2, 20)]),
        (4824, [(11, 3), (5, 3), (3, 60)]),
        (96_428, [(15, 2), (8, 1), (5, 20)]),
    ];
    assert!(rows.eq(expected));
}

#[test]
#[ignore = "70 to 90 seconds in the test profile"]
fn doubling_maxima_on_every_pair_of_eight_letters() {
    // As above on the 2,800,472 pairs of eight letters (`R:502-540`), in 70 to
    // 90 seconds in the test profile here: the maxima 19 of `c − N` and 11 of
    // `E − Γ`, each with every pair that attains it as the report lists them,
    // and 7 of `E − Q`, the intake's, at its maximizer and three more.
    let (pairs, most, examples) = extremes(8);
    assert_eq!((pairs, most), (2_800_472, [(19, 15), (11, 4), (7, 4)]));
    let unweighted: [[u64; 8]; 15] = [
        [0, 0, 0, 0, 15, 11, 11, 11],
        [0, 0, 0, 0, 15, 11, 11, 15],
        [0, 0, 0, 0, 15, 11, 15, 11],
        [0, 0, 0, 0, 15, 11, 15, 15],
        [0, 0, 0, 0, 15, 15, 11, 11],
        [0, 0, 0, 0, 15, 15, 11, 15],
        [0, 0, 0, 0, 15, 15, 15, 11],
        [0, 0, 0, 0, 15, 15, 15, 15],
        [0, 0, 3, 3, 3, 3, 31, 47],
        [0, 0, 3, 3, 3, 3, 31, 63],
        [0, 0, 3, 3, 3, 3, 47, 47],
        [0, 0, 3, 3, 3, 3, 47, 63],
        [0, 0, 3, 3, 3, 3, 63, 47],
        [0, 0, 3, 3, 3, 3, 63, 63],
        [0, 0, 3, 3, 3, 31, 31, 31],
    ];
    let weighted: [[u64; 8]; 4] = [
        [0, 1, 1, 1, 1, 31, 23, 23],
        [0, 1, 1, 1, 1, 31, 23, 31],
        [0, 1, 1, 1, 1, 31, 31, 23],
        [0, 1, 1, 1, 1, 31, 31, 31],
    ];
    let debt: [[u64; 8]; 4] = [
        [0, 0, 0, 2, 4, 10, 22, 46],
        [0, 0, 0, 2, 4, 10, 22, 47],
        [0, 0, 0, 2, 4, 10, 23, 46],
        [0, 0, 0, 2, 4, 10, 23, 47],
    ];
    assert!(examples[0].iter().eq(&unweighted));
    assert!(examples[1].iter().eq(&weighted));
    assert!(examples[2].iter().eq(&debt));
}

#[test]
fn doubling_meets_theorem_d_on_the_grouped_grid() {
    // the grid (`R:443-447`) within 64 letters: `g = 2, 3, 4`, `k = 1, 2,
    // 3, 4, 8` and `q` the distinct values of 0, 1, 2, 3, `k` and `2k`, each in
    // blocks, helpers first, latest ready letter first and pseudo-random
    // ready letters. On each pair `dense_pair` asserts the lemmas and Theorem D
    // as above, the covers and comparable pairs are the prompt's, and the bound
    // is proved at least `2Q` at every `t`, as the intake found wherever `Δ >
    // 0` to 1,344 letters, so here too it adds nothing to `E ≤ 2Q`.
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut rows = Vec::new();
    for g in 2..=4u32 {
        for k in [1, 2, 3, 4, 8u32] {
            for q in BTreeSet::from([0, 1, 2, 3, k, 2 * k]) {
                if 2 * g * (k + q + 1) > 64 {
                    continue;
                }
                let blocks = grouped(g, k, q, false);
                let letters: Vec<u32> = (0..blocks.width).collect();
                let latest = ready_word(&blocks.below, |ready| ready[ready.len() - 1]);
                let random = ready_word(&blocks.below, |ready| {
                    let index = next() % ready.len() as u64;
                    ready[usize::try_from(index).expect("an index")]
                });
                let front = grouped(g, k, q, true);
                let pairs = [
                    dense_pair(&blocks.below, &letters),
                    dense_pair(&front.below, &letters),
                    dense_pair(&blocks.below, &latest),
                    dense_pair(&blocks.below, &random),
                ];
                let [covers, comparable] = grouped_counts(g, k, q);
                let width = u64::from(blocks.width);
                for pair in pairs {
                    let incomparable = width * (width - 1) / 2 - comparable;
                    assert_eq!((pair.covers, pair.incomparable), (covers, incomparable));
                    assert_eq!(pair.dense, [true, false]);
                }
                rows.push((g, k, q, pairs.map(|pair| pair.objectives()[2])));
            }
        }
    }
    // 62 shapes. `E ≤ Q` on every pair, and `E = Q` only at `(2, 1, 0)` in
    // blocks, which is also its helpers-first word.
    assert_eq!(rows.len(), 62);
    let level: Vec<_> = rows
        .iter()
        .filter(|r| r.3.iter().any(|&d| d >= 0))
        .collect();
    assert_eq!(level, [&(2, 1, 0, [0, 0, -2, -4])]);
}

#[test]
fn doubling_excess_depends_on_the_word() {
    // The grouped order at `(g, k, q) = (2, 1, 0)` (`R:400-420`): `m = 8`, `c =
    // 6`, comp = 8, `Q = 20`. Over its 1,512 linear extensions E runs from 15 to
    // 23 with the report's histogram, so no function of `g`, `k`, `q` alone is
    // the exact count. The letters are Bs0, Bc0, Bs1, Bc1, Ts0, Tc0, Ts1, Tc1.
    let gate = grouped(2, 1, 0, false);
    let mut histogram = BTreeMap::new();
    linear_extensions(&gate.below, &mut Vec::new(), &mut |word| {
        let pair = dense_pair(&gate.below, word);
        assert_eq!((pair.covers, pair.incomparable), (6, 20));
        *histogram.entry(pair.excess()).or_insert(0) += 1;
    });
    let counts = [84, 252, 404, 364, 252, 90, 44, 16, 6];
    assert_eq!(histogram, (15..).zip(counts).collect());
    // The witnesses Bc0, Bs0, Bs1, Bc1, Tc0, Ts1, Ts0, Tc1 with P = 13, B = 2,
    // and Bs0, Bc0, Ts0, Bc1, Tc0, Bs1, Ts1, Tc1 with P = 17, B = 6.
    let witness = |word: [u32; 8]| {
        let pair = dense_pair(&gate.below, &word);
        (pair.positive, pair.split)
    };
    assert_eq!(witness([1, 0, 2, 3, 5, 6, 4, 7]), (13, 2));
    assert_eq!(witness([0, 1, 4, 3, 5, 2, 6, 7]), (17, 6));
}

#[test]
fn staircase_excess_exceeds_q_by_three_m_less_26() {
    // The intake's staircase S(4, 6, 9) with the word of its labels, on `Wide`
    // sets. The search of a letter reads only the letters before it (the size
    // cap never binds, as the open letters come before the letter), so one
    // run on 320 letters gives `E − Q` on every prefix, the staircase on fewer
    // letters: `3m − 26` at every `m` from 10 to 320, so `E − Q ≤ m` (`R:779`)
    // is false and the final debt grows linearly at least.
    let (m, word) = (320, (0..320).collect::<Vec<u32>>());
    let below = staircase(m);
    let mut asked = 0u64;
    let (left, tallies) = doubling_search(m, &word, |x, set: Wide| {
        asked += 1;
        below[x as usize].minus(set) == Wide::default()
    });
    assert_eq!(left, below);
    let (mut covers, mut debt, mut debts) = (0, 0, Vec::new());
    for (x, &pred) in (0..).zip(&below) {
        let earlier = (0..x).filter(|&z| pred.has(z));
        let deeper = earlier.fold(Wide::default(), |acc, z| acc.or(below[z as usize]));
        let tally = &tallies[x as usize];
        let lower = u64::from(pred.minus(deeper).count());
        assert_eq!(tally.holds.len() as u64, lower);
        covers += lower;
        // `E_x − q_x`.
        debt += i64::try_from(tally.positive + tally.split).expect("small");
        debt -= i64::from(x - pred.count());
        debts.push(debt);
    }
    assert_eq!(
        asked,
        covers + tallies.iter().map(|t| t.positive + t.split).sum::<u64>()
    );
    let formula: Vec<i64> = (10..=320).map(|m| 3 * m - 26).collect();
    assert_eq!(debts[9..], formula);
    assert_eq!(debts[..9], [0, 0, 0, -1, -2, -2, -2, 0, 2]);
    // Direct runs on `PosetGate` at 32, 48 and 64 letters, one sweep pass
    // each: the recognizer asks `2m + 2c + E` with `E = Q + 3m − 26`.
    for m in [32u32, 48, 64] {
        let gate = PosetGate::new(staircase(m).iter().map(|w| w[0]).collect());
        let letters: Vec<u32> = (0..m).collect();
        let pair = dense_pair(&gate.below, &letters);
        let [_, _, debt] = pair.objectives();
        assert_eq!(debt, 3 * i64::from(m) - 26);
        let (pass, total) = run(&gate, PosetGate::doubling_recognize);
        assert!(pass && total == 2 * pair.letters + 2 * pair.covers + pair.excess());
    }
}

#[test]
fn complete_layers_follow_the_exact_formula() {
    // `R:711-733`: on the ordinal sum of antichains of sizes `n_1`, ..., `n_l`
    // in layer order, E = F(n_1) + Σ (F(n_i) + G(n_i, ⌊log₂ n_(i−1)⌋)) with
    // F(n) = n ⌈log₂ n⌉ − 2^⌈log₂ n⌉ + 1 and G(n, h) = nu − 2^u + 1, u = min(h,
    // ⌈log₂ n⌉), on every tuple of one to four layers of one to eight letters.
    let f = |n: u32| n * ceil_log2(n) + 1 - (1 << ceil_log2(n));
    let g = |n: u32, h: u32| {
        let u = h.min(ceil_log2(n));
        n * u + 1 - (1 << u)
    };
    let layered_pair = |layers: &[u32]| {
        let below = layered(layers);
        let word: Vec<u32> = (0..).take(below.len()).collect();
        dense_pair(&below, &word)
    };
    let mut tuples = 0;
    for l in 1..=4 {
        for code in 0..8u32.pow(l) {
            let layers: Vec<u32> = (0..l).map(|i| 1 + code / 8u32.pow(i) % 8).collect();
            let later = layers.windows(2).map(|p| f(p[1]) + g(p[1], p[0].ilog2()));
            assert_eq!(
                layered_pair(&layers).excess(),
                u64::from(f(layers[0]) + later.sum::<u32>())
            );
            tuples += 1;
        }
    }
    assert_eq!(tuples, 4680);
    // With `l` layers of four, E − Q = m − 5.
    for l in 1..=16 {
        let [_, _, debt] = layered_pair(&alloc::vec![4; l]).objectives();
        assert_eq!(debt, 4 * i64::try_from(l).expect("small") - 5);
    }
    // Two layers of 32 have Δ = 0, and there the bound is proved below 2Q.
    let pair = layered_pair(&[32, 32]);
    assert_eq!(
        (pair.excess(), 2 * pair.incomparable, pair.dense),
        (387, 1984, [false, true])
    );
}
