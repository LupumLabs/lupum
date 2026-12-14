//! Commitment-atom audit (S821 intake).
//!
//! The report settles how realizability must be stated over
//! evidence that carries opaque commitments. Minerva's shipped
//! commitment roles (`CandidateContentCommitment`, `CandidateReference`)
//! are compared for equality at the epoch doors and never decoded; the
//! recorded-profile suite pins the discord refusal. The model side is
//! `proofs/MinervaOrder/MinervaOrder/CommitmentRealizability.lean`, which
//! owns the theorems at arbitrary size: the possession-gated
//! compilation, binding or an explicit artifact, lifting under
//! resolution, invariance outside the retained bytes, reveal
//! monotonicity, neutrality on commitment-free evidence, and the
//! three finite carriers. This suite is the bounded audit those
//! theorems license, over an exhaustively explored split machine with
//! tagged reports:
//!
//! * the injective carrier refutes unrestricted extraction: every
//!   extended fiber state forces the author's opener at the reporter,
//!   the compiled base fiber omits it, and the hash has no collision;
//! * the compiled evidence is one list under the two injective hashes
//!   while their forced cuts differ;
//! * on every carrier, each fiber endpoint dominates the compiled
//!   delivery-report row or carries the artifact, and the colliding
//!   carrier's omitting endpoint carries it;
//! * sampled evidence compiles identically under hashes and decoders
//!   that agree on the known preimages, and a later reveal dominates
//!   atom by atom;
//! * possession normalization returns a collision exactly when two
//!   distinct held preimages share a value;
//! * commitment-free evidence compiles to itself;
//! * the shipped commitment roles are equality carriers.
//!
//! Corroboration at carrier size, never proof authority.

extern crate alloc;

use crate::metis::{CandidateContentCommitment, CandidateReference, EpochAddress};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use proptest::prelude::*;

/// A cut over the three-station carrier.
type Cut = [u8; 3];

const ZERO: Cut = [0; 3];
const OBS: usize = 0;
const AUTHOR: usize = 1;
const REPORTER: usize = 2;

/// The pointwise join.
fn cjoin(left: Cut, right: Cut) -> Cut {
    [
        left[0].max(right[0]),
        left[1].max(right[1]),
        left[2].max(right[2]),
    ]
}

/// Whether `left` is pointwise at most `right`.
fn at_most(left: Cut, right: Cut) -> bool {
    left.iter().zip(right).all(|(l, r)| *l <= r)
}

/// The one-event cut of a station's opener.
fn one(station: usize) -> Cut {
    let mut cut = ZERO;
    cut[station] = 1;
    cut
}

/// An opaque hash as a table over the preimage domain.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Hash(Vec<u8>);

impl Hash {
    fn of(&self, preimage: u8) -> u8 {
        self.0[usize::from(preimage)]
    }

    /// The first pair of distinct preimages under one value.
    fn collision(&self) -> Option<(u8, u8)> {
        (0..self.0.len()).find_map(|first| {
            (first + 1..self.0.len())
                .find(|second| self.0[first] == self.0[*second])
                .map(|second| (as_preimage(first), as_preimage(second)))
        })
    }
}

/// A kind's decoder as a table over the preimage domain.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Decoder(Vec<Option<Cut>>);

impl Decoder {
    fn hidden_cut(&self, preimage: u8) -> Cut {
        self.0[usize::from(preimage)].unwrap_or(ZERO)
    }
}

fn as_preimage(index: usize) -> u8 {
    u8::try_from(index).expect("small preimage domain")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Plane {
    Receipt,
    Delivery,
}

/// A commitment tag: the public claim and the committed payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Tag {
    claim: Cut,
    payload: u8,
}

/// A base atom of the observer's history.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    Minted,
    Received {
        author: usize,
        vector: Cut,
    },
    Applied {
        author: usize,
        vector: Cut,
    },
    Report {
        source: usize,
        plane: Plane,
        threshold: Cut,
    },
    Sent {
        target: usize,
        plane: Plane,
        threshold: Cut,
    },
}

/// An atom of the extended language.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum XAtom {
    Settled(Atom),
    Commit {
        source: usize,
        plane: Plane,
        value: u8,
        claim: Cut,
    },
    CommitSent {
        target: usize,
        plane: Plane,
        claim: Cut,
        payload: u8,
    },
}

/// The observer's exact evidence.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Evidence {
    atoms: Vec<XAtom>,
    held: Vec<u8>,
}

/// The first held preimage under a value.
fn resolve(hash: &Hash, held: &[u8], value: u8) -> Option<u8> {
    held.iter().copied().find(|x| hash.of(*x) == value)
}

/// Consistency of the retained preimages, or the first colliding pair.
fn normalize(hash: &Hash, held: &[u8]) -> Result<(), (u8, u8)> {
    for (index, x) in held.iter().enumerate() {
        if let Some(y) = held[index + 1..]
            .iter()
            .find(|y| hash.of(**y) == hash.of(*x) && **y != *x)
        {
            return Err((*y, *x));
        }
    }
    Ok(())
}

/// Binary binding of two preimages under one value.
fn bind(hash: &Hash, x: u8, y: u8) -> Result<(), (u8, u8)> {
    assert_eq!(hash.of(x), hash.of(y), "binding needs one value");
    if x == y { Ok(()) } else { Err((x, y)) }
}

/// The possession-gated dispatcher.
fn compile_atom(hash: &Hash, decoder: &Decoder, held: &[u8], atom: XAtom) -> Atom {
    match atom {
        XAtom::Settled(base) => base,
        XAtom::Commit {
            source,
            plane,
            value,
            claim,
        } => {
            let content = resolve(hash, held, value).map_or(ZERO, |x| decoder.hidden_cut(x));
            Atom::Report {
                source,
                plane,
                threshold: cjoin(claim, content),
            }
        }
        XAtom::CommitSent {
            target,
            plane,
            claim,
            payload,
        } => Atom::Sent {
            target,
            plane,
            threshold: cjoin(claim, decoder.hidden_cut(payload)),
        },
    }
}

fn compile(hash: &Hash, decoder: &Decoder, evidence: &Evidence) -> Vec<Atom> {
    evidence
        .atoms
        .iter()
        .map(|atom| compile_atom(hash, decoder, &evidence.held, *atom))
        .collect()
}

/// The preimages the compilation may read.
fn known(evidence: &Evidence) -> Vec<u8> {
    let mut out = evidence.held.clone();
    out.extend(evidence.atoms.iter().filter_map(|atom| match atom {
        XAtom::CommitSent { payload, .. } => Some(*payload),
        _ => None,
    }));
    out
}

/// Threshold domination between base atoms of one shape.
fn dominates(left: Atom, right: Atom) -> bool {
    match (left, right) {
        (
            Atom::Report {
                source,
                plane,
                threshold,
            },
            Atom::Report {
                source: source2,
                plane: plane2,
                threshold: threshold2,
            },
        )
        | (
            Atom::Sent {
                target: source,
                plane,
                threshold,
            },
            Atom::Sent {
                target: source2,
                plane: plane2,
                threshold: threshold2,
            },
        ) => source == source2 && plane == plane2 && at_most(threshold, threshold2),
        _ => left == right,
    }
}

/// The delivery-plane report row of one peer.
fn report_row(atoms: &[Atom], peer: usize) -> Cut {
    atoms.iter().fold(ZERO, |acc, atom| match atom {
        Atom::Report {
            source,
            plane: Plane::Delivery,
            threshold,
        } if *source == peer => cjoin(acc, *threshold),
        _ => acc,
    })
}

/// One split-machine action, with an optional commitment tag on the
/// report actions.
#[derive(Clone, Copy, Debug)]
enum Act {
    Mint(usize),
    Receive(usize, usize),
    Deliver(usize, usize),
    Send(usize, usize, Plane, Cut, Option<Tag>),
    Recv(usize, usize, Plane, Cut, Option<Tag>),
}

/// The split-machine state with openers only, the observer's extended
/// history, and the artifact met so far.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Config {
    minted: [bool; 3],
    dep: [Cut; 3],
    observed: [Cut; 3],
    delivered: [Cut; 3],
    held: [[bool; 3]; 3],
    mail: BTreeSet<(usize, usize, Plane, Cut, Option<Tag>)>,
    evidence: Vec<XAtom>,
    artifact: Option<(u8, u8)>,
}

impl Config {
    fn start() -> Self {
        Self {
            minted: [false; 3],
            dep: [ZERO; 3],
            observed: [ZERO; 3],
            delivered: [ZERO; 3],
            held: [[false; 3]; 3],
            mail: BTreeSet::new(),
            evidence: Vec::new(),
            artifact: None,
        }
    }

    fn plane_cut(&self, plane: Plane, station: usize) -> Cut {
        match plane {
            Plane::Receipt => self.observed[station],
            Plane::Delivery => self.delivered[station],
        }
    }

    fn mint_know(&self, author: usize) -> Cut {
        let mut cut = self.observed[author];
        cut[author] += 1;
        cut
    }

    fn enabled(&self, decoder: &Decoder, act: Act) -> bool {
        let tag_ok = |threshold: Cut, tag: Option<Tag>| {
            tag.is_none_or(|t| threshold == cjoin(t.claim, decoder.hidden_cut(t.payload)))
        };
        match act {
            Act::Mint(author) => !self.minted[author],
            Act::Receive(_, author) => self.minted[author],
            Act::Deliver(station, author) => {
                self.held[station][author]
                    && self.delivered[station][author] == 0
                    && (0..3)
                        .filter(|b| *b != author)
                        .all(|b| self.dep[author][b] <= self.delivered[station][b])
            }
            Act::Send(station, _, plane, threshold, tag) => {
                tag_ok(threshold, tag) && at_most(threshold, self.plane_cut(plane, station))
            }
            Act::Recv(station, source, plane, threshold, tag) => {
                tag_ok(threshold, tag)
                    && self
                        .mail
                        .contains(&(source, station, plane, threshold, tag))
            }
        }
    }

    fn apply(&self, hash: &Hash, held: &[u8], act: Act) -> Self {
        let mut next = self.clone();
        match act {
            Act::Mint(author) => {
                let know = self.mint_know(author);
                next.minted[author] = true;
                next.dep[author] = know;
                next.observed[author] = know;
                if author == OBS {
                    next.evidence.push(XAtom::Settled(Atom::Minted));
                }
            }
            Act::Receive(station, author) => {
                next.observed[station] = cjoin(self.observed[station], self.dep[author]);
                next.held[station][author] = true;
                if station == OBS {
                    next.evidence.push(XAtom::Settled(Atom::Received {
                        author,
                        vector: self.dep[author],
                    }));
                }
            }
            Act::Deliver(station, author) => {
                next.delivered[station] = cjoin(self.delivered[station], self.dep[author]);
                if station == OBS {
                    next.evidence.push(XAtom::Settled(Atom::Applied {
                        author,
                        vector: self.dep[author],
                    }));
                }
            }
            Act::Send(station, target, plane, threshold, tag) => {
                let _ = next.mail.insert((station, target, plane, threshold, tag));
                if station == OBS {
                    next.evidence.push(tag.map_or(
                        XAtom::Settled(Atom::Sent {
                            target,
                            plane,
                            threshold,
                        }),
                        |t| XAtom::CommitSent {
                            target,
                            plane,
                            claim: t.claim,
                            payload: t.payload,
                        },
                    ));
                }
            }
            Act::Recv(station, source, plane, threshold, tag) => {
                if station == OBS {
                    next.evidence.push(tag.map_or(
                        XAtom::Settled(Atom::Report {
                            source,
                            plane,
                            threshold,
                        }),
                        |t| XAtom::Commit {
                            source,
                            plane,
                            value: hash.of(t.payload),
                            claim: t.claim,
                        },
                    ));
                    if let Some(t) = tag
                        && let Some(x) = resolve(hash, held, hash.of(t.payload))
                        && next.artifact.is_none()
                        && x != t.payload
                    {
                        next.artifact = Some((x, t.payload));
                    }
                }
            }
        }
        next
    }
}

/// The carrier alphabet: the author and observer openers, the reporter
/// receiving and applying the author's opener, and delivery-plane
/// reports from the reporter to the observer at both thresholds,
/// untagged or committing to either content with an empty claim.
fn alphabet(tags: bool) -> Vec<Act> {
    let mut acts = alloc::vec![
        Act::Mint(AUTHOR),
        Act::Mint(OBS),
        Act::Receive(REPORTER, AUTHOR),
        Act::Receive(OBS, AUTHOR),
        Act::Deliver(REPORTER, AUTHOR),
    ];
    let mut tag_choices = alloc::vec![None];
    if tags {
        tag_choices.push(Some(Tag {
            claim: ZERO,
            payload: 0,
        }));
        tag_choices.push(Some(Tag {
            claim: ZERO,
            payload: 1,
        }));
    }
    for threshold in [ZERO, one(AUTHOR)] {
        for tag in &tag_choices {
            acts.push(Act::Send(REPORTER, OBS, Plane::Delivery, threshold, *tag));
            acts.push(Act::Recv(OBS, REPORTER, Plane::Delivery, threshold, *tag));
        }
    }
    acts
}

/// Every state reachable under the alphabet with at most `bound`
/// observer atoms: finite, so exhaustive.
fn explore(
    hash: &Hash,
    decoder: &Decoder,
    held: &[u8],
    tags: bool,
    bound: usize,
) -> BTreeSet<Config> {
    let acts = alphabet(tags);
    let mut seen = BTreeSet::new();
    let mut work = alloc::vec![Config::start()];
    while let Some(state) = work.pop() {
        if !seen.insert(state.clone()) {
            continue;
        }
        if state.evidence.len() >= bound {
            continue;
        }
        work.extend(
            acts.iter()
                .filter(|act| state.enabled(decoder, **act))
                .map(|act| state.apply(hash, held, *act)),
        );
    }
    seen
}

/// The fiber of an evidence history in an explored state set.
fn fiber<'a>(states: &'a BTreeSet<Config>, atoms: &'a [XAtom]) -> impl Iterator<Item = &'a Config> {
    states.iter().filter(move |state| state.evidence == atoms)
}

/// `citing` decodes to the author's opener; `blank` decodes to nothing.
fn decoder() -> Decoder {
    Decoder(alloc::vec![Some(one(AUTHOR)), None])
}

fn hash_a() -> Hash {
    Hash(alloc::vec![0, 1])
}

fn hash_b() -> Hash {
    Hash(alloc::vec![1, 0])
}

fn hash_c() -> Hash {
    Hash(alloc::vec![0, 0])
}

/// One delivery-plane commitment from the reporter under value `0`
/// with an empty public claim.
fn commit_atom() -> XAtom {
    XAtom::Commit {
        source: REPORTER,
        plane: Plane::Delivery,
        value: 0,
        claim: ZERO,
    }
}

/// The carrier's evidence with the given retained preimages.
fn evidence(held: &[u8]) -> Evidence {
    Evidence {
        atoms: alloc::vec![commit_atom()],
        held: held.to_vec(),
    }
}

/// The base-fiber view of a compiled history: settled atoms only.
fn settled(atoms: &[Atom]) -> Vec<XAtom> {
    atoms.iter().map(|atom| XAtom::Settled(*atom)).collect()
}

/// The injective carrier: every extended fiber state forces the
/// author's opener at the reporter, the compiled base fiber holds a
/// state omitting it, and the hash has no collision
/// (`unrestricted_extraction_fails`, `plainRun_no_lift`).
#[test]
fn test_the_injective_carrier_refutes_unrestricted_extraction() {
    let (hash, decoder) = (hash_a(), decoder());
    let opaque = evidence(&[]);
    let extended = explore(&hash, &decoder, &opaque.held, true, 2);
    let forced: Vec<_> = fiber(&extended, &opaque.atoms).collect();
    assert!(!forced.is_empty(), "the extended fiber is inhabited");
    assert!(
        forced
            .iter()
            .all(|state| state.delivered[REPORTER][AUTHOR] >= 1),
        "every extended fiber state applied the opener at the reporter"
    );

    let compiled = compile(&hash, &decoder, &opaque);
    assert_eq!(
        compiled,
        alloc::vec![Atom::Report {
            source: REPORTER,
            plane: Plane::Delivery,
            threshold: ZERO
        }],
        "the unresolved commitment compiles to its public claim"
    );
    let base = explore(&hash, &decoder, &[], false, 2);
    assert!(
        fiber(&base, &settled(&compiled)).any(|state| state.delivered[REPORTER][AUTHOR] == 0),
        "the compiled base fiber omits the opener at the reporter"
    );
    assert_eq!(
        hash.collision(),
        None,
        "the injective hash has no collision"
    );
}

/// The compiled evidence is one list under the two injective hashes,
/// and the forced cut at the reporter differs
/// (`compile_hashA_eq_hashB`, `forced_cut_not_evidence_function`).
#[test]
fn test_the_compiled_row_is_a_function_of_the_evidence() {
    let decoder = decoder();
    let opaque = evidence(&[]);
    assert_eq!(known(&opaque), Vec::<u8>::new(), "nothing is known");
    assert_eq!(
        compile(&hash_a(), &decoder, &opaque),
        compile(&hash_b(), &decoder, &opaque),
        "the compiled row reads no hash outside the known preimages"
    );
    let under_b = explore(&hash_b(), &decoder, &[], true, 2);
    assert!(
        fiber(&under_b, &opaque.atoms).any(|state| state.delivered[REPORTER][AUTHOR] == 0),
        "under the swapped hash an extended fiber state omits the opener"
    );
}

/// On every carrier each fiber endpoint dominates the compiled
/// delivery-report row or carries the artifact; the colliding carrier's
/// omitting endpoint carries it (`floorOrArtifact`, `blankRun_artifact`).
#[test]
fn test_every_endpoint_dominates_the_compiled_row_or_carries_the_artifact() {
    let decoder = decoder();
    for (hash, held) in [(hash_a(), &[][..]), (hash_b(), &[]), (hash_c(), &[0])] {
        let exact = evidence(held);
        let row = report_row(&compile(&hash, &decoder, &exact), REPORTER);
        let states = explore(&hash, &decoder, held, true, 2);
        for state in fiber(&states, &exact.atoms) {
            assert!(
                at_most(row, state.delivered[REPORTER]) || state.artifact.is_some(),
                "the compiled row is sound or the artifact is carried"
            );
        }
    }

    let resolved = evidence(&[0]);
    let states = explore(&hash_c(), &decoder, &resolved.held, true, 2);
    let row = report_row(&compile(&hash_c(), &decoder, &resolved), REPORTER);
    assert_eq!(row, one(AUTHOR), "the resolved row covers the opener");
    let omitting: Vec<_> = fiber(&states, &resolved.atoms)
        .filter(|state| state.delivered[REPORTER][AUTHOR] == 0)
        .collect();
    assert!(
        !omitting.is_empty(),
        "a same-evidence state omits the opener"
    );
    assert!(
        omitting.iter().all(|state| state.artifact == Some((0, 1))),
        "every omitting state carries the retained-versus-actual collision"
    );
    assert_eq!(
        hash_c().collision(),
        Some((0, 1)),
        "the colliding hash exhibits the pair"
    );
    assert_eq!(
        bind(&hash_c(), 0, 1),
        Err((0, 1)),
        "binding the pair returns it"
    );
}

/// Commitment-free evidence compiles to itself (`compile_settled`).
#[test]
fn test_settled_evidence_compiles_to_itself() {
    let base = alloc::vec![
        Atom::Minted,
        Atom::Received {
            author: AUTHOR,
            vector: one(AUTHOR)
        },
        Atom::Report {
            source: REPORTER,
            plane: Plane::Delivery,
            threshold: one(AUTHOR)
        },
    ];
    let exact = Evidence {
        atoms: settled(&base),
        held: Vec::new(),
    };
    assert_eq!(compile(&hash_c(), &decoder(), &exact), base);
}

/// The shipped commitment roles are equality carriers: bytes in, bytes
/// out, equal exactly when the bytes are equal, and a reference binds
/// an address to one commitment. The recorded-profile suite pins the
/// discord refusal at the door.
#[test]
fn test_the_shipped_commitment_is_an_equality_carrier() {
    let left = CandidateContentCommitment::new([7; 32]);
    let right = CandidateContentCommitment::new([8; 32]);
    assert_eq!(left.as_bytes(), &[7; 32]);
    assert_eq!(left.into_bytes(), [7; 32]);
    assert_eq!(left, CandidateContentCommitment::new([7; 32]));
    assert_ne!(left, right);
    let address = EpochAddress::try_from_parts(1, (2, 9)).expect("the address is valid");
    let reference = CandidateReference::new(address, left);
    assert_eq!(reference.address(), address);
    assert_eq!(reference.content(), left);
    assert_ne!(reference, CandidateReference::new(address, right));
}

fn arb_cut() -> impl Strategy<Value = Cut> {
    prop::array::uniform3(0u8..=2)
}

fn arb_hash() -> impl Strategy<Value = Hash> {
    prop::collection::vec(0u8..=2, 4).prop_map(Hash)
}

fn arb_decoder() -> impl Strategy<Value = Decoder> {
    prop::collection::vec(prop::option::of(arb_cut()), 4).prop_map(Decoder)
}

fn arb_atom() -> impl Strategy<Value = XAtom> {
    let plane = prop_oneof![Just(Plane::Receipt), Just(Plane::Delivery)];
    prop_oneof![
        arb_cut().prop_map(|threshold| XAtom::Settled(Atom::Report {
            source: REPORTER,
            plane: Plane::Delivery,
            threshold,
        })),
        (0usize..3, plane.clone(), 0u8..4, arb_cut()).prop_map(|(source, plane, value, claim)| {
            XAtom::Commit {
                source,
                plane,
                value,
                claim,
            }
        }),
        (0usize..3, plane, arb_cut(), 0u8..4).prop_map(|(target, plane, claim, payload)| {
            XAtom::CommitSent {
                target,
                plane,
                claim,
                payload,
            }
        }),
    ]
}

fn arb_evidence() -> impl Strategy<Value = Evidence> {
    (
        prop::collection::vec(arb_atom(), 0..4),
        prop::collection::vec(0u8..4, 0..4),
    )
        .prop_map(|(atoms, held)| Evidence { atoms, held })
}

proptest! {
    /// Two hashes and decoders that agree on the known preimages compile
    /// the evidence identically (`compile_congr`).
    #[test]
    fn prop_compile_reads_only_the_known_preimages(
        exact in arb_evidence(),
        hash in arb_hash(),
        other in arb_hash(),
        decoder in arb_decoder(),
        other_decoder in arb_decoder(),
    ) {
        let known = known(&exact);
        let mut patched_hash = other;
        let mut patched_decoder = other_decoder;
        for x in &known {
            patched_hash.0[usize::from(*x)] = hash.of(*x);
            patched_decoder.0[usize::from(*x)] = decoder.0[usize::from(*x)];
        }
        prop_assert_eq!(
            compile(&hash, &decoder, &exact),
            compile(&patched_hash, &patched_decoder, &exact),
            "the compilation reads nothing outside the known preimages"
        );
    }

    /// A later reveal dominates the earlier compilation atom by atom
    /// (`compile_reveal`).
    #[test]
    fn prop_a_reveal_dominates(
        exact in arb_evidence(),
        more in prop::collection::vec(0u8..4, 0..3),
        hash in arb_hash(),
        decoder in arb_decoder(),
    ) {
        let mut revealed = exact.clone();
        revealed.held.extend(more);
        let before = compile(&hash, &decoder, &exact);
        let after = compile(&hash, &decoder, &revealed);
        prop_assert_eq!(before.len(), after.len());
        prop_assert!(
            before.iter().zip(&after).all(|(b, a)| dominates(*b, *a)),
            "every compiled threshold can only rise"
        );
    }

    /// Normalization returns a collision exactly when two distinct held
    /// preimages share a value, and the pair it returns is one
    /// (`normalize`).
    #[test]
    fn prop_normalization_finds_exactly_the_shared_values(
        held in prop::collection::vec(0u8..4, 0..5),
        hash in arb_hash(),
    ) {
        let shared = held.iter().any(|x| {
            held.iter().any(|y| x != y && hash.of(*x) == hash.of(*y))
        });
        match normalize(&hash, &held) {
            Ok(()) => prop_assert!(!shared, "consistency means no shared value"),
            Err((x, y)) => {
                prop_assert!(shared);
                prop_assert_ne!(x, y);
                prop_assert_eq!(hash.of(x), hash.of(y));
                prop_assert!(held.contains(&x) && held.contains(&y));
            }
        }
    }
}
