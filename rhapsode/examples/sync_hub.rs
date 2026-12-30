//! Multi-peer in-memory sync hub demonstrating `peek()` multiplexing across
//! `Text`, `ObservedMap`, and `ObservedSet`, dropped and reordered frame
//! recovery via `Premature` -> `claim()` -> `changes_since()`, and
//! `WriterBehind` handling for a fault-injected stale writer.
//!
//! Host responsibilities: `rhapsode` does not authenticate peers or allocate
//! station IDs. In this in-process walkthrough, both peers are trusted; a real
//! host must authenticate every incoming frame, verify peer authorization, and
//! enforce exclusive station ownership per object across restarts.

use std::collections::VecDeque;
use std::error::Error;

use rhapsode::collections::{
    CollectionError, CollectionLimits, Frame, FrameLimits, MapChange, MapClaim, Read, SetChange,
    SetClaim,
};
use rhapsode::text::{Change, Claim, DocumentId, TextError, TextLimits};
use rhapsode::{Family, Kind, ObservedMap, ObservedSet, Scope, Text, Writer, peek};

const DOC_ID: DocumentId = DocumentId(100);
const MAP_SCOPE: Scope = Scope {
    object: 200,
    domain: 7,
    generation: 0,
};
const SET_SCOPE: Scope = Scope {
    object: 300,
    domain: 7,
    generation: 0,
};

struct Peer {
    name: &'static str,
    text: Text,
    text_writable: bool,
    metadata: ObservedMap<Vec<u8>, Vec<u8>>,
    map_writable: bool,
    tags: ObservedSet<Vec<u8>>,
    set_writable: bool,
    frame_limits: FrameLimits,
    premature_count: usize,
    writer_behind_count: usize,
}

impl Peer {
    fn new(name: &'static str, station: u32) -> Self {
        let collection_limits = CollectionLimits::default();
        Self {
            name,
            text: Text::new(
                DOC_ID,
                Writer::assume_exclusive(station),
                TextLimits::default(),
            ),
            text_writable: true,
            metadata: ObservedMap::new(
                MAP_SCOPE,
                Writer::assume_exclusive(station),
                collection_limits,
            ),
            map_writable: true,
            tags: ObservedSet::new(
                SET_SCOPE,
                Writer::assume_exclusive(station),
                collection_limits,
            ),
            set_writable: true,
            frame_limits: FrameLimits::default(),
            premature_count: 0,
            writer_behind_count: 0,
        }
    }

    /// Applies a local text insertion only while this station is still writable.
    fn try_insert_text(
        &mut self,
        offset: usize,
        text: &str,
    ) -> Result<Option<Vec<u8>>, Box<dyn Error>> {
        if !self.text_writable {
            return Ok(None);
        }
        Ok(Some(self.text.insert(offset, text)?.to_bytes()?))
    }

    /// Routes one authenticated `RHAP` frame using `peek()` (family first, then
    /// scope) and returns any follow-up frames (claims or `changes_since` replies).
    /// A real host must authenticate the sender before calling `deliver()`.
    fn deliver(&mut self, frame: &[u8]) -> Result<Vec<Vec<u8>>, Box<dyn Error>> {
        let header = peek(frame)?;
        let mut replies = Vec::new();
        match header.family {
            Family::Text => {
                // `Text` carries only `DocumentId` in `header.scope.object`;
                // always match `header.family` before inspecting `header.scope`.
                if DocumentId(header.scope.object) != self.text.document() {
                    return Ok(replies);
                }
                match header.kind {
                    Kind::Change | Kind::Snapshot => {
                        let change = Change::from_bytes(frame, self.text.limits())?;
                        match self.text.receive(&change) {
                            Ok(_) => {}
                            Err(TextError::Premature { .. }) => {
                                // A dependent edit arrived before its prerequisite.
                                // Request missing history via a claim instead of buffering.
                                self.premature_count += 1;
                                replies.push(self.text.claim().to_bytes()?);
                            }
                            Err(TextError::WriterBehind { .. }) => {
                                // An authentic peer knows newer local writes from our
                                // station: stop editing until recovered from authoritative state.
                                self.writer_behind_count += 1;
                                self.text_writable = false;
                            }
                            Err(err) => return Err(err.into()),
                        }
                    }
                    Kind::Claim => {
                        let claim = Claim::from_bytes(frame, self.text.limits())?;
                        match self.text.changes_since(&claim) {
                            Ok(answer) if !answer.is_empty() => {
                                replies.push(answer.to_bytes()?);
                            }
                            Ok(_) => {}
                            Err(TextError::WriterBehind { .. }) => {
                                self.writer_behind_count += 1;
                                self.text_writable = false;
                            }
                            Err(err) => return Err(err.into()),
                        }
                    }
                    _ => {}
                }
            }
            Family::Map => {
                if header.scope != self.metadata.scope() {
                    return Ok(replies);
                }
                match header.kind {
                    Kind::Change | Kind::Snapshot => {
                        let change = MapChange::from_bytes(frame, self.frame_limits)?;
                        match self.metadata.receive(&change) {
                            Ok(_) => {}
                            Err(CollectionError::WriterBehind { .. }) => {
                                self.writer_behind_count += 1;
                                self.map_writable = false;
                            }
                            Err(err) => return Err(err.into()),
                        }
                    }
                    Kind::Claim => {
                        let claim = MapClaim::from_bytes(frame, self.frame_limits)?;
                        match self.metadata.changes_since(&claim) {
                            Ok(answer) if !answer.is_empty() => {
                                replies.push(answer.to_bytes(self.frame_limits)?);
                            }
                            Ok(_) => {}
                            Err(CollectionError::WriterBehind { .. }) => {
                                self.writer_behind_count += 1;
                                self.map_writable = false;
                            }
                            Err(err) => return Err(err.into()),
                        }
                    }
                    _ => {}
                }
            }
            Family::Set => {
                if header.scope != self.tags.scope() {
                    return Ok(replies);
                }
                match header.kind {
                    Kind::Change | Kind::Snapshot => {
                        let change = SetChange::from_bytes(frame, self.frame_limits)?;
                        match self.tags.receive(&change) {
                            Ok(_) => {}
                            Err(CollectionError::WriterBehind { .. }) => {
                                self.writer_behind_count += 1;
                                self.set_writable = false;
                            }
                            Err(err) => return Err(err.into()),
                        }
                    }
                    Kind::Claim => {
                        let claim = SetClaim::from_bytes(frame, self.frame_limits)?;
                        match self.tags.changes_since(&claim) {
                            Ok(answer) if !answer.is_empty() => {
                                replies.push(answer.to_bytes(self.frame_limits)?);
                            }
                            Ok(_) => {}
                            Err(CollectionError::WriterBehind { .. }) => {
                                self.writer_behind_count += 1;
                                self.set_writable = false;
                            }
                            Err(err) => return Err(err.into()),
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        Ok(replies)
    }

    fn all_claims(&self) -> Result<Vec<Vec<u8>>, Box<dyn Error>> {
        Ok(vec![
            self.text.claim().to_bytes()?,
            self.metadata.claim().to_bytes(self.frame_limits)?,
            self.tags.claim().to_bytes(self.frame_limits)?,
        ])
    }
}

/// Drains queued frames between two peers with a strict round cap.
fn drain_hub(
    peers: &mut [Peer; 2],
    queue: &mut VecDeque<(usize, Vec<u8>)>,
) -> Result<usize, Box<dyn Error>> {
    const MAX_DELIVERIES: usize = 64;
    let mut delivered = 0;
    while let Some((target, frame)) = queue.pop_front() {
        assert!(
            delivered < MAX_DELIVERIES,
            "sync loop exceeded delivery bound"
        );
        delivered += 1;
        let sender = 1 - target;
        let replies = peers[target].deliver(&frame)?;
        for reply in replies {
            queue.push_back((sender, reply));
        }
    }
    Ok(delivered)
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut peers = [Peer::new("ada", 1), Peer::new("bea", 2)];
    let mut queue: VecDeque<(usize, Vec<u8>)> = VecDeque::new();

    // 1. Both peers make concurrent edits across Text, ObservedMap, and ObservedSet.
    let ada_text_1 = peers[0].text.insert(0, "hello ")?.to_bytes()?;
    let stale_ada_snapshot = peers[0].text.snapshot().clone();
    // Second edit depends on `ada_text_1` (anchored after "hello ").
    let ada_text_2 = peers[0].text.insert(6, "world")?.to_bytes()?;

    let ada_map_1 = peers[0]
        .metadata
        .put(b"status".to_vec(), b"draft".to_vec())?
        .change()
        .to_bytes(peers[0].frame_limits)?;
    let ada_map_2 = peers[0]
        .metadata
        .put(b"status".to_vec(), b"review".to_vec())?
        .change()
        .to_bytes(peers[0].frame_limits)?;

    let ada_set_add = peers[0]
        .tags
        .insert(b"urgent".to_vec())?
        .change()
        .to_bytes(peers[0].frame_limits)?;
    let ada_set_remove = peers[0]
        .tags
        .remove(b"urgent".as_slice())?
        .change()
        .to_bytes(peers[0].frame_limits)?;

    let bea_text_1 = peers[1].text.insert(0, "note: ")?.to_bytes()?;
    let bea_map_1 = peers[1]
        .metadata
        .put(b"owner".to_vec(), b"bea".to_vec())?
        .change()
        .to_bytes(peers[1].frame_limits)?;
    let bea_set_1 = peers[1]
        .tags
        .insert(b"v0.3".to_vec())?
        .change()
        .to_bytes(peers[1].frame_limits)?;

    // 2. Simulate packet loss and reordering on the wire:
    //    - Drop `ada_text_1` and deliver `ada_text_2` first -> triggers `Premature`.
    //    - Drop `ada_set_remove` -> Bea still shows "urgent" until anti-entropy claims run.
    let _dropped_text_prereq = ada_text_1;
    let _dropped_set_remove = ada_set_remove;

    queue.push_back((1, ada_text_2));
    queue.push_back((1, ada_map_2));
    queue.push_back((1, ada_map_1));
    queue.push_back((1, ada_set_add));
    queue.push_back((0, bea_text_1));
    queue.push_back((0, bea_map_1));
    queue.push_back((0, bea_set_1));

    let phase1 = drain_hub(&mut peers, &mut queue)?;
    // Bea hit `Premature` on `ada_text_2`, emitted a claim, and Ada healed Bea's text.
    assert_eq!(peers[1].premature_count, 1);
    assert_eq!(peers[0].text.text(), peers[1].text.text());
    // Because `ada_set_remove` was dropped, Bea still sees "urgent" before claims run.
    assert!(peers[1].tags.contains(b"urgent".as_slice()));

    // 3. Periodic anti-entropy: exchange claims across all families to heal dropped removals.
    for claim in peers[0].all_claims()? {
        queue.push_back((1, claim));
    }
    for claim in peers[1].all_claims()? {
        queue.push_back((0, claim));
    }
    let phase2 = drain_hub(&mut peers, &mut queue)?;

    // Verify full convergence across Text, ObservedMap, and ObservedSet.
    assert_eq!(peers[0].text.text(), peers[1].text.text());
    assert!(peers[0].text.text().contains("hello world"));
    assert!(peers[0].text.text().contains("note: "));
    for peer in &peers {
        assert!(peer.text_writable && peer.map_writable && peer.set_writable);
        assert!(matches!(
            peer.metadata.get(b"status".as_slice()),
            Read::One { value, .. } if value.as_slice() == b"review"
        ));
        assert!(matches!(
            peer.metadata.get(b"owner".as_slice()),
            Read::One { value, .. } if value.as_slice() == b"bea"
        ));
        assert!(!peer.tags.contains(b"urgent".as_slice()));
        assert!(peer.tags.contains(b"v0.3".as_slice()));
    }

    // Equal peers produce empty answers in both directions.
    assert!(
        peers[0]
            .text
            .changes_since(&peers[1].text.claim())?
            .is_empty()
    );
    assert!(
        peers[1]
            .text
            .changes_since(&peers[0].text.claim())?
            .is_empty()
    );
    assert!(
        peers[0]
            .metadata
            .changes_since(&peers[1].metadata.claim())?
            .is_empty()
    );
    assert!(
        peers[1]
            .metadata
            .changes_since(&peers[0].metadata.claim())?
            .is_empty()
    );
    assert!(
        peers[0]
            .tags
            .changes_since(&peers[1].tags.claim())?
            .is_empty()
    );
    assert!(
        peers[1]
            .tags
            .changes_since(&peers[0].tags.claim())?
            .is_empty()
    );

    // 4. WriterBehind fault injection: deliberately restore station 1's `Text`
    //    from an outdated snapshot while reusing Ada's live collection replicas.
    //    This violates `Text::restore`'s precondition and must NEVER be done to
    //    resume normal editing; it simulates recovering a stale text backup so
    //    we can verify that `WriterBehind` halts further local writes.
    let [ada, bea] = peers;
    let converged_text = bea.text.text();
    let mut stale_ada = Peer {
        name: "stale-ada",
        text: Text::restore(
            stale_ada_snapshot,
            Writer::assume_exclusive(1),
            TextLimits::default(),
        )?,
        text_writable: true,
        metadata: ada.metadata,
        map_writable: ada.map_writable,
        tags: ada.tags,
        set_writable: ada.set_writable,
        frame_limits: ada.frame_limits,
        premature_count: 0,
        writer_behind_count: 0,
    };
    let bea_claim = bea.text.claim().to_bytes()?;
    let stale_replies = stale_ada.deliver(&bea_claim)?;
    assert!(stale_replies.is_empty());
    assert_eq!(stale_ada.writer_behind_count, 1);
    assert!(!stale_ada.text_writable);
    assert!(stale_ada.try_insert_text(0, "must-not-write")?.is_none());

    println!(
        "sync_hub converged ({} + {} frames): text={:?}, status=review, tags=[v0.3], {} blocked local edits on WriterBehind",
        phase1, phase2, converged_text, stale_ada.name,
    );
    Ok(())
}
