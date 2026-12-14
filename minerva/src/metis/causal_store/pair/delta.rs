use crate::metis::{Cut, DotSet};

use super::super::{BOTTOM, DotStore};
use super::Dotted;

impl<S: DotStore> Dotted<S> {
    /// The delta this pair owes a peer whose context is `peer_context`: the
    /// store fragment the peer has not seen, paired with a context that
    /// carries every removal this pair has made. Merging it into the peer
    /// converges the peer to exactly what merging this whole pair would
    /// (PRD 0015 open question 3, answered S97).
    ///
    /// *Removals ride the context; survivors ride the store.* The context
    /// carries every superseded dot whole --- every dot this pair saw and
    /// dropped --- never trimmed, plus the coverage of the novel store dots.
    /// Trimming removals loses them; carrying shared survivors kills them.
    /// Both hazards, and the equivalence law, are
    /// `docs/metis-delta-context-law.adoc`.
    ///
    /// The store is [`novel_to`](DotStore::novel_to) the peer's context, so
    /// the transfer is support-minimal. A store with a recording plane beside
    /// its support --- the sequence store's ordering skeleton --- rides that
    /// plane whole per `novel_to`'s selection law, so a caught-up peer's
    /// fragment is support-empty rather than bottom.
    #[must_use]
    pub fn delta_for(&self, peer_context: &DotSet) -> Self {
        let store = self.store.novel_to(peer_context);
        self.frame_delta(store)
    }

    /// [`delta_for`](Self::delta_for) under a *recording-possession witness*:
    /// the owed delta when the peer states, beside its context, which
    /// recording state it holds (its own recording plane as a have-set; the
    /// sequence store's [`woven`](crate::metis::Rhapsody::woven) read is the
    /// canonical source).
    ///
    /// The context law is [`delta_for`](Self::delta_for)'s verbatim. Only the
    /// *store* half changes: selected by
    /// [`novel_to_witnessed`](DotStore::novel_to_witnessed), so a store
    /// carrying a recording plane withholds exactly what the witness claims
    /// instead of shipping the plane whole per probe. Support selection is
    /// unchanged, so the equivalence law survives.
    ///
    /// The witness is a claim whose failure directions are both safe:
    /// under-claiming over-serves and the grow-only recording union absorbs
    /// it, over-claiming starves only the claimant. Hence a bare [`DotSet`]
    /// is the right trust grade.
    #[must_use]
    pub fn delta_for_witnessed(&self, peer_context: &DotSet, peer_recording: &DotSet) -> Self {
        let store = self.store.novel_to_witnessed(peer_context, peer_recording);
        self.frame_delta(store)
    }

    /// Frames a selected store fragment as a covered owed delta under the
    /// removal discipline both public reads share: removals ride whole,
    /// surviving coverage rides the fragment. The held set reads through
    /// [`support`](DotStore::support), the maintained have-set form where
    /// the store keeps one.
    fn frame_delta(&self, store: S) -> Self {
        let held = self.store.support();
        let mut context = DotSet::new();
        for dot in self.context.difference(&held) {
            let _ = context.insert(dot);
        }
        for dot in store.dots() {
            let _ = context.insert(dot);
        }
        Self { store, context }
    }

    /// Rebuilds the whole survivor store and context using a witnessed floor seed.
    ///
    /// The seed is the peer prefix intersected with this pair's context `C`.
    /// Adding every removal and survivor then reconstructs exactly `C`:
    /// `(prefix(peer) ∩ C) ∪ (C \ support(S)) ∪ support(S) = C`.
    /// The result is therefore whole-state in value; this implementation does
    /// not produce a smaller context frame from the peer floor.
    ///
    /// [`delta_for`](Self::delta_for) instead selects support against an exact
    /// peer context. The coverage and merge laws are documented in
    /// `docs/metis-delta-context-law.adoc`.
    #[must_use]
    pub fn delta_for_since(&self, peer: &Cut) -> Self {
        // Rebuild every survivor and recording component without requiring Clone.
        let store = self.store.novel_to(&BOTTOM);
        let held = self.store.support();
        // The seed claims no dot outside our context. The following unions
        // reconstruct that full context regardless of the selected floor.
        let mut context = peer.to_have_set().intersect(&self.context);
        // Include every removal.
        for dot in self.context.difference(&held) {
            let _ = context.insert(dot);
        }
        // Include survivor coverage without marking a retained dot as removed.
        for dot in store.dots() {
            let _ = context.insert(dot);
        }
        Self { store, context }
    }
}
