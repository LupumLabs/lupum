use super::Replica;

/// Gossips the whole text state from `from` to `into`, carrying payloads,
/// through the witnessed owed read (S192): the receiver states its context
/// and its woven witness, the flow the field consumer runs, so the studio
/// instrument exercises what the field exercises.
pub fn gossip_text(from: &Replica, into: &mut Replica) {
    let delta = from.text_owed_witnessed(into.text_context(), into.text_woven());
    let chars = from.chars().clone();
    into.absorb_text(from.station(), &delta, &chars);
}

/// Gossips the whole cursor state from `from` to `into`.
pub fn gossip_cursors(from: &Replica, into: &mut Replica) {
    let delta = from.cursor_owed_to(into.cursor_context());
    into.absorb_cursor(from.station(), &delta);
}
