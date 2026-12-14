use super::PetriSelectionError;
use super::tokens::Consumed;

// Checked net syntax and owned execution storage establish equal row widths.
pub(super) const fn enabled(marking: &[u64], pre: &[u64]) -> bool {
    let mut place = 0;
    while place < marking.len() {
        if Consumed::check(marking[place], pre[place]).is_none() {
            return false;
        }
        place += 1;
    }
    true
}

// Only scratch is mutable. Success replaces every entry; refusal may leave a prefix.
pub(super) const fn prepare(
    marking: &[u64],
    pre: &[u64],
    post: &[u64],
    remaining: u64,
    candidate: &mut [u64],
) -> Result<(), PetriSelectionError> {
    if !enabled(marking, pre) {
        return Err(PetriSelectionError::Disabled);
    }
    if remaining == 0 {
        return Err(PetriSelectionError::Budget);
    }
    let mut place = 0;
    while place < marking.len() {
        let Some(consumed) = Consumed::check(marking[place], pre[place]) else {
            return Err(PetriSelectionError::Disabled);
        };
        let Some(produced) = consumed.produce(post[place]) else {
            return Err(PetriSelectionError::Overflow { place });
        };
        candidate[place] = produced;
        place += 1;
    }
    Ok(())
}
