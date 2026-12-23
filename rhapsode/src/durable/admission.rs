/// Returns the new retained station prefix when the fixed ceiling covers every birth.
pub(super) fn checked_end(held: u32, limit: u32, added: u32) -> Option<u32> {
    match held.checked_add(added) {
        Some(end) if end <= limit => Some(end),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::checked_end;

    #[test]
    fn admission_at_the_word_boundary() {
        assert_eq!(checked_end(u32::MAX - 1, u32::MAX, 1), Some(u32::MAX));
        assert_eq!(checked_end(u32::MAX, u32::MAX, 0), Some(u32::MAX));
        assert_eq!(checked_end(u32::MAX, u32::MAX, 1), None);
        assert_eq!(checked_end(u32::MAX, u32::MAX - 1, 0), None);
    }
}
