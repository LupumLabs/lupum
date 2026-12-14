#![no_std]
extern crate alloc;
use alloc::collections::BTreeMap;
pub fn suffix<'a>(
    mut rest: &'a [u8],
    count: u64,
    map: &mut BTreeMap<u64, u64>,
) -> Result<&'a [u8], ()> {
    for i in 1..=count {
        let entry: [u8; 8] = rest.get(..8).and_then(|e| e.try_into().ok()).ok_or(())?;
        rest = &rest[8..];
        if map.insert(u64::from_be_bytes(entry), i).is_some() {
            return Err(());
        }
    }
    Ok(rest)
}
pub fn offset<'a>(
    rest: &'a [u8],
    count: u64,
    map: &mut BTreeMap<u64, u64>,
) -> Result<&'a [u8], ()> {
    let mut consumed = 0;
    for i in 1..=count {
        let tail = &rest[consumed..];
        let entry: [u8; 8] = tail.get(..8).and_then(|e| e.try_into().ok()).ok_or(())?;
        consumed += 8;
        if map.insert(u64::from_be_bytes(entry), i).is_some() {
            return Err(());
        }
    }
    Ok(&rest[consumed..])
}
