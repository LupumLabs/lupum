//! Paged per-station identity storage.

extern crate alloc;

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::slot::Slot;

/// Slots per fiber page.
pub(in crate::metis::rhapsody) const PAGE_LEN: usize = 64;
pub(super) const PAGE_LEN_U64: u64 = 64;

/// One station page with an occupancy count for eager reclamation.
#[derive(Clone, Debug)]
pub(super) struct Page {
    pub(super) slots: [Slot; PAGE_LEN],
    pub(super) occupancy: u16,
}

impl Page {
    const fn empty() -> Self {
        Self {
            slots: [Slot::EMPTY; PAGE_LEN],
            occupancy: 0,
        }
    }
}

/// One station's dense low-page prefix and sparse high-page exceptions.
#[derive(Clone, Debug, Default)]
pub(super) struct StationFiber {
    pub(super) prefix: Vec<Option<Box<Page>>>,
    pub(super) above: BTreeMap<u64, Box<Page>>,
}

impl StationFiber {
    pub(super) fn is_empty(&self) -> bool {
        self.above.is_empty() && self.prefix.iter().all(Option::is_none)
    }

    pub(super) fn page(&self, page_number: u64) -> Option<&Page> {
        match usize::try_from(page_number) {
            Ok(offset) if offset < self.prefix.len() => self.prefix[offset].as_deref(),
            _ => self.above.get(&page_number).map(Box::as_ref),
        }
    }

    pub(super) fn page_mut(&mut self, page_number: u64) -> Option<&mut Page> {
        match usize::try_from(page_number) {
            Ok(offset) if offset < self.prefix.len() => self.prefix[offset].as_deref_mut(),
            _ => self.above.get_mut(&page_number).map(Box::as_mut),
        }
    }

    /// Creates a missing page and promotes newly contiguous exceptions.
    pub(super) fn page_mut_or_create(&mut self, page_number: u64) -> &mut Page {
        if let Ok(offset) = usize::try_from(page_number) {
            if offset < self.prefix.len() {
                return self.prefix[offset].get_or_insert_with(|| Box::new(Page::empty()));
            }
            if offset == self.prefix.len() {
                self.prefix.push(Some(Box::new(Page::empty())));
                self.promote_contiguous_exceptions();
                return self.prefix[offset]
                    .as_deref_mut()
                    .expect("the page was just pushed");
            }
        }
        self.above
            .entry(page_number)
            .or_insert_with(|| Box::new(Page::empty()))
    }

    fn promote_contiguous_exceptions(&mut self) {
        while let Ok(next) = u64::try_from(self.prefix.len()) {
            let Some(page) = self.above.remove(&next) else {
                break;
            };
            self.prefix.push(Some(page));
        }
    }

    /// Drops an empty page and trims freed slots from the prefix tail.
    pub(super) fn free_page(&mut self, page_number: u64) {
        match usize::try_from(page_number) {
            Ok(offset) if offset < self.prefix.len() => {
                self.prefix[offset] = None;
                while self.prefix.last().is_some_and(Option::is_none) {
                    let _ = self.prefix.pop();
                }
            }
            _ => {
                let _ = self.above.remove(&page_number);
            }
        }
    }
}

/// Page number and slot offset for a one-based dot index.
pub(super) fn page_slot(index: u64) -> (u64, usize) {
    (
        (index - 1) / PAGE_LEN_U64,
        usize::from(
            u8::try_from((index - 1) % PAGE_LEN_U64).expect("page slot modulo PAGE_LEN fits in u8"),
        ),
    )
}
