//! Sparse dot-to-node addressing for the ancestry arena.

extern crate alloc;

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::num::NonZeroU32;

use super::super::identity::PAGE_LEN;
use super::super::placement::Dot;

const PAGE_LEN_U64: u64 = PAGE_LEN as u64;

/// A non-null arena address. `None` is the only absent link spelling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct NodeId(NonZeroU32);

const _: () = assert!(core::mem::size_of::<Option<NodeId>>() == 4);

impl NodeId {
    pub(super) const ROOT: Self = Self(NonZeroU32::MIN);

    pub(super) fn for_index(index: usize) -> Option<Self> {
        u32::try_from(index)
            .ok()
            .and_then(|raw| raw.checked_add(1))
            .and_then(NonZeroU32::new)
            .map(Self)
    }

    pub(super) const fn index(self) -> usize {
        self.0.get() as usize - 1
    }
}

#[derive(Clone, Debug)]
struct AddressPage {
    slots: [Option<NodeId>; PAGE_LEN],
    occupancy: u8,
}

impl AddressPage {
    const fn empty() -> Self {
        Self {
            slots: [None; PAGE_LEN],
            occupancy: 0,
        }
    }
}

/// A station fiber with the identity plane's dense-prefix/sparse-exception
/// split.
#[derive(Clone, Debug, Default)]
struct AddressFiber {
    prefix: Vec<Option<Box<AddressPage>>>,
    above: BTreeMap<u64, Box<AddressPage>>,
}

impl AddressFiber {
    fn page(&self, number: u64) -> Option<&AddressPage> {
        match usize::try_from(number) {
            Ok(offset) if offset < self.prefix.len() => self.prefix[offset].as_deref(),
            _ => self.above.get(&number).map(Box::as_ref),
        }
    }

    fn page_mut_or_create(&mut self, number: u64) -> &mut AddressPage {
        if let Ok(offset) = usize::try_from(number) {
            if offset < self.prefix.len() {
                return self.prefix[offset].get_or_insert_with(|| Box::new(AddressPage::empty()));
            }
            if offset == self.prefix.len() {
                self.prefix.push(Some(Box::new(AddressPage::empty())));
                self.promote_contiguous();
                return self.prefix[offset]
                    .as_deref_mut()
                    .expect("the page was just inserted");
            }
        }
        self.above
            .entry(number)
            .or_insert_with(|| Box::new(AddressPage::empty()))
    }

    fn promote_contiguous(&mut self) {
        while let Ok(next) = u64::try_from(self.prefix.len()) {
            let Some(page) = self.above.remove(&next) else {
                break;
            };
            self.prefix.push(Some(page));
        }
    }

    #[cfg(any(test, feature = "instrumentation"))]
    fn pages(&self) -> usize {
        self.prefix.iter().filter(|page| page.is_some()).count() + self.above.len()
    }

    #[cfg(any(test, feature = "instrumentation"))]
    const fn prefix_slots(&self) -> usize {
        self.prefix.len()
    }

    #[cfg(any(test, feature = "instrumentation"))]
    const fn prefix_capacity(&self) -> usize {
        self.prefix.capacity()
    }

    #[cfg(any(test, feature = "instrumentation"))]
    fn exception_pages(&self) -> usize {
        self.above.len()
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct AddressPlane {
    stations: BTreeMap<u32, AddressFiber>,
    len: usize,
}

impl AddressPlane {
    pub(super) fn get(&self, dot: Dot) -> Option<NodeId> {
        let (page, slot) = page_slot(dot.counter())?;
        self.stations.get(&dot.station())?.page(page)?.slots[slot]
    }

    pub(super) fn insert(&mut self, dot: Dot, id: NodeId) -> bool {
        let Some((page_number, slot)) = page_slot(dot.counter()) else {
            return false;
        };
        let page = self
            .stations
            .entry(dot.station())
            .or_default()
            .page_mut_or_create(page_number);
        if page.slots[slot].is_some() {
            return false;
        }
        page.slots[slot] = Some(id);
        page.occupancy += 1;
        self.len += 1;
        true
    }

    pub(super) const fn len(&self) -> usize {
        self.len
    }

    #[cfg(any(test, feature = "instrumentation"))]
    pub(super) fn pages(&self) -> usize {
        self.stations.values().map(AddressFiber::pages).sum()
    }

    #[cfg(any(test, feature = "instrumentation"))]
    pub(super) fn prefix_slots(&self) -> usize {
        self.stations.values().map(AddressFiber::prefix_slots).sum()
    }

    #[cfg(any(test, feature = "instrumentation"))]
    pub(super) fn prefix_capacity(&self) -> usize {
        self.stations
            .values()
            .map(AddressFiber::prefix_capacity)
            .sum()
    }

    #[cfg(any(test, feature = "instrumentation"))]
    pub(super) fn exception_pages(&self) -> usize {
        self.stations
            .values()
            .map(AddressFiber::exception_pages)
            .sum()
    }

    #[cfg(any(test, feature = "instrumentation"))]
    pub(super) fn station_fibers(&self) -> usize {
        self.stations.len()
    }
}

fn page_slot(index: u64) -> Option<(u64, usize)> {
    let zero_based = index.checked_sub(1)?;
    Some((
        zero_based / PAGE_LEN_U64,
        usize::try_from(zero_based % PAGE_LEN_U64).expect("a page offset fits usize"),
    ))
}
