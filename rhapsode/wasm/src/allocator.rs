//! Single-threaded segregated free-list allocator over Wasm linear memory pages.
//!
//! Small allocations (`<= 16 KiB`, `align <= 16`) use O(1) power-of-two size classes
//! carved from 64 KiB slabs. Larger or higher-aligned allocations use page-rounded
//! blocks with a coalescing address-ordered free list so large frames and snapshots
//! are returned and reused without unbounded linear-memory growth. Freed large pages
//! can refill small slabs, while pages carved into small slabs remain dedicated to
//! small size classes for the lifetime of the Wasm instance.

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
compile_error!("rhapsode-wasm allocator requires single-threaded wasm32 without atomics");

#[cfg(all(target_arch = "wasm32", not(test)))]
use core::alloc::GlobalAlloc;
use core::alloc::Layout;
#[cfg(all(target_arch = "wasm32", not(test)))]
use core::cell::UnsafeCell;
use core::ptr;

const PAGE_SIZE: usize = 65_536;
/// Maximum exclusive page count representable as a `usize` byte offset (`65,535` on wasm32).
const MAX_REPRESENTABLE_PAGES: usize = usize::MAX / PAGE_SIZE;

/// Checks whether growing from `current_pages` by `pages` stays within representable
/// non-zero linear memory without stranding pages via a post-grow rejection.
#[cfg_attr(not(any(target_arch = "wasm32", test)), allow(dead_code))]
pub(crate) fn can_grow_pages(current_pages: usize, pages: usize) -> bool {
    if current_pages == 0 || pages == 0 {
        return false;
    }
    matches!(
        current_pages.checked_add(pages),
        Some(end) if end <= MAX_REPRESENTABLE_PAGES
    )
}
const HEADER_ALIGN: usize = 16;
const HEADER_SIZE: usize = 16;

// Power-of-two payload classes: 16, 32, 64, ..., 16384 bytes (11 classes).
const MIN_CLASS_SHIFT: u32 = 4; // 16 B
const NUM_CLASSES: usize = 11; // up to 16384 B
const MAX_SMALL_PAYLOAD: usize = 1 << (MIN_CLASS_SHIFT as usize + NUM_CLASSES - 1);

#[repr(C, align(16))]
struct BlockHeader {
    /// For small blocks: class index `0..NUM_CLASSES`.
    /// For large blocks: total byte size (`>= PAGE_SIZE`, multiple of `PAGE_SIZE`).
    tag: usize,
    /// Original base pointer of the allocation (equals header address unless over-aligned).
    base: usize,
}

#[repr(C)]
struct FreeNode {
    next: *mut FreeNode,
}

#[repr(C)]
struct LargeFreeNode {
    size: usize,
    next: *mut LargeFreeNode,
}

/// Core allocator state, parameterized by a page-growth callback for host unit testing.
pub(crate) struct Heap {
    small_free: [*mut FreeNode; NUM_CLASSES],
    large_free: *mut LargeFreeNode,
    slab_ptr: *mut u8,
    slab_rem: usize,
}

impl Heap {
    pub(crate) const fn new() -> Self {
        Self {
            small_free: [ptr::null_mut(); NUM_CLASSES],
            large_free: ptr::null_mut(),
            slab_ptr: ptr::null_mut(),
            slab_rem: 0,
        }
    }

    fn class_for(size: usize) -> usize {
        let clamped = size.max(1 << MIN_CLASS_SHIFT);
        let shift = usize::BITS - (clamped - 1).leading_zeros();
        (shift - MIN_CLASS_SHIFT) as usize
    }

    const fn class_payload(class: usize) -> usize {
        1 << (MIN_CLASS_SHIFT as usize + class)
    }

    /// Allocates memory matching `layout`, calling `grow(pages)` to obtain fresh 64 KiB pages.
    ///
    /// # Safety
    /// `grow(pages)` must return either null or a `PAGE_SIZE`-aligned pointer to `pages * PAGE_SIZE`
    /// writable, exclusive bytes that remain valid for the lifetime of the heap. All non-null
    /// regions returned by `grow` for a given `Heap` must belong to one contiguous backing
    /// allocation whose provenance permits pointer arithmetic and access across any numerically
    /// adjacent regions (satisfied by WebAssembly's single linear memory and by a single backing
    /// buffer in tests).
    #[expect(unsafe_code, reason = "raw memory allocator manipulates heap pointers")]
    pub(crate) unsafe fn alloc(
        &mut self,
        layout: Layout,
        grow: impl FnMut(usize) -> *mut u8,
    ) -> *mut u8 {
        let size = layout.size().max(1);
        let align = layout.align();
        if size <= MAX_SMALL_PAYLOAD && align <= HEADER_ALIGN {
            let class = Self::class_for(size);
            // SAFETY: caller upholds `grow` contract.
            return unsafe { self.alloc_small(class, grow) };
        }
        // SAFETY: caller upholds `grow` contract.
        unsafe { self.alloc_large(size, align, grow) }
    }

    #[expect(unsafe_code, reason = "raw memory allocator manipulates heap pointers")]
    unsafe fn alloc_small(
        &mut self,
        class: usize,
        mut grow: impl FnMut(usize) -> *mut u8,
    ) -> *mut u8 {
        let head = self.small_free[class];
        if !head.is_null() {
            // SAFETY: free list nodes were written into live payload regions of this class.
            self.small_free[class] = unsafe { (*head).next };
            return head.cast::<u8>();
        }
        let block_size = HEADER_SIZE + Self::class_payload(class);
        if self.slab_rem < block_size {
            let pages = block_size.div_ceil(PAGE_SIZE);
            // Reuse a whole page from the large free list before growing linear memory.
            // SAFETY: caller upholds `grow` contract; `take_large` yields a `PAGE_SIZE`-aligned block.
            let raw = unsafe { self.take_large(pages * PAGE_SIZE) }.unwrap_or_else(|| grow(pages));
            if raw.is_null() {
                return ptr::null_mut();
            }
            // Recycle leftover bytes in the retiring slab into smaller free lists
            // before installing the new slab (at most 16 bytes can remain uncarvable).
            // SAFETY: `self.slab_ptr` owns `self.slab_rem` 16-byte-aligned writable bytes.
            unsafe { self.recycle_slab_remainder() };
            self.slab_ptr = raw;
            self.slab_rem = pages * PAGE_SIZE;
        }
        let base = self.slab_ptr;
        self.slab_rem -= block_size;
        if self.slab_rem > 0 {
            // SAFETY: `self.slab_rem > 0` guarantees `base + block_size` lies strictly inside
            // the mapped slab and can never wrap past the wasm32 address space.
            self.slab_ptr = unsafe { base.add(block_size) };
        } else {
            self.slab_ptr = ptr::null_mut();
        }
        let header = base.cast::<BlockHeader>();
        // SAFETY: `base` is 16-byte aligned and holds at least `HEADER_SIZE` bytes.
        unsafe {
            header.write(BlockHeader {
                tag: class,
                base: base as usize,
            });
            base.add(HEADER_SIZE)
        }
    }

    /// Carves `self.slab_rem` from the largest fitting small class down to class 0
    /// into `self.small_free`, reclaiming remainder bytes before installing a new slab.
    /// Avoids leaving a 16-byte uncarvable stub when `self.slab_rem >= 32` (for example,
    /// carving 64 bytes as two 32-byte class-0 blocks rather than 48 + 16), so any
    /// 16-byte-aligned remainder >= 32 bytes is reclaimed completely.
    #[expect(unsafe_code, reason = "raw memory allocator manipulates heap pointers")]
    unsafe fn recycle_slab_remainder(&mut self) {
        for c in (0..NUM_CLASSES).rev() {
            let step = HEADER_SIZE + Self::class_payload(c);
            while self.slab_rem >= step && (c == 0 || self.slab_rem - step != HEADER_SIZE) {
                let base = self.slab_ptr;
                self.slab_rem -= step;
                if self.slab_rem > 0 {
                    // SAFETY: `self.slab_rem > 0` guarantees `base + step` lies strictly inside
                    // the retiring slab.
                    self.slab_ptr = unsafe { base.add(step) };
                } else {
                    self.slab_ptr = ptr::null_mut();
                }
                // SAFETY: `base` is 16-byte aligned and owns `step >= 32` writable bytes.
                unsafe {
                    base.cast::<BlockHeader>().write(BlockHeader {
                        tag: c,
                        base: base as usize,
                    });
                    let node = base.add(HEADER_SIZE).cast::<FreeNode>();
                    node.write(FreeNode {
                        next: self.small_free[c],
                    });
                    self.small_free[c] = node;
                }
            }
        }
    }

    #[expect(unsafe_code, reason = "raw memory allocator manipulates heap pointers")]
    unsafe fn alloc_large(
        &mut self,
        size: usize,
        align: usize,
        mut grow: impl FnMut(usize) -> *mut u8,
    ) -> *mut u8 {
        let eff_align = align.max(HEADER_ALIGN);
        // Reserve room for alignment padding + 16-byte BlockHeader right before the returned ptr.
        let Some(total) = size
            .checked_add(HEADER_SIZE)
            .and_then(|n| n.checked_add(eff_align - 1))
        else {
            return ptr::null_mut();
        };
        let pages = total.div_ceil(PAGE_SIZE);
        let Some(alloc_bytes) = pages.checked_mul(PAGE_SIZE) else {
            return ptr::null_mut();
        };
        if alloc_bytes > isize::MAX as usize {
            return ptr::null_mut();
        }
        let base = unsafe { self.take_large(alloc_bytes) }.unwrap_or_else(|| grow(pages));
        if base.is_null() {
            return ptr::null_mut();
        }
        let base_addr = base as usize;
        let Some(aligned) = align_large_payload(base_addr, eff_align) else {
            // SAFETY: `base` is a page-aligned live block of `alloc_bytes` writable bytes
            // returned by `take_large` or `grow`; return it to `large_free` instead of leaking.
            unsafe { self.insert_large(base, alloc_bytes) };
            return ptr::null_mut();
        };
        let payload = base.with_addr(aligned);
        // SAFETY: `aligned >= base_addr + HEADER_SIZE` and `aligned + size <= base_addr + alloc_bytes`.
        let header = unsafe { payload.sub(HEADER_SIZE) }.cast::<BlockHeader>();
        unsafe {
            header.write(BlockHeader {
                tag: alloc_bytes,
                base: base_addr,
            });
        }
        payload
    }

    /// First-fit search in the address-ordered large free list, splitting excess pages.
    #[expect(unsafe_code, reason = "raw memory allocator manipulates heap pointers")]
    unsafe fn take_large(&mut self, needed: usize) -> Option<*mut u8> {
        let mut prev: *mut LargeFreeNode = ptr::null_mut();
        let mut cur = self.large_free;
        while !cur.is_null() {
            // SAFETY: all nodes on `large_free` are valid page-aligned blocks >= PAGE_SIZE.
            let size = unsafe { (*cur).size };
            let next = unsafe { (*cur).next };
            if size >= needed {
                let remainder = size - needed;
                if remainder >= PAGE_SIZE {
                    // SAFETY: `needed < size` and every coalesced region belongs to one contiguous
                    // backing allocation per `Heap::alloc`'s `grow` contract, so `cur + needed`
                    // stays within the same allocation with valid provenance.
                    let split = unsafe { cur.cast::<u8>().add(needed) }.cast::<LargeFreeNode>();
                    unsafe {
                        split.write(LargeFreeNode {
                            size: remainder,
                            next,
                        });
                    }
                    if prev.is_null() {
                        self.large_free = split;
                    } else {
                        unsafe { (*prev).next = split };
                    }
                } else if prev.is_null() {
                    self.large_free = next;
                } else {
                    unsafe { (*prev).next = next };
                }
                return Some(cur.cast::<u8>());
            }
            prev = cur;
            cur = next;
        }
        None
    }

    /// Frees a pointer previously returned by `alloc`.
    ///
    /// # Safety
    /// `ptr` must be a live pointer returned by `Self::alloc` for `layout`.
    #[expect(unsafe_code, reason = "raw memory allocator manipulates heap pointers")]
    pub(crate) unsafe fn dealloc(&mut self, ptr: *mut u8) {
        if ptr.is_null() {
            return;
        }
        // SAFETY: every allocated pointer has a valid `BlockHeader` immediately preceding it.
        let header = unsafe { ptr.sub(HEADER_SIZE).cast::<BlockHeader>().read() };
        if header.tag < NUM_CLASSES {
            let class = header.tag;
            let node = ptr.cast::<FreeNode>();
            // SAFETY: payload of any small class is at least 16 bytes, holding `FreeNode`.
            unsafe {
                node.write(FreeNode {
                    next: self.small_free[class],
                });
            }
            self.small_free[class] = node;
            return;
        }
        let base = ptr.with_addr(header.base);
        let size = header.tag;
        // SAFETY: `base` is page-aligned and `size` is a non-zero multiple of `PAGE_SIZE`.
        unsafe { self.insert_large(base, size) };
    }

    /// Resizes a live allocation, returning `ptr` in-place in O(1) whenever `new_size`
    /// fits the existing small class or the same 64 KiB page count of a large block.
    ///
    /// When a multi-page large block shrinks by one or more whole pages, trailing pages
    /// are returned to the address-ordered large free list without moving `ptr`.
    ///
    /// # Safety
    /// `ptr` must be a live pointer returned by `Self::alloc` for `layout`, and `grow`
    /// must satisfy `Self::alloc`'s contract.
    #[expect(unsafe_code, reason = "raw memory allocator manipulates heap pointers")]
    pub(crate) unsafe fn realloc(
        &mut self,
        ptr: *mut u8,
        layout: Layout,
        new_size: usize,
        grow: impl FnMut(usize) -> *mut u8,
    ) -> *mut u8 {
        if ptr.is_null() {
            return ptr::null_mut();
        }
        let req_size = new_size.max(1);
        // SAFETY: every live allocated pointer has a valid `BlockHeader` immediately preceding it.
        let header_ptr = unsafe { ptr.sub(HEADER_SIZE) }.cast::<BlockHeader>();
        let header = unsafe { header_ptr.read() };

        if header.tag < NUM_CLASSES {
            let capacity = Self::class_payload(header.tag);
            if req_size <= capacity {
                return ptr;
            }
        } else {
            let alloc_bytes = header.tag;
            let base_addr = header.base;
            let ptr_addr = ptr as usize;
            let used_prefix = ptr_addr.saturating_sub(base_addr);
            let capacity = alloc_bytes.saturating_sub(used_prefix);
            if req_size <= capacity {
                // Release whole trailing pages if a multi-page large block shrank.
                if let Some(needed_end) = used_prefix.checked_add(req_size) {
                    let needed_bytes = needed_end.div_ceil(PAGE_SIZE) * PAGE_SIZE;
                    if needed_bytes >= PAGE_SIZE && needed_bytes < alloc_bytes {
                        let excess = alloc_bytes - needed_bytes;
                        let base = ptr.with_addr(base_addr);
                        // SAFETY: `needed_bytes < alloc_bytes` keeps `base + needed_bytes`
                        // inside the live page-aligned allocation, and `excess` is a non-zero
                        // multiple of `PAGE_SIZE`.
                        unsafe {
                            header_ptr.write(BlockHeader {
                                tag: needed_bytes,
                                base: base_addr,
                            });
                            self.insert_large(base.add(needed_bytes), excess);
                        }
                    }
                }
                return ptr;
            }
        }

        let Ok(new_layout) = Layout::from_size_align(new_size, layout.align()) else {
            return ptr::null_mut();
        };
        // SAFETY: caller upholds `grow` contract.
        let new_ptr = unsafe { self.alloc(new_layout, grow) };
        if new_ptr.is_null() {
            return ptr::null_mut();
        }
        let copy_len = layout.size().min(new_size);
        if copy_len > 0 {
            // SAFETY: `ptr` and `new_ptr` are distinct live allocations valid for `copy_len` bytes.
            unsafe { ptr::copy_nonoverlapping(ptr, new_ptr, copy_len) };
        }
        // SAFETY: `ptr` is live and replaced by `new_ptr`.
        unsafe { self.dealloc(ptr) };
        new_ptr
    }

    /// Inserts a freed page region into the address-ordered free list and coalesces neighbors.
    #[expect(unsafe_code, reason = "raw memory allocator manipulates heap pointers")]
    unsafe fn insert_large(&mut self, base: *mut u8, size: usize) {
        let base_addr = base as usize;
        let mut prev: *mut LargeFreeNode = ptr::null_mut();
        let mut cur = self.large_free;
        while !cur.is_null() && (cur as usize) < base_addr {
            prev = cur;
            cur = unsafe { (*cur).next };
        }
        let node_ptr = base.cast::<LargeFreeNode>();
        let mut node_size = size;
        let mut node_next = cur;

        // Coalesce with next block if contiguous.
        if !cur.is_null() && base_addr.checked_add(node_size) == Some(cur as usize) {
            node_size += unsafe { (*cur).size };
            node_next = unsafe { (*cur).next };
        }

        // Coalesce with previous block if contiguous.
        if !prev.is_null() {
            let prev_size = unsafe { (*prev).size };
            if (prev as usize).checked_add(prev_size) == Some(base_addr) {
                unsafe {
                    (*prev).size = prev_size + node_size;
                    (*prev).next = node_next;
                }
                return;
            }
            unsafe {
                node_ptr.write(LargeFreeNode {
                    size: node_size,
                    next: node_next,
                });
                (*prev).next = node_ptr;
            }
        } else {
            unsafe {
                node_ptr.write(LargeFreeNode {
                    size: node_size,
                    next: node_next,
                });
            }
            self.large_free = node_ptr;
        }
    }
}

/// Grows WebAssembly linear memory 0 by `pages`, returning null if the growth would
/// exceed representable address space or fail.
#[cfg(all(target_arch = "wasm32", not(test)))]
fn grow_wasm_pages(pages: usize) -> *mut u8 {
    // Pre-check representable page ceiling before growing so no pages are stranded.
    let cur = core::arch::wasm32::memory_size(0);
    if !can_grow_pages(cur, pages) {
        return ptr::null_mut();
    }
    let prev = core::arch::wasm32::memory_grow(0, pages);
    if prev == usize::MAX || prev == 0 {
        return ptr::null_mut();
    }
    let Some(byte_offset) = prev.checked_mul(PAGE_SIZE) else {
        return ptr::null_mut();
    };
    // SAFETY: `memory_grow` returns the starting page index of a newly mapped,
    // exclusive region inside Wasm linear memory 0.
    core::ptr::with_exposed_provenance_mut(byte_offset)
}

/// Global allocator for single-threaded `wasm32-unknown-unknown`.
#[cfg(all(target_arch = "wasm32", not(test)))]
pub(crate) struct WasmAllocator(UnsafeCell<Heap>);

// SAFETY: `wasm32-unknown-unknown` without atomics is strictly single-threaded.
#[cfg(all(target_arch = "wasm32", not(test)))]
#[expect(
    unsafe_code,
    reason = "single-threaded wasm32 GlobalAlloc requires Sync"
)]
unsafe impl Sync for WasmAllocator {}

#[cfg(all(target_arch = "wasm32", not(test)))]
impl WasmAllocator {
    pub(crate) const fn new() -> Self {
        Self(UnsafeCell::new(Heap::new()))
    }
}

#[cfg(all(target_arch = "wasm32", not(test)))]
#[expect(
    unsafe_code,
    reason = "wasm32 memory_grow and GlobalAlloc implementation"
)]
unsafe impl GlobalAlloc for WasmAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: single-threaded wasm32 guarantees exclusive access to `self.0`.
        let heap = unsafe { &mut *self.0.get() };
        // SAFETY: `grow_wasm_pages` extends WebAssembly's single contiguous linear memory
        // (memory 0), so all returned regions share one backing allocation and exposed provenance.
        unsafe { heap.alloc(layout, grow_wasm_pages) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, _layout: Layout) {
        // SAFETY: single-threaded wasm32 guarantees exclusive access to `self.0`.
        let heap = unsafe { &mut *self.0.get() };
        unsafe { heap.dealloc(ptr) };
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: single-threaded wasm32 guarantees exclusive access to `self.0`.
        let heap = unsafe { &mut *self.0.get() };
        // SAFETY: caller upholds `GlobalAlloc::realloc` preconditions and `grow_wasm_pages`
        // extends WebAssembly's single contiguous linear memory.
        unsafe { heap.realloc(ptr, layout, new_size, grow_wasm_pages) }
    }
}

/// Computes the aligned payload address inside a large block, failing closed on address overflow.
fn align_large_payload(base_addr: usize, eff_align: usize) -> Option<usize> {
    let min_payload = base_addr.checked_add(HEADER_SIZE)?;
    let rounded_up = min_payload.checked_add(eff_align - 1)?;
    Some(rounded_up & !(eff_align - 1))
}

#[cfg(test)]
mod tests {
    extern crate std;

    use std::alloc::Layout;
    use std::vec::Vec;

    use super::{
        HEADER_SIZE, Heap, MAX_REPRESENTABLE_PAGES, PAGE_SIZE, align_large_payload, can_grow_pages,
    };

    /// Contiguous simulated linear memory backed by an aligned host allocation.
    struct MockMemory {
        buf: Vec<u8>,
        base_offset: usize,
        used_pages: usize,
        max_pages: usize,
    }

    impl MockMemory {
        fn new(max_pages: usize) -> Self {
            let total = (max_pages + 1) * PAGE_SIZE;
            let buf = std::vec![0u8; total];
            let addr = buf.as_ptr() as usize;
            let rem = addr % PAGE_SIZE;
            let base_offset = if rem == 0 { 0 } else { PAGE_SIZE - rem };
            Self {
                buf,
                base_offset,
                used_pages: 0,
                max_pages,
            }
        }

        fn grow(&mut self, pages: usize) -> *mut u8 {
            if self.used_pages.saturating_add(pages) > self.max_pages {
                return core::ptr::null_mut();
            }
            let offset = self.base_offset + self.used_pages * PAGE_SIZE;
            self.used_pages += pages;
            // SAFETY: all pointers are derived from `self.buf.as_mut_ptr()` (one contiguous
            // allocation), and `offset + pages * PAGE_SIZE <= self.buf.len()`.
            #[expect(unsafe_code, reason = "test harness simulated linear memory")]
            unsafe {
                self.buf.as_mut_ptr().add(offset)
            }
        }
    }

    #[test]
    #[expect(unsafe_code, reason = "exercises raw Heap::alloc and Heap::dealloc")]
    fn small_classes_reuse_freed_blocks_without_growing() {
        let mut mem = MockMemory::new(16);
        let mut heap = Heap::new();
        for &size in &[1usize, 7, 16, 17, 64, 512, 4096, 16384] {
            let layout = Layout::from_size_align(size, 16).unwrap();
            let p1 = unsafe { heap.alloc(layout, |n| mem.grow(n)) };
            assert!(!p1.is_null());
            assert_eq!(p1 as usize % 16, 0);
            unsafe { core::ptr::write_bytes(p1, 0x5a, size) };
            unsafe { heap.dealloc(p1) };
            let pages_before = mem.used_pages;
            let p2 = unsafe { heap.alloc(layout, |n| mem.grow(n)) };
            assert_eq!(p1, p2);
            assert_eq!(mem.used_pages, pages_before);
            unsafe { heap.dealloc(p2) };
        }
    }

    #[test]
    #[expect(unsafe_code, reason = "exercises raw Heap::alloc and Heap::dealloc")]
    fn large_blocks_split_coalesce_and_respect_alignment() {
        let mut mem = MockMemory::new(16);
        let mut heap = Heap::new();

        // Allocate three 1-page large blocks (20 KiB each), free out of order to test coalescing.
        let layout_1p = Layout::from_size_align(20_000, 64).unwrap();
        let a = unsafe { heap.alloc(layout_1p, |n| mem.grow(n)) };
        let b = unsafe { heap.alloc(layout_1p, |n| mem.grow(n)) };
        let c = unsafe { heap.alloc(layout_1p, |n| mem.grow(n)) };
        assert!(!a.is_null() && !b.is_null() && !c.is_null());
        assert_eq!(a as usize % 64, 0);
        assert_eq!(b as usize % 64, 0);
        assert_eq!(c as usize % 64, 0);
        assert_eq!(mem.used_pages, 3);

        // Free a, then c, then b so b coalesces with both neighbors into one 3-page region.
        unsafe {
            heap.dealloc(a);
            heap.dealloc(c);
            heap.dealloc(b);
        }

        // Request a 3-page block (~150 KiB) with 4096-byte alignment; must reuse with 0 growth.
        let layout_3p = Layout::from_size_align(150_000, 4096).unwrap();
        let big = unsafe { heap.alloc(layout_3p, |n| mem.grow(n)) };
        assert!(!big.is_null());
        assert_eq!(big as usize % 4096, 0);
        assert_eq!(mem.used_pages, 3);
        unsafe {
            core::ptr::write_bytes(big, 0xa5, 150_000);
            heap.dealloc(big);
        }

        // Request a 1-page block; splits the 3-page free block cleanly.
        let split1 = unsafe { heap.alloc(layout_1p, |n| mem.grow(n)) };
        let split2 = unsafe { heap.alloc(layout_1p, |n| mem.grow(n)) };
        assert!(!split1.is_null() && !split2.is_null() && split1 != split2);
        assert_eq!(mem.used_pages, 3);
        unsafe {
            heap.dealloc(split1);
            heap.dealloc(split2);
        }
    }

    #[test]
    #[expect(unsafe_code, reason = "exercises OOM and arithmetic boundary handling")]
    fn oom_and_boundary_sizes_return_null_without_panicking() {
        let mut mem = MockMemory::new(2);
        let mut heap = Heap::new();
        let layout = Layout::from_size_align(3 * PAGE_SIZE, 16).unwrap();
        assert!(unsafe { heap.alloc(layout, |n| mem.grow(n)) }.is_null());

        // A Layout near isize::MAX that rounds past isize::MAX when page-aligned must fail closed.
        let huge = Layout::from_size_align((isize::MAX as usize) - 32, 16).unwrap();
        assert!(unsafe { heap.alloc(huge, |n| mem.grow(n)) }.is_null());

        // Exact slab exhaustion: 2048 blocks of (16 header + 16 payload) == 65,536 bytes.
        let small = Layout::from_size_align(16, 16).unwrap();
        let mut ptrs = Vec::with_capacity(2048);
        for _ in 0..2048 {
            let p = unsafe { heap.alloc(small, |n| mem.grow(n)) };
            assert!(!p.is_null());
            ptrs.push(p);
        }
        assert_eq!(mem.used_pages, 1);
        assert_eq!(heap.slab_rem, 0);
        assert!(heap.slab_ptr.is_null());
        for p in ptrs {
            unsafe { heap.dealloc(p) };
        }

        // Pre-grow ceiling check never strands pages at or beyond the representable limit.
        assert!(!can_grow_pages(0, 1));
        assert!(!can_grow_pages(1, 0));
        assert!(can_grow_pages(MAX_REPRESENTABLE_PAGES - 1, 1));
        assert!(!can_grow_pages(MAX_REPRESENTABLE_PAGES - 1, 2));
        assert!(!can_grow_pages(MAX_REPRESENTABLE_PAGES, 1));
    }

    #[test]
    #[expect(unsafe_code, reason = "verifies non-overlapping live allocations")]
    fn stress_mixed_alloc_dealloc_preserves_contents() {
        let mut mem = MockMemory::new(64);
        let mut heap = Heap::new();
        let mut live: Vec<(*mut u8, usize, u8)> = Vec::new();
        let mut rng: u64 = 0x1234_5678_9abc_def0;
        let next = |state: &mut u64| -> u64 {
            *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            *state >> 32
        };

        for step in 0..500 {
            if !live.is_empty() && (live.len() > 24 || next(&mut rng) % 3 == 0) {
                let idx = (next(&mut rng) as usize) % live.len();
                let (ptr, size, fill) = live.swap_remove(idx);
                let slice = unsafe { core::slice::from_raw_parts(ptr, size) };
                assert!(slice.iter().all(|&b| b == fill));
                unsafe { heap.dealloc(ptr) };
            } else {
                let size = if next(&mut rng) % 5 == 0 {
                    20_000 + (next(&mut rng) as usize % 60_000)
                } else {
                    1 + (next(&mut rng) as usize % 4096)
                };
                let align = 1 << (next(&mut rng) % 5); // 1..=16
                let layout = Layout::from_size_align(size, align).unwrap();
                let ptr = unsafe { heap.alloc(layout, |n| mem.grow(n)) };
                if !ptr.is_null() {
                    assert_eq!(ptr as usize % align, 0);
                    let fill = (step & 0xff) as u8;
                    unsafe { core::ptr::write_bytes(ptr, fill, size) };
                    live.push((ptr, size, fill));
                }
            }
        }
        for (ptr, size, fill) in live {
            let slice = unsafe { core::slice::from_raw_parts(ptr, size) };
            assert!(slice.iter().all(|&b| b == fill));
            unsafe { heap.dealloc(ptr) };
        }
    }

    #[test]
    #[expect(
        unsafe_code,
        reason = "verifies cross-class page reuse under 1-page cap"
    )]
    fn freed_large_page_is_reused_for_small_slab_at_memory_ceiling() {
        let mut mem = MockMemory::new(1);
        let mut heap = Heap::new();
        let big_layout = Layout::from_size_align(20_000, 16).unwrap();
        let big = unsafe { heap.alloc(big_layout, |n| mem.grow(n)) };
        assert!(!big.is_null());
        assert_eq!(mem.used_pages, 1);
        unsafe {
            core::ptr::write_bytes(big, 0x5a, 20_000);
            heap.dealloc(big);
        }

        // Memory is at its 1-page ceiling (`grow` would return null); the freed large page
        // must satisfy a subsequent small allocation without growing.
        let small_layout = Layout::from_size_align(16, 16).unwrap();
        let small = unsafe { heap.alloc(small_layout, |n| mem.grow(n)) };
        assert!(!small.is_null());
        assert_eq!(mem.used_pages, 1);
        unsafe {
            core::ptr::write_bytes(small, 0x3c, 16);
            assert_eq!(core::slice::from_raw_parts(small, 16), &[0x3c; 16]);
            heap.dealloc(small);
        }
    }

    #[test]
    #[expect(
        unsafe_code,
        reason = "verifies zero leaked remainder when retiring a partially used slab"
    )]
    fn retiring_slab_recycles_full_remainder_into_small_free_lists() {
        // 2-page budget: page 1 holds three 16 KiB blocks (3 * 16,400 = 49,200 B), leaving
        // 16,336 B in the retiring slab when a fourth 16 KiB block installs page 2.
        // 16,336 = 8,208 + 4,112 + 2,064 + 1,040 + 528 + 272 + 80 + 32 (zero bytes leaked).
        let mut mem = MockMemory::new(2);
        let mut heap = Heap::new();
        let max_small = Layout::from_size_align(16_384, 16).unwrap();

        let mut big_small = Vec::new();
        for i in 0..4 {
            let p = unsafe { heap.alloc(max_small, |n| mem.grow(n)) };
            assert!(!p.is_null());
            unsafe { core::ptr::write_bytes(p, (i + 1) as u8, 16_384) };
            big_small.push(p);
        }
        assert_eq!(mem.used_pages, 2);

        // Allocate the exact recycled classes from the retired 16,336-byte remainder;
        // every allocation must be served from `small_free` without touching page 2's slab.
        let slab_rem_before = heap.slab_rem;
        let expected_payloads = [8_192usize, 4_096, 2_048, 1_024, 512, 256, 64, 16];
        let mut recycled = Vec::new();
        for (idx, &size) in expected_payloads.iter().enumerate() {
            let layout = Layout::from_size_align(size, 16).unwrap();
            let p = unsafe { heap.alloc(layout, |n| mem.grow(n)) };
            assert!(!p.is_null(), "recycled block of size {size} must succeed");
            unsafe { core::ptr::write_bytes(p, (0xa0 + idx) as u8, size) };
            recycled.push((p, size, (0xa0 + idx) as u8));
        }
        assert_eq!(mem.used_pages, 2);
        assert_eq!(
            heap.slab_rem, slab_rem_before,
            "all 16,336 remainder bytes must come from recycled free lists, not the new slab"
        );

        // Verify contents of both live sets stayed uncorrupted, then free everything.
        for (i, p) in big_small.into_iter().enumerate() {
            let slice = unsafe { core::slice::from_raw_parts(p, 16_384) };
            assert!(slice.iter().all(|&b| b == (i + 1) as u8));
            unsafe { heap.dealloc(p) };
        }
        for (p, size, fill) in recycled {
            let slice = unsafe { core::slice::from_raw_parts(p, size) };
            assert!(slice.iter().all(|&b| b == fill));
            unsafe { heap.dealloc(p) };
        }
    }

    #[test]
    #[expect(
        unsafe_code,
        reason = "verifies in-place small/large realloc, shrink, cross-class growth, and OOM"
    )]
    fn realloc_handles_in_place_growth_shrink_cross_class_and_oom() {
        let mut mem = MockMemory::new(4);
        let mut heap = Heap::new();

        // 1. Small in-place growth & shrink within class (32-byte class: 17..=32 bytes).
        let l1 = Layout::from_size_align(20, 8).unwrap();
        let p = unsafe { heap.alloc(l1, |n| mem.grow(n)) };
        assert!(!p.is_null());
        unsafe { core::ptr::write_bytes(p, 0x11, 20) };
        let pages_after_small = mem.used_pages;

        let p_grow_in_class = unsafe { heap.realloc(p, l1, 32, |n| mem.grow(n)) };
        assert_eq!(p_grow_in_class, p, "growth within class must be in-place");
        assert_eq!(unsafe { core::slice::from_raw_parts(p, 20) }, &[0x11; 20]);

        let l2 = Layout::from_size_align(32, 8).unwrap();
        let p_shrink_in_class = unsafe { heap.realloc(p, l2, 8, |n| mem.grow(n)) };
        assert_eq!(
            p_shrink_in_class, p,
            "shrink within small block must be in-place"
        );
        assert_eq!(unsafe { core::slice::from_raw_parts(p, 8) }, &[0x11; 8]);
        assert_eq!(mem.used_pages, pages_after_small);

        // 2. Small cross-class growth (32-byte class -> 128-byte class).
        let l3 = Layout::from_size_align(8, 8).unwrap();
        let p_cross = unsafe { heap.realloc(p, l3, 100, |n| mem.grow(n)) };
        assert!(!p_cross.is_null() && p_cross != p);
        assert_eq!(
            unsafe { core::slice::from_raw_parts(p_cross, 8) },
            &[0x11; 8]
        );
        unsafe { core::ptr::write_bytes(p_cross, 0x22, 100) };

        // 3. Small -> large growth (100 B -> 20 KiB, 1 page).
        let l4 = Layout::from_size_align(100, 8).unwrap();
        let p_large = unsafe { heap.realloc(p_cross, l4, 20_000, |n| mem.grow(n)) };
        assert!(!p_large.is_null());
        assert_eq!(
            unsafe { core::slice::from_raw_parts(p_large, 100) },
            &[0x22; 100]
        );
        unsafe { core::ptr::write_bytes(p_large, 0x33, 20_000) };
        let pages_after_large = mem.used_pages;

        // 4. Large in-place growth & shrink within the same 64 KiB page.
        let l5 = Layout::from_size_align(20_000, 8).unwrap();
        let p_large_grow = unsafe { heap.realloc(p_large, l5, 60_000, |n| mem.grow(n)) };
        assert_eq!(
            p_large_grow, p_large,
            "growth inside 64 KiB page must stay in-place with zero growth"
        );
        assert_eq!(mem.used_pages, pages_after_large);
        assert_eq!(
            unsafe { core::slice::from_raw_parts(p_large, 20_000) },
            &[0x33; 20_000]
        );

        let l6 = Layout::from_size_align(60_000, 8).unwrap();
        let p_large_shrink = unsafe { heap.realloc(p_large, l6, 10_000, |n| mem.grow(n)) };
        assert_eq!(p_large_shrink, p_large);
        assert_eq!(
            unsafe { core::slice::from_raw_parts(p_large, 10_000) },
            &[0x33; 10_000]
        );

        // 5. Large cross-page growth (1 page -> 2 pages), then shrink releasing 1 trailing page.
        let l7 = Layout::from_size_align(10_000, 8).unwrap();
        let p_2p = unsafe { heap.realloc(p_large, l7, 100_000, |n| mem.grow(n)) };
        assert!(!p_2p.is_null());
        assert_eq!(
            unsafe { core::slice::from_raw_parts(p_2p, 10_000) },
            &[0x33; 10_000]
        );
        assert_eq!(mem.used_pages, 4);

        let l8 = Layout::from_size_align(100_000, 8).unwrap();
        let p_2p_shrunk = unsafe { heap.realloc(p_2p, l8, 20_000, |n| mem.grow(n)) };
        assert_eq!(
            p_2p_shrunk, p_2p,
            "multi-page shrink must keep ptr in-place"
        );

        // At the 4-page ceiling (page 1 = small slab, page 2 = freed 1-page block,
        // page 3 = shrunk `p_2p`, page 4 = released trailing page), allocating and
        // retaining TWO 1-page blocks proves the trailing page was genuinely released.
        let l_extra = Layout::from_size_align(20_000, 16).unwrap();
        let extra1 = unsafe { heap.alloc(l_extra, |n| mem.grow(n)) };
        let extra2 = unsafe { heap.alloc(l_extra, |n| mem.grow(n)) };
        assert!(!extra1.is_null() && !extra2.is_null() && extra1 != extra2);
        assert_eq!(mem.used_pages, 4);
        unsafe {
            core::ptr::write_bytes(extra1, 0x44, 20_000);
            core::ptr::write_bytes(extra2, 0x55, 20_000);
        }

        // 6. Attempt to regrow `p_2p` back to 100,000 bytes with all 4 pages occupied:
        // must fail (proving `header.tag` was updated and cannot grow into `extra2`)
        // while preserving all three live allocations intact.
        let l9 = Layout::from_size_align(20_000, 8).unwrap();
        let oom = unsafe { heap.realloc(p_2p, l9, 100_000, |n| mem.grow(n)) };
        assert!(oom.is_null());
        assert_eq!(
            unsafe { core::slice::from_raw_parts(p_2p, 10_000) },
            &[0x33; 10_000]
        );
        assert_eq!(
            unsafe { core::slice::from_raw_parts(extra1, 20_000) },
            &[0x44; 20_000]
        );
        assert_eq!(
            unsafe { core::slice::from_raw_parts(extra2, 20_000) },
            &[0x55; 20_000]
        );

        unsafe {
            heap.dealloc(extra1);
            heap.dealloc(extra2);
            heap.dealloc(p_2p);
        }
    }

    #[test]
    #[expect(
        unsafe_code,
        reason = "verifies 8,080-byte slab remainder avoids 16-byte stub fragmentation"
    )]
    fn retiring_slab_avoids_16_byte_stub_for_seven_8k_blocks() {
        // 7 * 8,208 = 57,456 B, leaving 8,080 B; avoiding the 48+16 split at 64 B
        // carves two 32-byte class-0 blocks instead, reclaiming all 8,080 bytes.
        let mut mem = MockMemory::new(2);
        let mut heap = Heap::new();
        let l8k = Layout::from_size_align(8_192, 16).unwrap();
        let mut blocks = Vec::new();
        for _ in 0..8 {
            let p = unsafe { heap.alloc(l8k, |n| mem.grow(n)) };
            assert!(!p.is_null());
            blocks.push(p);
        }
        assert_eq!(mem.used_pages, 2);
        let slab_rem_before = heap.slab_rem;
        // 8,080 = 4,112 + 2,064 + 1,040 + 528 + 272 + 32 + 32.
        let mut reclaimed = Vec::new();
        for &size in &[4_096usize, 2_048, 1_024, 512, 256, 16, 16] {
            let p =
                unsafe { heap.alloc(Layout::from_size_align(size, 16).unwrap(), |n| mem.grow(n)) };
            assert!(!p.is_null());
            reclaimed.push(p);
        }
        assert_eq!(heap.slab_rem, slab_rem_before);
        for p in blocks.into_iter().chain(reclaimed) {
            unsafe { heap.dealloc(p) };
        }
    }

    #[test]
    #[expect(
        unsafe_code,
        reason = "verifies over-aligned multi-page shrink preserves alignment, releases tail pages, and coalesces"
    )]
    fn over_aligned_multi_page_shrink_preserves_alignment_releases_tail_and_coalesces() {
        let mut mem = MockMemory::new(3);
        let mut heap = Heap::new();

        // 150,000 B at 4096-byte alignment consumes all 3 pages (196,608 B).
        let l_3p = Layout::from_size_align(150_000, 4096).unwrap();
        let p = unsafe { heap.alloc(l_3p, |n| mem.grow(n)) };
        assert!(!p.is_null());
        assert_eq!(p as usize % 4096, 0);
        assert_eq!(mem.used_pages, 3);
        unsafe { core::ptr::write_bytes(p, 0x7a, 150_000) };

        // Shrink to 20,000 B: prefix (4096 B) + 20,000 B fits inside 1 page, releasing 2 tail pages.
        let shrunk = unsafe { heap.realloc(p, l_3p, 20_000, |n| mem.grow(n)) };
        assert_eq!(shrunk, p, "over-aligned shrink must stay in-place");
        assert_eq!(shrunk as usize % 4096, 0);
        assert_eq!(
            unsafe { core::slice::from_raw_parts(shrunk, 20_000) },
            &[0x7a; 20_000]
        );

        // Allocate a 2-page block at the 3-page ceiling, proving both trailing pages were released.
        let l_2p = Layout::from_size_align(100_000, 16).unwrap();
        let tail = unsafe { heap.alloc(l_2p, |n| mem.grow(n)) };
        assert!(!tail.is_null() && tail != p);
        assert_eq!(mem.used_pages, 3);
        unsafe { core::ptr::write_bytes(tail, 0x9c, 100_000) };

        // Regrowing `p` to 150,000 B must fail closed (header updated to 1 page) without
        // corrupting either live allocation.
        let l_1p = Layout::from_size_align(20_000, 4096).unwrap();
        assert!(unsafe { heap.realloc(p, l_1p, 150_000, |n| mem.grow(n)) }.is_null());
        assert_eq!(
            unsafe { core::slice::from_raw_parts(p, 20_000) },
            &[0x7a; 20_000]
        );
        assert_eq!(
            unsafe { core::slice::from_raw_parts(tail, 100_000) },
            &[0x9c; 100_000]
        );

        // Free both blocks and verify they coalesce back into a single 3-page free block.
        unsafe {
            heap.dealloc(tail);
            heap.dealloc(p);
        }
        let coalesced = unsafe { heap.alloc(l_3p, |n| mem.grow(n)) };
        assert!(!coalesced.is_null());
        assert_eq!(coalesced as usize % 4096, 0);
        assert_eq!(mem.used_pages, 3);
        unsafe { heap.dealloc(coalesced) };
    }

    #[test]
    #[expect(
        unsafe_code,
        reason = "verifies realloc with usize::MAX / isize::MAX fails closed for small and large blocks"
    )]
    fn realloc_usize_max_fails_closed_for_small_and_large_blocks() {
        let mut mem = MockMemory::new(4);
        let mut heap = Heap::new();

        let l_small = Layout::from_size_align(32, 8).unwrap();
        let small = unsafe { heap.alloc(l_small, |n| mem.grow(n)) };
        assert!(!small.is_null());
        unsafe { core::ptr::write_bytes(small, 0xab, 32) };

        let l_large = Layout::from_size_align(20_000, 16).unwrap();
        let large = unsafe { heap.alloc(l_large, |n| mem.grow(n)) };
        assert!(!large.is_null());
        unsafe { core::ptr::write_bytes(large, 0xcd, 20_000) };

        for huge in [usize::MAX, isize::MAX as usize] {
            assert!(unsafe { heap.realloc(small, l_small, huge, |n| mem.grow(n)) }.is_null());
            assert!(unsafe { heap.realloc(large, l_large, huge, |n| mem.grow(n)) }.is_null());
            assert_eq!(
                unsafe { core::slice::from_raw_parts(small, 32) },
                &[0xab; 32]
            );
            assert_eq!(
                unsafe { core::slice::from_raw_parts(large, 20_000) },
                &[0xcd; 20_000]
            );
        }

        unsafe {
            heap.dealloc(small);
            heap.dealloc(large);
        }
    }

    #[test]
    fn align_large_payload_checks_header_and_alignment_overflow() {
        assert_eq!(
            align_large_payload(PAGE_SIZE, 16),
            Some(PAGE_SIZE + HEADER_SIZE)
        );
        assert_eq!(align_large_payload(PAGE_SIZE, 4096), Some(PAGE_SIZE + 4096));
        assert_eq!(
            align_large_payload(usize::MAX - (HEADER_SIZE - 1), 16),
            None
        );
        assert_eq!(align_large_payload(usize::MAX - 32, 4096), None);
    }
}
