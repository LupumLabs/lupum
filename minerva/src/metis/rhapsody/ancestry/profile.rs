//! Structural accounting for the ancestry coordinate.

/// Complete structural accounting.
///
/// Container allocator overhead is allocator-specific. Every retained element
/// that drives it is counted here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct AncestryProfile {
    /// Woven identities with reserved coordinate nodes.
    pub resident_nodes: usize,
    /// Allocated node arena slots, including the synthetic root.
    pub node_capacity: usize,
    /// Resident 64-dot address pages.
    pub address_pages: usize,
    /// Address slots per resident page.
    pub address_page_capacity: usize,
    /// Dense-prefix page slots across station fibers.
    pub address_prefix_slots: usize,
    /// Allocated dense-prefix page slots across station fibers.
    pub address_prefix_capacity: usize,
    /// Sparse address pages above station prefixes.
    pub address_exception_pages: usize,
    /// Stations retaining at least one address fiber.
    pub station_fibers: usize,
    /// Reusable node slots retained after removal.
    pub free_nodes: usize,
    /// Allocated reusable-node slots.
    pub free_node_capacity: usize,
}
