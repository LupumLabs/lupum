//! Clean-room accelerator fabric link-state routing (NVLink, PCIe, RDMA, Ethernet)
//! for `lupum` (`MIT OR Apache-2.0`).
//!
//! Designed as a protocol-compatible link-state router for `lupum`:
//! - Maintains causal-stamped link-state advertisements across heterogeneous
//!   interconnects (`nvlink`, `pcie`, `rdma`, `ethernet`).
//! - Computes deterministic shortest-path routes (minimizing latency + congestion
//!   penalty) and link-disjoint backup paths for failover.
//! - Supports live link-cut simulation and topology health diagnostics.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Physical accelerator or cluster interconnect transport medium.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FabricMedium {
    /// Intra-node high-bandwidth GPU-to-GPU NVLink.
    Nvlink,
    /// Host/device PCIe Gen5/Gen6 switch fabric.
    Pcie,
    /// InfiniBand / RoCEv2 remote direct memory access.
    Rdma,
    /// Standard data-center Ethernet fabric.
    Ethernet,
}

impl FabricMedium {
    /// Canonical lowercase label.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Nvlink => "nvlink",
            Self::Pcie => "pcie",
            Self::Rdma => "rdma",
            Self::Ethernet => "ethernet",
        }
    }
}

/// Directed causal-stamped link-state advertisement between two fabric nodes.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct FabricLinkAdvert {
    /// Unique link identifier (for example `"nv0-g0-g1"`).
    pub link_id: String,
    /// Source node ID (for example `"gpu-0"`).
    pub from: String,
    /// Destination node ID (for example `"gpu-1"`).
    pub to: String,
    /// Interconnect medium.
    pub medium: FabricMedium,
    /// Peak link bandwidth in Gbps.
    pub bandwidth_gbps: u32,
    /// Base one-way propagation + switch latency in nanoseconds.
    pub latency_ns: u64,
    /// Current utilization in basis points (`0..=10_000`).
    pub utilization_bps: u16,
    /// True when link is operationally up and eligible for forwarding.
    pub up: bool,
    /// Monotonic causal stamp (epoch/sequence) of this advertisement.
    pub causal_stamp: u64,
}

impl FabricLinkAdvert {
    /// Deterministic routing cost incorporating latency and congestion penalty.
    #[must_use]
    pub fn effective_cost_ns(&self) -> u64 {
        let congestion_multiplier = 10_000u64 + u64::from(self.utilization_bps);
        self.latency_ns.saturating_mul(congestion_multiplier) / 10_000
            + (100_000 / u64::from(self.bandwidth_gbps.max(1)))
    }
}

/// Computed multi-hop path across the accelerator fabric.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct FabricPath {
    /// Ordered node IDs from source to destination.
    pub nodes: Vec<String>,
    /// Ordered link IDs traversed.
    pub link_ids: Vec<String>,
    /// Media traversed along each hop.
    pub media: Vec<String>,
    /// Cumulative base latency in nanoseconds.
    pub total_latency_ns: u64,
    /// Effective congestion-adjusted cost in nanoseconds.
    pub total_cost_ns: u64,
    /// Bottleneck (minimum) link bandwidth along the path in Gbps.
    pub bottleneck_bandwidth_gbps: u32,
}

/// Request body for `POST /api/v1/fabric/route`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct FabricRouteRequest {
    /// Source node identifier (for example `"gpu-0"`).
    pub source: String,
    /// Destination node identifier (for example `"gpu-3"`).
    pub destination: String,
    /// Optional simulated failed link IDs to exclude during failover computation.
    #[serde(default)]
    pub exclude_links: Vec<String>,
}

/// Response returned by `POST /api/v1/fabric/route`.
#[derive(Clone, Debug, Serialize)]
pub struct FabricRouteResponse {
    /// Requested source node.
    pub source: String,
    /// Requested destination node.
    pub destination: String,
    /// Primary optimal deterministic shortest path.
    pub primary_path: Option<FabricPath>,
    /// Link-disjoint backup failover path (excluding links used by `primary_path`).
    pub backup_path: Option<FabricPath>,
    /// Number of active links considered.
    pub active_links_considered: usize,
    /// Simulated failed links excluded from this calculation.
    pub excluded_links: Vec<String>,
}

/// Request body for `POST /api/v1/fabric/links/status`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct FabricLinkToggleRequest {
    /// Link ID to update.
    pub link_id: String,
    /// Desired operational state (`true` = up, `false` = cut/down).
    pub up: bool,
    /// Optional updated utilization in basis points (`0..=10_000`).
    #[serde(default)]
    pub utilization_bps: Option<u16>,
}

/// Full topology snapshot returned by `GET /api/v1/fabric/topology`.
#[derive(Clone, Debug, Serialize)]
pub struct FabricTopologySnapshot {
    /// Distinct node IDs in deterministic lexical order.
    pub nodes: Vec<String>,
    /// All link advertisements in deterministic order.
    pub links: Vec<FabricLinkAdvert>,
    /// Count of operationally `up` links.
    pub up_links: usize,
    /// Count of operationally `down` links.
    pub down_links: usize,
    /// Highest causal stamp observed across advertisements.
    pub max_causal_stamp: u64,
}

/// Stateful accelerator fabric link-state database (LSDB).
#[derive(Clone, Debug)]
pub struct FabricRouter {
    links: BTreeMap<String, FabricLinkAdvert>,
}

impl Default for FabricRouter {
    fn default() -> Self {
        let mut links = BTreeMap::new();
        // 4-GPU + 2-Host + Storage cluster across NVLink, PCIe, RDMA, and Ethernet.
        let seed = [
            (
                "nv-0-1",
                "gpu-0",
                "gpu-1",
                FabricMedium::Nvlink,
                900,
                350,
                1800,
            ),
            (
                "nv-1-0",
                "gpu-1",
                "gpu-0",
                FabricMedium::Nvlink,
                900,
                350,
                1800,
            ),
            (
                "nv-2-3",
                "gpu-2",
                "gpu-3",
                FabricMedium::Nvlink,
                900,
                350,
                2100,
            ),
            (
                "nv-3-2",
                "gpu-3",
                "gpu-2",
                FabricMedium::Nvlink,
                900,
                350,
                2100,
            ),
            (
                "pcie-0-h0",
                "gpu-0",
                "host-0",
                FabricMedium::Pcie,
                128,
                950,
                2500,
            ),
            (
                "pcie-h0-0",
                "host-0",
                "gpu-0",
                FabricMedium::Pcie,
                128,
                950,
                2500,
            ),
            (
                "pcie-1-h0",
                "gpu-1",
                "host-0",
                FabricMedium::Pcie,
                128,
                950,
                2200,
            ),
            (
                "pcie-h0-1",
                "host-0",
                "gpu-1",
                FabricMedium::Pcie,
                128,
                950,
                2200,
            ),
            (
                "pcie-2-h1",
                "gpu-2",
                "host-1",
                FabricMedium::Pcie,
                128,
                950,
                2000,
            ),
            (
                "pcie-h1-2",
                "host-1",
                "gpu-2",
                FabricMedium::Pcie,
                128,
                950,
                2000,
            ),
            (
                "pcie-3-h1",
                "gpu-3",
                "host-1",
                FabricMedium::Pcie,
                128,
                950,
                2400,
            ),
            (
                "pcie-h1-3",
                "host-1",
                "gpu-3",
                FabricMedium::Pcie,
                128,
                950,
                2400,
            ),
            (
                "rdma-h0-h1",
                "host-0",
                "host-1",
                FabricMedium::Rdma,
                400,
                1800,
                3200,
            ),
            (
                "rdma-h1-h0",
                "host-1",
                "host-0",
                FabricMedium::Rdma,
                400,
                1800,
                3200,
            ),
            (
                "eth-h0-r2",
                "host-0",
                "storage-edge",
                FabricMedium::Ethernet,
                100,
                4200,
                1500,
            ),
            (
                "eth-r2-h0",
                "storage-edge",
                "host-0",
                FabricMedium::Ethernet,
                100,
                4200,
                1500,
            ),
            (
                "eth-h1-r2",
                "host-1",
                "storage-edge",
                FabricMedium::Ethernet,
                100,
                4200,
                1600,
            ),
            (
                "eth-r2-h1",
                "storage-edge",
                "host-1",
                FabricMedium::Ethernet,
                100,
                4200,
                1600,
            ),
        ];
        for (idx, (id, from, to, medium, bw, lat, util)) in seed.into_iter().enumerate() {
            links.insert(
                id.to_owned(),
                FabricLinkAdvert {
                    link_id: id.to_owned(),
                    from: from.to_owned(),
                    to: to.to_owned(),
                    medium,
                    bandwidth_gbps: bw,
                    latency_ns: lat,
                    utilization_bps: util,
                    up: true,
                    causal_stamp: (idx as u64) + 1,
                },
            );
        }
        Self { links }
    }
}

impl FabricRouter {
    /// Captures the full link-state topology snapshot.
    #[must_use]
    pub fn snapshot(&self) -> FabricTopologySnapshot {
        let mut nodes = BTreeSet::new();
        let mut up_links = 0usize;
        let mut down_links = 0usize;
        let mut max_causal_stamp = 0u64;
        let mut links = Vec::with_capacity(self.links.len());
        for link in self.links.values() {
            nodes.insert(link.from.clone());
            nodes.insert(link.to.clone());
            if link.up {
                up_links += 1;
            } else {
                down_links += 1;
            }
            max_causal_stamp = max_causal_stamp.max(link.causal_stamp);
            links.push(link.clone());
        }
        FabricTopologySnapshot {
            nodes: nodes.into_iter().collect(),
            links,
            up_links,
            down_links,
            max_causal_stamp,
        }
    }

    /// Updates a link's operational state and causal stamp.
    ///
    /// # Errors
    /// Returns an error when `link_id` does not exist or utilization exceeds `10_000`.
    pub fn set_link_status(
        &mut self,
        req: &FabricLinkToggleRequest,
    ) -> Result<FabricLinkAdvert, String> {
        if let Some(u) = req.utilization_bps
            && u > 10_000
        {
            return Err("utilization_bps must be in 0..=10000".into());
        }
        let max_stamp = self
            .links
            .values()
            .map(|l| l.causal_stamp)
            .max()
            .unwrap_or(0);
        let link = self
            .links
            .get_mut(req.link_id.trim())
            .ok_or_else(|| format!("unknown link_id `{}`", req.link_id))?;
        link.up = req.up;
        if let Some(u) = req.utilization_bps {
            link.utilization_bps = u;
        }
        link.causal_stamp = max_stamp.saturating_add(1);
        Ok(link.clone())
    }

    /// Computes primary optimal shortest path and link-disjoint backup failover path.
    ///
    /// # Errors
    /// Refuses empty source/destination or identical endpoints.
    pub fn compute_route(&self, req: &FabricRouteRequest) -> Result<FabricRouteResponse, String> {
        let src = req.source.trim();
        let dst = req.destination.trim();
        if src.is_empty() || dst.is_empty() {
            return Err("source and destination node IDs are required".into());
        }
        if src == dst {
            return Err("source and destination must be distinct nodes".into());
        }
        let excluded: BTreeSet<&str> = req.exclude_links.iter().map(String::as_str).collect();
        let active_links: Vec<&FabricLinkAdvert> = self
            .links
            .values()
            .filter(|l| l.up && !excluded.contains(l.link_id.as_str()))
            .collect();

        let primary_path = dijkstra(&active_links, src, dst, &BTreeSet::new());
        let backup_path = primary_path.as_ref().and_then(|p| {
            let primary_links: BTreeSet<&str> = p.link_ids.iter().map(String::as_str).collect();
            dijkstra(&active_links, src, dst, &primary_links)
        });

        Ok(FabricRouteResponse {
            source: src.to_owned(),
            destination: dst.to_owned(),
            primary_path,
            backup_path,
            active_links_considered: active_links.len(),
            excluded_links: req.exclude_links.clone(),
        })
    }
}

fn dijkstra(
    links: &[&FabricLinkAdvert],
    src: &str,
    dst: &str,
    forbid_links: &BTreeSet<&str>,
) -> Option<FabricPath> {
    let mut dist: BTreeMap<&str, u64> = BTreeMap::new();
    let mut prev: BTreeMap<&str, (&str, &FabricLinkAdvert)> = BTreeMap::new();
    let mut visited: BTreeSet<&str> = BTreeSet::new();

    dist.insert(src, 0);

    loop {
        // Deterministic min-cost selection with lexical tie-break on node ID.
        let next = dist
            .iter()
            .filter(|(node, _)| !visited.contains(*node))
            .min_by(|(na, ca), (nb, cb)| ca.cmp(cb).then_with(|| na.cmp(nb)))
            .map(|(&node, &cost)| (node, cost));
        let Some((u, cost_u)) = next else {
            break;
        };
        if u == dst {
            break;
        }
        visited.insert(u);
        for link in links {
            if link.from != u || forbid_links.contains(link.link_id.as_str()) {
                continue;
            }
            let cand = cost_u.saturating_add(link.effective_cost_ns());
            let v = link.to.as_str();
            let better = dist.get(v).is_none_or(|&cur| cand < cur);
            if better {
                dist.insert(v, cand);
                prev.insert(v, (u, link));
            }
        }
    }

    if !dist.contains_key(dst) {
        return None;
    }

    let mut rev_nodes = vec![dst.to_owned()];
    let mut rev_links = Vec::new();
    let mut cur = dst;
    while cur != src {
        let &(parent, link) = prev.get(cur)?;
        rev_links.push(link);
        rev_nodes.push(parent.to_owned());
        cur = parent;
    }
    rev_nodes.reverse();
    rev_links.reverse();

    let total_latency_ns = rev_links.iter().map(|l| l.latency_ns).sum();
    let total_cost_ns = rev_links.iter().map(|l| l.effective_cost_ns()).sum();
    let bottleneck_bandwidth_gbps = rev_links
        .iter()
        .map(|l| l.bandwidth_gbps)
        .min()
        .unwrap_or(0);

    Some(FabricPath {
        nodes: rev_nodes,
        link_ids: rev_links.iter().map(|l| l.link_id.clone()).collect(),
        media: rev_links
            .iter()
            .map(|l| l.medium.as_str().to_owned())
            .collect(),
        total_latency_ns,
        total_cost_ns,
        bottleneck_bandwidth_gbps,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn computes_shortest_rdma_path_and_ethernet_failover_backup() {
        let router = FabricRouter::default();
        let res = router
            .compute_route(&FabricRouteRequest {
                source: "gpu-0".into(),
                destination: "gpu-3".into(),
                exclude_links: vec![],
            })
            .expect("route computes");
        let primary = res.primary_path.expect("primary route via rdma");
        assert!(primary.link_ids.iter().any(|l| l == "rdma-h0-h1"));
        let backup = res.backup_path.expect("disjoint failover via storage-edge");
        assert!(backup.link_ids.iter().any(|l| l == "eth-h0-r2"));
        assert!(backup.total_latency_ns > primary.total_latency_ns);
    }

    #[test]
    fn link_cut_reroutes_deterministically() {
        let mut router = FabricRouter::default();
        router
            .set_link_status(&FabricLinkToggleRequest {
                link_id: "rdma-h0-h1".into(),
                up: false,
                utilization_bps: None,
            })
            .expect("cut rdma link");
        let res = router
            .compute_route(&FabricRouteRequest {
                source: "gpu-0".into(),
                destination: "gpu-3".into(),
                exclude_links: vec![],
            })
            .expect("failover computes");
        let primary = res.primary_path.expect("rerouted via ethernet");
        assert!(primary.link_ids.iter().any(|l| l == "eth-h0-r2"));
    }
}
