//! Capability-gated concurrent event archive and minimal S3-compatible object
//! storage (`lupum::plethos`, `MIT OR Apache-2.0`).
//!
//! Architectural invariants (aligned with `plethos::pinax`):
//! - **Append-only Pinax archive:** Every object `PUT` and `DELETE` appends an
//!   immutable event stamped with `(station_id, seq)` and a keyed capability token.
//! - **Order-independent multiset synopsis:** Every archived event's 256-bit SHA-256
//!   digest folds via commutative wrapping 64-bit lane addition into a 32-byte
//!   synopsis commitment, so replicas holding the same event set in any arrival
//!   order compute the identical synopsis hex digest.
//! - **Slim S3-compatible API:** Supports bucket listing (`ListAllMyBucketsResult`),
//!   ListObjectsV2 (`ListBucketResult`), `PUT`/`GET`/`HEAD`/`DELETE` with standard
//!   `ETag`, `x-amz-version-id`, `x-plethos-capability-token`, and
//!   `x-plethos-synopsis-sha256` headers.
//! - **Bounded & crash-safe:** Enforces strict bucket/key path validation, per-object
//!   byte ceilings, total object caps, and optional crash-safe durable persistence
//!   (`blobs/<sha256>` + fsynced `pinax-events.jsonl`).

use std::collections::{BTreeMap, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

/// Default station identifier stamped onto local Pinax archive events.
pub const DEFAULT_PLETHOS_STATION_ID: &str = "lupum-pinax-01";

/// Default upper bound on active live objects retained across all buckets.
pub const DEFAULT_MAX_PLETHOS_OBJECTS: usize = 256;

/// Default maximum payload bytes per stored object (64 KiB).
pub const DEFAULT_MAX_OBJECT_BYTES: usize = 64 * 1024;

/// Maximum Pinax archive events retained in memory.
pub const MAX_PLETHOS_EVENTS: usize = 2_048;

/// Built-in default buckets provisioned on startup.
pub const DEFAULT_BUCKETS: [&str; 3] = ["lupum-artifacts", "lupum-rlvr", "lupum-audits"];

/// Default hot cache entry ceiling.
pub const DEFAULT_CACHE_MAX_ENTRIES: usize = 128;

/// Default hot cache byte ceiling (4 MiB).
pub const DEFAULT_CACHE_MAX_BYTES: usize = 4 * 1024 * 1024;

/// Default hot cache TTL in seconds (5 minutes).
pub const DEFAULT_CACHE_TTL_SECS: u64 = 300;

/// Declarative Cloudflare R2 / S3-compatible remote storage backend configuration.
///
/// Secrets are never stored inline: credentials are loaded strictly from environment
/// variables named by `access_key_id_env` and `secret_access_key_env`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct R2RemoteConfig {
    /// S3-compatible HTTPS (or local test HTTP) endpoint, for example
    /// `"https://<account_id>.r2.cloudflarestorage.com"`.
    pub endpoint: String,
    /// Target R2 bucket name.
    pub bucket: String,
    /// SigV4 signing region (Cloudflare R2 uses `"auto"`).
    #[serde(default = "default_r2_region")]
    pub region: String,
    /// Optional key prefix inside the remote R2 bucket (for example `"lupum/"`).
    #[serde(default)]
    pub key_prefix: String,
    /// Environment variable holding the R2 Access Key ID.
    #[serde(default = "default_r2_access_key_env")]
    pub access_key_id_env: String,
    /// Environment variable holding the R2 Secret Access Key.
    #[serde(default = "default_r2_secret_key_env")]
    pub secret_access_key_env: String,
    /// Mirror `PUT` writes through to R2 (default `true`).
    #[serde(default = "default_true")]
    pub write_through: bool,
    /// On local cache/store miss, backfill objects from R2 (default `true`).
    #[serde(default = "default_true")]
    pub read_through: bool,
    /// Upstream HTTP timeout in milliseconds.
    #[serde(default = "default_r2_timeout_ms")]
    pub timeout_ms: u64,
}

fn default_r2_region() -> String {
    "auto".to_owned()
}
fn default_r2_access_key_env() -> String {
    "LUPUM_R2_ACCESS_KEY_ID".to_owned()
}
fn default_r2_secret_key_env() -> String {
    "LUPUM_R2_SECRET_ACCESS_KEY".to_owned()
}
const fn default_true() -> bool {
    true
}
const fn default_r2_timeout_ms() -> u64 {
    8_000
}

impl R2RemoteConfig {
    /// Constructs an [`R2RemoteConfig`] from standard `LUPUM_R2_*` environment variables
    /// when `LUPUM_R2_ENDPOINT` and `LUPUM_R2_BUCKET` are both set.
    #[must_use]
    pub fn from_env() -> Option<Self> {
        let endpoint = std::env::var("LUPUM_R2_ENDPOINT").ok()?;
        let bucket = std::env::var("LUPUM_R2_BUCKET").ok()?;
        if endpoint.trim().is_empty() || bucket.trim().is_empty() {
            return None;
        }
        let region = std::env::var("LUPUM_R2_REGION")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .unwrap_or_else(default_r2_region);
        let key_prefix = std::env::var("LUPUM_R2_PREFIX").unwrap_or_default();
        Some(Self {
            endpoint: endpoint.trim().trim_end_matches('/').to_owned(),
            bucket: bucket.trim().to_owned(),
            region,
            key_prefix,
            access_key_id_env: default_r2_access_key_env(),
            secret_access_key_env: default_r2_secret_key_env(),
            write_through: true,
            read_through: true,
            timeout_ms: default_r2_timeout_ms(),
        })
    }
}

/// Configuration for the gateway's [`PlethosObjectStore`] and tiered LRU cache.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PlethosConfig {
    /// Immutable archive / station identifier stamped onto Pinax events.
    #[serde(default = "default_plethos_station_id")]
    pub station_id: String,
    /// Hard upper bound on active stored objects across all buckets.
    #[serde(default = "default_max_plethos_objects")]
    pub max_objects: usize,
    /// Hard upper bound on bytes per object.
    #[serde(default = "default_max_object_bytes")]
    pub max_object_bytes: usize,
    /// Optional local directory for crash-safe blob + `pinax-events.jsonl` persistence.
    #[serde(default)]
    pub storage_dir: Option<PathBuf>,
    /// Pre-seed a small demonstration manifest artifact on fresh startup.
    #[serde(default)]
    pub seed_demo_objects: bool,
    /// Maximum entries held in the hot in-memory LRU object cache.
    #[serde(default = "default_cache_max_entries")]
    pub cache_max_entries: usize,
    /// Maximum cumulative bytes held in the hot in-memory LRU object cache.
    #[serde(default = "default_cache_max_bytes")]
    pub cache_max_bytes: usize,
    /// Hot cache TTL in seconds (`>= 5`).
    #[serde(default = "default_cache_ttl_secs")]
    pub cache_ttl_secs: u64,
    /// Optional Cloudflare R2 / S3-compatible remote backing store.
    #[serde(default)]
    pub r2: Option<R2RemoteConfig>,
}

fn default_plethos_station_id() -> String {
    DEFAULT_PLETHOS_STATION_ID.to_owned()
}
const fn default_max_plethos_objects() -> usize {
    DEFAULT_MAX_PLETHOS_OBJECTS
}
const fn default_max_object_bytes() -> usize {
    DEFAULT_MAX_OBJECT_BYTES
}
const fn default_cache_max_entries() -> usize {
    DEFAULT_CACHE_MAX_ENTRIES
}
const fn default_cache_max_bytes() -> usize {
    DEFAULT_CACHE_MAX_BYTES
}
const fn default_cache_ttl_secs() -> u64 {
    DEFAULT_CACHE_TTL_SECS
}

impl Default for PlethosConfig {
    fn default() -> Self {
        Self {
            station_id: default_plethos_station_id(),
            max_objects: default_max_plethos_objects(),
            max_object_bytes: default_max_object_bytes(),
            storage_dir: None,
            seed_demo_objects: false,
            cache_max_entries: default_cache_max_entries(),
            cache_max_bytes: default_cache_max_bytes(),
            cache_ttl_secs: default_cache_ttl_secs(),
            r2: None,
        }
    }
}

/// Cache tier disposition reported via `x-lupum-cache` on `GET` and `HEAD`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "SCREAMING-KEBAB-CASE")]
pub enum CacheOutcome {
    /// Served directly from hot in-memory LRU cache within TTL.
    Hit,
    /// Cache miss satisfied from local durable Pinax store and promoted into hot cache.
    MissLocal,
    /// Cache and local miss satisfied via SigV4 read-through backfill from Cloudflare R2.
    MissR2Backfill,
}

impl CacheOutcome {
    /// Header value emitted on `x-lupum-cache`.
    #[must_use]
    pub const fn as_header_value(self) -> &'static str {
        match self {
            Self::Hit => "HIT",
            Self::MissLocal => "MISS-LOCAL",
            Self::MissR2Backfill => "MISS-R2-BACKFILL",
        }
    }
}

/// Live telemetry for Plethos tiered caching and Cloudflare R2 replication.
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize)]
pub struct PlethosCacheTelemetry {
    /// Configured hot cache entry ceiling.
    pub max_entries: usize,
    /// Configured hot cache byte ceiling.
    pub max_bytes: usize,
    /// Configured hot cache TTL in seconds.
    pub ttl_secs: u64,
    /// Current hot cache entries.
    pub cached_entries: usize,
    /// Current hot cache payload bytes.
    pub cached_bytes: usize,
    /// Cumulative hot cache hits.
    pub hits: u64,
    /// Cumulative hot cache misses satisfied locally.
    pub local_misses: u64,
    /// Cumulative read-through backfills fetched from Cloudflare R2.
    pub r2_backfills: u64,
    /// Cumulative write-through `PUT`s synced to Cloudflare R2.
    pub r2_writes: u64,
    /// Cumulative `DELETE`s propagated to Cloudflare R2.
    pub r2_deletes: u64,
    /// Cumulative upstream R2 transport or status errors.
    pub r2_errors: u64,
    /// Cumulative LRU/TTL cache evictions.
    pub evictions: u64,
    /// Cache hit ratio in basis points (`0..=10_000`).
    pub hit_rate_bps: u32,
}

/// Event kind recorded in the append-only Pinax event archive.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PlethosEventKind {
    /// Object created or overwritten with content-addressed SHA-256 payload.
    PutObject,
    /// Object tombstoned (removed from active bucket view; history preserved).
    DeleteObject,
}

/// Immutable append-only event recorded in the Plethos Pinax archive.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct PlethosArchiveEvent {
    /// Originating station identifier.
    pub station_id: String,
    /// Monotonic per-station sequence number (`>= 1`).
    pub seq: u64,
    /// Event kind (`put_object` or `delete_object`).
    pub kind: PlethosEventKind,
    /// Target S3 bucket name.
    pub bucket: String,
    /// Validated S3 object key.
    pub key: String,
    /// MIME content type.
    pub content_type: String,
    /// Optional data-classification tag (`public`, `internal`, `confidential`, `restricted`).
    pub classification: String,
    /// Payload size in bytes (`0` for delete tombstones).
    pub size_bytes: usize,
    /// SHA-256 hex digest of object bytes (or empty payload digest for tombstones).
    pub content_sha256: String,
    /// Canonical SHA-256 digest of this event frame (folded into the multiset synopsis).
    pub event_sha256: String,
    /// Keyed Pinax capability token attesting archive admission.
    pub capability_token: String,
}

/// Active S3 object metadata entry returned by listing and `HEAD` operations.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PlethosObjectMeta {
    /// Bucket name.
    pub bucket: String,
    /// Object key.
    pub key: String,
    /// MIME content type.
    pub content_type: String,
    /// Governance classification label.
    pub classification: String,
    /// Payload byte length.
    pub size_bytes: usize,
    /// Quoted S3 ETag (`"<sha256>"`).
    pub etag: String,
    /// Raw SHA-256 hex digest of the object payload.
    pub content_sha256: String,
    /// Pinax version identifier (`"<station_id>-<seq>"`).
    pub version_id: String,
    /// Keyed Pinax capability token.
    pub capability_token: String,
    /// Monotonic Pinax sequence number of the latest mutation.
    pub seq: u64,
}

/// Complete retrieved object (metadata + raw bytes).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlethosObject {
    /// Object metadata.
    pub meta: PlethosObjectMeta,
    /// Raw payload bytes.
    pub bytes: Vec<u8>,
}

/// Bucket summary entry.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PlethosBucketSummary {
    /// Bucket name.
    pub name: String,
    /// Active object count in this bucket.
    pub object_count: usize,
    /// Cumulative active object bytes in this bucket.
    pub total_bytes: usize,
}

/// Order-independent multiset synopsis & Pinax archive status (`GET /v1/plethos/synopsis`).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PlethosSynopsisReport {
    /// Station / archive identifier.
    pub station_id: String,
    /// Latest local sequence number (`0` when empty).
    pub head_seq: u64,
    /// Total active objects across all buckets.
    pub active_objects: usize,
    /// Total active object payload bytes across all buckets.
    pub total_active_bytes: usize,
    /// Total Pinax archive events (including tombstones).
    pub total_events: usize,
    /// Order-independent 256-bit multiset synopsis hex digest over all archived events.
    pub synopsis_sha256: String,
    /// Live hot LRU cache and R2 tiering telemetry.
    pub cache: PlethosCacheTelemetry,
    /// True iff a Cloudflare R2 / S3 remote backend is configured and active.
    pub r2_configured: bool,
    /// Configured R2 bucket name (redacted: never includes access keys).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub r2_bucket: Option<String>,
    /// Configured R2 endpoint host (redacted).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub r2_endpoint_host: Option<String>,
    /// Active bucket summaries.
    pub buckets: Vec<PlethosBucketSummary>,
}

/// Result of a `ListObjectsV2` query on one bucket.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ListObjectsResult {
    /// Bucket queried.
    pub bucket: String,
    /// Optional prefix filter applied.
    pub prefix: String,
    /// Maximum keys requested.
    pub max_keys: usize,
    /// True iff more objects matched beyond `max_keys`.
    pub is_truncated: bool,
    /// Order-independent archive synopsis digest at list time.
    pub synopsis_sha256: String,
    /// Matching objects ordered lexicographically by `key`.
    pub contents: Vec<PlethosObjectMeta>,
}

/// Validates an S3-compatible bucket name (`3..=63` lowercase alphanumeric + hyphen).
pub fn validate_bucket_name(bucket: &str) -> Result<(), String> {
    if bucket.len() < 3 || bucket.len() > 63 {
        return Err(format!(
            "bucket name `{bucket}` must be 3..=63 characters long"
        ));
    }
    let bytes = bucket.as_bytes();
    if !bytes[0].is_ascii_lowercase() && !bytes[0].is_ascii_digit() {
        return Err("bucket name must start with lowercase letter or digit".into());
    }
    if !bytes[bytes.len() - 1].is_ascii_lowercase() && !bytes[bytes.len() - 1].is_ascii_digit() {
        return Err("bucket name must end with lowercase letter or digit".into());
    }
    if !bytes
        .iter()
        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'-')
    {
        return Err("bucket name may contain only lowercase letters, digits, and `-`".into());
    }
    Ok(())
}

/// Validates an S3 object key fail-closed against path traversal and control characters.
pub fn validate_object_key(key: &str) -> Result<String, String> {
    let trimmed = key.trim_start_matches('/');
    if trimmed.is_empty() || trimmed.len() > 256 {
        return Err("object key must be 1..=256 characters".into());
    }
    if trimmed.contains("..") || trimmed.contains('\\') || trimmed.chars().any(char::is_control) {
        return Err(
            "object key contains forbidden traversal (`..`, `\\`) or control characters".into(),
        );
    }
    if trimmed.split('/').any(str::is_empty) {
        return Err("object key must not contain empty path segments (`//`)".into());
    }
    Ok(trimmed.to_owned())
}

/// Computes an order-independent 256-bit multiset synopsis over a set of 64-hex event digests
/// using commutative wrapping 64-bit lane addition (invariant under arbitrary event permutation).
#[must_use]
pub fn compute_multiset_synopsis<'a, I>(event_digests: I) -> String
where
    I: IntoIterator<Item = &'a str>,
{
    let mut acc = [0u64; 4];
    for hex in event_digests {
        if let Some(bytes) = decode_hex_32(hex) {
            let (chunks, _) = bytes.as_chunks::<8>();
            for (lane, chunk) in acc.iter_mut().zip(chunks) {
                *lane = lane.wrapping_add(u64::from_le_bytes(*chunk));
            }
        }
    }
    let mut out = [0u8; 32];
    for (i, lane) in acc.iter().enumerate() {
        out[i * 8..(i + 1) * 8].copy_from_slice(&lane.to_le_bytes());
    }
    hex_digest(&out)
}

/// Computes a keyed Pinax capability token for an archive event.
#[must_use]
pub fn compute_capability_token(
    archive_key: &[u8; 32],
    station_id: &str,
    seq: u64,
    event_sha256: &str,
) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.plethos.cap.v1\0");
    hasher.update(archive_key);
    hasher.update(station_id.as_bytes());
    hasher.update(b"\0");
    hasher.update(seq.to_be_bytes());
    hasher.update(event_sha256.as_bytes());
    let digest = hasher.finalize();
    // 16-byte (32-hex) compact capability token matching pinax token shape.
    hex_digest(&digest[..16])
}

/// Renders an S3-compatible `ListAllMyBucketsResult` XML document.
#[must_use]
pub fn render_list_buckets_xml(station_id: &str, buckets: &[PlethosBucketSummary]) -> String {
    let mut xml = String::from(
        "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<ListAllMyBucketsResult xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\"><Owner><ID>",
    );
    xml.push_str(&escape_xml(station_id));
    xml.push_str("</ID><DisplayName>lupum-plethos</DisplayName></Owner><Buckets>");
    for b in buckets {
        xml.push_str("<Bucket><Name>");
        xml.push_str(&escape_xml(&b.name));
        xml.push_str("</Name><CreationDate>2026-12-16T00:00:00.000Z</CreationDate></Bucket>");
    }
    xml.push_str("</Buckets></ListAllMyBucketsResult>");
    xml
}

/// Renders an S3-compatible `ListBucketResult` (ListObjectsV2) XML document.
#[must_use]
pub fn render_list_objects_v2_xml(list: &ListObjectsResult) -> String {
    let mut xml = String::from(
        "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<ListBucketResult xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\">",
    );
    xml.push_str("<Name>");
    xml.push_str(&escape_xml(&list.bucket));
    xml.push_str("</Name><Prefix>");
    xml.push_str(&escape_xml(&list.prefix));
    xml.push_str("</Prefix><KeyCount>");
    xml.push_str(&list.contents.len().to_string());
    xml.push_str("</KeyCount><MaxKeys>");
    xml.push_str(&list.max_keys.to_string());
    xml.push_str("</MaxKeys><IsTruncated>");
    xml.push_str(if list.is_truncated { "true" } else { "false" });
    xml.push_str("</IsTruncated>");
    for obj in &list.contents {
        xml.push_str("<Contents><Key>");
        xml.push_str(&escape_xml(&obj.key));
        xml.push_str("</Key><LastModified>2026-12-16T00:00:00.000Z</LastModified><ETag>");
        xml.push_str(&escape_xml(&obj.etag));
        xml.push_str("</ETag><Size>");
        xml.push_str(&obj.size_bytes.to_string());
        xml.push_str("</Size><StorageClass>PLETHOS_PINAX</StorageClass></Contents>");
    }
    xml.push_str("</ListBucketResult>");
    xml
}

#[derive(Clone, Debug)]
struct CachedObjectEntry {
    object: PlethosObject,
    inserted_at: Instant,
    last_access_tick: u64,
}

/// Bounded capability-gated Pinax archive, tiered LRU cache, and S3-compatible object store.
#[derive(Clone)]
pub struct PlethosObjectStore {
    station_id: String,
    archive_key: [u8; 32],
    max_objects: usize,
    max_object_bytes: usize,
    storage_dir: Option<PathBuf>,
    buckets: std::collections::BTreeSet<String>,
    objects: BTreeMap<(String, String), PlethosObject>,
    events: VecDeque<PlethosArchiveEvent>,
    next_seq: u64,
    synopsis_lanes: [u64; 4],
    cache_max_entries: usize,
    cache_max_bytes: usize,
    cache_ttl: Duration,
    hot_cache: BTreeMap<(String, String), CachedObjectEntry>,
    cache_bytes: usize,
    cache_access_clock: u64,
    cache_hits: u64,
    cache_local_misses: u64,
    cache_r2_backfills: u64,
    cache_r2_writes: u64,
    cache_r2_deletes: u64,
    cache_r2_errors: u64,
    cache_evictions: u64,
    r2_configured: bool,
    r2_bucket: Option<String>,
    r2_endpoint_host: Option<String>,
}

impl std::fmt::Debug for PlethosObjectStore {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PlethosObjectStore")
            .field("station_id", &self.station_id)
            .field("archive_key", &"<redacted>")
            .field("max_objects", &self.max_objects)
            .field("max_object_bytes", &self.max_object_bytes)
            .field("storage_dir", &self.storage_dir)
            .field("bucket_count", &self.buckets.len())
            .field("object_count", &self.objects.len())
            .field("event_count", &self.events.len())
            .field("next_seq", &self.next_seq)
            .field("r2_configured", &self.r2_configured)
            .field("r2_bucket", &self.r2_bucket)
            .field("r2_endpoint_host", &self.r2_endpoint_host)
            .finish()
    }
}

impl PlethosObjectStore {
    /// Opens an in-memory or durable [`PlethosObjectStore`] from `config`.
    pub fn open(config: PlethosConfig) -> Result<Self, String> {
        let station_id = if config.station_id.trim().is_empty() {
            DEFAULT_PLETHOS_STATION_ID.to_owned()
        } else {
            config.station_id.trim().chars().take(64).collect()
        };
        let mut key_hasher = Sha256::new();
        key_hasher.update(b"lupum.plethos.archive_root.v1\0");
        key_hasher.update(station_id.as_bytes());
        let key_digest = key_hasher.finalize();
        let mut archive_key = [0u8; 32];
        archive_key.copy_from_slice(&key_digest);

        let mut buckets = std::collections::BTreeSet::new();
        for b in DEFAULT_BUCKETS {
            buckets.insert(b.to_owned());
        }

        let mut store = Self {
            station_id,
            archive_key,
            max_objects: config.max_objects.clamp(16, 4_096),
            max_object_bytes: config.max_object_bytes.clamp(1024, 1024 * 1024),
            storage_dir: None,
            buckets,
            objects: BTreeMap::new(),
            events: VecDeque::new(),
            next_seq: 1,
            synopsis_lanes: [0u64; 4],
            cache_max_entries: config.cache_max_entries.clamp(8, 2_048),
            cache_max_bytes: config.cache_max_bytes.clamp(16 * 1024, 64 * 1024 * 1024),
            cache_ttl: Duration::from_secs(config.cache_ttl_secs.clamp(5, 86_400)),
            hot_cache: BTreeMap::new(),
            cache_bytes: 0,
            cache_access_clock: 0,
            cache_hits: 0,
            cache_local_misses: 0,
            cache_r2_backfills: 0,
            cache_r2_writes: 0,
            cache_r2_deletes: 0,
            cache_r2_errors: 0,
            cache_evictions: 0,
            r2_configured: false,
            r2_bucket: None,
            r2_endpoint_host: None,
        };

        if let Some(ref dir) = config.storage_dir {
            std::fs::create_dir_all(dir.join("blobs")).map_err(|e| {
                format!(
                    "failed to create plethos storage dir {}: {e}",
                    dir.display()
                )
            })?;
            store.replay_dir(dir)?;
            store.storage_dir = Some(dir.clone());
        }

        if store.events.is_empty() && config.seed_demo_objects {
            let manifest = serde_json::json!({
                "service": "lupum",
                "storage": "plethos-pinax-s3",
                "license": "MIT OR Apache-2.0",
                "buckets": DEFAULT_BUCKETS,
                "capabilities": ["s3_put_get_head_delete", "list_objects_v2", "multiset_synopsis", "capability_tokens"]
            })
            .to_string();
            let _ = store.put_object(
                "lupum-artifacts",
                "manifests/gateway-capabilities.json",
                "application/json",
                "public",
                manifest.into_bytes(),
            )?;
        }

        Ok(store)
    }

    fn replay_dir(&mut self, dir: &Path) -> Result<(), String> {
        let log_path = dir.join("pinax-events.jsonl");
        if !log_path.exists() {
            return Ok(());
        }
        let file = File::open(&log_path)
            .map_err(|e| format!("failed to open {}: {e}", log_path.display()))?;
        let reader = BufReader::new(file);
        for (idx, line_res) in reader.lines().enumerate() {
            let line = line_res.map_err(|e| {
                format!(
                    "failed to read {} line {}: {e}",
                    log_path.display(),
                    idx + 1
                )
            })?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let ev: PlethosArchiveEvent = serde_json::from_str(trimmed).map_err(|e| {
                format!(
                    "corrupt plethos event {} line {}: {e}",
                    log_path.display(),
                    idx + 1
                )
            })?;
            let expected_ev_sha = compute_event_sha256(
                &ev.station_id,
                ev.seq,
                ev.kind,
                &ev.bucket,
                &ev.key,
                &ev.content_sha256,
                ev.size_bytes,
            );
            if ev.event_sha256 != expected_ev_sha {
                return Err(format!(
                    "plethos event #{} SHA-256 integrity mismatch in {}",
                    ev.seq,
                    log_path.display()
                ));
            }
            self.buckets.insert(ev.bucket.clone());
            match ev.kind {
                PlethosEventKind::PutObject => {
                    let blob_path = dir.join("blobs").join(&ev.content_sha256);
                    let bytes = std::fs::read(&blob_path).map_err(|e| {
                        format!(
                            "missing plethos blob {} for event #{}: {e}",
                            blob_path.display(),
                            ev.seq
                        )
                    })?;
                    let actual_sha = sha256_bytes_hex(&bytes);
                    if actual_sha != ev.content_sha256 {
                        return Err(format!(
                            "plethos blob {} SHA-256 mismatch (expected {}, got {actual_sha})",
                            blob_path.display(),
                            ev.content_sha256
                        ));
                    }
                    let meta = meta_from_event(&ev);
                    self.objects.insert(
                        (ev.bucket.clone(), ev.key.clone()),
                        PlethosObject { meta, bytes },
                    );
                }
                PlethosEventKind::DeleteObject => {
                    self.objects.remove(&(ev.bucket.clone(), ev.key.clone()));
                }
            }
            self.fold_event_into_synopsis(&ev.event_sha256);
            self.next_seq = self.next_seq.max(ev.seq.saturating_add(1));
            if self.events.len() >= MAX_PLETHOS_EVENTS {
                self.events.pop_front();
            }
            self.events.push_back(ev);
        }
        Ok(())
    }

    fn persist_blob_and_event(
        &self,
        bytes: Option<&[u8]>,
        ev: &PlethosArchiveEvent,
    ) -> Result<(), String> {
        let Some(ref dir) = self.storage_dir else {
            return Ok(());
        };
        if let Some(payload) = bytes {
            let blob_path = dir.join("blobs").join(&ev.content_sha256);
            if !blob_path.exists() {
                let mut f = File::create(&blob_path).map_err(|e| {
                    format!("failed to write plethos blob {}: {e}", blob_path.display())
                })?;
                f.write_all(payload).map_err(|e| {
                    format!("failed to write plethos blob {}: {e}", blob_path.display())
                })?;
                f.sync_data().map_err(|e| {
                    format!("failed to fsync plethos blob {}: {e}", blob_path.display())
                })?;
            }
        }
        let log_path = dir.join("pinax-events.jsonl");
        let mut line = serde_json::to_string(ev)
            .map_err(|e| format!("failed to serialize plethos event: {e}"))?;
        line.push('\n');
        let mut log = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&log_path)
            .map_err(|e| format!("failed to open {}: {e}", log_path.display()))?;
        log.write_all(line.as_bytes())
            .map_err(|e| format!("failed to append {}: {e}", log_path.display()))?;
        log.sync_data()
            .map_err(|e| format!("failed to fsync {}: {e}", log_path.display()))?;
        Ok(())
    }

    fn fold_event_into_synopsis(&mut self, event_sha256: &str) {
        if let Some(bytes) = decode_hex_32(event_sha256) {
            let (chunks, _) = bytes.as_chunks::<8>();
            for (lane, chunk) in self.synopsis_lanes.iter_mut().zip(chunks) {
                *lane = lane.wrapping_add(u64::from_le_bytes(*chunk));
            }
        }
    }

    /// Current order-independent 256-bit multiset synopsis hex digest.
    #[must_use]
    pub fn synopsis_sha256(&self) -> String {
        let mut out = [0u8; 32];
        for (i, lane) in self.synopsis_lanes.iter().enumerate() {
            out[i * 8..(i + 1) * 8].copy_from_slice(&lane.to_le_bytes());
        }
        hex_digest(&out)
    }

    /// Stores or overwrites an object in `bucket/key`, appending an immutable Pinax event.
    pub fn put_object(
        &mut self,
        bucket: &str,
        key: &str,
        content_type: &str,
        classification: &str,
        bytes: Vec<u8>,
    ) -> Result<(PlethosObjectMeta, String), String> {
        validate_bucket_name(bucket)?;
        let normalized_key = validate_object_key(key)?;
        if bytes.len() > self.max_object_bytes {
            return Err(format!(
                "object size {} bytes exceeds max_object_bytes {}",
                bytes.len(),
                self.max_object_bytes
            ));
        }
        let map_key = (bucket.to_owned(), normalized_key.clone());
        if !self.objects.contains_key(&map_key) && self.objects.len() >= self.max_objects {
            return Err(format!(
                "plethos object store capacity reached ({} active objects)",
                self.max_objects
            ));
        }
        let ct: String = content_type
            .trim()
            .chars()
            .filter(|c| !c.is_control())
            .take(96)
            .collect();
        let resolved_ct = if ct.is_empty() {
            "application/octet-stream".to_owned()
        } else {
            ct
        };
        let cls: String = classification
            .trim()
            .to_ascii_lowercase()
            .chars()
            .filter(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '-')
            .take(32)
            .collect();
        let resolved_cls = if cls.is_empty() {
            "internal".to_owned()
        } else {
            cls
        };

        let seq = self.next_seq;
        let content_sha256 = sha256_bytes_hex(&bytes);
        let event_sha256 = compute_event_sha256(
            &self.station_id,
            seq,
            PlethosEventKind::PutObject,
            bucket,
            &normalized_key,
            &content_sha256,
            bytes.len(),
        );
        let capability_token =
            compute_capability_token(&self.archive_key, &self.station_id, seq, &event_sha256);
        let ev = PlethosArchiveEvent {
            station_id: self.station_id.clone(),
            seq,
            kind: PlethosEventKind::PutObject,
            bucket: bucket.to_owned(),
            key: normalized_key,
            content_type: resolved_ct,
            classification: resolved_cls,
            size_bytes: bytes.len(),
            content_sha256,
            event_sha256: event_sha256.clone(),
            capability_token,
        };

        self.persist_blob_and_event(Some(&bytes), &ev)?;

        self.buckets.insert(bucket.to_owned());
        let meta = meta_from_event(&ev);
        let obj = PlethosObject {
            meta: meta.clone(),
            bytes,
        };
        self.objects.insert(map_key.clone(), obj.clone());
        self.cache_insert(map_key, obj);
        self.fold_event_into_synopsis(&event_sha256);
        self.next_seq = seq.saturating_add(1);
        if self.events.len() >= MAX_PLETHOS_EVENTS {
            self.events.pop_front();
        }
        self.events.push_back(ev);

        Ok((meta, self.synopsis_sha256()))
    }

    /// Marks the active R2 backend metadata (redacted host + bucket) on this store.
    pub fn set_r2_status(
        &mut self,
        configured: bool,
        bucket: Option<String>,
        endpoint_host: Option<String>,
    ) {
        self.r2_configured = configured;
        self.r2_bucket = bucket;
        self.r2_endpoint_host = endpoint_host;
    }

    /// Returns the configured hot cache TTL in seconds.
    #[must_use]
    pub const fn cache_ttl_secs(&self) -> u64 {
        self.cache_ttl.as_secs()
    }

    fn cache_insert(&mut self, map_key: (String, String), obj: PlethosObject) {
        let obj_size = obj.bytes.len();
        if obj_size > self.cache_max_bytes {
            return;
        }
        if let Some(prev) = self.hot_cache.remove(&map_key) {
            self.cache_bytes = self.cache_bytes.saturating_sub(prev.object.bytes.len());
        }
        // Evict expired entries first, then LRU entries until within entry and byte ceilings.
        let now = Instant::now();
        let expired: Vec<(String, String)> = self
            .hot_cache
            .iter()
            .filter(|(_, e)| now.duration_since(e.inserted_at) >= self.cache_ttl)
            .map(|(k, _)| k.clone())
            .collect();
        for k in expired {
            if let Some(old) = self.hot_cache.remove(&k) {
                self.cache_bytes = self.cache_bytes.saturating_sub(old.object.bytes.len());
                self.cache_evictions = self.cache_evictions.saturating_add(1);
            }
        }
        while !self.hot_cache.is_empty()
            && (self.hot_cache.len() >= self.cache_max_entries
                || self.cache_bytes.saturating_add(obj_size) > self.cache_max_bytes)
        {
            let lru_key = self
                .hot_cache
                .iter()
                .min_by_key(|(_, e)| e.last_access_tick)
                .map(|(k, _)| k.clone());
            if let Some(k) = lru_key
                && let Some(old) = self.hot_cache.remove(&k)
            {
                self.cache_bytes = self.cache_bytes.saturating_sub(old.object.bytes.len());
                self.cache_evictions = self.cache_evictions.saturating_add(1);
            } else {
                break;
            }
        }
        self.cache_access_clock = self.cache_access_clock.saturating_add(1);
        self.cache_bytes = self.cache_bytes.saturating_add(obj_size);
        self.hot_cache.insert(
            map_key,
            CachedObjectEntry {
                object: obj,
                inserted_at: now,
                last_access_tick: self.cache_access_clock,
            },
        );
    }

    /// Reads an object through the hot LRU+TTL cache first, falling back to the durable local
    /// Pinax store and promoting on miss.
    pub fn get_object_cached(
        &mut self,
        bucket: &str,
        key: &str,
    ) -> Option<(PlethosObject, CacheOutcome, String)> {
        let normalized = validate_object_key(key).ok()?;
        let map_key = (bucket.to_owned(), normalized);
        let now = Instant::now();
        if let Some(entry) = self.hot_cache.get_mut(&map_key) {
            if now.duration_since(entry.inserted_at) < self.cache_ttl {
                self.cache_access_clock = self.cache_access_clock.saturating_add(1);
                entry.last_access_tick = self.cache_access_clock;
                self.cache_hits = self.cache_hits.saturating_add(1);
                let obj = entry.object.clone();
                return Some((obj, CacheOutcome::Hit, self.synopsis_sha256()));
            }
            if let Some(expired) = self.hot_cache.remove(&map_key) {
                self.cache_bytes = self.cache_bytes.saturating_sub(expired.object.bytes.len());
                self.cache_evictions = self.cache_evictions.saturating_add(1);
            }
        }
        let local = self.objects.get(&map_key).cloned()?;
        self.cache_local_misses = self.cache_local_misses.saturating_add(1);
        self.cache_insert(map_key, local.clone());
        Some((local, CacheOutcome::MissLocal, self.synopsis_sha256()))
    }

    /// Records a read-through object backfilled from Cloudflare R2 into local Pinax + hot cache.
    pub fn record_r2_backfill(
        &mut self,
        bucket: &str,
        key: &str,
        content_type: &str,
        bytes: Vec<u8>,
    ) -> Result<(PlethosObject, String), String> {
        let (meta, syn) = self.put_object(bucket, key, content_type, "internal", bytes.clone())?;
        self.cache_r2_backfills = self.cache_r2_backfills.saturating_add(1);
        Ok((PlethosObject { meta, bytes }, syn))
    }

    /// Clears all hot LRU cache entries without modifying durable Pinax blobs or R2.
    pub fn purge_hot_cache(&mut self) -> usize {
        let count = self.hot_cache.len();
        self.hot_cache.clear();
        self.cache_bytes = 0;
        self.cache_evictions = self.cache_evictions.saturating_add(count as u64);
        count
    }

    /// Increments R2 write-through telemetry counter.
    pub fn note_r2_write(&mut self) {
        self.cache_r2_writes = self.cache_r2_writes.saturating_add(1);
    }

    /// Increments R2 delete telemetry counter.
    pub fn note_r2_delete(&mut self) {
        self.cache_r2_deletes = self.cache_r2_deletes.saturating_add(1);
    }

    /// Increments R2 error telemetry counter.
    pub fn note_r2_error(&mut self) {
        self.cache_r2_errors = self.cache_r2_errors.saturating_add(1);
    }

    /// Retrieves an active object `(meta, bytes)` by `(bucket, key)` without mutating cache stats.
    #[must_use]
    pub fn get_object(&self, bucket: &str, key: &str) -> Option<PlethosObject> {
        let normalized = validate_object_key(key).ok()?;
        self.objects.get(&(bucket.to_owned(), normalized)).cloned()
    }

    /// Deletes an active object by appending a Pinax tombstone event (returns `true` if deleted).
    pub fn delete_object(&mut self, bucket: &str, key: &str) -> Result<bool, String> {
        validate_bucket_name(bucket)?;
        let normalized_key = validate_object_key(key)?;
        let map_key = (bucket.to_owned(), normalized_key.clone());
        if !self.objects.contains_key(&map_key) {
            return Ok(false);
        }
        let seq = self.next_seq;
        let empty_sha = sha256_bytes_hex(&[]);
        let event_sha256 = compute_event_sha256(
            &self.station_id,
            seq,
            PlethosEventKind::DeleteObject,
            bucket,
            &normalized_key,
            &empty_sha,
            0,
        );
        let capability_token =
            compute_capability_token(&self.archive_key, &self.station_id, seq, &event_sha256);
        let ev = PlethosArchiveEvent {
            station_id: self.station_id.clone(),
            seq,
            kind: PlethosEventKind::DeleteObject,
            bucket: bucket.to_owned(),
            key: normalized_key,
            content_type: "application/x-tombstone".to_owned(),
            classification: "internal".to_owned(),
            size_bytes: 0,
            content_sha256: empty_sha,
            event_sha256: event_sha256.clone(),
            capability_token,
        };
        self.persist_blob_and_event(None, &ev)?;
        self.objects.remove(&map_key);
        if let Some(old) = self.hot_cache.remove(&map_key) {
            self.cache_bytes = self.cache_bytes.saturating_sub(old.object.bytes.len());
        }
        self.fold_event_into_synopsis(&event_sha256);
        self.next_seq = seq.saturating_add(1);
        if self.events.len() >= MAX_PLETHOS_EVENTS {
            self.events.pop_front();
        }
        self.events.push_back(ev);
        Ok(true)
    }

    /// Lists all buckets with active object counts and total bytes.
    #[must_use]
    pub fn list_buckets(&self) -> Vec<PlethosBucketSummary> {
        self.buckets
            .iter()
            .map(|name| {
                let mut count = 0usize;
                let mut bytes = 0usize;
                for ((b, _), obj) in &self.objects {
                    if b == name {
                        count += 1;
                        bytes += obj.meta.size_bytes;
                    }
                }
                PlethosBucketSummary {
                    name: name.clone(),
                    object_count: count,
                    total_bytes: bytes,
                }
            })
            .collect()
    }

    /// Executes an S3 `ListObjectsV2` query over `bucket`.
    pub fn list_objects(
        &self,
        bucket: &str,
        prefix: &str,
        max_keys: usize,
    ) -> Result<ListObjectsResult, String> {
        validate_bucket_name(bucket)?;
        if !self.buckets.contains(bucket) {
            return Err(format!("unknown plethos bucket `{bucket}`"));
        }
        let limit = max_keys.clamp(1, 256);
        let mut matched: Vec<PlethosObjectMeta> = self
            .objects
            .iter()
            .filter(|((b, k), _)| b == bucket && k.starts_with(prefix))
            .map(|(_, obj)| obj.meta.clone())
            .collect();
        let is_truncated = matched.len() > limit;
        matched.truncate(limit);
        Ok(ListObjectsResult {
            bucket: bucket.to_owned(),
            prefix: prefix.to_owned(),
            max_keys: limit,
            is_truncated,
            synopsis_sha256: self.synopsis_sha256(),
            contents: matched,
        })
    }

    /// Returns the Pinax archive synopsis, cache telemetry, R2 status, and bucket summary.
    #[must_use]
    pub fn synopsis(&self) -> PlethosSynopsisReport {
        let total_active_bytes = self.objects.values().map(|o| o.meta.size_bytes).sum();
        let total_reads = self
            .cache_hits
            .saturating_add(self.cache_local_misses)
            .saturating_add(self.cache_r2_backfills);
        let hit_rate_bps = if total_reads == 0 {
            0
        } else {
            ((u128::from(self.cache_hits) * 10_000) / u128::from(total_reads)) as u32
        };
        PlethosSynopsisReport {
            station_id: self.station_id.clone(),
            head_seq: self.next_seq.saturating_sub(1),
            active_objects: self.objects.len(),
            total_active_bytes,
            total_events: self.events.len(),
            synopsis_sha256: self.synopsis_sha256(),
            cache: PlethosCacheTelemetry {
                max_entries: self.cache_max_entries,
                max_bytes: self.cache_max_bytes,
                ttl_secs: self.cache_ttl.as_secs(),
                cached_entries: self.hot_cache.len(),
                cached_bytes: self.cache_bytes,
                hits: self.cache_hits,
                local_misses: self.cache_local_misses,
                r2_backfills: self.cache_r2_backfills,
                r2_writes: self.cache_r2_writes,
                r2_deletes: self.cache_r2_deletes,
                r2_errors: self.cache_r2_errors,
                evictions: self.cache_evictions,
                hit_rate_bps,
            },
            r2_configured: self.r2_configured,
            r2_bucket: self.r2_bucket.clone(),
            r2_endpoint_host: self.r2_endpoint_host.clone(),
            buckets: self.list_buckets(),
        }
    }

    /// Lists recent immutable Pinax archive events (oldest-to-newest, capped at `limit`).
    #[must_use]
    pub fn list_events(&self, limit: usize) -> Vec<PlethosArchiveEvent> {
        let cap = limit.clamp(1, 256);
        let skip = self.events.len().saturating_sub(cap);
        self.events.iter().skip(skip).cloned().collect()
    }

    /// Verifies that a caller-presented `capability_token` matches event `seq` in constant time.
    #[must_use]
    pub fn verify_capability_token(&self, seq: u64, presented_token: &str) -> bool {
        let Some(ev) = self.events.iter().find(|e| e.seq == seq) else {
            return false;
        };
        let expected =
            compute_capability_token(&self.archive_key, &ev.station_id, ev.seq, &ev.event_sha256);
        constant_time_eq(expected.as_bytes(), presented_token.as_bytes())
    }
}

fn meta_from_event(ev: &PlethosArchiveEvent) -> PlethosObjectMeta {
    PlethosObjectMeta {
        bucket: ev.bucket.clone(),
        key: ev.key.clone(),
        content_type: ev.content_type.clone(),
        classification: ev.classification.clone(),
        size_bytes: ev.size_bytes,
        etag: format!("\"{}\"", ev.content_sha256),
        content_sha256: ev.content_sha256.clone(),
        version_id: format!("{}-{}", ev.station_id, ev.seq),
        capability_token: ev.capability_token.clone(),
        seq: ev.seq,
    }
}

fn compute_event_sha256(
    station_id: &str,
    seq: u64,
    kind: PlethosEventKind,
    bucket: &str,
    key: &str,
    content_sha256: &str,
    size_bytes: usize,
) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.plethos.pinax.event.v1\0");
    hasher.update(station_id.as_bytes());
    hasher.update(b"\0");
    hasher.update(seq.to_be_bytes());
    hasher.update(format!("{kind:?}").as_bytes());
    hasher.update(b"\0");
    hasher.update(bucket.as_bytes());
    hasher.update(b"\0");
    hasher.update(key.as_bytes());
    hasher.update(b"\0");
    hasher.update(content_sha256.as_bytes());
    hasher.update((size_bytes as u64).to_be_bytes());
    hex_digest(&hasher.finalize())
}

fn sha256_bytes_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex_digest(&hasher.finalize())
}

fn hex_digest(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn decode_hex_32(hex: &str) -> Option<[u8; 32]> {
    if hex.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[i * 2..i * 2 + 2], 16).ok()?;
    }
    Some(out)
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn escape_xml(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            c => out.push(c),
        }
    }
    out
}

/// Pure-Rust RFC 2104 HMAC-SHA256.
#[must_use]
pub fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; 32] {
    let mut key_block = [0u8; 64];
    if key.len() > 64 {
        let hashed = Sha256::digest(key);
        key_block[..32].copy_from_slice(&hashed);
    } else {
        key_block[..key.len()].copy_from_slice(key);
    }
    let mut o_key_pad = [0x5cu8; 64];
    let mut i_key_pad = [0x36u8; 64];
    for i in 0..64 {
        o_key_pad[i] ^= key_block[i];
        i_key_pad[i] ^= key_block[i];
    }
    let mut inner = Sha256::new();
    inner.update(i_key_pad);
    inner.update(data);
    let inner_hash = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(o_key_pad);
    outer.update(inner_hash);
    let mut out = [0u8; 32];
    out.copy_from_slice(&outer.finalize());
    out
}

/// Formats a Unix timestamp as `(YYYYMMDD, YYYYMMDDTHHMMSSZ)` for AWS SigV4 without external crates.
#[must_use]
pub fn format_sigv4_timestamps(unix_secs: u64) -> (String, String) {
    let days = (unix_secs / 86_400) as i64;
    let secs_of_day = unix_secs % 86_400;
    let hour = secs_of_day / 3_600;
    let min = (secs_of_day % 3_600) / 60;
    let sec = secs_of_day % 60;

    // Howard Hinnant's exact civil-from-days algorithm.
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if m <= 2 { y + 1 } else { y };

    let date_stamp = format!("{year:04}{m:02}{d:02}");
    let amz_date = format!("{date_stamp}T{hour:02}{min:02}{sec:02}Z");
    (date_stamp, amz_date)
}

/// AWS Signature Version 4 (`AWS4-HMAC-SHA256`) header outputs for S3 / Cloudflare R2 requests.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SigV4Headers {
    /// `Authorization` header (`AWS4-HMAC-SHA256 Credential=..., SignedHeaders=..., Signature=...`).
    pub authorization: String,
    /// `x-amz-date` header (`YYYYMMDDTHHMMSSZ`).
    pub amz_date: String,
    /// `x-amz-content-sha256` header (lowercase SHA-256 hex digest of payload).
    pub payload_sha256: String,
}

/// Signs an S3 / Cloudflare R2 HTTP request using AWS Signature Version 4 (`AWS4-HMAC-SHA256`).
#[must_use]
#[allow(clippy::too_many_arguments)]
pub fn sign_aws_sigv4(
    method: &str,
    host: &str,
    canonical_uri: &str,
    canonical_query: &str,
    payload: &[u8],
    region: &str,
    access_key_id: &str,
    secret_access_key: &str,
    unix_secs: u64,
) -> SigV4Headers {
    let (date_stamp, amz_date) = format_sigv4_timestamps(unix_secs);
    let payload_sha256 = sha256_bytes_hex(payload);
    let canonical_headers =
        format!("host:{host}\nx-amz-content-sha256:{payload_sha256}\nx-amz-date:{amz_date}\n");
    let signed_headers = "host;x-amz-content-sha256;x-amz-date";
    let canonical_request = format!(
        "{method}\n{canonical_uri}\n{canonical_query}\n{canonical_headers}\n{signed_headers}\n{payload_sha256}"
    );
    let canonical_request_hash = sha256_bytes_hex(canonical_request.as_bytes());
    let credential_scope = format!("{date_stamp}/{region}/s3/aws4_request");
    let string_to_sign =
        format!("AWS4-HMAC-SHA256\n{amz_date}\n{credential_scope}\n{canonical_request_hash}");

    let k_date = hmac_sha256(
        format!("AWS4{secret_access_key}").as_bytes(),
        date_stamp.as_bytes(),
    );
    let k_region = hmac_sha256(&k_date, region.as_bytes());
    let k_service = hmac_sha256(&k_region, b"s3");
    let k_signing = hmac_sha256(&k_service, b"aws4_request");
    let sig = hex_digest(&hmac_sha256(&k_signing, string_to_sign.as_bytes()));

    let authorization = format!(
        "AWS4-HMAC-SHA256 Credential={access_key_id}/{credential_scope}, SignedHeaders={signed_headers}, Signature={sig}"
    );
    SigV4Headers {
        authorization,
        amz_date,
        payload_sha256,
    }
}

fn uri_encode_path(path: &str) -> String {
    let mut out = String::with_capacity(path.len());
    for b in path.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~' | b'/') {
            out.push(b as char);
        } else {
            use std::fmt::Write as _;
            let _ = write!(&mut out, "%{b:02X}");
        }
    }
    out
}

/// Async Cloudflare R2 / S3-compatible remote client authenticated with AWS SigV4.
#[derive(Clone)]
pub struct R2Client {
    http: reqwest::Client,
    endpoint: String,
    host: String,
    bucket: String,
    region: String,
    key_prefix: String,
    access_key_id: String,
    secret_access_key: String,
    write_through: bool,
    read_through: bool,
}

impl std::fmt::Debug for R2Client {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("R2Client")
            .field("endpoint", &self.endpoint)
            .field("host", &self.host)
            .field("bucket", &self.bucket)
            .field("region", &self.region)
            .field("key_prefix", &self.key_prefix)
            .field("access_key_id", &"<redacted>")
            .field("secret_access_key", &"<redacted>")
            .field("write_through", &self.write_through)
            .field("read_through", &self.read_through)
            .finish()
    }
}

impl R2Client {
    /// Builds an [`R2Client`] from [`R2RemoteConfig`], loading credentials strictly from
    /// environment variables (returns `Ok(None)` when credential env vars are unset so
    /// gateways degrade gracefully to local tiered caching unless R2 secrets are supplied).
    pub fn from_config(cfg: &R2RemoteConfig) -> Result<Option<Self>, String> {
        let access_key_id = match std::env::var(&cfg.access_key_id_env) {
            Ok(v) if !v.trim().is_empty() => v.trim().to_owned(),
            _ => return Ok(None),
        };
        let secret_access_key = match std::env::var(&cfg.secret_access_key_env) {
            Ok(v) if !v.trim().is_empty() => v.trim().to_owned(),
            _ => return Ok(None),
        };
        Self::new_explicit(
            cfg.endpoint.clone(),
            cfg.bucket.clone(),
            cfg.region.clone(),
            cfg.key_prefix.clone(),
            access_key_id,
            secret_access_key,
            cfg.write_through,
            cfg.read_through,
            cfg.timeout_ms,
        )
        .map(Some)
    }

    /// Constructs an [`R2Client`] from explicit parameters (also usable in tests against
    /// a local S3-compatible mock server).
    #[allow(clippy::too_many_arguments)]
    pub fn new_explicit(
        endpoint: String,
        bucket: String,
        region: String,
        key_prefix: String,
        access_key_id: String,
        secret_access_key: String,
        write_through: bool,
        read_through: bool,
        timeout_ms: u64,
    ) -> Result<Self, String> {
        validate_bucket_name(&bucket)?;
        let ep = endpoint.trim().trim_end_matches('/').to_owned();
        let parsed =
            reqwest::Url::parse(&ep).map_err(|e| format!("invalid R2 endpoint `{ep}`: {e}"))?;
        if parsed.scheme() != "https" && parsed.scheme() != "http" {
            return Err(format!(
                "R2 endpoint must use https or http, got `{}`",
                parsed.scheme()
            ));
        }
        let host = match (parsed.host_str(), parsed.port()) {
            (Some(h), Some(p)) => format!("{h}:{p}"),
            (Some(h), None) => h.to_owned(),
            (None, _) => return Err("R2 endpoint missing host".into()),
        };
        let http = reqwest::Client::builder()
            .timeout(Duration::from_millis(timeout_ms.clamp(500, 30_000)))
            .redirect(reqwest::redirect::Policy::none())
            .no_proxy()
            .build()
            .map_err(|e| format!("failed to build R2 HTTP client: {e}"))?;
        Ok(Self {
            http,
            endpoint: ep,
            host,
            bucket,
            region: if region.trim().is_empty() {
                "auto".to_owned()
            } else {
                region.trim().to_owned()
            },
            key_prefix: key_prefix.trim_matches('/').to_owned(),
            access_key_id,
            secret_access_key,
            write_through,
            read_through,
        })
    }

    /// Configured remote bucket name.
    #[must_use]
    pub fn bucket(&self) -> &str {
        &self.bucket
    }

    /// Configured remote endpoint host (safe to log/display).
    #[must_use]
    pub fn endpoint_host(&self) -> &str {
        &self.host
    }

    /// Whether write-through replication is enabled.
    #[must_use]
    pub const fn write_through(&self) -> bool {
        self.write_through
    }

    /// Whether read-through cache backfill is enabled.
    #[must_use]
    pub const fn read_through(&self) -> bool {
        self.read_through
    }

    fn remote_uri_path(&self, local_bucket: &str, key: &str) -> String {
        let mut object_path = String::new();
        if !self.key_prefix.is_empty() {
            object_path.push_str(&self.key_prefix);
            object_path.push('/');
        }
        object_path.push_str(local_bucket);
        object_path.push('/');
        object_path.push_str(key.trim_start_matches('/'));
        uri_encode_path(&format!("/{}/{}", self.bucket, object_path))
    }

    fn now_unix_secs() -> u64 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_secs())
    }

    /// Writes an object to Cloudflare R2 via signed `PUT`.
    pub async fn put_object(
        &self,
        local_bucket: &str,
        key: &str,
        content_type: &str,
        bytes: &[u8],
    ) -> Result<(), String> {
        let canonical_uri = self.remote_uri_path(local_bucket, key);
        let sig = sign_aws_sigv4(
            "PUT",
            &self.host,
            &canonical_uri,
            "",
            bytes,
            &self.region,
            &self.access_key_id,
            &self.secret_access_key,
            Self::now_unix_secs(),
        );
        let url = format!("{}{}", self.endpoint, canonical_uri);
        let resp = self
            .http
            .put(&url)
            .header("host", &self.host)
            .header("content-type", content_type)
            .header("x-amz-content-sha256", &sig.payload_sha256)
            .header("x-amz-date", &sig.amz_date)
            .header("authorization", &sig.authorization)
            .body(bytes.to_vec())
            .send()
            .await
            .map_err(|e| format!("R2 PUT transport error: {e}"))?;
        if !resp.status().is_success() {
            return Err(format!("R2 PUT failed with HTTP {}", resp.status()));
        }
        Ok(())
    }

    /// Reads an object from Cloudflare R2 via signed `GET` (returns `Ok(None)` on HTTP 404).
    pub async fn get_object(
        &self,
        local_bucket: &str,
        key: &str,
        max_bytes: usize,
    ) -> Result<Option<(String, Vec<u8>)>, String> {
        let canonical_uri = self.remote_uri_path(local_bucket, key);
        let sig = sign_aws_sigv4(
            "GET",
            &self.host,
            &canonical_uri,
            "",
            &[],
            &self.region,
            &self.access_key_id,
            &self.secret_access_key,
            Self::now_unix_secs(),
        );
        let url = format!("{}{}", self.endpoint, canonical_uri);
        let mut resp = self
            .http
            .get(&url)
            .header("host", &self.host)
            .header("x-amz-content-sha256", &sig.payload_sha256)
            .header("x-amz-date", &sig.amz_date)
            .header("authorization", &sig.authorization)
            .send()
            .await
            .map_err(|e| format!("R2 GET transport error: {e}"))?;
        if resp.status() == reqwest::StatusCode::NOT_FOUND {
            return Ok(None);
        }
        if !resp.status().is_success() {
            return Err(format!("R2 GET failed with HTTP {}", resp.status()));
        }
        if let Some(content_len) = resp.content_length()
            && content_len > max_bytes as u64
        {
            return Err(format!(
                "R2 object content-length {content_len} exceeds max_object_bytes {max_bytes}"
            ));
        }
        let ct = resp
            .headers()
            .get(reqwest::header::CONTENT_TYPE)
            .and_then(|v| v.to_str().ok())
            .unwrap_or("application/octet-stream")
            .to_owned();
        let mut bytes = Vec::new();
        while let Some(chunk) = resp
            .chunk()
            .await
            .map_err(|e| format!("R2 GET body read error: {e}"))?
        {
            if bytes.len().saturating_add(chunk.len()) > max_bytes {
                return Err(format!(
                    "R2 object size exceeds max_object_bytes {max_bytes}"
                ));
            }
            bytes.extend_from_slice(&chunk);
        }
        Ok(Some((ct, bytes)))
    }

    /// Deletes an object from Cloudflare R2 via signed `DELETE`.
    pub async fn delete_object(&self, local_bucket: &str, key: &str) -> Result<(), String> {
        let canonical_uri = self.remote_uri_path(local_bucket, key);
        let sig = sign_aws_sigv4(
            "DELETE",
            &self.host,
            &canonical_uri,
            "",
            &[],
            &self.region,
            &self.access_key_id,
            &self.secret_access_key,
            Self::now_unix_secs(),
        );
        let url = format!("{}{}", self.endpoint, canonical_uri);
        let resp = self
            .http
            .delete(&url)
            .header("host", &self.host)
            .header("x-amz-content-sha256", &sig.payload_sha256)
            .header("x-amz-date", &sig.amz_date)
            .header("authorization", &sig.authorization)
            .send()
            .await
            .map_err(|e| format!("R2 DELETE transport error: {e}"))?;
        if !resp.status().is_success() && resp.status() != reqwest::StatusCode::NOT_FOUND {
            return Err(format!("R2 DELETE failed with HTTP {}", resp.status()));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn plethos_store_persists_replays_verifies_tokens_and_renders_s3_xml() {
        let dir = std::env::temp_dir().join(format!("lupum-plethos-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);

        let token;
        let expected_syn;
        {
            let mut store = PlethosObjectStore::open(PlethosConfig {
                storage_dir: Some(dir.clone()),
                seed_demo_objects: false,
                ..Default::default()
            })
            .unwrap();
            assert!(validate_object_key("../etc/passwd").is_err());
            assert!(validate_bucket_name("BAD_BUCKET").is_err());

            let (meta, syn) = store
                .put_object(
                    "lupum-artifacts",
                    "circuits/divider.json",
                    "application/json",
                    "internal",
                    b"{\"ok\":true}".to_vec(),
                )
                .unwrap();
            assert!(store.verify_capability_token(meta.seq, &meta.capability_token));
            assert!(!store.verify_capability_token(meta.seq, "0000"));
            token = meta.capability_token;
            expected_syn = syn;

            let list = store
                .list_objects("lupum-artifacts", "circuits/", 10)
                .unwrap();
            assert_eq!(list.contents.len(), 1);
            let xml = render_list_objects_v2_xml(&list);
            assert!(xml.contains("<ListBucketResult"));
            assert!(xml.contains("<Key>circuits/divider.json</Key>"));
        }

        // Reopen from disk and confirm exact replay + synopsis match!
        let mut reopened = PlethosObjectStore::open(PlethosConfig {
            storage_dir: Some(dir.clone()),
            seed_demo_objects: false,
            ..Default::default()
        })
        .unwrap();
        assert_eq!(reopened.synopsis_sha256(), expected_syn);
        assert!(reopened.verify_capability_token(1, &token));
        let obj = reopened
            .get_object("lupum-artifacts", "circuits/divider.json")
            .unwrap();
        assert_eq!(obj.bytes, b"{\"ok\":true}");

        assert!(
            reopened
                .delete_object("lupum-artifacts", "circuits/divider.json")
                .unwrap()
        );
        assert!(
            reopened
                .get_object("lupum-artifacts", "circuits/divider.json")
                .is_none()
        );
        assert_eq!(reopened.synopsis().total_events, 2);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn aws_sigv4_signing_and_lru_cache_hit_miss_purge_behave_deterministically() {
        // Verify date formatting on 2013-05-24T00:00:00Z (1369353600).
        let (date_stamp, amz_date) = format_sigv4_timestamps(1_369_353_600);
        assert_eq!(date_stamp, "20130524");
        assert_eq!(amz_date, "20130524T000000Z");

        // Verify AWS SigV4 structure and deterministic signature generation.
        let sig = sign_aws_sigv4(
            "GET",
            "example.r2.cloudflarestorage.com",
            "/lupum-cache/lupum-artifacts/test.txt",
            "",
            &[],
            "auto",
            "AKIAEXAMPLE",
            "wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY",
            1_369_353_600,
        );
        assert!(
            sig.authorization.starts_with(
                "AWS4-HMAC-SHA256 Credential=AKIAEXAMPLE/20130524/auto/s3/aws4_request"
            )
        );
        assert_eq!(
            sig.payload_sha256,
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );

        // Verify hot LRU cache: PUT populates hot cache -> GET is HIT -> purge -> GET is MISS-LOCAL -> GET is HIT.
        let mut store = PlethosObjectStore::open(PlethosConfig::default()).unwrap();
        let _ = store
            .put_object(
                "lupum-artifacts",
                "cache/item.txt",
                "text/plain",
                "public",
                b"cached-bytes".to_vec(),
            )
            .unwrap();
        let (_, o1, _) = store
            .get_object_cached("lupum-artifacts", "cache/item.txt")
            .unwrap();
        assert_eq!(o1, CacheOutcome::Hit);

        assert_eq!(store.purge_hot_cache(), 1);
        let (_, o2, _) = store
            .get_object_cached("lupum-artifacts", "cache/item.txt")
            .unwrap();
        assert_eq!(o2, CacheOutcome::MissLocal);

        let (_, o3, _) = store
            .get_object_cached("lupum-artifacts", "cache/item.txt")
            .unwrap();
        assert_eq!(o3, CacheOutcome::Hit);

        let syn = store.synopsis();
        assert_eq!(syn.cache.hits, 2);
        assert_eq!(syn.cache.local_misses, 1);
        assert_eq!(syn.cache.hit_rate_bps, 6_666);
    }

    proptest! {
        #[test]
        fn multiset_synopsis_is_permutation_invariant(
            a in prop::collection::vec(any::<u8>(), 1..32),
            b in prop::collection::vec(any::<u8>(), 1..32),
            c in prop::collection::vec(any::<u8>(), 1..32),
        ) {
            let ha = sha256_bytes_hex(&a);
            let hb = sha256_bytes_hex(&b);
            let hc = sha256_bytes_hex(&c);
            let s1 = compute_multiset_synopsis([ha.as_str(), hb.as_str(), hc.as_str()]);
            let s2 = compute_multiset_synopsis([hc.as_str(), ha.as_str(), hb.as_str()]);
            let s3 = compute_multiset_synopsis([hb.as_str(), hc.as_str(), ha.as_str()]);
            prop_assert_eq!(&s1, &s2);
            prop_assert_eq!(&s2, &s3);
        }
    }
}
