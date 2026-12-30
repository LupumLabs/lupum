//! Capability-gated concurrent event archive and minimal S3-compatible object
//! storage (`maximus::plethos`, `MIT OR Apache-2.0`).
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
//!
//! **What an archive on disk survives:** a killed process, a power cut and a failed write, as long as
//! nothing but gateways writes to its directory. They lock the journal, so that only one of them
//! writes at a time. Another process that may write there can always break the archive, for example by
//! replacing `blobs` during a `PUT`. Some such changes are noticed, but none of them is promised to be.
//!
//! A power cut can still take the name of a file or directory that was made shortly before it, if its
//! directory cannot be synced. That is so on Windows and some file systems, and for a directory further
//! up that the gateway may not list. If a blob is lost that way, the archive cannot be opened until the
//! blob is back.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::PathBuf;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use anna::log::Record;
use anna::shape::{Field, Shape};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::journal::{
    Directory, Due, Entry, Journal, JournalError, Partial, Recorded, Said, Step, create_directory,
    hand_to_drive, is_denied, is_next, next_number, sync, sync_entry_of, sync_name, sync_names,
    usable_number,
};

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

/// Why something did not work.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Failed {
    pub(crate) why: String,
    /// The same may work later, without anybody doing something about it.
    pub(crate) is_transient: bool,
}

impl Failed {
    pub(crate) const fn for_now(why: String) -> Self {
        Self {
            why,
            is_transient: true,
        }
    }

    /// `doing` this, `error` came from the client, which may also not have been able to ask.
    fn to_ask(doing: &str, error: &reqwest::Error) -> Self {
        Self {
            why: format!("{doing} error: {error}"),
            is_transient: !error.is_builder(),
        }
    }
}

/// For good, unless it is said otherwise.
impl From<String> for Failed {
    fn from(why: String) -> Self {
        Self {
            why,
            is_transient: false,
        }
    }
}

impl From<JournalError> for Failed {
    fn from(error: JournalError) -> Self {
        // Another process has it for a moment.
        let is_transient = matches!(
            &error,
            JournalError::Io { source, .. } if source.kind() == io::ErrorKind::WouldBlock
        );
        Self {
            why: error.to_string(),
            is_transient,
        }
    }
}

/// Why an object was not deleted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum NotDeleted {
    Refused(String),
    /// R2 could bring it back, and there is no room to know of that.
    R2IsBehind {
        is_for_now: bool,
    },
}

impl fmt::Display for NotDeleted {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Refused(why) => why,
            Self::R2IsBehind { is_for_now: true } => {
                "R2 has yet to settle too many changes of other objects"
            }
            Self::R2IsBehind { is_for_now: false } => {
                "R2 never answered too many changes of other objects, and only a restart forgets them"
            }
        })
    }
}

impl From<String> for NotDeleted {
    fn from(why: String) -> Self {
        Self::Refused(why)
    }
}

/// Why R2 has not changed an object as it was asked to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct NotDone {
    pub(crate) why: String,
    /// It has not said that it will not, so it may still do that later.
    pub(crate) may_still_happen: bool,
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

/// What the event of a deletion says of the content that is no longer there.
const TOMBSTONE_TYPE: &str = "application/x-tombstone";
const TOMBSTONE_CLASS: &str = "internal";

/// The names in a record of a [`PlethosEventKind`].
const EVENT_KINDS: &[&str] = &["put_object", "delete_object"];

impl Recorded for PlethosArchiveEvent {
    const FIELDS: &'static [Field] = &[
        Field::always("station_id", Shape::text(MAX_STATION_ID_CHARS)),
        Field::always("seq", Shape::COUNT),
        Field::always("kind", Shape::one_of(EVENT_KINDS)),
        Field::always("bucket", Shape::text(MAX_BUCKET_CHARS)),
        Field::always("key", Shape::text(MAX_KEY_CHARS)),
        Field::always("content_type", Shape::text(MAX_CONTENT_TYPE_CHARS)),
        Field::always("classification", Shape::text(MAX_CLASSIFICATION_CHARS)),
        Field::always("size_bytes", Shape::COUNT),
        Field::always("content_sha256", Shape::hex(64)),
        Field::always("event_sha256", Shape::hex(64)),
        Field::always("capability_token", Shape::hex(32)),
    ];
    const SEALS: &'static [&'static str] = &["event_sha256", "capability_token"];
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
    if bucket.len() < 3 || bucket.len() > MAX_BUCKET_CHARS {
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
    if trimmed.is_empty() || trimmed.len() > MAX_KEY_CHARS {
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

/// The limits on what may be configured.
const MOST_OBJECTS: usize = 4_096;
const MOST_OBJECT_BYTES: usize = 1024 * 1024;

const MAX_STATION_ID_CHARS: usize = 64;
const MAX_BUCKET_CHARS: usize = 63;
const MAX_KEY_CHARS: usize = 256;
const MAX_CONTENT_TYPE_CHARS: usize = 96;
const MAX_CLASSIFICATION_CHARS: usize = 32;

/// The classification of what R2 holds, which does not tell it.
const FROM_R2: &str = "confidential";

fn is_in_classification(c: char) -> bool {
    c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_' || c == '-'
}

/// The classification that an object is stored with, if this one was asked for.
pub(crate) fn normalized_classification(classification: &str) -> String {
    let lower = classification.trim().to_ascii_lowercase();
    let kept = lower.chars().filter(|&c| is_in_classification(c));
    let kept: String = kept.take(MAX_CLASSIFICATION_CHARS).collect();
    if kept.is_empty() {
        return "internal".to_owned();
    }
    kept
}

/// Whether `id` is what may be left of a configured one, trimmed and then cut.
fn is_station_id(id: &str) -> bool {
    let count = id.chars().count();
    (1..=MAX_STATION_ID_CHARS).contains(&count)
        && !id.starts_with(char::is_whitespace)
        && (count == MAX_STATION_ID_CHARS || !id.ends_with(char::is_whitespace))
}

/// The bucket and the key that an object is stored under, if it was asked for with these.
pub(crate) fn stored_name(bucket: &str, key: &str) -> Result<(String, String), String> {
    validate_bucket_name(bucket)?;
    Ok((bucket.to_owned(), validate_object_key(key)?))
}

/// Rejects standalone `.` or `..` path segments that URL normalization alters between the
/// SigV4 canonical URI and the transmitted HTTP request path, without imposing the stricter local
/// archive key grammar on direct [`R2Client`] callers.
fn reject_url_dot_segments(key: &str) -> Result<(), String> {
    if key
        .trim_start_matches('/')
        .split('/')
        .any(|segment| segment == "." || segment == "..")
    {
        return Err(
            "object key must not contain standalone `.` or `..` path segments for R2".into(),
        );
    }
    Ok(())
}

/// Validates a key at the gateway pipeline boundary for R2 replication, combining
/// [`validate_object_key`] with [`reject_url_dot_segments`]. Existing local journal records remain
/// valid under [`validate_object_key`].
pub(crate) fn validate_r2_object_key(key: &str) -> Result<String, String> {
    let key = validate_object_key(key)?;
    reject_url_dot_segments(&key)?;
    Ok(key)
}

/// Whether `key` is stored as it is.
fn is_kept_key(key: &str) -> bool {
    validate_object_key(key).is_ok_and(|kept| kept == key)
}

/// The key of the station that writes an event, which another that reads it later may not be.
fn archive_key_of(station_id: &str) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(b"lupum.plethos.archive_root.v1\0");
    hasher.update(station_id.as_bytes());
    hasher.finalize().into()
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

/// Where a durable store keeps its blobs and the journal of its events.
#[derive(Clone)]
struct Storage {
    dir: PathBuf,
    events: Journal,
    /// The directory that had the blob of every event as the journal was read.
    blobs: Directory,
}

/// Bounded capability-gated Pinax archive, tiered LRU cache, and S3-compatible object store.
#[derive(Clone)]
pub struct PlethosObjectStore {
    station_id: String,
    archive_key: [u8; 32],
    max_objects: usize,
    max_object_bytes: usize,
    storage: Option<Storage>,
    buckets: std::collections::BTreeSet<String>,
    objects: BTreeMap<(String, String), PlethosObject>,
    events: VecDeque<PlethosArchiveEvent>,
    next_seq: u64,
    /// The links that were replayed as blobs, until the ways that they lead are synced.
    relocated: BTreeSet<PathBuf>,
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
            .field("storage_dir", &self.storage.as_ref().map(|s| &s.dir))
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
            let id = config.station_id.trim().chars();
            id.take(MAX_STATION_ID_CHARS).collect()
        };
        let archive_key = archive_key_of(&station_id);

        let mut buckets = std::collections::BTreeSet::new();
        for b in DEFAULT_BUCKETS {
            buckets.insert(b.to_owned());
        }

        let mut store = Self {
            station_id,
            archive_key,
            max_objects: config.max_objects.clamp(16, MOST_OBJECTS),
            max_object_bytes: config.max_object_bytes.clamp(1024, MOST_OBJECT_BYTES),
            storage: None,
            buckets,
            objects: BTreeMap::new(),
            events: VecDeque::new(),
            next_seq: 1,
            relocated: BTreeSet::new(),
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

        if let Some(dir) = config.storage_dir {
            let blobs = dir.join("blobs");
            // One that is there is synced later, so that what it holds can be read even if it cannot be.
            let made = create_directory(if blobs.is_dir() { &dir } else { &blobs });
            made.map_err(|e| {
                format!(
                    "failed to create plethos storage dir {}: {e}",
                    dir.display()
                )
            })?;
            let blobs = Directory::hold(&blobs)
                .map_err(|e| format!("cannot use the plethos blobs {}: {e}", blobs.display()))?;
            let named = |e| format!("cannot use the plethos blobs of {}: {e}", dir.display());
            let path = dir.join("pinax-events.jsonl");
            let shown = path.display().to_string();
            let events = Journal::open(path, |step| {
                store
                    .answer(&blobs, step)
                    .map_err(|e| format!("plethos journal {shown} {e}"))
            })?;
            blobs.ensure_in_place().map_err(named)?;
            store.storage = Some(Storage { dir, events, blobs });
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

    /// What the journal asks as it is opened.
    fn answer(
        &mut self,
        blobs: &Directory,
        step: Step<'_, PlethosArchiveEvent>,
    ) -> Result<(), String> {
        match step {
            Step::Replay { record, is_ended } => {
                let number = record.number;
                self.replay(blobs, record, is_ended)
                    .map_err(|e| format!("line {number}: {e}"))?;
            }
            Step::Field(field, event, due) => {
                usable_number(self.next_seq)?;
                *due = self.due(field, event);
            }
            Step::Seal(event) => seal(event),
            // All are tried, even if only one of them can be done.
            Step::Sync => {
                let ways = sync_ways_to_all(&mut self.relocated);
                for synced in [ways, sync_way_to(blobs), blobs.sync_if_possible()] {
                    match synced {
                        // What is there can still be read. The next object that is stored tries again.
                        Err(error) if is_denied(&error) => {
                            tracing::warn!(target: "lupum::plethos", directory = %blobs.path.display(), %error, "cannot sync the blobs");
                        }
                        synced => synced.map_err(|e| format!("cannot sync its blobs: {e}"))?,
                    }
                }
            }
        }
        Ok(())
    }

    /// What [`Self::put_object`] and [`Self::delete_object`] may archive for `field` next, after what
    /// `event` says, under whatever name and limits the station had then.
    fn due(&self, field: &str, event: &Said) -> Due {
        let deletes = event.get("kind") == Some(PlethosEventKind::DeleteObject);
        let is_full = self.objects.len() >= MOST_OBJECTS;
        // Nothing else can be deleted, nor stored if there is no room for one more.
        let is_held = deletes || is_full;
        // Some other version or program may have stored one under a name that no request leads to.
        let held = self
            .objects
            .keys()
            .filter(|(bucket, key)| validate_bucket_name(bucket).is_ok() && is_kept_key(key));
        let holds_none = held.clone().next().is_none();
        let nothing = sha256_bytes_hex(&[]);
        match field {
            // Then no event can be archived at all, whatever it starts with.
            _ if is_full && holds_none => Due::one_of([""; 0]),
            "station_id" => Due::Text {
                is: is_station_id,
                ends: &["", "a"],
            },
            "seq" => Due::one_of([self.next_seq]),
            "kind" if holds_none => Due::one_of([PlethosEventKind::PutObject]),
            "bucket" if is_held => Due::one_of(held.map(|(bucket, _)| bucket)),
            "bucket" => Due::Text {
                is: |bucket| validate_bucket_name(bucket).is_ok(),
                // It is no shorter than that, and may not end with everything it may hold.
                ends: &["", "a", "aa", "aaa"],
            },
            "key" if is_held => {
                let bucket = event.get::<String>("bucket");
                let held = held.filter(|(held, _)| Some(held) == bucket.as_ref());
                Due::one_of(held.map(|(_, key)| key))
            }
            "key" => Due::Text {
                is: is_kept_key,
                ends: &["", "a"],
            },
            "content_type" if deletes => Due::one_of([TOMBSTONE_TYPE]),
            "content_type" => Due::cleaned::<MAX_CONTENT_TYPE_CHARS>(),
            "classification" if deletes => Due::one_of([TOMBSTONE_CLASS]),
            "classification" => Due::Text {
                is: |text| {
                    (1..=MAX_CLASSIFICATION_CHARS).contains(&text.len())
                        && text.chars().all(is_in_classification)
                },
                ends: &["", "a"],
            },
            "size_bytes" if deletes => Due::one_of([0]),
            "size_bytes" => Due::UpTo(MOST_OBJECT_BYTES as u64),
            "content_sha256" if event.get("size_bytes") == Some(0) => Due::one_of([nothing]),
            "content_sha256" => Due::AnyBut(format!("\"{nothing}\"")),
            _ => Due::Any,
        }
    }

    /// Verifies one journal record and the blob it names, and applies its event.
    fn replay(
        &mut self,
        blobs: &Directory,
        record: Record<'_>,
        is_ended: bool,
    ) -> Result<(), String> {
        let ev: PlethosArchiveEvent =
            serde_json::from_slice(record.bytes).map_err(|e| format!("corrupt event: {e}"))?;
        let mut expected = ev.clone();
        seal(&mut expected);
        if ev.event_sha256 != expected.event_sha256 {
            return Err(format!("event #{} SHA-256 integrity mismatch", ev.seq));
        }
        if ev.capability_token != expected.capability_token {
            return Err(format!("event #{} capability token mismatch", ev.seq));
        }
        let next_seq = usable_number(ev.seq)? + 1;
        // No event says which one it follows, so a copy of an earlier one would do what that did
        // again. Older versions could use a number twice, after an event that they wrote but could not
        // sync, but only with its newline. One without it has to be what could be written next, and is
        // judged as if a crash had cost it its last byte too.
        let torn = &record.bytes[..record.bytes.len() - 1];
        if !is_ended && !is_next(torn, |step| self.answer(blobs, step))? {
            return Err(format!(
                "event #{} has no newline and is not one that could come next",
                ev.seq
            ));
        }
        self.buckets.insert(ev.bucket.clone());
        match ev.kind {
            PlethosEventKind::PutObject => {
                if ev.size_bytes > MOST_OBJECT_BYTES {
                    return Err(format!(
                        "event #{} says that its object has {} bytes, but none may have more than \
                         {MOST_OBJECT_BYTES}",
                        ev.seq, ev.size_bytes
                    ));
                }
                let blob_path = blobs.path_of(&ev.content_sha256);
                let bytes = read_blob(blobs, &ev.content_sha256, ev.size_bytes).map_err(|e| {
                    format!(
                        "cannot read plethos blob {} for event #{}: {e}",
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
                // Older versions did not sync one that was there already, and this event may last now.
                let opened = blobs.open_to_sync(&ev.content_sha256);
                match opened.and_then(|file| hand_to_drive(&file)) {
                    Err(error) if is_denied(&error) => {}
                    synced => {
                        synced.map_err(|e| format!("cannot sync {}: {e}", blob_path.display()))?
                    }
                }
                let found = fs::symlink_metadata(&blob_path);
                let found =
                    found.map_err(|e| format!("cannot look at {}: {e}", blob_path.display()))?;
                if found.is_symlink() {
                    self.relocated.insert(blob_path);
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
        self.next_seq = self.next_seq.max(next_seq);
        if self.events.len() >= MAX_PLETHOS_EVENTS {
            self.events.pop_front();
        }
        self.events.push_back(ev);
        Ok(())
    }

    fn persist_blob_and_event(
        &mut self,
        bytes: Option<&[u8]>,
        ev: &PlethosArchiveEvent,
    ) -> Result<(), JournalError> {
        let Some(Storage { events, blobs, .. }) = &mut self.storage else {
            return Ok(());
        };
        let relocated = &mut self.relocated;
        // Under the journal's lock, so no other gateway sees or replaces a blob half written.
        let store = |journal: &File| {
            let Some(payload) = bytes else {
                return Ok(());
            };
            // The journal would be replaced as a broken blob, or change a whole one with this event.
            if blobs.leads_to(&ev.content_sha256, journal)? {
                return Err(io::Error::other(
                    "the name of its blob leads to the journal",
                ));
            }
            // Another one may lack the blobs of earlier events, and neither would then have them all.
            blobs.ensure_in_place()?;
            // Another link may lead there since the last time.
            sync_way_to(blobs)?;
            // Without the blobs of earlier events, this one could not be read again either.
            sync_ways_to_all(relocated)?;
            store_blob(blobs, &ev.content_sha256, payload)
        };
        events.append_after(ev, store)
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
        let put = self.try_put(bucket, key, content_type, classification, bytes);
        put.map_err(|failed| failed.why)
    }

    fn try_put(
        &mut self,
        bucket: &str,
        key: &str,
        content_type: &str,
        classification: &str,
        bytes: Vec<u8>,
    ) -> Result<(PlethosObjectMeta, String), Failed> {
        let ev = self.event_of_put(bucket, key, content_type, classification, &bytes)?;
        self.archive(&ev, &bytes)?;
        Ok(self.install(ev, bytes))
    }

    /// Puts the event of a put on disk, with its object, if there is room for one more.
    fn archive(&mut self, ev: &PlethosArchiveEvent, bytes: &[u8]) -> Result<(), Failed> {
        let map_key = (ev.bucket.clone(), ev.key.clone());
        if !self.objects.contains_key(&map_key) && self.objects.len() >= self.max_objects {
            return Err(format!(
                "plethos object store capacity reached ({} active objects)",
                self.max_objects
            )
            .into());
        }
        Ok(self.persist_blob_and_event(Some(bytes), ev)?)
    }

    /// The event that would store `bytes` next, if they and their names are acceptable.
    fn event_of_put(
        &self,
        bucket: &str,
        key: &str,
        content_type: &str,
        classification: &str,
        bytes: &[u8],
    ) -> Result<PlethosArchiveEvent, String> {
        validate_bucket_name(bucket)?;
        let normalized_key = validate_object_key(key)?;
        if bytes.len() > self.max_object_bytes {
            return Err(format!(
                "object size {} bytes exceeds max_object_bytes {}",
                bytes.len(),
                self.max_object_bytes
            ));
        }
        let ct: String = content_type
            .trim()
            .chars()
            .filter(|c| !c.is_control())
            .take(MAX_CONTENT_TYPE_CHARS)
            .collect();
        let resolved_ct = if ct.is_empty() {
            "application/octet-stream".to_owned()
        } else {
            ct
        };
        let resolved_cls = normalized_classification(classification);

        let seq = next_number(self.next_seq)?;
        let content_sha256 = sha256_bytes_hex(bytes);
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
        Ok(PlethosArchiveEvent {
            station_id: self.station_id.clone(),
            seq,
            kind: PlethosEventKind::PutObject,
            bucket: bucket.to_owned(),
            key: normalized_key,
            content_type: resolved_ct,
            classification: resolved_cls,
            size_bytes: bytes.len(),
            content_sha256,
            event_sha256,
            capability_token,
        })
    }

    /// Applies the event of a put that is on disk.
    fn install(&mut self, ev: PlethosArchiveEvent, bytes: Vec<u8>) -> (PlethosObjectMeta, String) {
        let map_key = (ev.bucket.clone(), ev.key.clone());
        self.buckets.insert(ev.bucket.clone());
        let meta = meta_from_event(&ev);
        let obj = PlethosObject {
            meta: meta.clone(),
            bytes,
        };
        self.objects.insert(map_key.clone(), obj.clone());
        self.cache_insert(map_key, obj);
        self.fold_event_into_synopsis(&ev.event_sha256);
        self.next_seq = ev.seq + 1;
        if self.events.len() >= MAX_PLETHOS_EVENTS {
            self.events.pop_front();
        }
        self.events.push_back(ev);

        (meta, self.synopsis_sha256())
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
        // Also if the new one is too large, as the old one would be served in its place.
        if let Some(prev) = self.hot_cache.remove(&map_key) {
            self.cache_bytes = self.cache_bytes.saturating_sub(prev.object.bytes.len());
        }
        let obj_size = obj.bytes.len();
        if obj_size > self.cache_max_bytes {
            return;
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

    /// What is stored under this name, without the cache.
    pub(crate) fn stored(&self, name: &(String, String)) -> Option<&PlethosObject> {
        self.objects.get(name)
    }

    /// Records a read-through object backfilled from Cloudflare R2 into local Pinax + hot cache. It
    /// is taken for confidential, as R2 does not tell its classification.
    pub fn record_r2_backfill(
        &mut self,
        bucket: &str,
        key: &str,
        content_type: &str,
        bytes: Vec<u8>,
    ) -> Result<(PlethosObject, String), String> {
        let archived = self.archive_from_r2(bucket, key, content_type, bytes);
        archived.map_err(|failed| failed.why)
    }

    /// The same, but tells whether it may work later.
    pub(crate) fn archive_from_r2(
        &mut self,
        bucket: &str,
        key: &str,
        content_type: &str,
        bytes: Vec<u8>,
    ) -> Result<(PlethosObject, String), Failed> {
        let (meta, syn) = self.try_put(bucket, key, content_type, FROM_R2, bytes.clone())?;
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
        let seq = next_number(self.next_seq)?;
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
            content_type: TOMBSTONE_TYPE.to_owned(),
            classification: TOMBSTONE_CLASS.to_owned(),
            size_bytes: 0,
            content_sha256: empty_sha,
            event_sha256: event_sha256.clone(),
            capability_token,
        };
        self.persist_blob_and_event(None, &ev)
            .map_err(|error| error.to_string())?;
        self.objects.remove(&map_key);
        if let Some(old) = self.hot_cache.remove(&map_key) {
            self.cache_bytes = self.cache_bytes.saturating_sub(old.object.bytes.len());
        }
        self.fold_event_into_synopsis(&event_sha256);
        self.next_seq = seq + 1;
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
        // Older versions could use a number twice. Each such event is compared, so that how long this
        // takes does not tell which of them matches.
        let numbered = self.events.iter().filter(|ev| ev.seq == seq);
        numbered.fold(false, |is_one, ev| {
            // An earlier configuration may have named the station differently.
            let key = archive_key_of(&ev.station_id);
            let expected = compute_capability_token(&key, &ev.station_id, ev.seq, &ev.event_sha256);
            is_one | constant_time_eq(expected.as_bytes(), presented_token.as_bytes())
        })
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

/// Gives `ev` the digest and the token that the station which wrote it gave it.
fn seal(ev: &mut PlethosArchiveEvent) {
    ev.event_sha256 = compute_event_sha256(
        &ev.station_id,
        ev.seq,
        ev.kind,
        &ev.bucket,
        &ev.key,
        &ev.content_sha256,
        ev.size_bytes,
    );
    let key = archive_key_of(&ev.station_id);
    ev.capability_token = compute_capability_token(&key, &ev.station_id, ev.seq, &ev.event_sha256);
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
        let object = Some((content_type, bytes));
        let put = self.change(local_bucket, key, object).await;
        put.map_err(|error| error.why)
    }

    /// Has the object be this content type and these bytes there, or nothing.
    pub(crate) async fn change(
        &self,
        local_bucket: &str,
        key: &str,
        object: Option<(&str, &[u8])>,
    ) -> Result<(), NotDone> {
        reject_url_dot_segments(key).map_err(|why| NotDone {
            may_still_happen: false,
            why,
        })?;
        let method = if object.is_some() { "PUT" } else { "DELETE" };
        let canonical_uri = self.remote_uri_path(local_bucket, key);
        let sig = sign_aws_sigv4(
            method,
            &self.host,
            &canonical_uri,
            "",
            object.map_or(&[], |(_, bytes)| bytes),
            &self.region,
            &self.access_key_id,
            &self.secret_access_key,
            Self::now_unix_secs(),
        );
        let url = format!("{}{}", self.endpoint, canonical_uri);
        let request = match object {
            Some((content_type, bytes)) => {
                let put = self.http.put(&url).body(bytes.to_vec());
                put.header("content-type", content_type)
            }
            None => self.http.delete(&url),
        };
        let answer = request
            .header("host", &self.host)
            .header("x-amz-content-sha256", &sig.payload_sha256)
            .header("x-amz-date", &sig.amz_date)
            .header("authorization", &sig.authorization)
            .send()
            .await;
        let status = answer
            .map_err(|error| NotDone {
                may_still_happen: !(error.is_builder() || error.is_connect()),
                why: format!("R2 {method} transport error: {error}"),
            })?
            .status();
        let is_done = match object {
            Some(_) => matches!(status.as_u16(), 200 | 201 | 204),
            None => matches!(status.as_u16(), 200 | 204 | 404),
        };
        is_done.then_some(()).ok_or_else(|| NotDone {
            // After a 202, it is still to be done, and an error of the server does not say that it is not.
            may_still_happen: !status.is_client_error(),
            why: format!("R2 {method} failed with HTTP {status}"),
        })
    }

    /// Reads an object from Cloudflare R2 via signed `GET` (returns `Ok(None)` on HTTP 404).
    pub async fn get_object(
        &self,
        local_bucket: &str,
        key: &str,
        max_bytes: usize,
    ) -> Result<Option<(String, Vec<u8>)>, String> {
        let read = self.read_object(local_bucket, key, max_bytes).await;
        read.map_err(|not_read| not_read.why)
    }

    /// The same, but tells whether it may work later.
    pub(crate) async fn read_object(
        &self,
        local_bucket: &str,
        key: &str,
        max_bytes: usize,
    ) -> Result<Option<(String, Vec<u8>)>, Failed> {
        reject_url_dot_segments(key).map_err(|why| Failed {
            why,
            is_transient: false,
        })?;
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
            .map_err(|e| Failed::to_ask("R2 GET transport", &e))?;
        if resp.status() == reqwest::StatusCode::NOT_FOUND {
            return Ok(None);
        }
        if resp.status() != reqwest::StatusCode::OK {
            return Err(Failed {
                why: format!("R2 GET failed with HTTP {}", resp.status()),
                is_transient: matches!(resp.status().as_u16(), 408 | 425 | 429 | 500 | 502..=504),
            });
        }
        if let Some(content_len) = resp.content_length()
            && content_len > max_bytes as u64
        {
            return Err(Failed::from(format!(
                "R2 object content-length {content_len} exceeds max_object_bytes {max_bytes}"
            )));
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
            .map_err(|e| Failed::for_now(format!("R2 GET body read error: {e}")))?
        {
            if bytes.len().saturating_add(chunk.len()) > max_bytes {
                return Err(Failed::from(format!(
                    "R2 object size exceeds max_object_bytes {max_bytes}"
                )));
            }
            bytes.extend_from_slice(&chunk);
        }
        Ok(Some((ct, bytes)))
    }

    /// Deletes an object from Cloudflare R2 via signed `DELETE`.
    pub async fn delete_object(&self, local_bucket: &str, key: &str) -> Result<(), String> {
        let deleted = self.change(local_bucket, key, None).await;
        deleted.map_err(|error| error.why)
    }
}

/// Reads a blob if it has `size` bytes, and no more than that. The caller checks its digest.
fn read_blob(blobs: &Directory, name: &str, size: usize) -> io::Result<Vec<u8>> {
    let file = blobs.open(name)?;
    let len = file.metadata()?.len();
    if len != size as u64 {
        return Err(io::Error::other(format!("it does not hold {size} bytes")));
    }
    let mut held = Vec::new();
    file.take(len).read_to_end(&mut held)?;
    Ok(held)
}

/// Makes `blobs/<name>` hold `payload`, durably. Needs the journal's lock.
///
/// A crash can leave part of a blob, or one not yet synced, that no event names. So a blob that is
/// already there is compared, not trusted, and is synced again. One that cannot be read is an
/// error: an event may name it.
fn store_blob(blobs: &Directory, name: &str, payload: &[u8]) -> io::Result<()> {
    blobs.held()?;
    let is_there = blobs.entry(name)?;
    match is_there {
        Some(Entry::File) => {
            let file = blobs.open_to_sync(name)?;
            let mut held = Vec::new();
            (&file)
                .take(payload.len() as u64 + 1)
                .read_to_end(&mut held)?;
            if held == payload {
                sync(&file)?;
                return settle_blob(blobs, name, &file, payload);
            }
        }
        // Replaced without a look at what it leads to, which may change. But the way to another file,
        // such as the journal, may go through a directory.
        Some(Entry::Link) | None => {}
        Some(Entry::Other) => {
            return Err(io::Error::other(
                "something that is not a file has its name",
            ));
        }
    }
    // Written beside it and renamed, never written through: the name may be a link to another file.
    // The number is not reused, as another process may be writing to a file that is already there.
    // What it replaces was perhaps not for everyone to read.
    let replaces = is_there.is_some();
    if replaces {
        ensure_no_blob_leads_to(blobs, name)?;
        // The way of a link goes by paths.
        blobs.ensure_in_place()?;
    }
    let partial = blobs.create_partial(name, replaces)?;
    publish(&partial, name, payload)?;
    settle_blob(blobs, name, &partial.file, payload)
}

/// Makes sure that `blobs` can be found after a power cut. The journal has the way to the directory that
/// they are in synced, but not the way that a link leads.
fn sync_way_to(blobs: &Directory) -> io::Result<()> {
    if fs::symlink_metadata(&blobs.path)?.is_symlink() {
        sync_name(&blobs.path)
    } else {
        sync_entry_of(&blobs.path)
    }
}

/// The same for blobs that are links. They are forgotten once that is done, and not before.
fn sync_ways_to_all(relocated: &mut BTreeSet<PathBuf>) -> io::Result<()> {
    sync_names(relocated.iter().map(PathBuf::as_path))?;
    relocated.clear();
    Ok(())
}

/// Syncs the name of a blob, the last step before an event may name it, and looks at it once more. A
/// change by another process is only noticed if it came before that.
fn settle_blob(blobs: &Directory, name: &str, file: &File, payload: &[u8]) -> io::Result<()> {
    blobs.sync_if_possible()?;
    blobs.ensure_names(name, file)?;
    if read_blob(blobs, name, payload.len())? != payload {
        return Err(io::Error::other("another process wrote to it"));
    }
    blobs.ensure_in_place()
}

/// Fails if another blob is a link that leads to `name`, or that cannot be followed now. An event may
/// name that one, and would lose its bytes if they were replaced here.
fn ensure_no_blob_leads_to(blobs: &Directory, name: &str) -> io::Result<()> {
    for other in blobs.links()? {
        let digits = other.as_encoded_bytes();
        let is_blob = digits.len() == 64 && digits.iter().all(u8::is_ascii_hexdigit);
        if !is_blob || other.eq_ignore_ascii_case(name) {
            continue;
        }
        let refused = |why: String| io::Error::other(format!("{} {why}", other.display()));
        match blobs.link_leads_by(&other, name) {
            Ok(false) => {}
            Ok(true) => {
                return Err(refused(
                    "is a link that leads to it, and would lose what it holds".to_owned(),
                ));
            }
            Err(error) => {
                return Err(refused(format!(
                    "is a link that may lead to it, but cannot be followed: {error}"
                )));
            }
        }
    }
    Ok(())
}

/// Writes `payload` to `partial` and gives it `name`, or removes it if that fails.
fn publish(partial: &Partial<'_>, name: &str, payload: &[u8]) -> io::Result<()> {
    let blobs = partial.directory;
    let publish = || {
        (&partial.file).write_all(payload)?;
        sync(&partial.file)?;
        blobs.ensure_names(&partial.name, &partial.file)?;
        // An event is to name it, so it has to be readable, and whoever could guess its name could
        // write to it. Another event may already name what it replaces.
        if read_blob(blobs, &partial.name, payload.len())? != payload {
            return Err(io::Error::other("another process wrote to it"));
        }
        partial.rename(name)?;
        // The name may have gone to another file in between.
        blobs.ensure_names(name, &partial.file)
    };
    publish().inspect_err(|_| partial.discard())
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use std::fs;
    use std::path::Path;

    use super::*;
    #[cfg(unix)]
    use crate::journal::tests::{BEFORE_OPENING, in_time, run_again_in};
    use crate::journal::tests::{
        BEFORE_SYNCING, HOLDING_FAILS, SYNC_FAILS, SYNCED, SYNCED_FILES, assert_outlives_a_crash,
        can_be_left, grown, names_of, temporary_dir,
    };

    #[test]
    fn a_record_may_hold_any_name_that_is_written() {
        assert_eq!(EVENT_KINDS, names_of::<PlethosEventKind>());
    }

    #[test]
    fn plethos_store_persists_replays_verifies_tokens_and_renders_s3_xml() {
        let dir = std::env::temp_dir().join(format!("lupum-plethos-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);

        let token;
        let expected_syn;
        {
            let mut store = open_in(&dir).unwrap();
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
        let mut reopened = open_in(&dir).unwrap();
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

        // What was deleted stays deleted, and no number is used twice.
        let again = open_in(&dir).unwrap();
        assert_eq!(again.synopsis_sha256(), reopened.synopsis_sha256());
        assert_eq!((reopened.next_seq, again.next_seq), (3, 3));
        assert!(
            again
                .get_object("lupum-artifacts", "circuits/divider.json")
                .is_none()
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_crash_while_storing_an_object_does_not_stop_the_store() {
        let dir = temporary_dir("plethos-crash");
        let open = |station_id: &str| {
            PlethosObjectStore::open(PlethosConfig {
                station_id: station_id.into(),
                storage_dir: Some(dir.clone()),
                seed_demo_objects: false,
                ..Default::default()
            })
        };
        let put = |body: &[u8]| {
            let mut store = open("station")?;
            store.put_object(
                "lupum-artifacts",
                "a",
                "text/plain",
                "internal",
                body.to_vec(),
            )?;
            Ok(store.synopsis().total_events as u64)
        };
        put(b"first").unwrap();
        // The crash came before the event was written, but after part of its blob was.
        let blob = dir.join("blobs").join(sha256_bytes_hex(b"second"));
        std::fs::write(&blob, b"sec").unwrap();
        if cfg!(not(unix)) {
            assert!(put(b"second").is_err());
            assert_eq!(fs::read(&blob).unwrap(), b"sec");
            fs::remove_file(&blob).unwrap();
        }
        // Nor does a part that is not under that name matter anywhere.
        fs::write(blob.with_extension("partial-1"), b"sec").unwrap();
        assert_eq!(put(b"second"), Ok(2));
        assert_eq!(std::fs::read(&blob).unwrap(), b"second");
        let events = dir.join("pinax-events.jsonl");
        assert_outlives_a_crash::<PlethosArchiveEvent>(
            &events,
            "seq",
            ("\"key\":\"a\"", "\"key\":\"b\""),
            || put(b"third"),
        );

        // A token holds under whatever name the station has now.
        fs::write(&events, "").unwrap();
        put(b"first").unwrap();
        let store = open("renamed").unwrap();
        let first = &store.events[0];
        assert!(store.verify_capability_token(first.seq, &first.capability_token));
    }

    #[test]
    fn what_is_in_use_can_be_archived_later_but_not_what_has_no_room() {
        let dir = temporary_dir("plethos-in-use");
        let mut store = open_in(&dir).unwrap();
        let mut archive = |key: &str| {
            let archived = store.archive_from_r2("bucket", key, "", b"a".to_vec());
            archived.map(|_| ()).map_err(|failed| failed.is_transient)
        };
        assert_eq!(archive("first"), Ok(()));
        let other = File::open(dir.join("pinax-events.jsonl")).unwrap();
        other.lock().unwrap();
        assert_eq!(archive("a"), Err(true));
        other.unlock().unwrap();
        assert_eq!(archive("a"), Ok(()));
        assert_eq!(archive("../a"), Err(false));
        let full = (0..)
            .map(|key| archive(&key.to_string()))
            .find(Result::is_err);
        assert_eq!(full, Some(Err(false)));
    }

    #[tokio::test]
    async fn what_cannot_be_asked_of_r2_cannot_be_later_either() {
        let client = |region: &str| {
            let text = |text: &str| text.to_owned();
            let endpoint = text("http://127.0.0.1:9");
            let (key, secret) = (text("key"), text("secret"));
            R2Client::new_explicit(
                endpoint,
                text("bucket"),
                text(region),
                text(""),
                key,
                secret,
                true,
                true,
                500,
            )
            .unwrap()
        };
        for (region, is_transient) in [("auto", true), ("a\nb", false)] {
            let read = client(region).read_object("bucket", "a", 1024).await;
            assert_eq!(read.unwrap_err().is_transient, is_transient, "{region}");
        }
    }

    #[test]
    fn what_the_journal_refuses_changes_nothing_in_the_store() {
        let dir = temporary_dir("plethos-refused");
        let mut store = open_in(&dir).unwrap();
        let (kept, synopsis) = put(&mut store, "kept").unwrap();
        // No event names an object that could not be stored.
        let events = dir.join("pinax-events.jsonl");
        let held = fs::read(&events).unwrap();
        let blob = dir.join("blobs").join(sha256_bytes_hex(b"refused"));
        fs::create_dir(&blob).unwrap();
        assert!(put(&mut store, "refused").is_err());
        assert_eq!(fs::read(&events).unwrap(), held);
        fs::remove_dir(&blob).unwrap();
        // It no longer ends as it was left.
        fs::write(&events, "").unwrap();
        assert!(put(&mut store, "refused").is_err());
        assert!(put(&mut store, "kept").is_err());
        assert!(store.delete_object("bucket", "kept").is_err());
        assert_eq!(store.synopsis_sha256(), synopsis);
        assert_eq!(store.synopsis().total_events, 1);
        assert_eq!(store.next_seq, kept.seq + 1);
        assert!(store.get_object("bucket", "refused").is_none());
        assert_eq!(store.get_object("bucket", "kept").unwrap().bytes, b"kept");
    }

    #[test]
    fn an_object_is_on_disk_before_the_event_that_names_it() {
        let dir = temporary_dir("plethos-synced");
        let (events, blobs) = (dir.join("pinax-events.jsonl"), dir.join("blobs"));
        let mut store = open_in(&dir).unwrap();
        SYNCED.take();
        // The second finds its blob there.
        for key in ["a", "b"] {
            SYNCED_FILES.take();
            store
                .put_object("bucket", key, "text/plain", "internal", b"object".to_vec())
                .unwrap();
            let (directories, files) = (SYNCED.take(), SYNCED_FILES.take());
            // How long each file was, and how many directories were synced before it.
            let [(6, blob), (len, event)] = files[..] else {
                panic!("{files:?}");
            };
            assert_eq!(len, fs::metadata(&events).unwrap().len());
            assert_eq!(directories[blob - 1..event], [&*dir, &blobs]);
        }
    }

    #[cfg(unix)]
    #[test]
    fn an_object_whose_blob_would_be_the_journal_is_not_stored() {
        let dir = temporary_dir("plethos-journal-blob");
        let put = |store: &mut PlethosObjectStore, bytes: &[u8]| {
            store.put_object("bucket", "a", "text/plain", "internal", bytes.to_vec())
        };
        put(&mut open_in(&dir).unwrap(), b"kept").unwrap();
        let (events, blobs) = (dir.join("pinax-events.jsonl"), dir.join("blobs"));
        let held = fs::read(&events).unwrap();
        // The journal does not hold the first object, holds the second, and is behind another link.
        for (object, away) in [(&b"new"[..], None), (&held, None), (b"new", Some("away"))] {
            let blob = blobs.join(sha256_bytes_hex(object));
            let file = away.map_or(blob.clone(), |name| dir.join(name));
            fs::rename(fs::canonicalize(&events).unwrap(), &file).unwrap();
            let _ = fs::remove_file(&events);
            std::os::unix::fs::symlink(&blob, &events).unwrap();
            if file != blob {
                std::os::unix::fs::symlink(&file, &blob).unwrap();
            }
            let mut store = open_in(&dir).unwrap();
            let before = store.list_events(9);
            assert!(put(&mut store, object).is_err());
            assert_eq!(fs::read(&events).unwrap(), held);
            assert_eq!(fs::read_dir(&blobs).unwrap().count(), 2);
            assert_eq!(store.get_object("bucket", "a").unwrap().bytes, b"kept");
            assert_eq!(open_in(&dir).unwrap().list_events(9), before);
        }
        // Any other object still is.
        put(&mut open_in(&dir).unwrap(), b"other").unwrap();
        assert_eq!(open_in(&dir).unwrap().synopsis().total_events, 2);

        // Nor if the way to the journal goes through its name.
        let (far, way) = (dir.join("far"), blobs.join(sha256_bytes_hex(b"way")));
        fs::create_dir(&far).unwrap();
        fs::rename(fs::canonicalize(&events).unwrap(), far.join("events")).unwrap();
        fs::remove_file(&events).unwrap();
        std::os::unix::fs::symlink(&far, &way).unwrap();
        std::os::unix::fs::symlink(way.join("events"), &events).unwrap();
        let mut store = open_in(&dir).unwrap();
        assert!(put(&mut store, b"way").is_err());
        put(&mut store, b"third").unwrap();
        drop(store);
        assert_eq!(open_in(&dir).unwrap().synopsis().total_events, 3);
    }

    #[cfg(unix)]
    #[test]
    fn an_archive_in_a_directory_that_cannot_be_synced_is_still_read() {
        use std::os::unix::fs::PermissionsExt;

        let dir = temporary_dir("plethos-unsynced");
        let allow = |at: &Path, mode| {
            fs::set_permissions(at, fs::Permissions::from_mode(mode)).unwrap();
        };
        let may = |mode| allow(&dir, mode);
        // Files can be made in this directory, but it cannot be opened to be synced.
        may(0o300);
        let unsynced = fs::File::open(&dir).is_err();
        let made = open_in(&dir);
        may(0o700);
        assert_eq!(made.is_err(), unsynced);
        let mut store = open_in(&dir).unwrap();
        put(&mut store, "kept").unwrap();

        may(0o300);
        assert_eq!(put(&mut store, "next").is_err(), unsynced);
        let mut store = open_in(&dir).unwrap();
        let held = store
            .get_object("bucket", "kept")
            .map(|object| object.bytes.clone());
        let refused = put(&mut store, "new").is_err();
        may(0o700);
        assert_eq!(held.as_deref(), Some(&b"kept"[..]));
        assert_eq!(refused, unsynced);
        let blob = dir.join("blobs").join(sha256_bytes_hex(b"new"));
        assert_eq!(blob.exists(), !unsynced);
        put(&mut store, "new").unwrap();
        assert_eq!(
            open_in(&dir).unwrap().synopsis_sha256(),
            store.synopsis_sha256()
        );

        // Whoever may only pass through it made nothing there that could be lost.
        may(0o100);
        let passing = open_in(&dir).and_then(|mut store| put(&mut store, "passing"));
        may(0o700);
        passing.unwrap();

        // Without a look at what is in `blobs`, all of it can be read, but nothing more stored.
        let blobs = dir.join("blobs");
        allow(&blobs, 0o300);
        let opened = open_in(&dir).map(|mut store| {
            let refused = put(&mut store, "unlisted").is_err();
            (refused, store.delete_object("bucket", "kept"))
        });
        allow(&blobs, 0o700);
        assert_eq!(opened, Ok((unsynced, Ok(true))));
        let store = open_in(&dir).unwrap();
        assert!(store.get_object("bucket", "kept").is_none());
        assert!(store.get_object("bucket", "passing").is_some());
        assert_eq!(store.get_object("bucket", "unlisted").is_none(), unsynced);
        // Nor is what was refused left there.
        let blob = blobs.join(sha256_bytes_hex(b"unlisted"));
        assert_eq!(blob.exists(), !unsynced);
    }

    #[cfg(unix)]
    #[test]
    fn nothing_is_stored_where_a_link_leads_before_that_is_synced() {
        use std::os::unix::fs::PermissionsExt;

        let dir = temporary_dir("plethos-linked");
        let blobs = dir.join("blobs");
        let mut events = 0;
        for name in ["one", "other"] {
            let there = temporary_dir(&format!("plethos-{name}"));
            let may = |mode| fs::set_permissions(&there, fs::Permissions::from_mode(mode)).unwrap();
            fs::create_dir(there.join("blobs")).unwrap();
            if let Ok(before) = fs::read_dir(&blobs) {
                for blob in before.map(Result::unwrap) {
                    fs::copy(blob.path(), there.join("blobs").join(blob.file_name())).unwrap();
                }
                fs::remove_file(&blobs).unwrap();
            }
            std::os::unix::fs::symlink(there.join("blobs"), &blobs).unwrap();
            // It cannot be opened to be synced, nor could whoever made `blobs` there do that.
            may(0o300);
            let unsynced = fs::File::open(&there).is_err();
            let store = &mut open_in(&dir).unwrap();
            let held = store.synopsis().total_events;
            let refused = put(store, &format!("early in {name}")).is_err();
            may(0o700);
            assert_eq!(refused, unsynced);
            assert_eq!(store.synopsis().total_events == held, unsynced);
            put(store, name).unwrap();
            // Another may have taken its place since.
            may(0o300);
            assert_eq!(put(store, &format!("late in {name}")).is_err(), unsynced);
            may(0o700);
            events += if unsynced { 1 } else { 3 };
            let blob = there.join("blobs").join(sha256_bytes_hex(name.as_bytes()));
            assert_eq!(fs::read(blob).unwrap(), name.as_bytes());
        }
        assert_eq!(open_in(&dir).unwrap().synopsis().total_events, events);
    }

    #[cfg(unix)]
    #[test]
    fn nothing_is_stored_in_a_directory_that_replaced_that_of_earlier_blobs() {
        let dir = temporary_dir("plethos-switched");
        let (blobs, away) = (dir.join("blobs"), dir.join("away"));
        let mut store = open_in(&dir).unwrap();
        put(&mut store, "a").unwrap();
        fs::rename(&blobs, &away).unwrap();
        fs::create_dir(&blobs).unwrap();
        assert!(put(&mut store, "b").is_err());
        assert_eq!(fs::read_dir(&blobs).unwrap().count(), 0);
        assert!(open_in(&dir).is_err());

        fs::remove_dir(&blobs).unwrap();
        // It is the same one by way of a link.
        std::os::unix::fs::symlink(&away, &blobs).unwrap();
        put(&mut store, "b").unwrap();
        fs::remove_file(&blobs).unwrap();
        fs::rename(&away, &blobs).unwrap();
        put(&mut store, "b").unwrap();
        let synopsis = store.synopsis_sha256();
        assert_eq!(open_in(&dir).unwrap().synopsis_sha256(), synopsis);
    }

    #[test]
    fn a_last_event_without_its_newline_is_one_that_could_be_next() {
        let dir = temporary_dir("plethos-repeated");
        let mut store = open_in(&dir).unwrap();
        store
            .put_object("bucket", "a", "text/plain", "internal", b"gone".to_vec())
            .unwrap();
        store.delete_object("bucket", "a").unwrap();
        let events = dir.join("pinax-events.jsonl");
        let held = fs::read_to_string(&events).unwrap();
        let lines: Vec<_> = held.lines().collect();
        let first = format!("{}\n", lines[0]);
        let changed = |at: usize, change: fn(&mut PlethosArchiveEvent)| {
            let mut event = store.events[at].clone();
            change(&mut event);
            seal(&mut event);
            serde_json::to_string(&event).unwrap()
        };
        for (before, event) in [
            // One would bring back what is gone, and nothing is left for the others to delete.
            (&held, lines[0].to_owned()),
            (&held, lines[1].to_owned()),
            (&held, changed(1, |event| event.seq = 3)),
            (&first, changed(1, |event| event.seq = 3)),
            // No digest covers these.
            (&first, changed(1, |event| event.content_type.clear())),
            (
                &first,
                changed(1, |event| event.classification = "public".into()),
            ),
            (
                &first,
                changed(0, |event| {
                    (event.seq, event.classification) = (2, "A".into())
                }),
            ),
        ] {
            // Whether or not its last byte is there too.
            for cut in 0..2 {
                let ending = format!("{before}{}", &event[..event.len() - cut]);
                fs::write(&events, &ending).unwrap();
                let refused = open_in(&dir).err().unwrap();
                let is_told = refused.contains("no newline and is not one that could come next");
                assert_eq!(is_told, cut == 0, "{refused}");
                assert_eq!(fs::read_to_string(&events).unwrap(), ending);
            }
            // With its newline it may be from an older version, or have been changed by hand.
            fs::write(&events, format!("{before}{event}\n")).unwrap();
            assert!(open_in(&dir).is_ok(), "{event}");
        }
        for (kept, end) in [(1, ""), (2, ""), (1, "\r"), (2, "\r")] {
            let whole = lines[..kept].join("\n") + end;
            fs::write(&events, &whole).unwrap();
            assert_eq!(
                open_in(&dir).unwrap().list_events(9),
                store.list_events(9)[..kept]
            );
            assert_eq!(fs::read_to_string(&events).unwrap(), whole + "\n");
        }
        // Older versions used a number again after an event that they wrote but could not sync.
        fs::write(&events, format!("{}\n{held}", lines[0])).unwrap();
        assert_eq!(open_in(&dir).unwrap().synopsis().total_events, 3);
        let [mut again, other] = [0, 1].map(|at| store.events[at].clone());
        again.seq = other.seq;
        seal(&mut again);
        let twice = format!("{held}{}\n", serde_json::to_string(&again).unwrap());
        fs::write(&events, twice).unwrap();
        let store = open_in(&dir).unwrap();
        for event in [again, other] {
            assert!(store.verify_capability_token(event.seq, &event.capability_token));
        }
    }

    #[test]
    fn an_object_that_is_larger_than_any_may_be_is_not_read() {
        let dir = temporary_dir("plethos-large");
        let open = || {
            PlethosObjectStore::open(PlethosConfig {
                storage_dir: Some(dir.clone()),
                seed_demo_objects: false,
                max_object_bytes: usize::MAX,
                ..Default::default()
            })
        };
        let most = vec![0; MOST_OBJECT_BYTES];
        let mut store = open().unwrap();
        store
            .put_object("bucket", "a", "text/plain", "internal", most.clone())
            .unwrap();
        assert!(open().is_ok());

        // One byte more, and otherwise as good as that one.
        let larger = [&most[..], &[0]].concat();
        let mut event = store.events[0].clone();
        event.size_bytes = larger.len();
        event.content_sha256 = sha256_bytes_hex(&larger);
        seal(&mut event);
        let blob = dir.join("blobs").join(&event.content_sha256);
        fs::write(&blob, &larger).unwrap();
        let line = serde_json::to_string(&event).unwrap();
        fs::write(dir.join("pinax-events.jsonl"), line + "\n").unwrap();
        let refused = open().err().unwrap();
        assert!(
            refused.contains("none may have more than 1048576"),
            "{refused}"
        );
    }

    #[test]
    fn a_blob_is_read_back_only_if_it_is_a_file_of_the_size_it_had() {
        let dir = temporary_dir("plethos-read");
        let open = open_in;
        let mut store = open(&dir).unwrap();
        store
            .put_object("bucket", "a", "text/plain", "internal", b"whole".to_vec())
            .unwrap();
        let blob = dir.join("blobs").join(sha256_bytes_hex(b"whole"));
        for held in ["whol", "whole and more", "other"] {
            fs::write(&blob, held).unwrap();
            assert!(open(&dir).is_err());
        }
        fs::remove_file(&blob).unwrap();
        #[cfg(unix)]
        {
            let made = std::process::Command::new("mkfifo").arg(&blob).status();
            assert!(made.unwrap().success());
            let dir = dir.clone();
            assert!(in_time(move || open(&dir).is_err()));
            fs::remove_file(&blob).unwrap();
        }
        fs::write(&blob, "whole").unwrap();
        assert!(open(&dir).is_ok());

        // An event that a crash cut short is not kept, so neither has its object to be there.
        let events = dir.join("pinax-events.jsonl");
        let whole = fs::read(&events).unwrap();
        fs::write(&events, &whole[..whole.len() - 2]).unwrap();
        fs::remove_file(&blob).unwrap();
        let events = open(&dir).map(|store| store.synopsis().total_events);
        assert_eq!(events.ok(), cfg!(unix).then_some(0));
    }

    #[cfg(unix)] // Windows has no other way to tell files apart than what they hold and when.
    #[test]
    fn only_the_file_that_was_written_is_published() {
        let blobs = temporary_dir("plethos-publish");
        let path = blobs.join("blob");
        let held = Directory::hold(&blobs).unwrap();
        let create = || {
            let partial = held.create_partial("blob", false).unwrap();
            let its_path = blobs.join(&partial.name);
            (partial, its_path)
        };
        let (partial, its_path) = create();
        fs::remove_file(&its_path).unwrap();
        fs::write(&its_path, b"theirs").unwrap();
        assert!(publish(&partial, "blob", b"ours").is_err());
        assert_eq!(fs::read(&its_path).unwrap(), b"theirs");
        assert!(!path.exists());

        // A link to it would lead nowhere once what is left behind is cleaned up.
        let (partial, its_path) = create();
        let elsewhere = blobs.join("blob.partial-9");
        fs::rename(&its_path, &elsewhere).unwrap();
        std::os::unix::fs::symlink(&elsewhere, &its_path).unwrap();
        assert!(publish(&partial, "blob", b"ours").is_err());
        assert!(path.symlink_metadata().is_err());

        // Nor is what someone else had written to it, which goes on after what is written now.
        let (partial, its_path) = create();
        fs::write(&its_path, b"theirs").unwrap();
        fs::write(&elsewhere, b"ours").unwrap();
        std::os::unix::fs::symlink(&elsewhere, &path).unwrap();
        assert!(publish(&partial, "blob", b"ours").is_err());
        assert_eq!(fs::read(&path).unwrap(), b"ours");
        store_in(&blobs, "blob", b"ours").unwrap();
        assert!(!path.is_symlink());
        assert_eq!(fs::read(&path).unwrap(), b"ours");

        let (partial, its_path) = create();
        assert!(publish(&partial, "missing/blob", b"ours").is_err());
        assert!(!its_path.exists());
    }

    fn open_in(dir: &Path) -> Result<PlethosObjectStore, String> {
        PlethosObjectStore::open(PlethosConfig {
            storage_dir: Some(dir.to_owned()),
            seed_demo_objects: false,
            ..Default::default()
        })
    }

    fn put(
        store: &mut PlethosObjectStore,
        key: &str,
    ) -> Result<(PlethosObjectMeta, String), String> {
        store.put_object("bucket", key, "text/plain", "internal", key.into())
    }

    /// For a journal none of whose objects is there.
    fn nowhere() -> Directory {
        Directory::hold(Path::new(".")).unwrap()
    }

    fn store_in(blobs: &Path, name: &str, payload: &[u8]) -> io::Result<()> {
        store_blob(&Directory::hold(blobs)?, name, payload)
    }

    #[test]
    fn a_start_syncs_the_blobs_before_the_journal_that_names_them() {
        let dir = temporary_dir("plethos-start-order");
        let blobs = dir.join("blobs");
        let mut store = open_in(&dir).unwrap();
        put(&mut store, "a").unwrap();
        drop(store);
        let journal = dir.join("pinax-events.jsonl");
        let events = fs::read_to_string(&journal).unwrap();
        // The archive too, and then only the blobs, as nobody may list the archive.
        for (may_list, first) in [(true, &[&dir, &blobs][..]), (false, &[&blobs])] {
            // As a crash can leave one that an older version wrote.
            fs::write(&journal, events.trim_end()).unwrap();
            SYNCED.take();
            SYNCED_FILES.take();
            #[cfg(unix)]
            let allow = |mode| {
                use std::os::unix::fs::PermissionsExt as _;
                fs::set_permissions(&dir, fs::Permissions::from_mode(mode)).unwrap();
            };
            #[cfg(unix)]
            allow(if may_list { 0o700 } else { 0o300 });
            let opened = open_in(&dir).map(|store| store.synopsis().total_events);
            #[cfg(unix)]
            allow(0o700);
            assert_eq!(opened, Ok(1), "{may_list}");
            assert_eq!(fs::read_to_string(&journal).unwrap(), events);
            let (directories, files) = (SYNCED.take(), SYNCED_FILES.take());
            // The blob itself, then all that leads to it, and then the journal.
            let (blob, (len, before)) = (files[0], files[1]);
            assert_eq!((blob.0, len), (1, events.len() as u64));
            assert!(!directories[..blob.1].contains(&blobs));
            for first in first {
                assert!(directories[..before].contains(first), "{directories:?}");
            }
        }
        // One that was moved elsewhere before, where a link leads now.
        #[cfg(unix)]
        {
            let (blob, away) = (blobs.join(sha256_bytes_hex(b"a")), dir.join("away/a"));
            fs::create_dir(dir.join("away")).unwrap();
            fs::rename(&blob, &away).unwrap();
            std::os::unix::fs::symlink(&away, &blob).unwrap();
            fs::write(&journal, events.trim_end()).unwrap();
            fn lose(directory: &Path) {
                if directory.ends_with("away") {
                    fs::rename(directory, directory.with_extension("lost")).unwrap();
                } else {
                    BEFORE_SYNCING.set(Some(lose));
                }
            }
            BEFORE_SYNCING.set(Some(lose));
            let failed = open_in(&dir).err().unwrap();
            assert!(failed.contains("cannot sync"), "{failed}");
            assert_eq!(fs::read_to_string(&journal).unwrap(), events.trim_end());
            fs::rename(dir.join("away.lost"), dir.join("away")).unwrap();
        }
        fs::write(&journal, events.trim_end()).unwrap();
        SYNC_FAILS.set(Some(io::ErrorKind::StorageFull));
        let failed = open_in(&dir).err().unwrap();
        assert!(failed.contains("cannot sync"), "{failed}");
        assert_eq!(fs::read_to_string(&journal).unwrap(), events.trim_end());
    }

    #[test]
    fn blobs_that_cannot_be_opened_just_now_stop_the_start() {
        let dir = temporary_dir("plethos-out-of-files");
        for (kind, is_refused) in [
            (io::ErrorKind::Other, true),
            (io::ErrorKind::PermissionDenied, false),
        ] {
            HOLDING_FAILS.set(Some(kind));
            assert_eq!(open_in(&dir).is_err(), is_refused, "{kind}");
        }
        put(&mut open_in(&dir).unwrap(), "a").unwrap();
        HOLDING_FAILS.set(Some(io::ErrorKind::PermissionDenied));
        // Where it can be read at all, not even what is there already is stored.
        assert!(
            open_in(&dir)
                .and_then(|mut store| put(&mut store, "a"))
                .is_err()
        );
    }

    #[cfg(unix)]
    #[test]
    fn every_way_to_a_blob_is_synced_even_if_that_of_another_may_not_be() {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let dir = fs::canonicalize(temporary_dir("plethos-two-links")).unwrap();
        let mut store = open_in(&dir).unwrap();
        for key in ["a", "b"] {
            put(&mut store, key).unwrap();
            let (blob, away) = (
                dir.join("blobs").join(sha256_bytes_hex(key.as_bytes())),
                dir.join(key),
            );
            fs::create_dir(&away).unwrap();
            fs::rename(&blob, away.join("blob")).unwrap();
            symlink(away.join("blob"), blob).unwrap();
        }
        for (closed, other) in [("a", "b"), ("b", "a")].map(|(a, b)| (dir.join(a), dir.join(b))) {
            let may =
                |mode| fs::set_permissions(&closed, fs::Permissions::from_mode(mode)).unwrap();
            // Files can still be made there, so whoever made this one may not have synced it.
            may(0o300);
            let is_denied = fs::File::open(&closed).is_err();
            SYNCED.take();
            let mut store = open_in(&dir).unwrap();
            assert!(SYNCED.take().contains(&other));
            assert_eq!(put(&mut store, "c").is_err(), is_denied);
            may(0o700);
            SYNCED.take();
            put(&mut store, "c").unwrap();
            assert_eq!(SYNCED.take().contains(&closed), is_denied);
        }
        // The blobs are gone just as the first one was read, and back for the next.
        BEFORE_OPENING.set(Some(|_| {
            BEFORE_OPENING.set(Some(|blobs| {
                fs::rename(blobs, blobs.with_extension("gone")).unwrap();
                BEFORE_OPENING.set(Some(|blobs| {
                    fs::rename(blobs.with_extension("gone"), blobs).unwrap();
                }));
            }));
        }));
        let refused = open_in(&dir).unwrap_err();
        assert!(refused.contains("cannot look at"), "{refused}");
    }

    thread_local! {
        /// The blobs that a test may replace. Whatever else is synced belongs to someone else.
        static OURS: std::cell::RefCell<PathBuf> = const { std::cell::RefCell::new(PathBuf::new()) };
    }

    #[cfg(unix)] // Windows renames no directory that is open.
    #[test]
    fn a_directory_that_takes_the_place_of_the_blobs_is_left_as_it_is() {
        let outer = fs::canonicalize(temporary_dir("plethos-untouched")).unwrap();
        let theirs = outer.join("blobs");
        fs::create_dir(&theirs).unwrap();
        let dir = outer.join("archive");
        let (blobs, name) = (dir.join("blobs"), sha256_bytes_hex(b"a"));
        OURS.set(blobs.clone());
        // As its way is synced, and then only as it is synced itself.
        for syncs in [1, 2] {
            thread_local! {
                static LEFT: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
            }
            fn replace_blobs(directory: &Path) {
                let blobs = OURS.with_borrow(Clone::clone);
                // The journal has other directories synced first.
                let is_near = directory == blobs || Some(directory) == blobs.parent();
                LEFT.set(LEFT.get() - u32::from(is_near));
                if LEFT.get() > 0 || !is_near {
                    return BEFORE_SYNCING.set(Some(replace_blobs));
                }
                fs::rename(&blobs, blobs.with_extension("old")).unwrap();
                fs::create_dir(&blobs).unwrap();
                fs::write(blobs.join(sha256_bytes_hex(b"a")), b"theirs").unwrap();
            }
            let mut store = open_in(&dir).unwrap();
            LEFT.set(syncs);
            BEFORE_SYNCING.set(Some(replace_blobs));
            let refused = store.put_object("bucket", "a", "text/plain", "internal", b"a".into());
            assert!(refused.is_err());
            assert!(BEFORE_SYNCING.take().is_none());
            assert_eq!(fs::read_dir(&blobs).unwrap().count(), 1);
            assert_eq!(fs::read(blobs.join(&name)).unwrap(), b"theirs");
            assert_eq!(blobs.with_extension("old").join(&name).exists(), syncs > 1);
            drop(store);
            fs::remove_dir_all(&blobs).unwrap();
            fs::rename(blobs.with_extension("old"), &blobs).unwrap();
        }
        assert_eq!(fs::read_dir(&theirs).unwrap().count(), 0);
        assert_eq!(fs::read_dir(&outer).unwrap().count(), 2);
    }

    #[cfg(unix)]
    #[test]
    fn an_archive_whose_blobs_are_replaced_while_it_is_read_is_not_opened() {
        let dir = temporary_dir("plethos-replayed");
        let mut store = open_in(&dir).unwrap();
        for key in ["a", "b"] {
            put(&mut store, key).unwrap();
        }
        drop(store);
        // Neither directory has every object after this.
        BEFORE_OPENING.set(Some(|_| {
            BEFORE_OPENING.set(Some(|_| {
                BEFORE_OPENING.set(Some(|blobs| {
                    let (old, name) = (blobs.with_extension("old"), sha256_bytes_hex(b"b"));
                    fs::rename(blobs, &old).unwrap();
                    fs::create_dir(blobs).unwrap();
                    fs::copy(old.join(&name), blobs.join(&name)).unwrap();
                }));
            }));
        }));
        let refused = open_in(&dir).unwrap_err();
        assert!(BEFORE_OPENING.take().is_none());
        assert!(refused.contains("took its place"), "{refused}");
    }

    #[cfg(windows)]
    #[test]
    fn the_blobs_of_an_open_archive_keep_their_name() {
        let dir = temporary_dir("plethos-held");
        let _store = open_in(&dir).unwrap();
        assert!(fs::rename(dir.join("blobs"), dir.join("away")).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn no_event_names_a_blob_whose_directory_was_replaced_before_it_was_synced() {
        let dir = temporary_dir("plethos-replaced");
        let put = |store: &mut PlethosObjectStore| {
            store.put_object("bucket", "a", "text/plain", "internal", b"a".into())
        };
        let store = open_in(&dir).unwrap();
        let blobs = dir.join("blobs");
        BEFORE_SYNCING.set(Some(|blobs| {
            fs::rename(blobs, blobs.with_extension("old")).unwrap();
            fs::create_dir(blobs).unwrap();
        }));
        let refused = store_in(&blobs, "name", b"a").unwrap_err();
        assert!(refused.to_string().contains("took its place"), "{refused}");
        assert!(blobs.with_extension("old").join("name").is_file());
        fs::remove_dir_all(blobs.with_extension("old")).unwrap();

        // The store itself has the way to that directory synced before.
        drop(store);
        let mut store = open_in(&dir).unwrap();
        OURS.set(blobs.clone());
        fn replace_blobs(directory: &Path) {
            if OURS.with_borrow(|ours| directory == ours) {
                fs::rename(directory, directory.with_extension("old")).unwrap();
                fs::create_dir(directory).unwrap();
            } else {
                BEFORE_SYNCING.set(Some(replace_blobs));
            }
        }
        BEFORE_SYNCING.set(Some(replace_blobs));
        assert!(put(&mut store).is_err());
        assert!(BEFORE_SYNCING.take().is_none());
        drop(store);
        assert_eq!(open_in(&dir).unwrap().synopsis().total_events, 0);
    }

    #[test]
    fn no_event_names_a_blob_that_was_written_to_while_its_name_was_synced() {
        let dir = temporary_dir("plethos-overwritten");
        let blobs = dir.join("blobs");
        fs::create_dir_all(&blobs).unwrap();
        for is_there in [false, true] {
            if is_there {
                store_in(&blobs, "name", b"a").unwrap();
            }
            for meanwhile in [b"b".as_slice(), b"", b"ab"] {
                thread_local! {
                    static WRITTEN: std::cell::Cell<&'static [u8]> = const { std::cell::Cell::new(b"") };
                }
                WRITTEN.set(meanwhile);
                BEFORE_SYNCING.set(Some(|blobs| {
                    fs::write(blobs.join("name"), WRITTEN.get()).unwrap();
                }));
                assert!(store_in(&blobs, "name", b"a").is_err());
                assert!(BEFORE_SYNCING.take().is_none());
                if is_there {
                    fs::write(blobs.join("name"), b"a").unwrap();
                } else {
                    fs::remove_file(blobs.join("name")).unwrap();
                }
            }
        }
        store_in(&blobs, "name", b"a").unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_blob_that_another_one_is_a_link_to_is_not_replaced() {
        use std::os::unix::fs::symlink;

        let dir = temporary_dir("plethos-linked-blob");
        let put = |store: &mut PlethosObjectStore, key: &str, bytes: &[u8]| {
            store.put_object("bucket", key, "text/plain", "internal", bytes.to_vec())
        };
        put(&mut open_in(&dir).unwrap(), "kept", b"kept").unwrap();
        let (blobs, away) = (dir.join("blobs"), dir.join("away"));
        let [kept, new] = [b"kept", b"new!"].map(|object| sha256_bytes_hex(object));
        // Neither that nor a link to nothing or to itself is about the new one.
        for (name, target) in [
            ("missing", "nowhere"),
            ("loop", "loop"),
            ("not in", "loop/a"),
        ] {
            symlink(target, blobs.join(name)).unwrap();
        }

        let by_way_of_another = format!("../blobs/{new}");
        // One more path to the same directory, that a Mac does not take for another name of it.
        let real = fs::canonicalize(&blobs).unwrap().join(&new);
        let alias = Path::new("/System/Volumes/Data").join(real.strip_prefix("/").unwrap());
        let by_an_alias = if alias.parent().unwrap().is_dir() {
            alias.to_str().unwrap()
        } else {
            &by_way_of_another
        };
        for (target, is_behind_a_link) in [
            (new.as_str(), false),
            (by_way_of_another.as_str(), false),
            (by_an_alias, false),
            (new.as_str(), true),
        ] {
            fs::rename(blobs.join(&kept), &away).unwrap();
            if is_behind_a_link {
                symlink(&away, blobs.join(&new)).unwrap();
            } else {
                fs::copy(&away, blobs.join(&new)).unwrap();
            }
            symlink(target, blobs.join(&kept)).unwrap();

            let mut store = open_in(&dir).unwrap();
            assert!(put(&mut store, "new", b"new!").is_err());
            let refused = store_in(&blobs, &new, b"new!").unwrap_err();
            assert!(refused.to_string().contains(&kept), "{refused}");
            assert!(store.get_object("bucket", "new").is_none());
            drop(store);
            let held = open_in(&dir).unwrap().get_object("bucket", "kept").unwrap();
            assert_eq!(held.bytes, b"kept");

            for name in [&kept, &new] {
                fs::remove_file(blobs.join(name)).unwrap();
            }
            fs::rename(&away, blobs.join(&kept)).unwrap();
        }
        // Nothing depends on this one, although it holds what the other should.
        fs::copy(blobs.join(&kept), blobs.join(&new)).unwrap();
        put(&mut open_in(&dir).unwrap(), "new", b"new!").unwrap();
        assert_eq!(open_in(&dir).unwrap().synopsis().active_objects, 2);
    }

    #[cfg(unix)]
    #[test]
    fn a_blob_is_not_replaced_while_the_link_of_another_cannot_be_followed() {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let dir = temporary_dir("plethos-unplugged");
        let put = |store: &mut PlethosObjectStore, key: &str, bytes: &[u8]| {
            store.put_object("bucket", key, "text/plain", "internal", bytes.to_vec())
        };
        put(&mut open_in(&dir).unwrap(), "kept", b"kept").unwrap();
        let (blobs, drive, unplugged) = (dir.join("blobs"), dir.join("drive"), dir.join("away"));
        let [kept, new] = [b"kept", b"new!"].map(|object| blobs.join(sha256_bytes_hex(object)));
        let new_name = new.file_name().unwrap();
        fs::create_dir(&drive).unwrap();
        fs::rename(&kept, drive.join("whole")).unwrap();
        symlink(&new, drive.join("way")).unwrap();

        for (of_new, of_kept) in [
            // By way of a link to the file, or to its directory, or of a link on the drive.
            (Some(drive.join("whole")), PathBuf::from(new_name)),
            (Some(drive.clone()), Path::new(new_name).join("whole")),
            (None, drive.join("way")),
        ] {
            match of_new {
                Some(target) => symlink(target, &new).unwrap(),
                None => drop(fs::copy(drive.join("whole"), &new).unwrap()),
            }
            symlink(of_kept, &kept).unwrap();

            let mut store = open_in(&dir).unwrap();
            fs::rename(&drive, &unplugged).unwrap();
            assert!(put(&mut store, "new", b"new!").is_err());
            let refused = store_in(&blobs, new_name.to_str().unwrap(), b"new!").unwrap_err();
            fs::rename(&unplugged, &drive).unwrap();
            let refused = refused.to_string();
            assert!(refused.contains("cannot be followed"), "{refused}");
            let held = open_in(&dir).unwrap().get_object("bucket", "kept").unwrap();
            assert_eq!(held.bytes, b"kept");
            for blob in [&kept, &new] {
                fs::remove_file(blob).unwrap();
            }
        }

        // What cannot be looked at now may be a directory, on the way to anything.
        symlink(&blobs, drive.join("directory")).unwrap();
        symlink(drive.join("directory"), &new).unwrap();
        let allow = |mode| fs::set_permissions(&drive, fs::Permissions::from_mode(mode)).unwrap();
        allow(0o000);
        let stored = store_in(&blobs, new_name.to_str().unwrap(), b"new!");
        allow(0o700);
        assert!(stored.is_err() && new.is_symlink());
    }

    #[cfg(unix)]
    #[test]
    fn an_archive_in_a_working_directory_that_cannot_be_listed_is_still_read() {
        use std::os::unix::fs::PermissionsExt;

        const UNLISTED: &str = "LUPUM_TEST_UNLISTED_DIRECTORY";
        let allow = |directory: &Path, mode| {
            fs::set_permissions(directory, fs::Permissions::from_mode(mode)).unwrap();
        };
        let open = |directory: &Path| open_in(directory);
        // The other process is told which one that is, so that it changes no other.
        let Some(unlisted) = std::env::var_os(UNLISTED) else {
            let dir = fs::canonicalize(temporary_dir("plethos-unlisted")).unwrap();
            put(&mut open(&dir).unwrap(), "kept").unwrap();
            let ran = run_again_in(&dir, UNLISTED, &dir);
            allow(&dir, 0o700);
            return ran.unwrap();
        };
        let here = Path::new(".");
        assert_eq!(fs::canonicalize(here).unwrap(), unlisted);
        let before = fs::metadata(here).unwrap().permissions();
        for (storage, key) in [("", "a"), (".", "b")] {
            allow(here, 0o300);
            let unsynced = fs::File::open(here).is_err();
            let mut store = open(Path::new(storage)).unwrap();
            assert_eq!(store.get_object("bucket", "kept").unwrap().bytes, b"kept");
            assert_eq!(put(&mut store, key).is_err(), unsynced);
            fs::set_permissions(here, before.clone()).unwrap();
            put(&mut store, key).unwrap();
        }
    }

    #[cfg(unix)]
    #[test]
    fn an_archive_below_a_directory_that_may_not_be_passed_takes_objects() {
        use std::os::unix::fs::PermissionsExt;

        const CLOSED: &str = "LUPUM_TEST_CLOSED_DIRECTORY";
        let may_pass = |directory: &Path, may: bool| {
            let mode = if may { 0o700 } else { 0o000 };
            fs::set_permissions(directory, fs::Permissions::from_mode(mode)).unwrap();
        };
        // The other process is told which one to close.
        let Some(closed) = std::env::var_os(CLOSED) else {
            let closed = fs::canonicalize(temporary_dir("plethos-below")).unwrap();
            let work = closed.join("work");
            fs::create_dir(&work).unwrap();
            let ran = run_again_in(&work, CLOSED, &closed);
            may_pass(&closed, true);
            ran.unwrap();
            assert!(work.join("data/blobs").is_dir());
            return;
        };
        assert_eq!(fs::canonicalize("..").unwrap(), closed);
        may_pass(Path::new(&closed), false);
        for (key, others) in [("a", 0), ("b", 1)] {
            let mut store = open_in(Path::new("data")).unwrap();
            assert_eq!(store.synopsis().active_objects, others);
            for key in [key, "deleted"] {
                put(&mut store, key).unwrap();
            }
            assert!(store.delete_object("bucket", "deleted").unwrap());
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_blob_that_cannot_be_read_is_not_replaced() {
        use std::os::unix::fs::PermissionsExt;

        let blobs = temporary_dir("plethos-blob");
        let blob = blobs.join("name");
        store_in(&blobs, "name", b"whole").unwrap();
        store_in(&blobs, "name", b"whole").unwrap();
        std::fs::set_permissions(&blob, std::fs::Permissions::from_mode(0o200)).unwrap();
        let unreadable = std::fs::File::open(&blob).is_err();
        assert_eq!(store_in(&blobs, "name", b"other").is_err(), unreadable);
        std::fs::set_permissions(&blob, std::fs::Permissions::from_mode(0o600)).unwrap();
        if unreadable {
            assert_eq!(std::fs::read(&blob).unwrap(), b"whole");
        }
        // Nobody but a person can tell what a pipe or a directory is there for.
        let directory = blobs.join("directory");
        fs::create_dir(&directory).unwrap();
        let refused = store_in(&blobs, "directory", b"whole").unwrap_err();
        assert!(refused.to_string().contains("not a file"), "{refused}");
        assert_eq!(fs::read_dir(&blobs).unwrap().count(), 2);
        // Longer than what it should hold, and starting with it.
        store_in(&blobs, "name", b"who").unwrap();
        assert_eq!(std::fs::read(&blob).unwrap(), b"who");

        // What lets others read a file is not only its permissions, so none of it is kept.
        let mode_of = |blob: &Path| fs::metadata(blob).unwrap().permissions().mode() & 0o777;
        fs::set_permissions(&blob, fs::Permissions::from_mode(0o644)).unwrap();
        store_in(&blobs, "name", b"why").unwrap();
        assert_eq!(mode_of(&blob), 0o600);

        // A blob that is a link, or a leftover that is one, does not lead to another file.
        let other = blobs.join("other");
        std::fs::write(&other, b"theirs").unwrap();
        // A new one is like any other file.
        store_in(&blobs, "new", b"ours").unwrap();
        assert_eq!(mode_of(&blobs.join("new")), mode_of(&other));
        for name in ["symbolic", "symbolic.partial-1"] {
            std::os::unix::fs::symlink(&other, blobs.join(name)).unwrap();
        }
        std::fs::hard_link(&other, blobs.join("hard")).unwrap();
        for (name, target) in [
            ("matching", other.as_path()),
            ("nowhere", Path::new("missing")),
        ] {
            std::os::unix::fs::symlink(target, blobs.join(name)).unwrap();
            store_in(&blobs, name, b"theirs").unwrap();
            assert!(fs::symlink_metadata(blobs.join(name)).unwrap().is_file());
            assert_eq!(mode_of(&blobs.join(name)), 0o600);
        }
        // The way to something else may go through this one.
        let way = blobs.join("way");
        std::os::unix::fs::symlink(&blobs, &way).unwrap();
        let refused = store_in(&blobs, "way", b"theirs").unwrap_err();
        assert!(refused.to_string().contains("not a file"), "{refused}");
        assert!(way.is_symlink());
        for name in ["symbolic", "hard"] {
            store_in(&blobs, name, b"ours").unwrap();
            assert_eq!(std::fs::read(blobs.join(name)).unwrap(), b"ours");
            assert_eq!(std::fs::read(&other).unwrap(), b"theirs");
        }
        // Whoever wrote that leftover may not be done with it.
        assert!(blobs.join("symbolic.partial-1").is_symlink());
        assert!(!blobs.join("symbolic.partial-2").exists());
    }

    #[test]
    fn an_object_too_large_for_the_cache_replaces_the_one_in_it() {
        let config = PlethosConfig {
            cache_max_bytes: 16 * 1024,
            ..PlethosConfig::default()
        };
        let mut store = PlethosObjectStore::open(config).unwrap();
        for (classification, len) in [("internal", 1), ("restricted", 16 * 1024 + 1)] {
            let put = store.put_object("bucket", "a", "", classification, vec![b'a'; len]);
            put.unwrap();
            let (object, ..) = store.get_object_cached("bucket", "a").unwrap();
            assert_eq!(object.bytes.len(), len);
            assert_eq!(object.meta.classification, classification);
        }
        assert_eq!(store.cache_bytes, 0);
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

    fn in_memory(station_id: &str) -> PlethosObjectStore {
        PlethosObjectStore::open(PlethosConfig {
            station_id: station_id.into(),
            max_objects: usize::MAX,
            max_object_bytes: usize::MAX,
            seed_demo_objects: false,
            ..Default::default()
        })
        .unwrap()
    }

    /// Whether a crash can leave the first `cut` bytes of `event` where `store` archives the next.
    fn can_be_left_to(
        store: &mut PlethosObjectStore,
        event: &PlethosArchiveEvent,
        cut: usize,
    ) -> bool {
        let line = serde_json::to_vec(event).unwrap();
        can_be_left(&line, cut, |step| store.answer(&nowhere(), step))
    }

    #[test]
    fn an_end_that_no_event_goes_on_from_is_damage() {
        let digest = "0123456789abcdef".repeat(4);
        let mut store = in_memory("station");
        let mut event = |end: &str| {
            let start = "{\"station_id\":\"a \\\"b\",\"seq\":1,\"kind\":\"";
            let line = [start, end].concat();
            can_be_left(line.as_bytes(), line.len(), |step| {
                store.answer(&nowhere(), step)
            })
        };
        let object = "put_object\",\"bucket\":\"bucket\",\"key\":\"k\",\"content_type\":\"t\"";
        let sized = format!("{object},\"classification\":\"public\",\"size_bytes\":");
        let content = format!("{sized}4,\"content_sha256\":\"");
        for end in ["put", &sized, &content, &format!("{content}{digest}")] {
            assert!(event(end), "{end}");
        }
        for end in [
            "bogus",
            "put_object\",\"key\":\"",
            &format!("{sized}\"4"),
            &format!("{content}xyz"),
            &format!("{content}{digest}0"),
        ] {
            assert!(!event(end), "{end}");
        }
    }

    #[test]
    fn the_longest_event_may_be_cut_short_anywhere() {
        let mut store = in_memory("station");
        let key = ["k".repeat(127), "k".repeat(128)].join("/");
        let (bucket, kind, class) = ("b".repeat(63), "é".repeat(96), "c".repeat(32));
        store
            .put_object(&bucket, &key, &kind, &class, vec![0])
            .unwrap();
        let mut event = store.events[0].clone();
        event.seq = store.next_seq;
        // Trimmed before it was cut, not after.
        event.station_id = format!("{} ", "s".repeat(63));
        seal(&mut event);
        for cut in 1..serde_json::to_vec(&event).unwrap().len() {
            assert!(can_be_left_to(&mut store, &event, cut), "{cut}");
        }
    }

    #[test]
    fn once_the_numbers_are_used_up_none_is_used_again() {
        let dir = temporary_dir("plethos-numbers");
        let path = dir.join("pinax-events.jsonl");
        let put = |store: &mut PlethosObjectStore, key| {
            store.put_object("bucket", key, "text/plain", "internal", vec![0])
        };
        let mut store = open_in(&dir).unwrap();
        store.next_seq = u64::MAX - 1;
        put(&mut store, "last").unwrap();
        for mut store in [store, open_in(&dir).unwrap()] {
            assert!(put(&mut store, "more").is_err());
            assert!(store.delete_object("bucket", "last").is_err());
            assert!(store.get_object("bucket", "last").is_some());
        }
        let held = fs::read(&path).unwrap();
        let mut event = open_in(&dir).unwrap().events[0].clone();
        let copy = serde_json::to_vec(&event).unwrap();
        event.seq = u64::MAX;
        seal(&mut event);
        let after = serde_json::to_vec(&event).unwrap();
        let ended = [&*after, b"\n"].concat();
        let twice = [&*ended, &after].concat();
        for end in [
            &copy[..],
            &copy[..40],
            &after,
            &after[..40],
            &ended,
            &twice,
            b"{",
        ] {
            let written = [&*held, end].concat();
            fs::write(&path, &written).unwrap();
            let refused = open_in(&dir).unwrap_err();
            assert!(refused.contains("18446744073709551615"), "{refused}");
            assert_eq!(fs::read(&path).unwrap(), written);
        }
    }

    #[test]
    fn an_event_that_is_never_archived_is_not_one_that_a_crash_cut_short() {
        let mut store = in_memory("station");
        for key in ["a", "b"] {
            store
                .put_object("bucket", key, "text/plain", "internal", vec![0])
                .unwrap();
        }
        store.delete_object("bucket", "a").unwrap();
        store
            .put_object("bucket", "a", "text/plain", "internal", Vec::new())
            .unwrap();
        // The last two of those again, next, and then changed.
        let [mut deletion, mut empty] = [2, 3].map(|at| store.events[at].clone());
        (deletion.seq, empty.seq) = (store.next_seq, store.next_seq);
        let full = PlethosArchiveEvent {
            size_bytes: 1,
            content_sha256: sha256_bytes_hex(&[0]),
            ..empty.clone()
        };
        let mut is_left = |event: &PlethosArchiveEvent| {
            let line = serde_json::to_string(event).unwrap();
            can_be_left_to(&mut store, event, line.find(",\"event_sha256").unwrap())
        };
        for event in [&deletion, &empty, &full] {
            assert!(is_left(event), "{event:?}");
        }
        type Change = fn(&mut PlethosArchiveEvent);
        let of_any: [Change; 14] = [
            |event| event.classification.clear(),
            |event| event.seq += 1,
            |event| event.station_id.clear(),
            |event| event.station_id = " station".into(),
            |event| event.station_id = "station ".into(),
            |event| event.station_id = "s".repeat(65),
            |event| event.bucket = "b".into(),
            |event| event.key = "/a".into(),
            |event| event.key.clear(),
            |event| event.content_type.clear(),
            |event| event.content_type.push('\u{1}'),
            |event| event.content_type = "t".repeat(97),
            |event| event.classification = "Internal".into(),
            |event| event.classification = "i".repeat(33),
        ];
        let of_deletion: [Change; 5] = [
            |event| event.key = "c".into(),
            |event| event.content_type = "text/plain".into(),
            |event| event.classification = "public".into(),
            |event| event.size_bytes = 1,
            |event| event.content_sha256 = sha256_bytes_hex(&[0]),
        ];
        let of_empty: [Change; 2] = [
            |event| event.size_bytes = 1,
            |event| event.content_sha256 = sha256_bytes_hex(&[0]),
        ];
        let of_full: [Change; 3] = [
            |event| event.size_bytes = 0,
            |event| event.size_bytes = 1024 * 1024 + 1,
            |event| event.content_sha256 = sha256_bytes_hex(&[]),
        ];
        for (event, changes) in [
            (&deletion, &of_any[..]),
            (&full, &of_any),
            (&deletion, &of_deletion),
            (&empty, &of_empty),
            (&full, &of_full),
        ] {
            for (at, change) in changes.iter().enumerate() {
                let mut changed = event.clone();
                change(&mut changed);
                assert!(!is_left(&changed), "{at}: {changed:?}");
            }
        }
        // What no event goes on from is told as soon as it is there.
        let begun = |event: &PlethosArchiveEvent, end: &str| {
            let line = serde_json::to_string(event).unwrap();
            line[..line.find(end).unwrap()].to_owned()
        };
        let digest = "\",\"event_sha256";
        let nothing = &*empty.content_sha256;
        let full_name = format!("{} ", "a".repeat(62));
        for (start, right, wrong) in [
            (begun(&deletion, "station\",\"seq"), &*full_name, " "),
            (begun(&deletion, "station\",\"seq"), "é \\\"\\", " "),
            (begun(&deletion, "delete"), "d", "g"),
            (begun(&deletion, "bucket\",\"key"), "buck", "bucks"),
            (begun(&full, "bucket\",\"key"), "b", "B"),
            (begun(&full, "bucket\",\"key"), "b-", "b-\",\""),
            (begun(&deletion, "a\",\"content"), "b", "c"),
            (begun(&full, "a\",\"content"), "c/", "c//"),
            (begun(&full, "a\",\"content"), "c.\\", "c.."),
            (begun(&deletion, "application"), "app", "text"),
            (begun(&full, "text/plain"), "t", "\\u0"),
            (begun(&full, "internal"), "i", "I"),
            (begun(&full, "1,\"content"), "1048576", "1048577"),
            (begun(&empty, "e3b0"), "e3b0", "e3b1"),
            // The digest of nothing, which the last one here is.
            (begun(&full, &full.content_sha256), &nothing[..63], nothing),
            (begun(&full, digest), "", "0"),
        ] {
            for (end, may_be_left) in [(right, true), (wrong, false)] {
                let line = format!("{start}{end}");
                let is_left = can_be_left(line.as_bytes(), line.len(), |step| {
                    store.answer(&nowhere(), step)
                });
                assert_eq!(is_left, may_be_left, "{line}");
            }
        }
        // Nor is anything deleted from an empty store.
        let mut store = in_memory("station");
        for (kind, may_be_left) in [("put_o", true), ("d", false)] {
            let line = format!("{{\"station_id\":\"station\",\"seq\":1,\"kind\":\"{kind}");
            let is_left = can_be_left(line.as_bytes(), line.len(), |step| {
                store.answer(&nowhere(), step)
            });
            assert_eq!(is_left, may_be_left, "{line}");
        }
    }

    #[test]
    fn what_no_request_leads_to_is_not_what_a_crash_cut_the_deletion_of_short() {
        let dir = temporary_dir("plethos-names");
        let put = |store: &mut PlethosObjectStore, key| {
            store
                .put_object("bucket", key, "text/plain", "internal", vec![0])
                .unwrap()
        };
        let mut store = open_in(&dir).unwrap();
        put(&mut store, "a");
        store.delete_object("bucket", "a").unwrap();
        let [stored, deletion] = [0, 1].map(|at| store.events[at].clone());
        // As if it had been stored, and then deleted, under that name.
        let named = |event: &PlethosArchiveEvent, (bucket, key): (&str, &str)| {
            let mut event = event.clone();
            (event.bucket, event.key) = (bucket.into(), key.into());
            seal(&mut event);
            serde_json::to_string(&event).unwrap()
        };
        let events = dir.join("pinax-events.jsonl");
        for (name, may_be_deleted) in [
            (("bucket", "a"), cfg!(unix)),
            (("bucket", "/a"), false),
            (("Bucket", "a"), false),
        ] {
            let (stored, deletion) = (named(&stored, name), named(&deletion, name));
            let key = deletion.find("\"key\"").unwrap();
            for cut in [deletion.find("delete").unwrap() + 1, key, key + 9] {
                let held = format!("{stored}\n{}", &deletion[..cut]);
                fs::write(&events, &held).unwrap();
                assert_eq!(open_in(&dir).is_ok(), may_be_deleted, "{held}");
                let left = if may_be_deleted {
                    stored.clone() + "\n"
                } else {
                    held
                };
                assert_eq!(fs::read_to_string(&events).unwrap(), left);
            }
        }
        // It is still there, and so is not in the way of another.
        fs::write(&events, named(&stored, ("bucket", "/a")) + "\n").unwrap();
        let mut store = open_in(&dir).unwrap();
        put(&mut store, "a");
        assert_eq!(open_in(&dir).unwrap().objects.len(), 2);
    }

    #[test]
    fn an_event_for_which_there_was_no_room_is_not_one_that_a_crash_cut_short() {
        let mut store = in_memory("station");
        for key in 0..MOST_OBJECTS {
            let (seq, key) = (store.next_seq, key.to_string());
            store
                .put_object("bucket", &key, "text/plain", "internal", vec![0])
                .unwrap();
            let mut event = store.events.back().unwrap().clone();
            event.seq = seq + 1;
            if !matches!(event.seq, 4_096 | 4_097) {
                continue;
            }
            let cut = serde_json::to_string(&event).unwrap().len() / 2;
            assert!(can_be_left_to(&mut store, &event, cut));
            event.key = "new".into();
            assert_eq!(can_be_left_to(&mut store, &event, cut), seq == 4_095);
        }
    }

    #[test]
    fn a_store_that_can_neither_take_nor_delete_an_object_has_no_event_to_cut_short() {
        let mut store = in_memory("station");
        store
            .put_object("bucket", "a", "text/plain", "internal", vec![0])
            .unwrap();
        let mut event = store.events.back().unwrap().clone();
        event.seq += 1;
        let line = serde_json::to_string(&event).unwrap();
        // No request leads to any of these names.
        let (_, object) = store.objects.pop_first().unwrap();
        for key in 0..MOST_OBJECTS {
            let name = ("bucket".to_owned(), format!("/{key}"));
            store.objects.insert(name, object.clone());
        }
        let until_bucket = line.find("\"bucket\"").unwrap();
        for has_room in [false, true] {
            for cut in 1..=until_bucket {
                let is_left =
                    can_be_left(line.as_bytes(), cut, |step| store.answer(&nowhere(), step));
                assert_eq!(is_left, has_room, "{}", &line[..cut]);
            }
            store.objects.pop_first();
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(24))]

        #[test]
        fn whatever_a_crash_can_leave_is_the_start_of_an_event(seed: u64) {
            let holding = |station_id: &str| {
                let mut store = in_memory(station_id);
                for (bucket, key) in [("bucket", "a"), ("bucket", "é \"b\""), ("bucket-2", "a/b")] {
                    store.put_object(bucket, key, "", "", vec![0]).unwrap();
                }
                store
            };
            let mut store = holding("station");
            let line = grown(seed, "event_sha256", |step| store.answer(&nowhere(), step));
            let event: PlethosArchiveEvent =
                serde_json::from_str(&format!("{line}\"\",\"capability_token\":\"\"}}")).unwrap();
            // The name of the station was cut to its length, and the type cleaned.
            let mut store = holding(&format!("{}a", event.station_id));
            if store.station_id != event.station_id {
                store = holding(&event.station_id);
            }
            if event.kind == PlethosEventKind::DeleteObject {
                assert!(store.delete_object(&event.bucket, &event.key).unwrap());
            } else {
                let content_type = format!("\u{1}{}\u{1}", event.content_type);
                let content = vec![0; event.size_bytes];
                store
                    .put_object(&event.bucket, &event.key, &content_type, &event.classification, content)
                    .unwrap();
            }
            let mut archived = store.events.pop_back().unwrap();
            if event.size_bytes > 0 {
                // Nobody can tell whether there is anything with this one.
                prop_assert_ne!(&event.content_sha256, &sha256_bytes_hex(&[]));
                archived.content_sha256.clone_from(&event.content_sha256);
            }
            let archived = serde_json::to_string(&archived).unwrap();
            prop_assert!(archived.starts_with(&line), "{line} is not the start of {archived}");
        }
    }

    proptest! {
        #[test]
        fn every_event_that_is_archived_may_be_cut_short_anywhere(
            station_id in "[ a\\x01\"\\\\\u{2003}é]{0,70}",
            key in "/{0,2}[ ab\"é]{1,9}(/[ .a]{1,3})?",
            content_type in "[ \\x01a/\"\u{2003}é]{0,100}",
            classification in "[ A-C\\x01_-]{0,40}",
            bytes in prop::collection::vec(any::<u8>(), 0..3),
            deletes: bool,
            cut: prop::sample::Index,
        ) {
            let mut store = in_memory(&station_id);
            let put = store.put_object("bucket", &key, &content_type, &classification, bytes);
            prop_assume!(put.is_ok());
            // What is next may have been begun under another name.
            let mut next = in_memory("station");
            if deletes {
                store.delete_object("bucket", &key).unwrap();
                next.put_object("bucket", &key, "", "", Vec::new()).unwrap();
            }
            let event = store.events.back().unwrap();
            let length = serde_json::to_vec(event).unwrap().len();
            prop_assert!(can_be_left_to(&mut next, event, 1 + cut.index(length - 1)));
        }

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
