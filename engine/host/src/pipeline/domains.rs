//! Specialized domain services: Plethos/S3/R2, Kalos, Atlantic, Finance, Fabric, Tabular ETL, Search, and SRE Ops.

use std::sync::atomic::Ordering;

use super::ServicePipeline;
use crate::atlantic::{
    AtlanticFleetSnapshot, BuoyReplayReport, BuoyReplayRequest, ResolveInDoubtRequest,
    StationActuateOutcome, StationActuateRequest, StationReconcileOutcome, StationReconcileRequest,
    StokesModeRequest, StokesModeSolution, run_buoy_replay, solve_stokes_mode,
};
use crate::fabric::{
    FabricLinkAdvert, FabricLinkToggleRequest, FabricRouteRequest, FabricRouteResponse,
    FabricTopologySnapshot,
};
use crate::finance::{FinancialAnalysisReport, FinancialAnalysisRequest, analyze_financials};
use crate::helena::NotificationEventKind;
use crate::kalos::{
    KalosArchiveReceipt, KalosDocumentReport, KalosDocumentRequest, KalosMediaReport,
    KalosMediaRequest, KalosStatusSnapshot, analyze_document, analyze_media,
};
use crate::ops::{
    ChaosDrillReport, ChaosDrillRequest, SloEvaluateReport, SloEvaluateRequest, SloSeverity,
    evaluate_slo, run_chaos_drill,
};
use crate::plethos::{
    CacheOutcome, ListObjectsResult, PlethosArchiveEvent, PlethosBucketSummary, PlethosObject,
    PlethosObjectMeta, PlethosSynopsisReport,
};
use crate::search::{
    SearchIndexOutcome, SearchIndexRequest, SearchQueryRequest, SearchQueryResponse,
    SearchStatsSnapshot,
};
use crate::tabular::{TabularAnalyzeReport, TabularAnalyzeRequest, analyze_tabular};

impl ServicePipeline {
    /// Returns the Plethos Pinax archive synopsis and bucket telemetry.
    pub fn plethos_synopsis(&self) -> PlethosSynopsisReport {
        self.plethos_store
            .read()
            .expect("plethos store lock")
            .synopsis()
    }

    /// Returns Kalos document, image, PDF, and MP4 video analysis capabilities and telemetry.
    pub fn kalos_status(&self) -> KalosStatusSnapshot {
        self.kalos_telemetry
            .read()
            .expect("kalos telemetry lock")
            .snapshot()
    }

    /// Returns the Atlantic autonomous coastal station fleet snapshot and safety counters.
    pub fn atlantic_fleet_snapshot(&self) -> AtlanticFleetSnapshot {
        self.atlantic_coordinator
            .read()
            .expect("atlantic coordinator lock")
            .snapshot()
    }

    /// Executes one irreversible sample-cartridge actuation on a coastal station.
    /// Emits a Helena `UserInteractionNeeded` cue when an actuation enters `in_doubt`.
    pub fn atlantic_actuate(
        &self,
        req: &StationActuateRequest,
    ) -> Result<StationActuateOutcome, String> {
        let outcome = self
            .atlantic_coordinator
            .write()
            .expect("atlantic coordinator lock")
            .actuate(req)?;
        if outcome.requires_reconciliation {
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::UserInteractionNeeded,
                "atlantic",
                format!(
                    "Station {} actuation `{}` entered in_doubt; explicit reconciliation required before retry",
                    outcome.record.owner_station_id, outcome.record.effect_id
                ),
                None,
            );
        }
        Ok(outcome)
    }

    /// Replicates an actuation commit record onto a peer station without double-consuming cartridges.
    pub fn atlantic_reconcile(
        &self,
        req: &StationReconcileRequest,
    ) -> Result<StationReconcileOutcome, String> {
        self.atlantic_coordinator
            .write()
            .expect("atlantic coordinator lock")
            .reconcile(req)
    }

    /// Resolves an `in_doubt` actuation after out-of-band hardware confirmation.
    pub fn atlantic_resolve_in_doubt(
        &self,
        req: &ResolveInDoubtRequest,
    ) -> Result<StationActuateOutcome, String> {
        self.atlantic_coordinator
            .write()
            .expect("atlantic coordinator lock")
            .resolve_in_doubt(req)
    }

    /// Solves one 3D periodic Stokes flow Fourier mode and records telemetry.
    pub fn atlantic_solve_stokes(
        &self,
        req: &StokesModeRequest,
    ) -> Result<StokesModeSolution, String> {
        let sol = solve_stokes_mode(req)?;
        self.atlantic_coordinator
            .write()
            .expect("atlantic coordinator lock")
            .record_stokes_solve();
        Ok(sol)
    }

    /// Runs a 72-hour coastal buoy RK4 vs. persistence replay and records telemetry.
    pub fn atlantic_buoy_replay(
        &self,
        req: &BuoyReplayRequest,
    ) -> Result<BuoyReplayReport, String> {
        let rep = run_buoy_replay(req)?;
        self.atlantic_coordinator
            .write()
            .expect("atlantic coordinator lock")
            .record_buoy_replay();
        Ok(rep)
    }

    /// Runs financial statement validation, DuPont ratios, and DCF/Residual-Income valuation.
    pub fn finance_analyze(
        &self,
        req: &FinancialAnalysisRequest,
    ) -> Result<FinancialAnalysisReport, String> {
        let rep = analyze_financials(req)?;
        self.finance_analyses_count.fetch_add(1, Ordering::Relaxed);
        Ok(rep)
    }

    /// Total financial valuations completed since boot.
    pub fn finance_analyses_completed(&self) -> u64 {
        self.finance_analyses_count.load(Ordering::Relaxed)
    }

    /// Captures the accelerator fabric topology snapshot.
    pub fn fabric_topology(&self) -> FabricTopologySnapshot {
        self.fabric_router
            .read()
            .expect("fabric router lock")
            .snapshot()
    }

    /// Computes primary and link-disjoint backup accelerator fabric paths.
    pub fn fabric_route(&self, req: &FabricRouteRequest) -> Result<FabricRouteResponse, String> {
        self.fabric_router
            .read()
            .expect("fabric router lock")
            .compute_route(req)
    }

    /// Updates a fabric link's operational up/down status and causal stamp.
    pub fn fabric_set_link_status(
        &self,
        req: &FabricLinkToggleRequest,
    ) -> Result<FabricLinkAdvert, String> {
        self.fabric_router
            .write()
            .expect("fabric router lock")
            .set_link_status(req)
    }

    /// Runs tabular CSV schema inference, group-by aggregation, and optional PII pseudonymization.
    pub fn tabular_analyze(
        &self,
        req: &TabularAnalyzeRequest,
    ) -> Result<TabularAnalyzeReport, String> {
        let rep = analyze_tabular(req)?;
        self.tabular_analyses_count.fetch_add(1, Ordering::Relaxed);
        Ok(rep)
    }

    /// Total tabular ETL analyses completed since boot.
    pub fn tabular_analyses_completed(&self) -> u64 {
        self.tabular_analyses_count.load(Ordering::Relaxed)
    }

    /// Returns aggregate Okapi BM25 search index statistics and document summaries.
    pub fn search_stats(&self) -> SearchStatsSnapshot {
        self.search_engine
            .read()
            .expect("search engine lock")
            .stats()
    }

    /// Indexes or updates a document in the BM25 search engine (with Wolfgang secret masking).
    pub fn search_index(&self, req: &SearchIndexRequest) -> Result<SearchIndexOutcome, String> {
        self.search_engine
            .write()
            .expect("search engine lock")
            .index_document(req)
    }

    /// Queries the stateful BM25 search engine.
    pub fn search_query(&self, req: &SearchQueryRequest) -> Result<SearchQueryResponse, String> {
        self.search_engine
            .read()
            .expect("search engine lock")
            .query(req)
    }

    /// Evaluates multi-window SLO burn rates and triggers a Helena alert on critical burn.
    pub fn ops_evaluate_slo(&self, req: &SloEvaluateRequest) -> Result<SloEvaluateReport, String> {
        let mut rep = evaluate_slo(req)?;
        self.slo_evaluations_count.fetch_add(1, Ordering::Relaxed);
        if rep.severity == SloSeverity::PageCritical {
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::ConflictPartition,
                "ops.slo_guard",
                format!(
                    "CRITICAL SLO burn on `{}` (fast={:.2}x, slow={:.2}x, budget={:.2}%)",
                    rep.service,
                    rep.fast_burn_rate,
                    rep.slow_burn_rate,
                    rep.error_budget_remaining_pct,
                ),
                None,
            );
            rep.helena_alert_triggered = true;
        }
        Ok(rep)
    }

    /// Runs deterministic chaos fault-injection resilience drills.
    pub fn ops_run_chaos_drill(&self, req: &ChaosDrillRequest) -> ChaosDrillReport {
        let rep = run_chaos_drill(req);
        self.chaos_drills_count.fetch_add(1, Ordering::Relaxed);
        rep
    }

    /// Returns `(slo_evaluations_completed, chaos_drills_completed)` since boot.
    pub fn ops_counts(&self) -> (u64, u64) {
        (
            self.slo_evaluations_count.load(Ordering::Relaxed),
            self.chaos_drills_count.load(Ordering::Relaxed),
        )
    }

    /// Runs Kalos document analysis and optionally archives the JSON report to Plethos + R2.
    pub async fn analyze_kalos_document(
        &self,
        req: &KalosDocumentRequest,
    ) -> Result<KalosDocumentReport, String> {
        let mut report = analyze_document(req)?;
        if req.archive_to_plethos {
            let short_hash = &report.content_sha256[..12.min(report.content_sha256.len())];
            let key = format!("kalos/doc-{short_hash}.json");
            let payload = serde_json::to_vec_pretty(&report)
                .map_err(|e| format!("failed to serialize kalos document report: {e}"))?;
            let (meta, _, r2_sync) = self
                .plethos_put_object(
                    "lupum-artifacts",
                    &key,
                    "application/json",
                    "internal",
                    payload,
                )
                .await?;
            report.archived_object = Some(KalosArchiveReceipt {
                bucket: meta.bucket,
                key: meta.key,
                content_sha256: meta.content_sha256,
                capability_token: meta.capability_token,
                r2_sync: r2_sync.to_owned(),
            });
        }
        self.kalos_telemetry
            .write()
            .expect("kalos telemetry lock")
            .record_document(&report.content_sha256);
        Ok(report)
    }

    /// Runs Kalos binary media analysis (MP4, PNG, JPEG, WebP, PDF, DOCX) and optionally
    /// archives the JSON report to Plethos + R2.
    pub async fn analyze_kalos_media(
        &self,
        req: &KalosMediaRequest,
    ) -> Result<KalosMediaReport, String> {
        let mut report = analyze_media(req)?;
        if req.archive_to_plethos {
            let short_hash = &report.content_sha256[..12.min(report.content_sha256.len())];
            let key = format!("kalos/{}-{short_hash}.json", report.format);
            let payload = serde_json::to_vec_pretty(&report)
                .map_err(|e| format!("failed to serialize kalos media report: {e}"))?;
            let (meta, _, r2_sync) = self
                .plethos_put_object(
                    "lupum-artifacts",
                    &key,
                    "application/json",
                    "internal",
                    payload,
                )
                .await?;
            report.archived_object = Some(KalosArchiveReceipt {
                bucket: meta.bucket,
                key: meta.key,
                content_sha256: meta.content_sha256,
                capability_token: meta.capability_token,
                r2_sync: r2_sync.to_owned(),
            });
        }
        self.kalos_telemetry
            .write()
            .expect("kalos telemetry lock")
            .record_media(&report.media_kind, &report.content_sha256);
        Ok(report)
    }

    /// Lists recent immutable Plethos Pinax archive events.
    pub fn plethos_list_events(&self, limit: usize) -> Vec<PlethosArchiveEvent> {
        self.plethos_store
            .read()
            .expect("plethos store lock")
            .list_events(limit)
    }

    /// Lists all active Plethos S3 buckets.
    pub fn plethos_list_buckets(&self) -> Vec<PlethosBucketSummary> {
        self.plethos_store
            .read()
            .expect("plethos store lock")
            .list_buckets()
    }

    /// Lists active objects inside `bucket` matching `prefix` (`ListObjectsV2`).
    pub fn plethos_list_objects(
        &self,
        bucket: &str,
        prefix: &str,
        max_keys: usize,
    ) -> Result<ListObjectsResult, String> {
        self.plethos_store
            .read()
            .expect("plethos store lock")
            .list_objects(bucket, prefix, max_keys)
    }

    /// Stores an object in Plethos (`PUT /v1/s3/{bucket}/{*key}`), applying `wolfgang`
    /// sensitive-data masking automatically on UTF-8 `confidential` / `restricted` payloads,
    /// populating the hot LRU cache, and optionally writing through to Cloudflare R2.
    pub async fn plethos_put_object(
        &self,
        bucket: &str,
        key: &str,
        content_type: &str,
        classification: &str,
        mut bytes: Vec<u8>,
    ) -> Result<(PlethosObjectMeta, String, &'static str), String> {
        let cls_lower = classification.trim().to_ascii_lowercase();
        if (cls_lower == "confidential" || cls_lower == "restricted")
            && let Ok(text) = std::str::from_utf8(&bytes)
        {
            let mask_emails = self
                .wolfgang
                .as_ref()
                .is_some_and(|w| w.config().mask_emails);
            let masked = crate::wolfgang::mask_sensitive_text(text, mask_emails);
            if !masked.redactions.is_empty() {
                bytes = masked.redacted_text.into_bytes();
            }
        }
        let (meta, syn) = self
            .plethos_store
            .write()
            .expect("plethos store lock")
            .put_object(bucket, key, content_type, classification, bytes.clone())?;

        // Never replicate `restricted` data to an external R2 bucket unless local-only policy permits.
        let r2_status = if let Some(ref client) = self.r2_client {
            if client.write_through() && cls_lower != "restricted" {
                match client
                    .put_object(bucket, &meta.key, &meta.content_type, &bytes)
                    .await
                {
                    Ok(()) => {
                        self.plethos_store
                            .write()
                            .expect("plethos store lock")
                            .note_r2_write();
                        "synced"
                    }
                    Err(err) => {
                        tracing::warn!(error = %err, "plethos R2 write-through failed");
                        self.plethos_store
                            .write()
                            .expect("plethos store lock")
                            .note_r2_error();
                        "error"
                    }
                }
            } else if cls_lower == "restricted" {
                "restricted-local-only"
            } else {
                "local-only"
            }
        } else {
            "local-only"
        };
        Ok((meta, syn, r2_status))
    }

    /// Retrieves an active object through the hot LRU+TTL cache, falling back to durable
    /// local Pinax storage and then read-through backfilling from Cloudflare R2 when configured.
    pub async fn plethos_get_object(
        &self,
        bucket: &str,
        key: &str,
    ) -> Option<(PlethosObject, CacheOutcome, String, u64)> {
        let ttl_secs = {
            let mut guard = self.plethos_store.write().expect("plethos store lock");
            let ttl = guard.cache_ttl_secs();
            if let Some((obj, outcome, syn)) = guard.get_object_cached(bucket, key) {
                return Some((obj, outcome, syn, ttl));
            }
            ttl
        };

        let client = self.r2_client.as_ref()?;
        if !client.read_through() {
            return None;
        }
        let max_bytes = self
            .config
            .plethos
            .max_object_bytes
            .clamp(1024, 1024 * 1024);
        match client.get_object(bucket, key, max_bytes).await {
            Ok(Some((ct, bytes))) => {
                let mut guard = self.plethos_store.write().expect("plethos store lock");
                match guard.record_r2_backfill(bucket, key, &ct, bytes) {
                    Ok((obj, syn)) => Some((obj, CacheOutcome::MissR2Backfill, syn, ttl_secs)),
                    Err(_) => {
                        guard.note_r2_error();
                        None
                    }
                }
            }
            Ok(None) => None,
            Err(err) => {
                tracing::warn!(error = %err, "plethos R2 read-through backfill failed");
                self.plethos_store
                    .write()
                    .expect("plethos store lock")
                    .note_r2_error();
                None
            }
        }
    }

    /// Tombstones an active object in the Plethos Pinax archive, evicts it from hot cache,
    /// and propagates deletion to Cloudflare R2 when configured.
    pub async fn plethos_delete_object(&self, bucket: &str, key: &str) -> Result<bool, String> {
        let deleted = self
            .plethos_store
            .write()
            .expect("plethos store lock")
            .delete_object(bucket, key)?;
        if deleted && let Some(ref client) = self.r2_client {
            match client.delete_object(bucket, key).await {
                Ok(()) => self
                    .plethos_store
                    .write()
                    .expect("plethos store lock")
                    .note_r2_delete(),
                Err(err) => {
                    tracing::warn!(error = %err, "plethos R2 delete failed");
                    self.plethos_store
                        .write()
                        .expect("plethos store lock")
                        .note_r2_error();
                }
            }
        }
        Ok(deleted)
    }

    /// Purges all entries from the hot LRU object cache without removing durable Pinax or R2 data.
    pub fn plethos_purge_hot_cache(&self) -> (usize, PlethosSynopsisReport) {
        let mut guard = self.plethos_store.write().expect("plethos store lock");
        let evicted = guard.purge_hot_cache();
        (evicted, guard.synopsis())
    }

    /// Snapshots live gateway Polis, Ethos, and RLVR episode NDJSON logs into Plethos S3 buckets.
    pub async fn plethos_archive_live_snapshots(&self) -> Result<Vec<PlethosObjectMeta>, String> {
        let polis_ndjson = self.polis_export_jsonl();
        let ethos_ndjson = self.ethos_export_jsonl();
        let mut episodes_ndjson = String::new();
        for ep in self.list_episodes(64) {
            let row = serde_json::json!({
                "episode_id": ep.episode_id.get(),
                "log_offset": ep.log_offset.get(),
                "session_id": ep.session.get(),
                "request_id": ep.request_id.get(),
                "route_id": ep.route_id.as_str(),
                "model": ep.response.model.as_str(),
                "policy_version": ep.policy_version.get(),
                "task_group": ep.task_group.as_ref().map(|g| g.as_str()),
                "verified_pass": ep.all_verifiers_passed(),
                "mean_score_bps": ep.mean_score_bps(),
                "cost_micro_usd": ep.cost_micro_usd,
                "total_tokens": ep.response.usage.total_tokens(),
            });
            episodes_ndjson.push_str(&row.to_string());
            episodes_ndjson.push('\n');
        }
        let mut out = Vec::with_capacity(3);
        let (m1, _, _) = self
            .plethos_put_object(
                "lupum-audits",
                "snapshots/polis-ledger.jsonl",
                "application/x-ndjson",
                "internal",
                polis_ndjson.into_bytes(),
            )
            .await?;
        out.push(m1);
        let (m2, _, _) = self
            .plethos_put_object(
                "lupum-audits",
                "snapshots/ethos-audit.jsonl",
                "application/x-ndjson",
                "internal",
                ethos_ndjson.into_bytes(),
            )
            .await?;
        out.push(m2);
        let (m3, _, _) = self
            .plethos_put_object(
                "lupum-rlvr",
                "snapshots/episodes.jsonl",
                "application/x-ndjson",
                "internal",
                episodes_ndjson.into_bytes(),
            )
            .await?;
        out.push(m3);
        Ok(out)
    }
}
