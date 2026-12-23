//! Clean-room document, image, PDF, and MP4 (ISO BMFF) video analysis engine for `lupum`.
//!
//! Designed as a protocol-compatible, `MIT OR Apache-2.0` companion to the `kalos` /
//! `kalos-display` toolkit used in Marcellus:
//! - Bounded input admission (`<= 8 MiB` encoded media, `<= 512 KiB` source documents).
//! - Dependency-free ISO BMFF (`MP4`) container and track inspector (`ftyp`, `moov`,
//!   `mvhd`, `trak`, `tkhd`, `mdhd`, `hdlr`, `stsd`, `stsz`, `stss`, `mdat`, `moof`).
//! - Header-only PNG, JPEG, WebP, PDF, and DOCX/OOXML structure inspection.
//! - Typst, AsciiDoc, Markdown, and LaTeX document structure, math, claim-grade, and
//!   LaTeX-preview elaboration.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

use crate::wolfgang;

/// Maximum encoded binary media payload accepted by the Kalos media analyzer (8 MiB).
pub const MAX_KALOS_MEDIA_BYTES: usize = 8 * 1024 * 1024;

/// Maximum source document payload accepted by the Kalos document analyzer (512 KiB).
pub const MAX_KALOS_DOCUMENT_BYTES: usize = 512 * 1024;

/// Maximum ISO BMFF boxes visited during one MP4 inspection.
pub const MAX_KALOS_MP4_BOXES: usize = 512;

/// Maximum container nesting depth permitted during MP4 inspection.
pub const MAX_KALOS_MP4_DEPTH: usize = 12;

/// Maximum tracks parsed from one MP4 `moov` box.
pub const MAX_KALOS_MP4_TRACKS: usize = 32;

/// Maximum pixel axis in `kalos-display`'s bounded RGBA raster target.
pub const KALOS_DISPLAY_MAX_AXIS: u32 = 2048;

/// Maximum pixel count in `kalos-display`'s `NaturalSize` admission bound (64 MiB RGBA).
pub const KALOS_DISPLAY_MAX_PIXELS: u64 = 1 << 24;

/// Closed catalogue of host-owned WGSL optical shader modes supported by `kalos-display`.
pub const KALOS_SHADER_MODES: [&str; 8] = [
    "original",
    "blueprint",
    "engraving",
    "glass",
    "halftone",
    "kaleidoscope",
    "prism",
    "relief",
];

/// Supported document authoring formats.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum KalosDocumentFormat {
    /// Typst markup (`.typ`).
    Typst,
    /// AsciiDoc markup (`.adoc`).
    AsciiDoc,
    /// Markdown markup (`.md`).
    Markdown,
    /// LaTeX source (`.tex`).
    Latex,
    /// Plain UTF-8 text.
    PlainText,
}

impl KalosDocumentFormat {
    /// Canonical lowercase identifier.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Typst => "typst",
            Self::AsciiDoc => "asciidoc",
            Self::Markdown => "markdown",
            Self::Latex => "latex",
            Self::PlainText => "plain_text",
        }
    }

    /// Infers format from an explicit hint, filename extension, or content heuristics.
    #[must_use]
    pub fn detect(hint: Option<&str>, filename: Option<&str>, content: &str) -> Self {
        if let Some(raw) = hint.map(str::trim).filter(|s| !s.is_empty()) {
            match raw.to_ascii_lowercase().as_str() {
                "typ" | "typst" => return Self::Typst,
                "adoc" | "asciidoc" => return Self::AsciiDoc,
                "md" | "markdown" => return Self::Markdown,
                "tex" | "latex" => return Self::Latex,
                "txt" | "plain" | "plain_text" => return Self::PlainText,
                _ => {}
            }
        }
        if let Some(name) = filename {
            let lower = name.to_ascii_lowercase();
            if lower.ends_with(".typ") {
                return Self::Typst;
            }
            if lower.ends_with(".adoc") || lower.ends_with(".asciidoc") {
                return Self::AsciiDoc;
            }
            if lower.ends_with(".md") || lower.ends_with(".markdown") {
                return Self::Markdown;
            }
            if lower.ends_with(".tex") {
                return Self::Latex;
            }
        }
        if content.contains("\\documentclass") || content.contains("\\begin{") {
            Self::Latex
        } else if content.lines().any(|l| l.starts_with("== "))
            || content.contains("[source,")
            || content.contains(":toc:")
        {
            Self::AsciiDoc
        } else if content.contains("#set ")
            || content.contains("#let ")
            || content
                .lines()
                .any(|l| l.starts_with("= ") && !l.starts_with("== "))
        {
            Self::Typst
        } else if content
            .lines()
            .any(|l| l.starts_with("# ") || l.starts_with("## "))
        {
            Self::Markdown
        } else {
            Self::PlainText
        }
    }
}

/// Request body for `POST /api/v1/kalos/analyze/document`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct KalosDocumentRequest {
    /// Optional logical filename (for example `"brief.typ"`).
    #[serde(default)]
    pub filename: Option<String>,
    /// Optional format override (`typst`, `asciidoc`, `markdown`, `latex`, `plain_text`).
    #[serde(default)]
    pub format: Option<String>,
    /// UTF-8 document text to inspect.
    pub content: String,
    /// When true, the gateway archives the JSON report into Plethos (+ R2 when configured).
    #[serde(default)]
    pub archive_to_plethos: bool,
}

/// One extracted structural heading from a document.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct KalosHeading {
    /// Heading depth (`1`..=`6`).
    pub level: u8,
    /// Trimmed heading title.
    pub text: String,
    /// 1-based line number in the source document.
    pub line: usize,
}

/// Summary of mathematical notation found in a document.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct KalosMathSummary {
    /// Inline math expressions detected (`$...$` or `\(...\)`).
    pub inline_count: usize,
    /// Display math expressions detected (`$$...$$`, `\[...\]`, or spaced Typst `$ ... $`).
    pub display_count: usize,
    /// Unique LaTeX / Typst symbolic math commands observed (bounded).
    pub commands: Vec<String>,
}

/// Recurring bracketed epistemic claim grade promoted by Kalos conventions.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct KalosClaimGrade {
    /// Bracketed uppercase label (for example `"SOURCE THEOREM"`).
    pub label: String,
    /// Number of occurrences in the document.
    pub occurrences: usize,
}

/// Archive receipt when an analysis report is persisted to Plethos + R2.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct KalosArchiveReceipt {
    /// Plethos bucket name (for example `"lupum-artifacts"`).
    pub bucket: String,
    /// Object key inside the bucket.
    pub key: String,
    /// Content SHA-256 hex digest of the archived JSON report.
    pub content_sha256: String,
    /// Capability token minted by Plethos for the stored object.
    pub capability_token: String,
    /// Cloudflare R2 write-through status (`"synced"`, `"local-only"`, or error note).
    pub r2_sync: String,
}

/// Complete document analysis report returned by `POST /api/v1/kalos/analyze/document`.
#[derive(Clone, Debug, Serialize)]
pub struct KalosDocumentReport {
    /// Detected or requested document format.
    pub format: KalosDocumentFormat,
    /// Filename attached to this analysis.
    pub filename: String,
    /// UTF-8 byte length of the source document.
    pub byte_len: usize,
    /// Total line count.
    pub line_count: usize,
    /// Whitespace-separated word count.
    pub word_count: usize,
    /// Estimated reading time in seconds (at 220 words/minute).
    pub estimated_reading_secs: u64,
    /// Lowercase SHA-256 hex digest of the source document bytes.
    pub content_sha256: String,
    /// Extracted heading outline (up to 64 headings).
    pub headings: Vec<KalosHeading>,
    /// Extracted mathematics statistics.
    pub math: KalosMathSummary,
    /// Count of hyperlinks / URLs / citations detected.
    pub citation_and_link_count: usize,
    /// Count of fenced/verbatim code blocks.
    pub code_block_count: usize,
    /// Recurring bracketed claim grades (for example `[LOCAL DEDUCTION]`).
    pub claim_grades: Vec<KalosClaimGrade>,
    /// Standalone LaTeX preview elaborated from the source document.
    pub elaborated_latex_preview: String,
    /// True when Wolfgang's sensitive-data and injection ingress scanner found no issues.
    pub wolfgang_security_clean: bool,
    /// Number of Wolfgang findings flagged in the source document.
    pub wolfgang_finding_count: usize,
    /// Optional Plethos + R2 archive receipt when `archive_to_plethos` was requested.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub archived_object: Option<KalosArchiveReceipt>,
}

/// Request body for `POST /api/v1/kalos/analyze/media`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct KalosMediaRequest {
    /// Optional filename (for example `"clip.mp4"`, `"diagram.png"`, `"paper.pdf"`).
    #[serde(default)]
    pub filename: Option<String>,
    /// Optional built-in sample fixture (`"mp4-sample"`, `"png-sample"`, `"pdf-sample"`).
    #[serde(default)]
    pub sample_id: Option<String>,
    /// Standard Base64-encoded binary payload (max 8 MiB decoded).
    #[serde(default)]
    pub content_base64: Option<String>,
    /// When true, archives the JSON media analysis report into Plethos (+ R2).
    #[serde(default)]
    pub archive_to_plethos: bool,
}

/// One top-level ISO BMFF box in an MP4 container.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct KalosMp4Box {
    /// Four-character box type (for example `"ftyp"`, `"moov"`, `"mdat"`).
    pub kind: String,
    /// Byte offset from start of container.
    pub offset: u64,
    /// Total box size in bytes including header.
    pub size: u64,
}

/// Summary of one parsed MP4 media track (`trak`).
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct KalosMp4Track {
    /// Track ID from `tkhd`.
    pub track_id: u32,
    /// Normalized track kind (`"video"`, `"audio"`, `"subtitle"`, `"hint"`, `"meta"`, or `"other"`).
    pub kind: String,
    /// Raw handler FourCC (`"vide"`, `"soun"`, etc.).
    pub handler: String,
    /// Sample-entry codec FourCC (`"avc1"`, `"hvc1"`, `"av01"`, `"mp4a"`, `"Opus"`, etc.).
    pub codec: Option<String>,
    /// Human-readable codec label.
    pub codec_label: Option<String>,
    /// Video frame width in pixels, when applicable.
    pub width: Option<u32>,
    /// Video frame height in pixels, when applicable.
    pub height: Option<u32>,
    /// Track timescale (ticks/second) from `mdhd`.
    pub timescale: Option<u32>,
    /// Track duration in milliseconds.
    pub duration_ms: Option<u64>,
    /// Total sample count from `stsz`.
    pub sample_count: u32,
    /// Sync/keyframe count from `stss`.
    pub keyframe_count: Option<u32>,
    /// Estimated average frames per second for video tracks.
    pub estimated_fps: Option<f64>,
}

/// Full ISO BMFF (MP4) container inspection metadata.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct KalosMp4Metadata {
    /// Major brand from `ftyp` (for example `"isom"`, `"mp42"`).
    pub major_brand: String,
    /// Minor version integer from `ftyp`.
    pub minor_version: u32,
    /// Compatible brand list from `ftyp`.
    pub compatible_brands: Vec<String>,
    /// Container timescale from `mvhd`.
    pub timescale: Option<u32>,
    /// Container duration in milliseconds from `mvhd`.
    pub duration_ms: Option<u64>,
    /// True when `moov` precedes the first `mdat` (streaming fast-start layout).
    pub fast_start: bool,
    /// True when `moof` fragmented boxes are present (fMP4 / DASH / CMAF).
    pub fragmented: bool,
    /// Estimated container bitrate in kilobits per second.
    pub estimated_bitrate_kbps: Option<u64>,
    /// Top-level boxes in container order.
    pub top_level_boxes: Vec<KalosMp4Box>,
    /// Parsed tracks inside `moov`.
    pub tracks: Vec<KalosMp4Track>,
}

/// Header-only raster image inspection metadata.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct KalosImageMetadata {
    /// Pixel width.
    pub width: u32,
    /// Pixel height.
    pub height: u32,
    /// Bits per channel, when advertised by the format header.
    pub bit_depth: Option<u8>,
    /// Human-readable color model (for example `"RGBA"`, `"RGB"`, `"YCbCr"`).
    pub color_model: String,
    /// Decoded 8-bit RGBA byte footprint (`width * height * 4`).
    pub decoded_rgba_bytes: u64,
    /// True when dimensions fit `kalos-display`'s `2048x2048` single-raster target directly.
    pub fits_kalos_display_direct: bool,
    /// True when pixel count fits `kalos-display`'s `NaturalSize::MAX_PIXELS` decode budget.
    pub fits_kalos_decode_budget: bool,
    /// Host-owned `kalos-display` WGSL optical shader modes compatible with this image.
    pub recommended_shader_modes: Vec<String>,
}

/// Header-only PDF container inspection metadata.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct KalosPdfMetadata {
    /// Header version string (for example `"1.7"`).
    pub version: String,
    /// Count of `/Type /Page` leaf objects detected.
    pub page_count: u32,
    /// True when an `/Encrypt` dictionary marker was detected.
    pub encrypted: bool,
    /// Extracted `/Title` string when present as a plain PDF literal.
    pub title: Option<String>,
}

/// Structural DOCX (OOXML ZIP) inspection metadata.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct KalosDocxMetadata {
    /// Count of ZIP local file headers scanned.
    pub zip_entry_count: usize,
    /// True when `word/document.xml` entry was detected.
    pub has_word_document_xml: bool,
    /// True when `_rels/.rels` or `word/_rels/` relationship parts were detected.
    pub has_relationships: bool,
    /// True when OMML mathematics markers (`oMath` / `math`) were detected in entry metadata.
    pub has_omml_math_hint: bool,
}

/// Complete binary media analysis report returned by `POST /api/v1/kalos/analyze/media`.
#[derive(Clone, Debug, Serialize)]
pub struct KalosMediaReport {
    /// High-level media category (`"video"`, `"image"`, `"document_pdf"`, `"document_docx"`).
    pub media_kind: String,
    /// Specific detected container/codec format (`"mp4"`, `"png"`, `"jpeg"`, `"webp"`, `"pdf"`, `"docx"`).
    pub format: String,
    /// Filename or sample identifier analyzed.
    pub filename: String,
    /// Encoded binary length in bytes.
    pub byte_len: usize,
    /// Lowercase SHA-256 hex digest of the analyzed binary bytes.
    pub content_sha256: String,
    /// MP4 container and track metadata (present when `format == "mp4"`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mp4: Option<KalosMp4Metadata>,
    /// Image header metadata (present for PNG/JPEG/WebP).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub image: Option<KalosImageMetadata>,
    /// PDF container metadata (present when `format == "pdf"`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pdf: Option<KalosPdfMetadata>,
    /// DOCX OOXML metadata (present when `format == "docx"`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub docx: Option<KalosDocxMetadata>,
    /// Advisory non-fatal findings (for example non-fast-start MP4 layout).
    pub warnings: Vec<String>,
    /// Optional Plethos + R2 archive receipt when `archive_to_plethos` was requested.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub archived_object: Option<KalosArchiveReceipt>,
}

/// Built-in sample fixture descriptor exposed to the console.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct KalosSampleDescriptor {
    /// Sample identifier usable in `sample_id`.
    pub id: String,
    /// Display title.
    pub label: String,
    /// Category (`"video"`, `"image"`, `"document_pdf"`, `"document"`).
    pub category: String,
    /// Format identifier (`"mp4"`, `"png"`, `"pdf"`, `"typst"`).
    pub format: String,
    /// Short description.
    pub description: String,
}

/// Live Kalos subsystem status returned by `GET /api/v1/kalos/status`.
#[derive(Clone, Debug, Serialize)]
pub struct KalosStatusSnapshot {
    /// Supported text document formats.
    pub supported_document_formats: Vec<String>,
    /// Supported binary media formats.
    pub supported_media_formats: Vec<String>,
    /// Maximum accepted encoded media size in bytes.
    pub max_encoded_bytes: usize,
    /// Maximum accepted source document size in bytes.
    pub max_document_bytes: usize,
    /// Closed `kalos-display` WGSL shader catalogue.
    pub shader_modes: Vec<String>,
    /// Built-in sample fixtures ready for one-click console runs.
    pub samples: Vec<KalosSampleDescriptor>,
    /// Total analyses completed since gateway boot.
    pub analyses_completed: u64,
    /// Total MP4 video analyses completed.
    pub mp4_analyses: u64,
    /// Total image analyses completed.
    pub image_analyses: u64,
    /// Total PDF/DOCX analyses completed.
    pub pdf_and_docx_analyses: u64,
    /// Total source document analyses completed.
    pub document_analyses: u64,
    /// SHA-256 digest of the most recent analyzed artifact, if any.
    pub last_analysis_sha256: Option<String>,
}

/// Mutable counters retained in gateway state for Kalos telemetry.
#[derive(Clone, Debug, Default)]
pub struct KalosTelemetry {
    /// Total analyses completed.
    pub analyses_completed: u64,
    /// Total MP4 video analyses.
    pub mp4_analyses: u64,
    /// Total image analyses.
    pub image_analyses: u64,
    /// Total PDF/DOCX analyses.
    pub pdf_and_docx_analyses: u64,
    /// Total text document analyses.
    pub document_analyses: u64,
    /// Most recent content SHA-256 digest.
    pub last_analysis_sha256: Option<String>,
}

impl KalosTelemetry {
    /// Builds a live status snapshot for `GET /api/v1/kalos/status`.
    #[must_use]
    pub fn snapshot(&self) -> KalosStatusSnapshot {
        KalosStatusSnapshot {
            supported_document_formats: vec![
                "typst".into(),
                "asciidoc".into(),
                "markdown".into(),
                "latex".into(),
                "plain_text".into(),
            ],
            supported_media_formats: vec![
                "mp4".into(),
                "png".into(),
                "jpeg".into(),
                "webp".into(),
                "pdf".into(),
                "docx".into(),
            ],
            max_encoded_bytes: MAX_KALOS_MEDIA_BYTES,
            max_document_bytes: MAX_KALOS_DOCUMENT_BYTES,
            shader_modes: KALOS_SHADER_MODES.iter().map(|s| (*s).to_owned()).collect(),
            samples: builtin_kalos_samples(),
            analyses_completed: self.analyses_completed,
            mp4_analyses: self.mp4_analyses,
            image_analyses: self.image_analyses,
            pdf_and_docx_analyses: self.pdf_and_docx_analyses,
            document_analyses: self.document_analyses,
            last_analysis_sha256: self.last_analysis_sha256.clone(),
        }
    }

    /// Records a completed document analysis.
    pub fn record_document(&mut self, sha256: &str) {
        self.analyses_completed = self.analyses_completed.saturating_add(1);
        self.document_analyses = self.document_analyses.saturating_add(1);
        self.last_analysis_sha256 = Some(sha256.to_owned());
    }

    /// Records a completed media analysis.
    pub fn record_media(&mut self, media_kind: &str, sha256: &str) {
        self.analyses_completed = self.analyses_completed.saturating_add(1);
        match media_kind {
            "video" => self.mp4_analyses = self.mp4_analyses.saturating_add(1),
            "image" => self.image_analyses = self.image_analyses.saturating_add(1),
            _ => self.pdf_and_docx_analyses = self.pdf_and_docx_analyses.saturating_add(1),
        }
        self.last_analysis_sha256 = Some(sha256.to_owned());
    }
}

/// Returns built-in console sample descriptors.
#[must_use]
pub fn builtin_kalos_samples() -> Vec<KalosSampleDescriptor> {
    vec![
        KalosSampleDescriptor {
            id: "mp4-sample".into(),
            label: "Sample H.264 + AAC MP4 Video (1280x720, 30 fps, fast-start)".into(),
            category: "video".into(),
            format: "mp4".into(),
            description: "Valid ISO BMFF container with ftyp, fast-start moov, H.264 video track, AAC audio track, sync keyframes, and mdat.".into(),
        },
        KalosSampleDescriptor {
            id: "png-sample".into(),
            label: "Sample RGBA PNG Raster (640x360, 8-bit)".into(),
            category: "image".into(),
            format: "png".into(),
            description: "Valid PNG header and pixel chunk eligible for all 8 kalos-display WGSL shader modes.".into(),
        },
        KalosSampleDescriptor {
            id: "pdf-sample".into(),
            label: "Sample 2-Page Technical Brief PDF (PDF 1.7)".into(),
            category: "document_pdf".into(),
            format: "pdf".into(),
            description: "Valid unencrypted 2-page PDF container with embedded title metadata.".into(),
        },
        KalosSampleDescriptor {
            id: "typst-sample".into(),
            label: "Sample Typst Research Brief (Math + Claim Grades)".into(),
            category: "document".into(),
            format: "typst".into(),
            description: "Typst technical brief with headings, inline/display math, citations, and recurring epistemic claim grades.".into(),
        },
    ]
}

/// Returns the built-in Typst research brief sample text.
#[must_use]
pub fn builtin_typst_sample_text() -> &'static str {
    "= Lupum Deterministic Routing Brief\n\
\n\
[SOURCE THEOREM] Every admitted turn settles exact token spend under integer `ExactSum64` conservation.\n\
\n\
== Cost-Circuit Objective\n\
\n\
Given candidate route weights $w_i > 0$ and verified pass rate $p_i in [0, 1]$, the policy update satisfies:\n\
\n\
$ J(theta) = sum_(i=1)^n w_i dot (r_i - bar(r)) / sigma_r $\n\
\n\
[LOCAL DEDUCTION] Bounded `kalos-display` rasters enforce $W times H <= 2^(24)$ pixels before decoding.\n\
\n\
== Video and Media Telemetry\n\
\n\
[SOURCE THEOREM] ISO BMFF `moov` placement ahead of `mdat` enables progressive streaming without seeking to EOF.\n\
[LOCAL DEDUCTION] Every analyzed document or MP4 manifest can be archived into Plethos and mirrored to Cloudflare R2 (https://lupum.io/console/).\n\
\n\
```rust\n\
let summary = inspect_mp4(source)?;\n\
assert!(summary.fast_start);\n\
```\n"
}

/// Analyzes a UTF-8 source document (`typst`, `asciidoc`, `markdown`, `latex`, or `plain_text`).
///
/// # Errors
/// Returns an error string when the document is empty or exceeds [`MAX_KALOS_DOCUMENT_BYTES`].
pub fn analyze_document(req: &KalosDocumentRequest) -> Result<KalosDocumentReport, String> {
    if req.content.trim().is_empty() {
        return Err("document content must not be empty".into());
    }
    if req.content.len() > MAX_KALOS_DOCUMENT_BYTES {
        return Err(format!(
            "document exceeds maximum size of {MAX_KALOS_DOCUMENT_BYTES} bytes"
        ));
    }

    let format =
        KalosDocumentFormat::detect(req.format.as_deref(), req.filename.as_deref(), &req.content);
    let filename = req
        .filename
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map_or_else(
            || match format {
                KalosDocumentFormat::Typst => "untitled.typ".to_owned(),
                KalosDocumentFormat::AsciiDoc => "untitled.adoc".to_owned(),
                KalosDocumentFormat::Markdown => "untitled.md".to_owned(),
                KalosDocumentFormat::Latex => "untitled.tex".to_owned(),
                KalosDocumentFormat::PlainText => "untitled.txt".to_owned(),
            },
            ToOwned::to_owned,
        );

    let content_sha256 = sha256_hex(req.content.as_bytes());
    let line_count = req.content.lines().count();
    let word_count = req.content.split_whitespace().count();
    let estimated_reading_secs = ((word_count as u64) * 60).div_ceil(220).max(1);

    let mut headings = Vec::new();
    let mut code_block_count = 0usize;
    let mut in_code_fence = false;

    for (idx, line) in req.content.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.starts_with("```") || trimmed == "----" {
            if !in_code_fence {
                code_block_count += 1;
            }
            in_code_fence = !in_code_fence;
            continue;
        }
        if in_code_fence || headings.len() >= 64 {
            continue;
        }
        if let Some((level, title)) = parse_heading_line(format, trimmed) {
            headings.push(KalosHeading {
                level,
                text: title.to_owned(),
                line: idx + 1,
            });
        }
    }

    let math = analyze_math(&req.content, format);
    let citation_and_link_count = count_citations_and_links(&req.content);
    let claim_grades = extract_claim_grades(&req.content);
    let elaborated_latex_preview = build_latex_preview(&filename, format, &headings, &req.content);

    let wg_finding_count = wolfgang::WolfgangInspector::new(
        wolfgang::WolfgangConfig::audit_preset(),
    )
    .map_or(0, |inspector| {
        let report = inspector.inspect_text(&req.content).1;
        report.findings.len() + report.redactions.len()
    });

    Ok(KalosDocumentReport {
        format,
        filename,
        byte_len: req.content.len(),
        line_count,
        word_count,
        estimated_reading_secs,
        content_sha256,
        headings,
        math,
        citation_and_link_count,
        code_block_count,
        claim_grades,
        elaborated_latex_preview,
        wolfgang_security_clean: wg_finding_count == 0,
        wolfgang_finding_count: wg_finding_count,
        archived_object: None,
    })
}

/// Analyzes an encoded binary media payload (`mp4`, `png`, `jpeg`, `webp`, `pdf`, or `docx`).
///
/// # Errors
/// Returns an error string when input is missing, invalid Base64, oversized, unrecognized,
/// or structurally malformed.
pub fn analyze_media(req: &KalosMediaRequest) -> Result<KalosMediaReport, String> {
    let (filename, bytes) = if let Some(b64) = req
        .content_base64
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        let decoded = decode_base64_bounded(b64, MAX_KALOS_MEDIA_BYTES)?;
        let name = req
            .filename
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .unwrap_or("uploaded-media.bin")
            .to_owned();
        (name, decoded)
    } else if let Some(sample_id) = req
        .sample_id
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        build_sample_media_bytes(sample_id)?
    } else {
        return Err("provide either `content_base64` or `sample_id`".into());
    };

    analyze_media_bytes(&filename, &bytes)
}

/// Analyzes raw encoded media bytes directly (used by HTTP handlers and tests).
///
/// # Errors
/// Returns an error string when bytes exceed [`MAX_KALOS_MEDIA_BYTES`], have an unrecognized
/// header signature, or fail bounded structural validation.
pub fn analyze_media_bytes(filename: &str, bytes: &[u8]) -> Result<KalosMediaReport, String> {
    if bytes.is_empty() {
        return Err("media payload must not be empty".into());
    }
    if bytes.len() > MAX_KALOS_MEDIA_BYTES {
        return Err(format!(
            "encoded media exceeds {MAX_KALOS_MEDIA_BYTES} bytes (8 MiB)"
        ));
    }

    let content_sha256 = sha256_hex(bytes);
    let mut warnings = Vec::new();

    if is_mp4_ftyp(bytes) {
        let mp4 = parse_mp4(bytes)?;
        if !mp4.fast_start {
            warnings.push(
                "moov atom appears after mdat; consider fast-start remuxing for progressive playback"
                    .into(),
            );
        }
        if mp4.tracks.is_empty() {
            warnings.push("container carries no parsed tracks inside moov".into());
        }
        return Ok(KalosMediaReport {
            media_kind: "video".into(),
            format: "mp4".into(),
            filename: filename.to_owned(),
            byte_len: bytes.len(),
            content_sha256,
            mp4: Some(mp4),
            image: None,
            pdf: None,
            docx: None,
            warnings,
            archived_object: None,
        });
    }

    if bytes.starts_with(&[0x89, b'P', b'N', b'G', b'\r', b'\n', 0x1A, b'\n']) {
        let image = parse_png_header(bytes)?;
        if !image.fits_kalos_decode_budget {
            warnings.push("image exceeds kalos-display 16M-pixel decode budget".into());
        }
        return Ok(KalosMediaReport {
            media_kind: "image".into(),
            format: "png".into(),
            filename: filename.to_owned(),
            byte_len: bytes.len(),
            content_sha256,
            mp4: None,
            image: Some(image),
            pdf: None,
            docx: None,
            warnings,
            archived_object: None,
        });
    }

    if bytes.starts_with(&[0xFF, 0xD8, 0xFF]) {
        let image = parse_jpeg_header(bytes)?;
        if !image.fits_kalos_decode_budget {
            warnings.push("image exceeds kalos-display 16M-pixel decode budget".into());
        }
        return Ok(KalosMediaReport {
            media_kind: "image".into(),
            format: "jpeg".into(),
            filename: filename.to_owned(),
            byte_len: bytes.len(),
            content_sha256,
            mp4: None,
            image: Some(image),
            pdf: None,
            docx: None,
            warnings,
            archived_object: None,
        });
    }

    if bytes.len() >= 12 && &bytes[0..4] == b"RIFF" && &bytes[8..12] == b"WEBP" {
        let image = parse_webp_header(bytes)?;
        return Ok(KalosMediaReport {
            media_kind: "image".into(),
            format: "webp".into(),
            filename: filename.to_owned(),
            byte_len: bytes.len(),
            content_sha256,
            mp4: None,
            image: Some(image),
            pdf: None,
            docx: None,
            warnings,
            archived_object: None,
        });
    }

    if bytes.starts_with(b"%PDF-") {
        let pdf = parse_pdf_header(bytes);
        if pdf.encrypted {
            warnings.push("PDF carries an /Encrypt marker; encrypted rendering is refused".into());
        }
        return Ok(KalosMediaReport {
            media_kind: "document_pdf".into(),
            format: "pdf".into(),
            filename: filename.to_owned(),
            byte_len: bytes.len(),
            content_sha256,
            mp4: None,
            image: None,
            pdf: Some(pdf),
            docx: None,
            warnings,
            archived_object: None,
        });
    }

    if bytes.starts_with(&[b'P', b'K', 0x03, 0x04]) {
        let docx = parse_docx_zip(bytes);
        if !docx.has_word_document_xml {
            warnings.push(
                "ZIP archive does not advertise word/document.xml; may not be a standard DOCX"
                    .into(),
            );
        }
        return Ok(KalosMediaReport {
            media_kind: "document_docx".into(),
            format: "docx".into(),
            filename: filename.to_owned(),
            byte_len: bytes.len(),
            content_sha256,
            mp4: None,
            image: None,
            pdf: None,
            docx: Some(docx),
            warnings,
            archived_object: None,
        });
    }

    Err(
        "unrecognized binary signature (supported: MP4/ISO BMFF, PNG, JPEG, WebP, PDF, DOCX)"
            .into(),
    )
}

/// Builds a valid synthetic sample binary payload by sample identifier.
///
/// # Errors
/// Returns an error when `sample_id` is unknown.
pub fn build_sample_media_bytes(sample_id: &str) -> Result<(String, Vec<u8>), String> {
    match sample_id {
        "mp4-sample" => Ok(("lupum-kalos-demo.mp4".into(), build_synthetic_mp4_sample())),
        "png-sample" => Ok(("lupum-kalos-demo.png".into(), build_synthetic_png_sample())),
        "pdf-sample" => Ok(("lupum-kalos-demo.pdf".into(), build_synthetic_pdf_sample())),
        other => Err(format!(
            "unknown sample_id `{other}` (expected `mp4-sample`, `png-sample`, or `pdf-sample`)"
        )),
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn parse_heading_line(format: KalosDocumentFormat, line: &str) -> Option<(u8, &str)> {
    match format {
        KalosDocumentFormat::Typst | KalosDocumentFormat::AsciiDoc => {
            let eqs = line.bytes().take_while(|&b| b == b'=').count();
            if (1..=6).contains(&eqs) && line.as_bytes().get(eqs) == Some(&b' ') {
                let title = line[eqs + 1..].trim();
                if !title.is_empty() {
                    return Some((eqs as u8, title));
                }
            }
            None
        }
        KalosDocumentFormat::Markdown => {
            let hashes = line.bytes().take_while(|&b| b == b'#').count();
            if (1..=6).contains(&hashes) && line.as_bytes().get(hashes) == Some(&b' ') {
                let title = line[hashes + 1..].trim();
                if !title.is_empty() {
                    return Some((hashes as u8, title));
                }
            }
            None
        }
        KalosDocumentFormat::Latex => {
            for (prefix, level) in [
                ("\\section{", 1u8),
                ("\\subsection{", 2u8),
                ("\\subsubsection{", 3u8),
            ] {
                if let Some(rest) = line.strip_prefix(prefix)
                    && let Some(end) = rest.find('}')
                {
                    let title = rest[..end].trim();
                    if !title.is_empty() {
                        return Some((level, title));
                    }
                }
            }
            None
        }
        KalosDocumentFormat::PlainText => None,
    }
}

fn analyze_math(content: &str, format: KalosDocumentFormat) -> KalosMathSummary {
    let mut inline_count = 0usize;
    let mut display_count = 0usize;
    let bytes = content.as_bytes();
    let mut i = 0usize;

    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            match bytes[i + 1] {
                b'[' => {
                    display_count += 1;
                    i += 2;
                    continue;
                }
                b'(' => {
                    inline_count += 1;
                    i += 2;
                    continue;
                }
                _ => {
                    i += 2;
                    continue;
                }
            }
        }
        if bytes[i] == b'$' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'$' {
                if let Some(close) = content[i + 2..].find("$$") {
                    display_count += 1;
                    i = i + 2 + close + 2;
                    continue;
                }
            } else if let Some(close) = content[i + 1..].find('$') {
                let inner = &content[i + 1..i + 1 + close];
                if format == KalosDocumentFormat::Typst
                    && (inner.starts_with(' ') || inner.starts_with('\n'))
                    && (inner.ends_with(' ') || inner.ends_with('\n'))
                {
                    display_count += 1;
                } else if !inner.trim().is_empty() {
                    inline_count += 1;
                }
                i = i + 1 + close + 1;
                continue;
            }
        }
        i += 1;
    }

    let mut commands = Vec::new();
    for token in [
        "\\frac",
        "\\sum",
        "\\int",
        "\\mathbb",
        "\\boxed",
        "\\begin{aligned}",
        "sum_",
        "integral",
        "sigma_",
        "theta",
    ] {
        if content.contains(token) && commands.len() < 16 {
            commands.push(token.to_owned());
        }
    }

    KalosMathSummary {
        inline_count,
        display_count,
        commands,
    }
}

fn count_citations_and_links(content: &str) -> usize {
    let urls = content.matches("https://").count() + content.matches("http://").count();
    let cites = content.matches("\\cite{").count() + content.matches("[@").count();
    urls + cites
}

fn extract_claim_grades(content: &str) -> Vec<KalosClaimGrade> {
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for line in content.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix('[')
            && let Some(end) = rest.find(']')
        {
            let label = rest[..end].trim();
            if (3..=48).contains(&label.len())
                && label
                    .bytes()
                    .all(|b| b.is_ascii_uppercase() || b == b' ' || b == b'-')
                && label.bytes().any(|b| b.is_ascii_uppercase())
            {
                *counts.entry(label.to_owned()).or_insert(0) += 1;
            }
        }
    }
    counts
        .into_iter()
        .map(|(label, occurrences)| KalosClaimGrade { label, occurrences })
        .collect()
}

fn build_latex_preview(
    filename: &str,
    format: KalosDocumentFormat,
    headings: &[KalosHeading],
    content: &str,
) -> String {
    let mut out = String::new();
    out.push_str("% Elaborated by lupum::kalos (");
    out.push_str(format.as_str());
    out.push_str(" -> LaTeX preview)\n");
    out.push_str("\\documentclass[11pt]{article}\n");
    out.push_str("\\usepackage{amsmath,amssymb}\n");
    out.push_str("\\begin{document}\n");
    let title = headings.first().map_or(filename, |h| h.text.as_str());
    out.push_str("\\title{");
    out.push_str(&escape_latex_inline(title));
    out.push_str("}\n\\maketitle\n");
    for h in headings.iter().skip(1).take(6) {
        let cmd = match h.level {
            1 | 2 => "\\section{",
            3 => "\\subsection{",
            _ => "\\subsubsection{",
        };
        out.push_str(cmd);
        out.push_str(&escape_latex_inline(&h.text));
        out.push_str("}\n");
    }
    let first_prose = content
        .lines()
        .map(str::trim)
        .find(|l| {
            !l.is_empty()
                && !l.starts_with('=')
                && !l.starts_with('#')
                && !l.starts_with("```")
                && !l.starts_with('\\')
        })
        .unwrap_or("");
    if !first_prose.is_empty() {
        let clipped: String = first_prose.chars().take(200).collect();
        out.push_str(&escape_latex_inline(&clipped));
        out.push('\n');
    }
    out.push_str("\\end{document}\n");
    out
}

fn escape_latex_inline(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("\\&"),
            '%' => out.push_str("\\%"),
            '#' => out.push_str("\\#"),
            '_' => out.push_str("\\_"),
            '{' => out.push_str("\\{"),
            '}' => out.push_str("\\}"),
            _ => out.push(ch),
        }
    }
    out
}

fn is_mp4_ftyp(bytes: &[u8]) -> bool {
    if bytes.len() < 12 || &bytes[4..8] != b"ftyp" {
        return false;
    }
    let size = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    let size_ok = size == 1 || (size >= 16 && size.is_multiple_of(4));
    size_ok && bytes[8..12].iter().all(|&b| (0x20..=0x7E).contains(&b))
}

fn fourcc_ascii(raw: [u8; 4]) -> String {
    raw.iter()
        .map(|&b| {
            if (0x20..=0x7E).contains(&b) {
                char::from(b)
            } else {
                '?'
            }
        })
        .collect()
}

fn codec_human_label(codec: &str) -> &'static str {
    match codec {
        "avc1" | "avc3" => "H.264 / AVC",
        "hvc1" | "hev1" => "H.265 / HEVC",
        "av01" => "AV1",
        "vp09" => "VP9",
        "mp4v" => "MPEG-4 Part 2 Video",
        "mp4a" => "AAC Audio",
        "Opus" => "Opus Audio",
        "ac-3" => "Dolby AC-3",
        "ec-3" => "Dolby E-AC-3",
        "fLaC" => "FLAC Lossless Audio",
        "tx3g" | "wvtt" => "Timed Text / Subtitles",
        _ => "ISO BMFF Elementary Stream",
    }
}

struct Mp4BoxView<'a> {
    kind: [u8; 4],
    offset: usize,
    total_size: usize,
    payload: &'a [u8],
}

fn parse_mp4_boxes<'a>(
    slice: &'a [u8],
    base_offset: usize,
    depth: usize,
    boxes_seen: &mut usize,
) -> Result<Vec<Mp4BoxView<'a>>, String> {
    if depth > MAX_KALOS_MP4_DEPTH {
        return Err("MP4 container nesting exceeds depth limit".into());
    }
    let mut out = Vec::new();
    let mut cursor = 0usize;
    while cursor < slice.len() {
        *boxes_seen += 1;
        if *boxes_seen > MAX_KALOS_MP4_BOXES {
            return Err(format!(
                "MP4 container exceeds box budget ({MAX_KALOS_MP4_BOXES} boxes)"
            ));
        }
        let remaining = slice.len() - cursor;
        if remaining < 8 {
            return Err("truncated MP4 box header".into());
        }
        let size32 = read_be_u32(slice, cursor)?;
        let kind = [
            slice[cursor + 4],
            slice[cursor + 5],
            slice[cursor + 6],
            slice[cursor + 7],
        ];
        let (header_len, box_size) = match size32 {
            0 => (8usize, remaining),
            1 => {
                if remaining < 16 {
                    return Err("truncated 64-bit MP4 box header".into());
                }
                let size64 = read_be_u64(slice, cursor + 8)?;
                let sz = usize::try_from(size64).map_err(|_| "MP4 box size overflow".to_owned())?;
                if sz < 16 {
                    return Err("invalid 64-bit MP4 box size".into());
                }
                (16usize, sz)
            }
            n => {
                let sz = usize::try_from(n).map_err(|_| "MP4 box size overflow".to_owned())?;
                if sz < 8 {
                    return Err("invalid MP4 box size (< 8 bytes)".into());
                }
                (8usize, sz)
            }
        };
        let end = cursor
            .checked_add(box_size)
            .ok_or_else(|| "MP4 box offset overflow".to_owned())?;
        if end > slice.len() {
            return Err("MP4 box extends past end of container".into());
        }
        out.push(Mp4BoxView {
            kind,
            offset: base_offset + cursor,
            total_size: box_size,
            payload: &slice[cursor + header_len..end],
        });
        cursor = end;
    }
    Ok(out)
}

fn parse_mp4(bytes: &[u8]) -> Result<KalosMp4Metadata, String> {
    let mut boxes_seen = 0usize;
    let top = parse_mp4_boxes(bytes, 0, 0, &mut boxes_seen)?;
    let first = top
        .first()
        .ok_or_else(|| "MP4 container has no boxes".to_owned())?;
    if &first.kind != b"ftyp" || first.payload.len() < 8 || !first.payload.len().is_multiple_of(4) {
        return Err("MP4 leading ftyp box is malformed".into());
    }
    let major_brand = fourcc_ascii([
        first.payload[0],
        first.payload[1],
        first.payload[2],
        first.payload[3],
    ]);
    let minor_version = read_be_u32(first.payload, 4)?;
    let mut compatible_brands = Vec::new();
    let mut off = 8usize;
    while off + 4 <= first.payload.len() && compatible_brands.len() < 32 {
        compatible_brands.push(fourcc_ascii([
            first.payload[off],
            first.payload[off + 1],
            first.payload[off + 2],
            first.payload[off + 3],
        ]));
        off += 4;
    }

    let mut top_level_boxes = Vec::with_capacity(top.len());
    let mut moov_offset = None;
    let mut first_mdat_offset = None;
    let mut fragmented = false;
    let mut timescale = None;
    let mut duration_ms = None;
    let mut tracks = Vec::new();

    for bx in top {
        top_level_boxes.push(KalosMp4Box {
            kind: fourcc_ascii(bx.kind),
            offset: bx.offset as u64,
            size: bx.total_size as u64,
        });
        match &bx.kind {
            b"moov" => {
                if moov_offset.is_none() {
                    moov_offset = Some(bx.offset);
                }
                for child in parse_mp4_boxes(bx.payload, 0, 1, &mut boxes_seen)? {
                    match &child.kind {
                        b"mvhd" => {
                            if let Some((ts, ms)) = parse_mvhd_or_mdhd(child.payload)? {
                                timescale = Some(ts);
                                duration_ms = Some(ms);
                            }
                        }
                        b"trak" => {
                            if tracks.len() >= MAX_KALOS_MP4_TRACKS {
                                return Err("MP4 track count exceeds limit".into());
                            }
                            if let Some(track) = parse_mp4_trak(child.payload, 2, &mut boxes_seen)?
                            {
                                tracks.push(track);
                            }
                        }
                        _ => {}
                    }
                }
            }
            b"mdat" => {
                if first_mdat_offset.is_none() {
                    first_mdat_offset = Some(bx.offset);
                }
            }
            b"moof" => fragmented = true,
            _ => {}
        }
    }

    let fast_start = match (moov_offset, first_mdat_offset) {
        (Some(moov), Some(mdat)) => moov < mdat,
        (Some(_), None) => true,
        _ => false,
    };
    let estimated_bitrate_kbps = duration_ms.and_then(|ms| {
        if ms == 0 {
            None
        } else {
            Some(((bytes.len() as u128) * 8) / (ms as u128)).and_then(|v| u64::try_from(v).ok())
        }
    });

    Ok(KalosMp4Metadata {
        major_brand,
        minor_version,
        compatible_brands,
        timescale,
        duration_ms,
        fast_start,
        fragmented,
        estimated_bitrate_kbps,
        top_level_boxes,
        tracks,
    })
}

fn parse_mvhd_or_mdhd(payload: &[u8]) -> Result<Option<(u32, u64)>, String> {
    if payload.len() < 4 {
        return Err("truncated mvhd/mdhd box".into());
    }
    let (ts, dur) = match payload[0] {
        0 => {
            if payload.len() < 20 {
                return Err("truncated version-0 mvhd/mdhd box".into());
            }
            (
                read_be_u32(payload, 12)?,
                u64::from(read_be_u32(payload, 16)?),
            )
        }
        1 => {
            if payload.len() < 32 {
                return Err("truncated version-1 mvhd/mdhd box".into());
            }
            (read_be_u32(payload, 20)?, read_be_u64(payload, 24)?)
        }
        _ => return Ok(None),
    };
    if ts == 0 {
        return Ok(None);
    }
    let ms = ((u128::from(dur) * 1_000) / u128::from(ts)) as u64;
    Ok(Some((ts, ms)))
}

fn parse_mp4_trak(
    payload: &[u8],
    depth: usize,
    boxes_seen: &mut usize,
) -> Result<Option<KalosMp4Track>, String> {
    let mut track_id = None;
    let mut tkhd_dims: Option<(u32, u32)> = None;
    let mut handler_raw: Option<[u8; 4]> = None;
    let mut timescale = None;
    let mut duration_ms = None;
    let mut codec_raw: Option<String> = None;
    let mut stsd_dims: Option<(u32, u32)> = None;
    let mut sample_count = 0u32;
    let mut keyframe_count = None;

    for child in parse_mp4_boxes(payload, 0, depth, boxes_seen)? {
        match &child.kind {
            b"tkhd" => {
                if child.payload.len() < 4 {
                    return Err("truncated tkhd box".into());
                }
                let (id, w_off) = match child.payload[0] {
                    0 if child.payload.len() >= 84 => (read_be_u32(child.payload, 12)?, 76usize),
                    1 if child.payload.len() >= 96 => (read_be_u32(child.payload, 20)?, 88usize),
                    _ => return Err("malformed tkhd box".into()),
                };
                track_id = Some(id);
                let w = read_be_u32(child.payload, w_off)? >> 16;
                let h = read_be_u32(child.payload, w_off + 4)? >> 16;
                if w > 0 && h > 0 {
                    tkhd_dims = Some((w, h));
                }
            }
            b"mdia" => {
                for m_child in parse_mp4_boxes(child.payload, 0, depth + 1, boxes_seen)? {
                    match &m_child.kind {
                        b"mdhd" => {
                            if let Some((ts, ms)) = parse_mvhd_or_mdhd(m_child.payload)? {
                                timescale = Some(ts);
                                duration_ms = Some(ms);
                            }
                        }
                        b"hdlr" => {
                            if m_child.payload.len() >= 12 {
                                handler_raw = Some([
                                    m_child.payload[8],
                                    m_child.payload[9],
                                    m_child.payload[10],
                                    m_child.payload[11],
                                ]);
                            }
                        }
                        b"minf" => {
                            for minf_c in
                                parse_mp4_boxes(m_child.payload, 0, depth + 2, boxes_seen)?
                            {
                                if &minf_c.kind == b"stbl" {
                                    for stbl_c in
                                        parse_mp4_boxes(minf_c.payload, 0, depth + 3, boxes_seen)?
                                    {
                                        match &stbl_c.kind {
                                            b"stsd" => {
                                                if stbl_c.payload.len() >= 16
                                                    && read_be_u32(stbl_c.payload, 4)? > 0
                                                {
                                                    let esz =
                                                        read_be_u32(stbl_c.payload, 8)? as usize;
                                                    if esz >= 16
                                                        && let Some(entry_end) =
                                                            8usize.checked_add(esz)
                                                        && entry_end <= stbl_c.payload.len()
                                                    {
                                                        let entry = &stbl_c.payload[8..entry_end];
                                                        codec_raw = Some(fourcc_ascii([
                                                            entry[4], entry[5], entry[6], entry[7],
                                                        ]));
                                                        if entry.len() >= 36 {
                                                            let w =
                                                                u32::from(u16::from_be_bytes([
                                                                    entry[32], entry[33],
                                                                ]));
                                                            let h =
                                                                u32::from(u16::from_be_bytes([
                                                                    entry[34], entry[35],
                                                                ]));
                                                            if w > 0 && h > 0 {
                                                                stsd_dims = Some((w, h));
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                            b"stsz" => {
                                                if stbl_c.payload.len() >= 12 {
                                                    sample_count = read_be_u32(stbl_c.payload, 8)?;
                                                }
                                            }
                                            b"stss" if stbl_c.payload.len() >= 8 => {
                                                keyframe_count =
                                                    Some(read_be_u32(stbl_c.payload, 4)?);
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    let Some(id) = track_id else {
        return Ok(None);
    };
    let h_bytes = handler_raw.unwrap_or(*b"unkn");
    let kind = match &h_bytes {
        b"vide" => "video",
        b"soun" => "audio",
        b"subt" | b"text" | b"sbtl" => "subtitle",
        b"hint" => "hint",
        b"meta" => "meta",
        _ => "other",
    };
    let (width, height) = if kind == "video" {
        stsd_dims
            .or(tkhd_dims)
            .map_or((None, None), |(w, h)| (Some(w), Some(h)))
    } else {
        (None, None)
    };
    let estimated_fps = if kind == "video" {
        duration_ms.and_then(|ms| {
            if ms > 0 && sample_count > 0 {
                let raw = (f64::from(sample_count) * 1000.0) / (ms as f64);
                Some((raw * 100.0).round() / 100.0)
            } else {
                None
            }
        })
    } else {
        None
    };
    let codec_label = codec_raw
        .as_deref()
        .map(|c| codec_human_label(c).to_owned());

    Ok(Some(KalosMp4Track {
        track_id: id,
        kind: kind.into(),
        handler: fourcc_ascii(h_bytes),
        codec: codec_raw,
        codec_label,
        width,
        height,
        timescale,
        duration_ms,
        sample_count,
        keyframe_count,
        estimated_fps,
    }))
}

fn parse_png_header(bytes: &[u8]) -> Result<KalosImageMetadata, String> {
    if bytes.len() < 29 || &bytes[12..16] != b"IHDR" {
        return Err("PNG missing IHDR header chunk".into());
    }
    let width = read_be_u32(bytes, 16)?;
    let height = read_be_u32(bytes, 20)?;
    if width == 0 || height == 0 {
        return Err("PNG has zero width or height".into());
    }
    let bit_depth = bytes[24];
    let color_model = match bytes[25] {
        0 => "Grayscale",
        2 => "RGB",
        3 => "Indexed",
        4 => "Grayscale+Alpha",
        6 => "RGBA",
        _ => "Unknown",
    };
    Ok(build_image_metadata(
        width,
        height,
        Some(bit_depth),
        color_model,
    ))
}

fn parse_jpeg_header(bytes: &[u8]) -> Result<KalosImageMetadata, String> {
    let mut i = 2usize;
    let mut segments = 0usize;
    while i + 1 < bytes.len() && segments < 1024 {
        segments += 1;
        while i < bytes.len() && bytes[i] == 0xFF {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let marker = bytes[i];
        i += 1;
        if marker == 0xD9 || marker == 0xDA {
            break;
        }
        if (0xD0..=0xD7).contains(&marker) || marker == 0x01 {
            continue;
        }
        if i + 2 > bytes.len() {
            return Err("truncated JPEG marker length".into());
        }
        let seg_len = usize::from(u16::from_be_bytes([bytes[i], bytes[i + 1]]));
        if seg_len < 2 || i + seg_len > bytes.len() {
            return Err("malformed JPEG marker segment".into());
        }
        // SOF0..SOF3, SOF5..SOF7, SOF9..SOF11, SOF13..SOF15
        let is_sof = matches!(
            marker,
            0xC0..=0xC3 | 0xC5..=0xC7 | 0xC9..=0xCB | 0xCD..=0xCF
        );
        if is_sof && seg_len >= 8 {
            let bit_depth = bytes[i + 2];
            let height = u32::from(u16::from_be_bytes([bytes[i + 3], bytes[i + 4]]));
            let width = u32::from(u16::from_be_bytes([bytes[i + 5], bytes[i + 6]]));
            let components = bytes[i + 7];
            if width == 0 || height == 0 {
                return Err("JPEG SOF carries zero dimensions".into());
            }
            let color_model = match components {
                1 => "Grayscale",
                3 => "YCbCr",
                4 => "CMYK/YCCK",
                _ => "Multi-channel",
            };
            return Ok(build_image_metadata(
                width,
                height,
                Some(bit_depth),
                color_model,
            ));
        }
        i += seg_len;
    }
    Err("JPEG missing start-of-frame (SOF) header".into())
}

fn parse_webp_header(bytes: &[u8]) -> Result<KalosImageMetadata, String> {
    if bytes.len() < 30 {
        return Err("truncated WebP header".into());
    }
    let chunk = &bytes[12..16];
    let (width, height, color_model) = match chunk {
        b"VP8X" => {
            let w = 1
                + (u32::from(bytes[24])
                    | (u32::from(bytes[25]) << 8)
                    | (u32::from(bytes[26]) << 16));
            let h = 1
                + (u32::from(bytes[27])
                    | (u32::from(bytes[28]) << 8)
                    | (u32::from(bytes[29]) << 16));
            (w, h, "RGBA/Extended")
        }
        b"VP8 " => {
            let w = u32::from(u16::from_le_bytes([bytes[26], bytes[27]]) & 0x3FFF);
            let h = u32::from(u16::from_le_bytes([bytes[28], bytes[29]]) & 0x3FFF);
            (w, h, "YUV420")
        }
        b"VP8L" => {
            let bits = u32::from_le_bytes([bytes[21], bytes[22], bytes[23], bytes[24]]);
            let w = (bits & 0x3FFF) + 1;
            let h = ((bits >> 14) & 0x3FFF) + 1;
            (w, h, "RGBA/Lossless")
        }
        _ => return Err("unsupported WebP chunk type".into()),
    };
    if width == 0 || height == 0 {
        return Err("WebP header carries zero dimensions".into());
    }
    Ok(build_image_metadata(width, height, Some(8), color_model))
}

fn build_image_metadata(
    width: u32,
    height: u32,
    bit_depth: Option<u8>,
    color_model: &str,
) -> KalosImageMetadata {
    let pixels = u64::from(width) * u64::from(height);
    let decoded_rgba_bytes = pixels.saturating_mul(4);
    let fits_direct = width <= KALOS_DISPLAY_MAX_AXIS && height <= KALOS_DISPLAY_MAX_AXIS;
    let fits_budget = pixels > 0 && pixels <= KALOS_DISPLAY_MAX_PIXELS;
    KalosImageMetadata {
        width,
        height,
        bit_depth,
        color_model: color_model.into(),
        decoded_rgba_bytes,
        fits_kalos_display_direct: fits_direct,
        fits_kalos_decode_budget: fits_budget,
        recommended_shader_modes: KALOS_SHADER_MODES.iter().map(|s| (*s).to_owned()).collect(),
    }
}

fn parse_pdf_header(bytes: &[u8]) -> KalosPdfMetadata {
    let head = String::from_utf8_lossy(&bytes[..bytes.len().min(32)]);
    let version = head
        .strip_prefix("%PDF-")
        .and_then(|s| s.split_whitespace().next())
        .map_or_else(|| "1.x".to_owned(), ToOwned::to_owned);
    let text = String::from_utf8_lossy(bytes);
    let mut page_count = 0u32;
    for (idx, _) in text.match_indices("/Type") {
        let tail = text[idx + 5..].trim_start();
        if let Some(after) = tail.strip_prefix("/Page")
            && !after.starts_with('s')
        {
            page_count = page_count.saturating_add(1);
        }
    }
    let encrypted = text.contains("/Encrypt");
    let title = text.find("/Title").and_then(|idx| {
        let rest = text[idx + 6..].trim_start();
        let inner = rest.strip_prefix('(')?;
        let end = inner.find(')')?;
        let candidate = inner[..end].trim();
        if candidate.is_empty() {
            None
        } else {
            Some(candidate.chars().take(120).collect())
        }
    });
    KalosPdfMetadata {
        version,
        page_count,
        encrypted,
        title,
    }
}

fn parse_docx_zip(bytes: &[u8]) -> KalosDocxMetadata {
    let mut entry_count = 0usize;
    let mut has_word_doc = false;
    let mut has_rels = false;
    let mut has_omml = false;
    let mut i = 0usize;
    while i + 30 <= bytes.len() && entry_count < 2048 {
        if &bytes[i..i + 4] == b"PK\x03\x04" {
            entry_count += 1;
            let name_len = usize::from(u16::from_le_bytes([bytes[i + 26], bytes[i + 27]]));
            let extra_len = usize::from(u16::from_le_bytes([bytes[i + 28], bytes[i + 29]]));
            let comp_size =
                u32::from_le_bytes([bytes[i + 18], bytes[i + 19], bytes[i + 20], bytes[i + 21]])
                    as usize;
            if let Some(name_end) = i
                .checked_add(30)
                .and_then(|start| start.checked_add(name_len))
                && name_end <= bytes.len()
            {
                let name = String::from_utf8_lossy(&bytes[i + 30..name_end]);
                if name == "word/document.xml" {
                    has_word_doc = true;
                }
                if name.ends_with(".rels") {
                    has_rels = true;
                }
                if name.contains("math") || name.contains("omml") {
                    has_omml = true;
                }
            }
            let step = 30usize
                .saturating_add(name_len)
                .saturating_add(extra_len)
                .saturating_add(comp_size);
            let Some(next_i) = i.checked_add(step) else {
                break;
            };
            if step == 0 || next_i > bytes.len() {
                break;
            }
            i = next_i;
        } else {
            i += 1;
        }
    }
    KalosDocxMetadata {
        zip_entry_count: entry_count,
        has_word_document_xml: has_word_doc,
        has_relationships: has_rels,
        has_omml_math_hint: has_omml,
    }
}

fn read_be_u32(bytes: &[u8], offset: usize) -> Result<u32, String> {
    let slice = bytes
        .get(offset..offset + 4)
        .ok_or_else(|| "unexpected end of binary buffer (u32)".to_owned())?;
    let arr: [u8; 4] = slice
        .try_into()
        .map_err(|_| "unexpected slice length (u32)".to_owned())?;
    Ok(u32::from_be_bytes(arr))
}

fn read_be_u64(bytes: &[u8], offset: usize) -> Result<u64, String> {
    let slice = bytes
        .get(offset..offset + 8)
        .ok_or_else(|| "unexpected end of binary buffer (u64)".to_owned())?;
    let arr: [u8; 8] = slice
        .try_into()
        .map_err(|_| "unexpected slice length (u64)".to_owned())?;
    Ok(u64::from_be_bytes(arr))
}

/// Decodes standard Base64 with whitespace ignored, enforcing `max_decoded_bytes`.
///
/// # Errors
/// Returns an error string on invalid Base64 characters, padding, or size overflow.
pub fn decode_base64_bounded(input: &str, max_decoded_bytes: usize) -> Result<Vec<u8>, String> {
    let cleaned: Vec<u8> = input.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    if cleaned.is_empty() || !cleaned.len().is_multiple_of(4) {
        return Err("invalid base64 payload length".into());
    }
    let estimated = (cleaned.len() / 4) * 3;
    if estimated > max_decoded_bytes + 3 {
        return Err(format!(
            "base64 payload exceeds maximum decoded size ({max_decoded_bytes} bytes)"
        ));
    }
    let mut out = Vec::with_capacity(estimated);
    for (chunk_idx, chunk) in cleaned.as_chunks::<4>().0.iter().enumerate() {
        let is_last = (chunk_idx + 1) * 4 == cleaned.len();
        let v0 = b64_val(chunk[0])?;
        let v1 = b64_val(chunk[1])?;
        out.push((v0 << 2) | (v1 >> 4));
        if chunk[2] == b'=' {
            if !is_last || chunk[3] != b'=' {
                return Err("invalid base64 padding".into());
            }
        } else {
            let v2 = b64_val(chunk[2])?;
            out.push((v1 << 4) | (v2 >> 2));
            if chunk[3] == b'=' {
                if !is_last {
                    return Err("invalid base64 padding".into());
                }
            } else {
                let v3 = b64_val(chunk[3])?;
                out.push((v2 << 6) | v3);
            }
        }
        if out.len() > max_decoded_bytes {
            return Err(format!(
                "decoded payload exceeds maximum size ({max_decoded_bytes} bytes)"
            ));
        }
    }
    Ok(out)
}

fn b64_val(b: u8) -> Result<u8, String> {
    match b {
        b'A'..=b'Z' => Ok(b - b'A'),
        b'a'..=b'z' => Ok(b - b'a' + 26),
        b'0'..=b'9' => Ok(b - b'0' + 52),
        b'+' | b'-' => Ok(62),
        b'/' | b'_' => Ok(63),
        _ => Err(format!("invalid base64 character byte 0x{b:02x}")),
    }
}

fn make_mp4_box(kind: [u8; 4], payload: &[u8]) -> Vec<u8> {
    let total = (8 + payload.len()) as u32;
    let mut out = Vec::with_capacity(8 + payload.len());
    out.extend_from_slice(&total.to_be_bytes());
    out.extend_from_slice(&kind);
    out.extend_from_slice(payload);
    out
}

fn build_synthetic_mp4_sample() -> Vec<u8> {
    let mut ftyp_p = Vec::new();
    ftyp_p.extend_from_slice(b"isom");
    ftyp_p.extend_from_slice(&512u32.to_be_bytes());
    ftyp_p.extend_from_slice(b"isom");
    ftyp_p.extend_from_slice(b"iso2");
    ftyp_p.extend_from_slice(b"avc1");
    ftyp_p.extend_from_slice(b"mp41");
    let ftyp = make_mp4_box(*b"ftyp", &ftyp_p);

    let ts = 1000u32;
    let dur = 5000u32; // 5.0s
    let mut mvhd_p = vec![0u8; 100];
    mvhd_p[12..16].copy_from_slice(&ts.to_be_bytes());
    mvhd_p[16..20].copy_from_slice(&dur.to_be_bytes());
    let mvhd = make_mp4_box(*b"mvhd", &mvhd_p);

    // Track 1: 1280x720 H.264 @ 30fps (150 frames, 5 keyframes)
    let mut tkhd1 = vec![0u8; 84];
    tkhd1[12..16].copy_from_slice(&1u32.to_be_bytes());
    tkhd1[76..80].copy_from_slice(&(1280u32 << 16).to_be_bytes());
    tkhd1[80..84].copy_from_slice(&(720u32 << 16).to_be_bytes());
    let mut mdhd1 = vec![0u8; 24];
    mdhd1[12..16].copy_from_slice(&ts.to_be_bytes());
    mdhd1[16..20].copy_from_slice(&dur.to_be_bytes());
    let mut hdlr1 = vec![0u8; 24];
    hdlr1[8..12].copy_from_slice(b"vide");
    let mut avc1_p = vec![0u8; 78];
    avc1_p[24..26].copy_from_slice(&1280u16.to_be_bytes());
    avc1_p[26..28].copy_from_slice(&720u16.to_be_bytes());
    let avc1_entry = make_mp4_box(*b"avc1", &avc1_p);
    let mut stsd1 = vec![0u8; 8];
    stsd1[4..8].copy_from_slice(&1u32.to_be_bytes());
    stsd1.extend_from_slice(&avc1_entry);
    let mut stsz1 = vec![0u8; 12];
    stsz1[4..8].copy_from_slice(&2048u32.to_be_bytes());
    stsz1[8..12].copy_from_slice(&150u32.to_be_bytes());
    let mut stss1 = vec![0u8; 28];
    stss1[4..8].copy_from_slice(&5u32.to_be_bytes());
    for (idx, frame) in [1u32, 31, 61, 91, 121].iter().enumerate() {
        stss1[8 + idx * 4..12 + idx * 4].copy_from_slice(&frame.to_be_bytes());
    }
    let mut stbl1_p = Vec::new();
    stbl1_p.extend_from_slice(&make_mp4_box(*b"stsd", &stsd1));
    stbl1_p.extend_from_slice(&make_mp4_box(*b"stsz", &stsz1));
    stbl1_p.extend_from_slice(&make_mp4_box(*b"stss", &stss1));
    let minf1 = make_mp4_box(*b"minf", &make_mp4_box(*b"stbl", &stbl1_p));
    let mut mdia1_p = Vec::new();
    mdia1_p.extend_from_slice(&make_mp4_box(*b"mdhd", &mdhd1));
    mdia1_p.extend_from_slice(&make_mp4_box(*b"hdlr", &hdlr1));
    mdia1_p.extend_from_slice(&minf1);
    let mut trak1_p = Vec::new();
    trak1_p.extend_from_slice(&make_mp4_box(*b"tkhd", &tkhd1));
    trak1_p.extend_from_slice(&make_mp4_box(*b"mdia", &mdia1_p));
    let trak1 = make_mp4_box(*b"trak", &trak1_p);

    // Track 2: AAC audio (48 kHz, 234 frames)
    let mut tkhd2 = vec![0u8; 84];
    tkhd2[12..16].copy_from_slice(&2u32.to_be_bytes());
    let mut mdhd2 = vec![0u8; 24];
    mdhd2[12..16].copy_from_slice(&48_000u32.to_be_bytes());
    mdhd2[16..20].copy_from_slice(&240_000u32.to_be_bytes());
    let mut hdlr2 = vec![0u8; 24];
    hdlr2[8..12].copy_from_slice(b"soun");
    let mp4a_entry = make_mp4_box(*b"mp4a", &[0u8; 28]);
    let mut stsd2 = vec![0u8; 8];
    stsd2[4..8].copy_from_slice(&1u32.to_be_bytes());
    stsd2.extend_from_slice(&mp4a_entry);
    let mut stsz2 = vec![0u8; 12];
    stsz2[4..8].copy_from_slice(&256u32.to_be_bytes());
    stsz2[8..12].copy_from_slice(&234u32.to_be_bytes());
    let mut stbl2_p = Vec::new();
    stbl2_p.extend_from_slice(&make_mp4_box(*b"stsd", &stsd2));
    stbl2_p.extend_from_slice(&make_mp4_box(*b"stsz", &stsz2));
    let minf2 = make_mp4_box(*b"minf", &make_mp4_box(*b"stbl", &stbl2_p));
    let mut mdia2_p = Vec::new();
    mdia2_p.extend_from_slice(&make_mp4_box(*b"mdhd", &mdhd2));
    mdia2_p.extend_from_slice(&make_mp4_box(*b"hdlr", &hdlr2));
    mdia2_p.extend_from_slice(&minf2);
    let mut trak2_p = Vec::new();
    trak2_p.extend_from_slice(&make_mp4_box(*b"tkhd", &tkhd2));
    trak2_p.extend_from_slice(&make_mp4_box(*b"mdia", &mdia2_p));
    let trak2 = make_mp4_box(*b"trak", &trak2_p);

    let mut moov_p = Vec::new();
    moov_p.extend_from_slice(&mvhd);
    moov_p.extend_from_slice(&trak1);
    moov_p.extend_from_slice(&trak2);
    let moov = make_mp4_box(*b"moov", &moov_p);

    let mdat = make_mp4_box(*b"mdat", &[0xAAu8; 256]);

    let mut out = Vec::new();
    out.extend_from_slice(&ftyp);
    out.extend_from_slice(&moov);
    out.extend_from_slice(&mdat);
    out
}

fn build_synthetic_png_sample() -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&[0x89, b'P', b'N', b'G', b'\r', b'\n', 0x1A, b'\n']);
    // IHDR: 640x360, 8-bit RGBA
    out.extend_from_slice(&13u32.to_be_bytes());
    out.extend_from_slice(b"IHDR");
    out.extend_from_slice(&640u32.to_be_bytes());
    out.extend_from_slice(&360u32.to_be_bytes());
    out.extend_from_slice(&[8, 6, 0, 0, 0]);
    out.extend_from_slice(&[0u8; 4]); // placeholder CRC for header-only fixture
    // IEND
    out.extend_from_slice(&0u32.to_be_bytes());
    out.extend_from_slice(b"IEND");
    out.extend_from_slice(&[0xAE, 0x42, 0x60, 0x82]);
    out
}

fn build_synthetic_pdf_sample() -> Vec<u8> {
    b"%PDF-1.7\n\
1 0 obj << /Type /Catalog /Pages 2 0 R >> endobj\n\
2 0 obj << /Type /Pages /Kids [3 0 R 4 0 R] /Count 2 >> endobj\n\
3 0 obj << /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] >> endobj\n\
4 0 obj << /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] >> endobj\n\
5 0 obj << /Title (Lupum Kalos Technical Brief) >> endobj\n\
%%EOF\n"
        .to_vec()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn analyzes_typst_document_with_math_headings_and_claim_grades() {
        let req = KalosDocumentRequest {
            filename: Some("routing-brief.typ".into()),
            format: None,
            content: builtin_typst_sample_text().into(),
            archive_to_plethos: false,
        };
        let report = analyze_document(&req).expect("typst sample must analyze");
        assert_eq!(report.format, KalosDocumentFormat::Typst);
        assert_eq!(report.headings.len(), 3);
        assert!(report.math.inline_count >= 2);
        assert!(report.math.display_count >= 1);
        assert_eq!(report.code_block_count, 1);
        assert!(report.citation_and_link_count >= 1);
        assert_eq!(report.claim_grades.len(), 2);
        assert!(report.elaborated_latex_preview.contains("\\documentclass"));
        assert!(report.wolfgang_security_clean);
    }

    #[test]
    fn analyzes_builtin_mp4_png_and_pdf_samples() {
        let mp4 = analyze_media(&KalosMediaRequest {
            filename: None,
            sample_id: Some("mp4-sample".into()),
            content_base64: None,
            archive_to_plethos: false,
        })
        .expect("mp4 sample");
        assert_eq!(mp4.media_kind, "video");
        assert_eq!(mp4.format, "mp4");
        let meta = mp4.mp4.expect("mp4 metadata");
        assert_eq!(meta.major_brand, "isom");
        assert!(meta.fast_start);
        assert_eq!(meta.duration_ms, Some(5_000));
        assert_eq!(meta.tracks.len(), 2);
        assert_eq!(meta.tracks[0].codec.as_deref(), Some("avc1"));
        assert_eq!(meta.tracks[0].width, Some(1280));
        assert_eq!(meta.tracks[0].height, Some(720));
        assert_eq!(meta.tracks[0].estimated_fps, Some(30.0));
        assert_eq!(meta.tracks[1].codec.as_deref(), Some("mp4a"));

        let png = analyze_media(&KalosMediaRequest {
            filename: None,
            sample_id: Some("png-sample".into()),
            content_base64: None,
            archive_to_plethos: false,
        })
        .expect("png sample");
        assert_eq!(png.media_kind, "image");
        let img = png.image.expect("image metadata");
        assert_eq!((img.width, img.height), (640, 360));
        assert!(img.fits_kalos_display_direct);
        assert_eq!(img.recommended_shader_modes.len(), 8);

        let pdf = analyze_media(&KalosMediaRequest {
            filename: None,
            sample_id: Some("pdf-sample".into()),
            content_base64: None,
            archive_to_plethos: false,
        })
        .expect("pdf sample");
        assert_eq!(pdf.media_kind, "document_pdf");
        let pdf_meta = pdf.pdf.expect("pdf metadata");
        assert_eq!(pdf_meta.version, "1.7");
        assert_eq!(pdf_meta.page_count, 2);
        assert_eq!(
            pdf_meta.title.as_deref(),
            Some("Lupum Kalos Technical Brief")
        );
    }

    #[test]
    fn base64_decoder_roundtrips_and_rejects_invalid_input() {
        let b64 = crate::helena::encode_base64(&build_synthetic_mp4_sample());
        let decoded = decode_base64_bounded(&b64, MAX_KALOS_MEDIA_BYTES).expect("valid b64");
        let report = analyze_media_bytes("uploaded.mp4", &decoded).expect("decoded mp4 parses");
        assert_eq!(report.format, "mp4");
        assert!(decode_base64_bounded("not!valid", 1024).is_err());
    }
}
