//! Linear-time, idempotent sensitive-data masking and bounded diagnostic sanitization.

use alloc::{borrow::ToOwned, format, string::String, vec::Vec};

use wolves::{MaskReport, RedactionRecord, SensitiveKind};

/// Truncates `input` at the largest valid UTF-8 char boundary `<= max_bytes`.
pub fn bounded_utf8_prefix(input: &str, max_bytes: usize) -> (&str, bool) {
    if input.len() <= max_bytes {
        return (input, false);
    }
    let mut end = max_bytes;
    while end > 0 && !input.is_char_boundary(end) {
        end -= 1;
    }
    (&input[..end], true)
}

#[derive(Clone, Copy, Debug)]
struct SpanMatch {
    start: usize,
    end: usize,
    kind: SensitiveKind,
}

/// Masks sensitive credentials, keys, tokens, Luhn-valid payment cards, US SSNs, and optionally
/// emails in `input`.
///
/// Idempotent: applying `mask_sensitive_text` to `MaskReport::redacted_text` yields zero
/// redactions and identical text.
pub fn mask_sensitive_text(input: &str, mask_emails: bool) -> MaskReport {
    let mut candidates = Vec::new();
    collect_pem_private_keys(input, &mut candidates);
    collect_bearer_tokens(input, &mut candidates);
    collect_jwts(input, &mut candidates);
    collect_api_keys(input, &mut candidates);
    collect_us_ssns(input, &mut candidates);
    collect_payment_cards(input, &mut candidates);
    if mask_emails {
        collect_emails(input, &mut candidates);
    }

    if candidates.is_empty() {
        return MaskReport {
            redacted_text: input.to_owned(),
            redactions: Vec::new(),
        };
    }

    // Sort by earliest start, then longest span so broader matches (for example PEM blocks)
    // win cleanly over nested tokens.
    candidates.sort_by(|a, b| a.start.cmp(&b.start).then_with(|| b.end.cmp(&a.end)));

    let mut out = String::with_capacity(input.len());
    let mut redactions = Vec::new();
    let mut cursor = 0usize;

    for m in candidates {
        if m.start < cursor || m.start >= m.end || m.end > input.len() {
            continue;
        }
        if !input.is_char_boundary(m.start) || !input.is_char_boundary(m.end) {
            continue;
        }
        out.push_str(&input[cursor..m.start]);
        out.push_str(m.kind.placeholder());
        redactions.push(RedactionRecord {
            kind: m.kind,
            message_index: None,
            byte_offset: m.start,
            original_len: m.end - m.start,
        });
        cursor = m.end;
    }
    out.push_str(&input[cursor..]);

    MaskReport {
        redacted_text: out,
        redactions,
    }
}

/// Masks recognizable credentials, tokens, PEM blocks, JWTs, US SSNs, and Luhn-valid payment
/// cards from an arbitrary diagnostic fragment or identifier (emails left intact).
pub fn mask_baseline_secrets(raw: &str) -> String {
    let mask = mask_sensitive_text(raw, false);
    if mask.redactions.is_empty() {
        raw.to_owned()
    } else {
        mask.redacted_text
    }
}

/// Bounds, secret-masks, and control-character-sanitizes diagnostic text for safe return
/// across HTTP JSON, SSE, and embedded Rust/Python/TypeScript/Ruby bindings.
///
/// Caps the synchronous masker scan window above `max_bytes` so megabyte-scale invalid
/// inputs never cause unbounded scanning work while still redacting any secret prefix that
/// could survive into the bounded output.
pub fn bound_redacted_diagnostic(raw: &str, max_bytes: usize) -> String {
    let scan_cap = max_bytes.saturating_mul(8).max(4_096);
    let (bounded_raw, was_raw_truncated) = bounded_utf8_prefix(raw, scan_cap);
    let masked = mask_baseline_secrets(bounded_raw);
    let sanitized: String = masked
        .chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect();
    if sanitized.len() <= max_bytes && !was_raw_truncated {
        return sanitized;
    }
    let (prefix, _) = bounded_utf8_prefix(&sanitized, max_bytes);
    format!("{prefix}...(truncated)")
}

fn collect_pem_private_keys(input: &str, out: &mut Vec<SpanMatch>) {
    const BEGIN: &str = "-----BEGIN ";
    const PRIVATE_KEY_TAIL: &str = "PRIVATE KEY-----";
    const END_PREFIX: &str = "-----END ";
    const MAX_PEM_LABEL_BYTES: usize = 48;
    const MAX_HEADER_SEARCH_BYTES: usize = MAX_PEM_LABEL_BYTES + PRIVATE_KEY_TAIL.len();

    let mut offset = 0usize;
    while let Some(rel) = input[offset..].find(BEGIN) {
        let start = offset + rel;
        let after_begin = start + BEGIN.len();
        // Bound the header tail search strictly so adversarial inputs with thousands of
        // incomplete `-----BEGIN ` prefixes stay O(n).
        let mut header_window_end = after_begin
            .saturating_add(MAX_HEADER_SEARCH_BYTES)
            .min(input.len());
        while header_window_end > after_begin && !input.is_char_boundary(header_window_end) {
            header_window_end -= 1;
        }
        let Some(header_end_rel) = input[after_begin..header_window_end].find(PRIVATE_KEY_TAIL)
        else {
            offset = after_begin;
            continue;
        };
        let label = &input[after_begin..after_begin + header_end_rel];
        if label.len() > MAX_PEM_LABEL_BYTES || label.contains('\n') || label.contains('\r') {
            offset = after_begin;
            continue;
        }
        let body_start = after_begin + header_end_rel + PRIVATE_KEY_TAIL.len();
        let end_marker = format!("{END_PREFIX}{label}{PRIVATE_KEY_TAIL}");
        if let Some(end_rel) = input[body_start..].find(&end_marker) {
            let end = body_start + end_rel + end_marker.len();
            out.push(SpanMatch {
                start,
                end,
                kind: SensitiveKind::PrivateKeyPem,
            });
            offset = end;
        } else {
            // Even a truncated PEM private key header + body is redacted to end of payload.
            out.push(SpanMatch {
                start,
                end: input.len(),
                kind: SensitiveKind::PrivateKeyPem,
            });
            break;
        }
    }
}

fn is_token_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.')
}

fn is_b64url_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_')
}

fn is_boundary_before(bytes: &[u8], pos: usize) -> bool {
    pos == 0 || !is_token_byte(bytes[pos - 1])
}

fn is_api_key_boundary(bytes: &[u8], pos: usize) -> bool {
    pos == 0
        || pos >= bytes.len()
        || !(bytes[pos].is_ascii_alphanumeric() || matches!(bytes[pos], b'-' | b'_'))
}

fn is_api_key_boundary_before(bytes: &[u8], pos: usize) -> bool {
    pos == 0 || is_api_key_boundary(bytes, pos - 1)
}

fn is_api_key_boundary_after(bytes: &[u8], pos: usize) -> bool {
    pos >= bytes.len() || is_api_key_boundary(bytes, pos)
}

fn is_boundary_after(bytes: &[u8], pos: usize) -> bool {
    pos >= bytes.len() || !is_token_byte(bytes[pos])
}

fn collect_bearer_tokens(input: &str, out: &mut Vec<SpanMatch>) {
    let bytes = input.as_bytes();
    let mut i = 0usize;
    while i + 7 < bytes.len() {
        if bytes[i..i + 6].eq_ignore_ascii_case(b"bearer")
            && (i == 0 || !bytes[i - 1].is_ascii_alphanumeric())
            && bytes[i + 6].is_ascii_whitespace()
        {
            let mut tok_start = i + 6;
            while tok_start < bytes.len() && matches!(bytes[tok_start], b' ' | b'\t') {
                tok_start += 1;
            }
            // Skip already-redacted placeholder `[REDACTED:...` to preserve idempotency.
            if tok_start < bytes.len() && bytes[tok_start] == b'[' {
                i = tok_start + 1;
                continue;
            }
            let mut tok_end = tok_start;
            while tok_end < bytes.len()
                && (is_token_byte(bytes[tok_end]) || matches!(bytes[tok_end], b'+' | b'/' | b'='))
            {
                tok_end += 1;
            }
            if tok_end.saturating_sub(tok_start) >= 16 {
                out.push(SpanMatch {
                    start: tok_start,
                    end: tok_end,
                    kind: SensitiveKind::BearerToken,
                });
                i = tok_end;
                continue;
            }
        }
        i += 1;
    }
}

fn collect_jwts(input: &str, out: &mut Vec<SpanMatch>) {
    let bytes = input.as_bytes();
    let mut i = 0usize;
    while i + 20 < bytes.len() {
        if bytes[i..].starts_with(b"eyJ") && is_boundary_before(bytes, i) {
            let mut p1 = i;
            while p1 < bytes.len() && is_b64url_byte(bytes[p1]) {
                p1 += 1;
            }
            if p1 - i >= 10 && p1 < bytes.len() && bytes[p1] == b'.' {
                let s2 = p1 + 1;
                if bytes[s2..].starts_with(b"eyJ") {
                    let mut p2 = s2;
                    while p2 < bytes.len() && is_b64url_byte(bytes[p2]) {
                        p2 += 1;
                    }
                    if p2 - s2 >= 10 && p2 < bytes.len() && bytes[p2] == b'.' {
                        let s3 = p2 + 1;
                        let mut p3 = s3;
                        while p3 < bytes.len() && is_b64url_byte(bytes[p3]) {
                            p3 += 1;
                        }
                        if p3 - s3 >= 10 && is_boundary_after(bytes, p3) {
                            out.push(SpanMatch {
                                start: i,
                                end: p3,
                                kind: SensitiveKind::Jwt,
                            });
                            i = p3;
                            continue;
                        }
                    }
                }
            }
        }
        i += 1;
    }
}

fn collect_api_keys(input: &str, out: &mut Vec<SpanMatch>) {
    const PREFIXES: &[(&[u8], usize)] = &[
        (b"sk-proj-", 24),
        (b"sk-ant-", 24),
        (b"sk-live-", 20),
        (b"sk-test-", 20),
        (b"sk-", 24),
        (b"github_pat_", 28),
        (b"ghp_", 24),
        (b"gho_", 24),
        (b"ghu_", 24),
        (b"ghs_", 24),
        (b"xoxb-", 20),
        (b"xoxp-", 20),
        (b"xoxa-", 20),
        (b"AIza", 35),
    ];

    let bytes = input.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if !is_api_key_boundary_before(bytes, i) {
            i += 1;
            continue;
        }

        // AWS IAM access key IDs: AKIA or ASIA followed by exactly 16 uppercase alphanumerics.
        if i + 20 <= bytes.len()
            && (bytes[i..].starts_with(b"AKIA") || bytes[i..].starts_with(b"ASIA"))
            && bytes[i + 4..i + 20]
                .iter()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit())
            && is_api_key_boundary_after(bytes, i + 20)
        {
            out.push(SpanMatch {
                start: i,
                end: i + 20,
                kind: SensitiveKind::ApiKey,
            });
            i += 20;
            continue;
        }

        let mut matched = false;
        for &(prefix, min_len) in PREFIXES {
            if bytes[i..].starts_with(prefix) {
                let mut end = i + prefix.len();
                while end < bytes.len()
                    && (bytes[end].is_ascii_alphanumeric() || matches!(bytes[end], b'-' | b'_'))
                {
                    end += 1;
                }
                if end - i >= min_len && is_api_key_boundary_after(bytes, end) {
                    out.push(SpanMatch {
                        start: i,
                        end,
                        kind: SensitiveKind::ApiKey,
                    });
                    i = end;
                    matched = true;
                    break;
                }
            }
        }
        if !matched {
            i += 1;
        }
    }
}

fn collect_us_ssns(input: &str, out: &mut Vec<SpanMatch>) {
    let bytes = input.as_bytes();
    let mut i = 0usize;
    while i + 11 <= bytes.len() {
        let prev_ok = i == 0 || (!bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'-');
        let next_ok = i + 11 == bytes.len()
            || (!bytes[i + 11].is_ascii_alphanumeric() && bytes[i + 11] != b'-');
        if prev_ok
            && next_ok
            && bytes[i + 3] == b'-'
            && bytes[i + 6] == b'-'
            && bytes[i..i + 3].iter().all(u8::is_ascii_digit)
            && bytes[i + 4..i + 6].iter().all(u8::is_ascii_digit)
            && bytes[i + 7..i + 11].iter().all(u8::is_ascii_digit)
        {
            let area: u16 = parse_ascii_u16(&bytes[i..i + 3]);
            let group: u16 = parse_ascii_u16(&bytes[i + 4..i + 6]);
            let serial: u16 = parse_ascii_u16(&bytes[i + 7..i + 11]);
            if area != 0 && area != 666 && area < 900 && group != 0 && serial != 0 {
                out.push(SpanMatch {
                    start: i,
                    end: i + 11,
                    kind: SensitiveKind::UsSsn,
                });
                i += 11;
                continue;
            }
        }
        i += 1;
    }
}

fn parse_ascii_u16(digits: &[u8]) -> u16 {
    let mut acc = 0u16;
    for &d in digits {
        acc = acc * 10 + u16::from(d - b'0');
    }
    acc
}

fn collect_payment_cards(input: &str, out: &mut Vec<SpanMatch>) {
    let bytes = input.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if !bytes[i].is_ascii_digit() {
            i += 1;
            continue;
        }
        if i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'.') {
            i += 1;
            continue;
        }

        let mut digits = [0u8; 20];
        let mut digit_count = 0usize;
        let mut end = i;
        let mut last_was_sep = false;
        let mut j = i;

        while j < bytes.len() && digit_count <= 19 {
            let b = bytes[j];
            if b.is_ascii_digit() {
                if digit_count < 20 {
                    digits[digit_count] = b - b'0';
                }
                digit_count += 1;
                end = j + 1;
                last_was_sep = false;
                j += 1;
            } else if matches!(b, b' ' | b'-') && !last_was_sep {
                last_was_sep = true;
                j += 1;
            } else {
                break;
            }
        }

        let next_ok =
            end == bytes.len() || (!bytes[end].is_ascii_alphanumeric() && bytes[end] != b'.');
        if (13..=19).contains(&digit_count)
            && next_ok
            && passes_luhn(&digits[..digit_count])
            && matches!(digits[0], 3..=6)
        {
            out.push(SpanMatch {
                start: i,
                end,
                kind: SensitiveKind::PaymentCard,
            });
            i = end;
        } else {
            i = end.max(i + 1);
        }
    }
}

fn passes_luhn(digits: &[u8]) -> bool {
    let mut sum = 0u32;
    let mut double = false;
    for &d in digits.iter().rev() {
        let mut v = u32::from(d);
        if double {
            v *= 2;
            if v > 9 {
                v -= 9;
            }
        }
        sum += v;
        double = !double;
    }
    sum.is_multiple_of(10)
}

fn collect_emails(input: &str, out: &mut Vec<SpanMatch>) {
    let bytes = input.as_bytes();
    let mut i = 1usize;
    while i + 3 < bytes.len() {
        if bytes[i] != b'@' {
            i += 1;
            continue;
        }
        let mut start = i;
        while start > 0
            && (bytes[start - 1].is_ascii_alphanumeric()
                || matches!(bytes[start - 1], b'.' | b'_' | b'%' | b'+' | b'-'))
        {
            start -= 1;
        }
        let mut end = i + 1;
        while end < bytes.len()
            && (bytes[end].is_ascii_alphanumeric() || matches!(bytes[end], b'.' | b'-'))
        {
            end += 1;
        }
        // Trim trailing punctuation dots.
        while end > i + 1 && bytes[end - 1] == b'.' {
            end -= 1;
        }
        let local = &bytes[start..i];
        let domain = &bytes[i + 1..end];
        if !local.is_empty()
            && local.len() <= 64
            && domain.len() >= 4
            && domain.len() <= 253
            && let Some(dot_pos) = domain.iter().rposition(|&b| b == b'.')
            && dot_pos > 0
            && domain.len() - dot_pos > 2
            && domain[dot_pos + 1..].iter().all(u8::is_ascii_alphabetic)
        {
            out.push(SpanMatch {
                start,
                end,
                kind: SensitiveKind::Email,
            });
            i = end;
            continue;
        }
        i += 1;
    }
}
