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

/// Most rescans of masked text before masking stops waiting for it to settle.
const MAX_PASSES: usize = 8;

/// Masks sensitive credentials, keys, tokens, Luhn-valid payment cards, US SSNs, and optionally
/// emails in `input`.
///
/// Idempotent: applying `mask_sensitive_text` to `MaskReport::redacted_text` yields zero
/// redactions and identical text. Overlapping matches merge into one span of the most
/// sensitive kind among them, so no part of either stays visible. A placeholder can turn its
/// neighbor into a match (a key glued to a masked block), so masked text is scanned again until
/// a scan finds nothing, and what later scans find is mapped back onto `input`. Input that has
/// not settled after `MAX_PASSES` rescans is masked whole, as the most sensitive kind found.
pub fn mask_sensitive_text(input: &str, mask_emails: bool) -> MaskReport {
    mask_within(input, mask_emails, MAX_PASSES)
}

fn mask_within(input: &str, mask_emails: bool, passes: usize) -> MaskReport {
    let find = |text: &str| merged_matches(text, mask_emails);
    let spans = settle(input, find(input), passes, find);
    let redactions = spans
        .iter()
        .map(|m| record(m.kind, m.start, m.end))
        .collect();
    MaskReport {
        redacted_text: render(input, &spans),
        redactions,
    }
}

/// `spans` of `input`, and what `find` finds with them masked, until it finds no more; all of it
/// sorted and disjoint, as `spans` have to be.
fn settle(
    input: &str,
    mut spans: Vec<SpanMatch>,
    passes: usize,
    find: impl Fn(&str) -> Vec<SpanMatch>,
) -> Vec<SpanMatch> {
    for _ in 0..passes {
        // Nothing masked means the text is the input, scanned already.
        let found = if spans.is_empty() {
            Vec::new()
        } else {
            find(&render(input, &spans))
        };
        if found.is_empty() {
            return spans;
        }
        let mut unrender = Unrender::new(&spans);
        let found: Vec<SpanMatch> = found
            .iter()
            .map(|m| SpanMatch {
                start: unrender.map(m.start, false),
                end: unrender.map(m.end, true),
                kind: m.kind,
            })
            .collect();
        spans = merge(&spans, &found);
    }
    // Spans were found on every scan, so there is a most sensitive one.
    let kind = spans
        .iter()
        .map(|m| m.kind)
        .max_by_key(|kind| kind.exposure_classification())
        .unwrap_or(SensitiveKind::PrivateKeyPem);
    alloc::vec![SpanMatch {
        start: 0,
        end: input.len(),
        kind,
    }]
}

fn record(kind: SensitiveKind, start: usize, end: usize) -> RedactionRecord {
    RedactionRecord {
        kind,
        message_index: None,
        byte_offset: start,
        original_len: end - start,
    }
}

/// Every detector's matches in `text` on char boundaries, as sorted, disjoint spans: matches
/// that overlap merge.
fn merged_matches(text: &str, mask_emails: bool) -> Vec<SpanMatch> {
    let mut candidates = Vec::new();
    collect_pem_private_keys(text, &mut candidates);
    collect_bearer_tokens(text, &mut candidates);
    collect_jwts(text, &mut candidates);
    collect_api_keys(text, &mut candidates);
    collect_us_ssns(text, &mut candidates);
    collect_payment_cards(text, LineBreaks::Part, &mut candidates);
    if mask_emails {
        collect_emails(text, &mut candidates);
    }
    candidates.retain(|m| {
        m.start < m.end
            && m.end <= text.len()
            && text.is_char_boundary(m.start)
            && text.is_char_boundary(m.end)
    });
    // Earliest start first, then longest, so a broader match (a PEM block) keeps its kind over
    // the equally sensitive tokens inside it.
    candidates.sort_by(|a, b| a.start.cmp(&b.start).then_with(|| b.end.cmp(&a.end)));
    merge(&candidates, &[])
}

/// `input` with each of the sorted, disjoint `spans` replaced by its placeholder.
fn render(input: &str, spans: &[SpanMatch]) -> String {
    let mut out = String::with_capacity(input.len());
    let mut cursor = 0usize;
    for m in spans {
        out.push_str(&input[cursor..m.start]);
        out.push_str(m.kind.placeholder());
        cursor = m.end;
    }
    out.push_str(&input[cursor..]);
    out
}

/// Maps offsets in the text [`render`] made back onto its input, for offsets that never
/// decrease. Text between placeholders is copied verbatim, so offsets there move together.
struct Unrender<'a> {
    spans: &'a [SpanMatch],
    next: usize,
    rendered: usize,
    original: usize,
}

impl<'a> Unrender<'a> {
    fn new(spans: &'a [SpanMatch]) -> Self {
        Self {
            spans,
            next: 0,
            rendered: 0,
            original: 0,
        }
    }

    /// The input offset of rendered offset `at`. Inside a placeholder it moves out to the span
    /// the placeholder replaced: to its start, or to its end for an `end` bound.
    fn map(&mut self, at: usize, end: bool) -> usize {
        while let Some(m) = self.spans.get(self.next) {
            let from = self.rendered + (m.start - self.original);
            let to = from + m.kind.placeholder().len();
            if at < from || (end && at == from) {
                break;
            }
            if at < to || (end && at == to) {
                return if end { m.end } else { m.start };
            }
            (self.rendered, self.original) = (to, m.end);
            self.next += 1;
        }
        self.original + (at - self.rendered)
    }
}

/// The union of two span lists sorted by start; overlapping spans merge as the more sensitive
/// kind, the earlier one on a tie.
fn merge(a: &[SpanMatch], b: &[SpanMatch]) -> Vec<SpanMatch> {
    let mut sorted = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        let take_a = j == b.len() || (i < a.len() && a[i].start <= b[j].start);
        sorted.push(if take_a { a[i] } else { b[j] });
        if take_a {
            i += 1;
        } else {
            j += 1;
        }
    }
    let mut out: Vec<SpanMatch> = Vec::with_capacity(sorted.len());
    for m in sorted {
        match out.last_mut() {
            Some(last) if m.start < last.end => {
                last.end = last.end.max(m.end);
                if m.kind.exposure_classification() > last.kind.exposure_classification() {
                    last.kind = m.kind;
                }
            }
            _ => out.push(m),
        }
    }
    out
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
/// Only a window of `raw`, wider than `max_bytes`, is scanned, so megabyte-scale invalid inputs
/// never cause unbounded scanning work. If that cuts `raw` short, what is shown ends where nothing
/// that follows could make a secret of it, which may be at once.
pub fn bound_redacted_diagnostic(raw: &str, max_bytes: usize) -> String {
    let scan_cap = max_bytes.saturating_mul(8).max(4_096);
    let (window, was_raw_truncated) = bounded_utf8_prefix(raw, scan_cap);
    // Whatever is masked in the text as it was given, or in that text with its controls as spaces,
    // stays so. Each is masked by itself, as a match of the one may leave less to find in the other.
    let (window, given) = lined(window, &mask_sensitive_text(window, false).redactions);
    let spaced = window.replace('\n', " ");
    let read = |text: &str| merged_matches(text, false);
    let read = settle(&spaced, read(&spaced), MAX_PASSES, read);
    let find = |text: &str| {
        let mut cards = Vec::new();
        collect_payment_cards(text, LineBreaks::MayJoin, &mut cards);
        merge(&merged_matches(&text.replace('\n', " "), false), &cards)
    };
    let first = merge(&merge(&given, &read), &find(&window));
    let mut spans = settle(&window, first, MAX_PASSES, find);
    let mut end = window.len();
    if was_raw_truncated {
        // A PEM block that is closed in the one may be open in the other.
        let open = [open_pem(&window, &given), open_pem(&spaced, &read)];
        let open = open.into_iter().flatten().min();
        let known = known_len(&spaced[..open.unwrap_or(end)]);
        spans.retain(|m| m.start < known);
        // Only a PEM block can hold `known`, and is shown as masked.
        end = spans.last().map_or(known, |m| m.end.max(known));
    }
    let masked = render(&spaced[..end], &spans);
    if masked.len() <= max_bytes && !was_raw_truncated {
        return masked;
    }
    let (prefix, _) = bounded_utf8_prefix(&masked, max_bytes);
    format!("{prefix}...(truncated)")
}

/// `text` with a line feed in place of each control character and CRLF, and where its
/// `redactions`, sorted and disjoint, are in that.
fn lined(text: &str, redactions: &[RedactionRecord]) -> (String, Vec<SpanMatch>) {
    fn push(out: &mut String, text: &str) {
        let mut chars = text.chars().peekable();
        while let Some(c) = chars.next() {
            if c == '\r' {
                let _ = chars.next_if_eq(&'\n');
            }
            out.push(if c.is_control() { '\n' } else { c });
        }
    }
    let mut out = String::with_capacity(text.len());
    let mut spans = Vec::with_capacity(redactions.len());
    let mut cursor = 0;
    for r in redactions {
        push(&mut out, &text[cursor..r.byte_offset]);
        cursor = r.byte_offset + r.original_len;
        let start = out.len();
        push(&mut out, &text[r.byte_offset..cursor]);
        spans.push(SpanMatch {
            start,
            end: out.len(),
            kind: r.kind,
        });
    }
    push(&mut out, &text[cursor..]);
    (out, spans)
}

/// Where in `text` the first PEM block starts that is not in any of `spans`, sorted and disjoint.
///
/// It may yet be masked, however long its label is, as masking shortens that.
fn open_pem(text: &str, spans: &[SpanMatch]) -> Option<usize> {
    let mut spans = spans.iter().peekable();
    let mut begins = text.match_indices(PEM_BEGIN);
    begins.find_map(|(at, begin)| {
        while spans.next_if(|m| m.end < at + begin.len()).is_some() {}
        spans.peek().is_none_or(|m| m.start > at).then_some(at)
    })
}

/// How much of `text`, of which there is more but in which no PEM block is open, is masked alike
/// whatever follows it.
///
/// That much ends with a character that is in no secret and next to none that depends on what is
/// after it. Only a PEM block goes across such characters.
fn known_len(text: &str) -> usize {
    let mut rest = text;
    while let Some(last) = rest.chars().next_back() {
        if last == ' ' {
            let word = rest.trim_end_matches(' ');
            // The groups of a card may go on after it.
            if !word.ends_with(|c: char| c.is_ascii_digit()) {
                return rest.len();
            }
            rest = word;
        } else if last.is_ascii_alphanumeric() || "-_.~+/=".contains(last) {
            rest = &rest[..rest.len() - 1];
        } else {
            return rest.len();
        }
    }
    0
}

const PEM_BEGIN: &str = "-----BEGIN ";
const PEM_PRIVATE_KEY_TAIL: &str = "PRIVATE KEY-----";
const MAX_PEM_LABEL_BYTES: usize = 48;

fn collect_pem_private_keys(input: &str, out: &mut Vec<SpanMatch>) {
    const END_PREFIX: &str = "-----END ";

    let mut offset = 0usize;
    while let Some(rel) = input[offset..].find(PEM_BEGIN) {
        let start = offset + rel;
        let after_begin = start + PEM_BEGIN.len();
        // Bound the header tail search strictly so adversarial inputs with thousands of
        // incomplete `-----BEGIN ` prefixes stay O(n).
        let mut header_window_end = after_begin
            .saturating_add(MAX_PEM_LABEL_BYTES + PEM_PRIVATE_KEY_TAIL.len())
            .min(input.len());
        while header_window_end > after_begin && !input.is_char_boundary(header_window_end) {
            header_window_end -= 1;
        }
        let Some(header_end_rel) = input[after_begin..header_window_end].find(PEM_PRIVATE_KEY_TAIL)
        else {
            offset = after_begin;
            continue;
        };
        let label = &input[after_begin..after_begin + header_end_rel];
        if label.len() > MAX_PEM_LABEL_BYTES || label.contains('\n') || label.contains('\r') {
            offset = after_begin;
            continue;
        }
        let body_start = after_begin + header_end_rel + PEM_PRIVATE_KEY_TAIL.len();
        let end_marker = format!("{END_PREFIX}{label}{PEM_PRIVATE_KEY_TAIL}");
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
    pos >= bytes.len() || !(bytes[pos].is_ascii_alphanumeric() || matches!(bytes[pos], b'-' | b'_'))
}

fn is_api_key_boundary_before(bytes: &[u8], pos: usize) -> bool {
    pos == 0
        || is_api_key_boundary(bytes, pos - 1)
        // A `-` or `_` with nothing before it joins the key to nothing, as in a diff or a list.
        || (!bytes[pos - 1].is_ascii_alphanumeric()
            && (pos == 1 || bytes[pos - 2].is_ascii_whitespace()))
}

fn is_api_key_boundary_after(bytes: &[u8], pos: usize) -> bool {
    pos >= bytes.len() || is_api_key_boundary(bytes, pos)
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
                && (is_token_byte(bytes[tok_end])
                    || matches!(bytes[tok_end], b'~' | b'+' | b'/' | b'='))
            {
                tok_end += 1;
            }
            if tok_end.saturating_sub(tok_start) >= 16 {
                out.push(SpanMatch {
                    start: tok_start,
                    end: tok_end,
                    kind: SensitiveKind::BearerToken,
                });
                // The token may itself end in `bearer` and precede another token.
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
                        if p3 - s3 >= 10 {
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
        (b"sk_live_", 20),
        (b"sk_test_", 20),
        (b"rk_live_", 20),
        (b"rk_test_", 20),
        (b"sk-", 24),
        (b"github_pat_", 28),
        (b"ghp_", 24),
        (b"gho_", 24),
        (b"ghu_", 24),
        (b"ghs_", 24),
        (b"ghr_", 24),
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

/// Most digits a card has.
const MAX_CARD_DIGITS: usize = 19;

/// What a line feed between two groups of digits says.
#[derive(Clone, Copy, PartialEq)]
enum LineBreaks {
    /// They are not of one card.
    Part,
    /// Nothing: a run of groups may go on over it, end before it or start after it.
    MayJoin,
}

/// Cards are runs of digit groups joined by single spaces or hyphens; a group too long for a card
/// ends the runs beside it. A whole run of 13 to 19 digits
/// may be a card however it is grouped; inside a longer run, a card is a stretch of its groups
/// laid out as cards are printed (one group, groups of four, or 4-6-4 and 4-6-5). So a printed
/// card is found beside an SSN, an expiry year, or another card, while a chain of other numbers
/// (SSNs one after another) is not read as one; an oddly grouped card inside a longer run is not
/// found.
fn collect_payment_cards(input: &str, breaks: LineBreaks, out: &mut Vec<SpanMatch>) {
    let bytes = input.as_bytes();
    // End of the group before, and whether it is part of a run: digits glued to a word or a point
    // before them (`v2 4111...`) are not, so the run starts after them.
    let mut before: Option<(usize, bool)> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        if !bytes[i].is_ascii_digit() {
            i += 1;
            continue;
        }
        let may_start =
            i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || is_decimal_point(bytes, i - 1));
        let joined =
            before.is_some_and(|(end, in_run)| in_run && end + 1 == i && bytes[end] != b'\n');
        if may_start && let Some(end) = longest_card_from(bytes, i, !joined, breaks) {
            out.push(SpanMatch {
                start: i,
                end,
                kind: SensitiveKind::PaymentCard,
            });
        }
        // Every group may start a card, inside another one too: overlapping matches merge.
        let start = i;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
        let joins = i - start <= MAX_CARD_DIGITS && joins_next_group(bytes, i, breaks);
        let after_point = start > 0 && bytes[start - 1] == b'.';
        before = joins.then_some((i, may_start && !after_point));
    }
}

/// Whether the digit group ending at `end` is joined to one after it that is short enough for a
/// card.
fn joins_next_group(bytes: &[u8], end: usize, breaks: LineBreaks) -> bool {
    let next = match bytes.get(end..) {
        Some([b' ' | b'-', next @ ..]) => next,
        Some([b'\n', next @ ..]) if breaks == LineBreaks::MayJoin => next,
        _ => return false,
    };
    let digits = next
        .iter()
        .take(MAX_CARD_DIGITS + 1)
        .take_while(|b| b.is_ascii_digit())
        .count();
    (1..=MAX_CARD_DIGITS).contains(&digits)
}

/// The end of the longest card starting at `start` (the first group of its run if
/// `starts_run`): 13 to 19 digits ending a group, issued by a card network, Luhn-valid, not
/// running on into a word or a decimal, and either a whole run or laid out as a card.
fn longest_card_from(
    bytes: &[u8],
    start: usize,
    starts_run: bool,
    breaks: LineBreaks,
) -> Option<usize> {
    let mut digits = [0u8; MAX_CARD_DIGITS];
    let mut count = 0usize;
    // Group lengths so far, while they still could be a card's layout.
    let mut groups = [0usize; MAX_CARD_DIGITS];
    let mut group_count = 0usize;
    let mut longest = None;
    let mut j = start;
    while count < digits.len() {
        let Some(&b) = bytes.get(j) else { break };
        if !b.is_ascii_digit() {
            break;
        }
        digits[count] = b - b'0';
        count += 1;
        groups[group_count] += 1;
        j += 1;
        let next = bytes.get(j).copied();
        if next.is_some_and(|b| b.is_ascii_digit()) {
            continue;
        }
        group_count += 1;
        let joins = joins_next_group(bytes, j, breaks);
        let whole_run = starts_run && (!joins || next == Some(b'\n'));
        let ends_cleanly =
            next.is_none_or(|b| !b.is_ascii_alphanumeric()) && !is_decimal_point(bytes, j);
        if (13..=MAX_CARD_DIGITS).contains(&count)
            && ends_cleanly
            && (whole_run || card_layout(&groups[..group_count]))
            && issued_by_a_network(&digits[..count])
            && passes_luhn(&digits[..count])
        {
            longest = Some(j);
        }
        if !joins {
            break;
        }
        // One separator joins the next group.
        j += 1;
    }
    longest
}

/// Whether a card network issues numbers that start like this: 3 to 6, or Mastercard's 16-digit
/// 2221 to 2720.
fn issued_by_a_network(digits: &[u8]) -> bool {
    match *digits {
        [3..=6, ..] => true,
        [2, a, b, c, ..] if digits.len() == 16 => {
            (221..=720).contains(&(u16::from(a) * 100 + u16::from(b) * 10 + u16::from(c)))
        }
        _ => false,
    }
}

/// Whether the byte at `at` is a point between two digits. Any other point is punctuation, so a
/// card may end a sentence.
fn is_decimal_point(bytes: &[u8], at: usize) -> bool {
    let digit = |i: usize| bytes.get(i).is_some_and(u8::is_ascii_digit);
    bytes.get(at) == Some(&b'.') && at > 0 && digit(at - 1) && digit(at + 1)
}

/// Whether digit groups are laid out as cards are printed: one group, groups of four with a
/// shorter last one, or 4-6-4 and 4-6-5.
fn card_layout(groups: &[usize]) -> bool {
    match groups {
        [_] | [4, 6, 4] | [4, 6, 5] => true,
        [fours @ .., last] => fours.iter().all(|&g| g == 4) && (1..=4).contains(last),
        [] => false,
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

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    /// Secrets longer than what shows before they are found, and what each starts with.
    const SECRETS: [(&str, &str); 10] = [
        // With what starts a JWT inside of it.
        ("sk-ant-", "Zz9Zz9eyJZz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9"),
        ("github_pat_", "Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9"),
        ("AIza", "Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9"),
        ("Bearer ", "Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9"),
        ("Bearer ", "Zz9~Zz9+Zz9/Zz9=Zz9-Zz9_Zz9.Zz9~Zz9+Zz9"),
        ("4111 ", "1111 1111 1111"),
        ("6 ", "2 0 5 5 0 0 0 0 0 0 0 0 0 0 0 0 0 4"),
        // With a secret of another kind inside of it.
        ("sk-", "Zz9_123-45-6789Zz9Zz9Zz9Zz9"),
        ("123-", "45-6789"),
        (
            "eyJ",
            "hbGciOiJIUzI1NiJ9.eyJzdWIiOiIxMjM0NTY3ODkwIiwibmFtZSI6IkpvaG4gRG9lIiwiaWF0IjoxNTE2\
             MjM5MDIyfQ.SflKxwRJSMeKKF2QT4fwpMeJf36POk6yJV_adQssw5c",
        ),
    ];

    /// A private key of `len` bytes, all of them masked.
    fn pem(len: usize) -> String {
        let (begin, end) = ("-----BEGIN PRIVATE KEY-----", "-----END PRIVATE KEY-----");
        format!("{begin}{}{end}", "A".repeat(len - begin.len() - end.len()))
    }

    #[test]
    fn a_secret_cut_short_by_the_scan_is_not_shown() {
        for (start, rest) in SECRETS {
            for shown in 0..=start.len() + rest.len() {
                // Masked, the long key leaves room for whatever follows it.
                let raw = format!("{} {start}{rest} and more", pem(4_096 - 1 - shown));
                let out = bound_redacted_diagnostic(&raw, 256);
                assert!(out.starts_with("[REDACTED:PRIVATE_KEY]"), "{out}");
                assert!(out.ends_with("...(truncated)"), "{out}");
                // What is left of it says no more than what kind of secret it is.
                let left = out.replace("[REDACTED:PRIVATE_KEY]", "");
                assert!(!left.contains(&rest[..3]), "{shown} bytes scanned: {out}");
            }
        }
    }

    #[test]
    fn text_without_spaces_is_still_shown_as_far_as_it_is_known() {
        let raw = "{\"error\":\"not found\"},".repeat(1_000);
        let out = bound_redacted_diagnostic(&raw, 64);
        assert_eq!(out, format!("{}...(truncated)", &raw[..64]));
        assert_eq!(bound_redacted_diagnostic(&raw[..64], 64), &raw[..64]);

        let after = " and more".repeat(1_000);
        let masked = format!("[REDACTED:US_SSN]{after}");
        let out = bound_redacted_diagnostic(&format!("123-45-6789{after}"), 64);
        assert_eq!(out, format!("{}...(truncated)", &masked[..64]));
    }

    #[test]
    fn a_key_glued_to_a_block_that_only_spaces_make_one_is_masked() {
        let (begin, end) = (
            "-----BEGIN RSA\nPRIVATE KEY-----",
            "-----END RSA\nPRIVATE KEY-----",
        );
        let raw = format!("{begin}AAAA{end}{}", SECRETS[0].0.to_owned() + SECRETS[0].1);
        let out = bound_redacted_diagnostic(&raw, 256);
        assert_eq!(out, "[REDACTED:PRIVATE_KEY][REDACTED:API_KEY]");
    }

    #[test]
    fn a_jwt_too_long_to_scan_is_not_shown() {
        let long = "Zz9".repeat(3_000);
        let raw = format!("denied: eyJ{long}.eyJ{long}.{long}");
        assert_eq!(
            bound_redacted_diagnostic(&raw, 256),
            "denied: ...(truncated)"
        );
    }

    #[test]
    fn a_card_is_masked_whatever_controls_part_it() {
        for part in ["\t", "\n", "\r", "\r\n", "\0", "\u{1b}", "\u{85}"] {
            let raw = ["card 4111", "1111", "1111", "1111"].join(part);
            assert_eq!(
                bound_redacted_diagnostic(&raw, 256),
                "card [REDACTED:PAYMENT_CARD]"
            );
        }
    }

    #[test]
    fn a_card_is_masked_whatever_control_comes_after_it() {
        for part in ["\t", "\n", "\r\n", "\u{85}"] {
            for within in [" ", "-", "\t", "\r\n"] {
                let raw = format!("é 7{part}41111111{within}11111111{part}2027");
                let out = bound_redacted_diagnostic(&raw, 256);
                assert_eq!(out, "é 7 [REDACTED:PAYMENT_CARD] 2027");
            }
        }
    }

    #[test]
    fn a_long_jwt_with_a_secret_inside_of_it_is_not_shown() {
        let long = "Zz9".repeat(1_000);
        let raw = format!("denied: eyJ{long}-123-45-6789-{long}.eyJ{long}.{long}");
        assert_eq!(
            bound_redacted_diagnostic(&raw, 256),
            "denied: ...(truncated)"
        );
        let raw = format!("denied: eyJ{long}.eyJ{long}.{long} and more");
        let out = bound_redacted_diagnostic(&raw, 2_048);
        assert_eq!(out, "denied: [REDACTED:JWT] and more");
    }

    #[test]
    fn a_key_that_only_masking_what_follows_it_shows_is_not_shown() {
        let long = format!("sk-{}", "A".repeat(80));
        for label in ["", &"A".repeat(47), &long] {
            for part in [" ", "\t", "\n"] {
                let header = format!("-----BEGIN{part}{label} PRIVATE KEY-----");
                let glued = format!("AKIAIOSFODNN7EXAMPLE{header}AAAA");
                for shown in 0..=glued.len() {
                    let raw = format!("{} {glued} and more", pem(4_096 - 1 - shown));
                    let out = bound_redacted_diagnostic(&raw, 256);
                    assert!(!out.contains("AKIA"), "{shown} bytes scanned: {out}");
                }
            }
        }
    }

    #[test]
    fn what_is_masked_however_the_text_is_read_is_masked() {
        for (raw, left) in [
            (
                "Bearer\n123-45-6789.4111 1111 1111 1111 and more",
                "Bearerandmore",
            ),
            // Nor does it matter how much shorter the text before it has become.
            (
                "\r\n\r\n\r\n\r\n\r\n\r\n\r\n\r\nBearer\n123-45-6789.4111 1111 1111 1111 and more",
                "Bearerandmore",
            ),
            // Its first 17 digits could be a card too.
            ("400-10-0006 41111111\t11111111 and more", "andmore"),
        ] {
            assert_eq!(shown(&bound_redacted_diagnostic(raw, 256)), left, "{raw}");
        }
    }

    #[test]
    fn a_private_key_that_only_the_text_as_given_starts_is_not_shown() {
        let head = " -----BEGIN\tPRIVATE KEY-----A-----BEGIN -----END PRIVATE\tKEY----- HIDDEN ";
        // Whether or not another one starts after it.
        for head in [head.to_owned(), format!("{head}-----BEGIN ")] {
            let raw = format!("{}{head}PRIVATE KEY-----body", pem(4_096 - head.len()));
            let out = bound_redacted_diagnostic(&raw, 512);
            assert!(!out.contains("HIDDEN"), "{out}");
        }
    }

    #[test]
    fn a_private_key_that_starts_at_the_end_of_a_token_is_not_shown() {
        let head = format!(" sk-{}-----BEGIN HIDDEN ", "Zz9".repeat(10));
        let raw = format!("{}{head}PRIVATE KEY-----body", pem(4_096 - head.len()));
        let out = bound_redacted_diagnostic(&raw, 512);
        assert!(!out.contains("HIDDEN"), "{out}");
    }

    #[test]
    fn closed_private_keys_do_not_hide_the_text_after_them() {
        let shown = "[REDACTED:PRIVATE_KEY] shown ".repeat(1_000);
        for key in [pem(80), pem(80).replace("BEGIN ", "BEGIN\t")] {
            let raw = format!("{key} shown ").repeat(1_000);
            let out = bound_redacted_diagnostic(&raw, 8_192);
            assert_eq!(out, format!("{}...(truncated)", &shown[..8_192]));
        }
    }

    /// What `text` shows, without spaces and what stands for something masked.
    fn shown(text: &str) -> String {
        let mut out = String::new();
        let mut rest = text;
        while let Some((before, after)) = rest.split_once("[REDACTED:") {
            out.push_str(before);
            rest = after.split_once(']').map_or("", |(_, rest)| rest);
        }
        out.push_str(rest);
        out.retain(|c| c != ' ' && !c.is_control());
        out
    }

    /// What the detectors look for, or a part of it, or what may come between.
    fn pieces() -> impl Strategy<Value = String> {
        const PIECES: &[&[&str]] = &[
            &["\t", "\n", "\r\n", "\0", "\u{85}", " ", " ", " "],
            &["-", ".", "_", "~", "[", ",", "é", ": "],
            &[
                "4111",
                "1111",
                "41111111",
                "11111111",
                "2027",
                "7",
                "123-45-6789",
                "400-10-0006 ",
                "41111111\t11111111",
            ],
            &[
                "4111 1111 1111 1111",
                "4111\t1111\n1111 1111",
                "1111 1111 1111",
            ],
            &[
                "Bearer",
                "Bearer ",
                "eyJ",
                "sk-ant-",
                "AIza",
                "Zz9Zz9Zz9Zz9",
                "a label",
            ],
            &[
                "AKIAIOSFODNN7EXAMPLE",
                "sk-Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9Zz9",
            ],
            &[
                "-----BEGIN ",
                "-----BEGIN\t",
                "PRIVATE KEY-----",
                "-----END ",
            ],
            &[
                "PRIVATE\tKEY-----",
                "-----BEGIN\tPRIVATE KEY-----",
                "-----END PRIVATE\tKEY-----",
            ],
            &["-----BEGIN PRIVATE KEY-----", "-----END PRIVATE KEY-----"],
        ];
        let piece = prop::sample::select(PIECES).prop_flat_map(prop::sample::select);
        proptest::collection::vec(piece, 0..24).prop_map(|pieces| pieces.concat())
    }

    proptest! {
        #[test]
        fn a_diagnostic_holds_nothing_that_would_be_masked(raw in pieces()) {
            let out = bound_redacted_diagnostic(&raw, 4_096);
            prop_assert!(!out.contains(char::is_control));
            prop_assert!(mask_sensitive_text(&out, false).redactions.is_empty(), "{out}");

            // Nor anything that is masked in the text as it was given, or with spaces for controls.
            let spaced = raw.replace("\r\n", " ").replace(char::is_control, " ");
            for read in [&raw, &spaced] {
                let read = shown(&mask_sensitive_text(read, false).redacted_text);
                let mut read = read.chars();
                prop_assert!(shown(&out).chars().all(|c| read.any(|r| r == c)), "{out}");
            }
        }

        #[test]
        fn a_cut_diagnostic_shows_nothing_that_the_whole_does_not(
            raw in pieces(),
            scanned in 0usize..400,
        ) {
            let raw = format!("{} {raw}{}", pem(4_095 - scanned), " and more".repeat(60));
            let whole = bound_redacted_diagnostic(&raw, 8_192);
            let cut = bound_redacted_diagnostic(&raw, 512);
            let cut = cut.strip_suffix("...(truncated)").expect("cut");
            prop_assert!(whole.starts_with(cut), "{cut}\n{whole}");
        }
    }

    fn span(start: usize, end: usize, kind: SensitiveKind) -> SpanMatch {
        SpanMatch { start, end, kind }
    }

    #[test]
    fn rendered_offsets_map_back_to_the_input() {
        // "ab123-45-6789cd": the SSN at 2..13 renders as its 17-byte placeholder at 2..19.
        let spans = [span(2, 13, SensitiveKind::UsSsn)];
        let mut unrender = Unrender::new(&spans);
        assert_eq!(unrender.map(0, false), 0);
        assert_eq!(
            unrender.map(2, true),
            2,
            "an end at a placeholder's start is before it"
        );
        assert_eq!(unrender.map(2, false), 2);
        assert_eq!(
            unrender.map(5, false),
            2,
            "a start inside moves out to the span's start"
        );
        assert_eq!(
            unrender.map(5, true),
            13,
            "an end inside moves out to the span's end"
        );
        assert_eq!(unrender.map(19, false), 13);
        assert_eq!(unrender.map(21, true), 15);
    }

    #[test]
    fn overlapping_spans_merge_as_the_more_sensitive_kind() {
        let merged = merge(
            &[
                span(0, 4, SensitiveKind::Email),
                span(10, 12, SensitiveKind::UsSsn),
            ],
            &[
                span(2, 6, SensitiveKind::ApiKey),
                span(12, 14, SensitiveKind::Email),
            ],
        );
        let shape: Vec<(usize, usize, SensitiveKind)> =
            merged.iter().map(|m| (m.start, m.end, m.kind)).collect();
        assert_eq!(
            shape,
            [
                (0, 6, SensitiveKind::ApiKey),
                (10, 12, SensitiveKind::UsSsn),
                (12, 14, SensitiveKind::Email),
            ]
        );
    }

    const JWT: &str =
        "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxMjM0NTY3ODkwIn0.dBjftJeZ4CVPmB92K27uhbUJU1p1r";

    #[test]
    fn a_jwt_before_a_full_stop_is_masked() {
        for (text, shown) in [
            ("The token is {}.", "The token is [REDACTED:JWT]."),
            ("Use {}. Rotate it.", "Use [REDACTED:JWT]. Rotate it."),
            ("Use {}...", "Use [REDACTED:JWT]..."),
            ("Use {}.Then rotate", "Use [REDACTED:JWT].Then rotate"),
        ] {
            let masked = mask_sensitive_text(&text.replace("{}", JWT), false);
            assert_eq!(masked.redacted_text, shown);
        }
    }

    #[test]
    fn stripe_and_github_refresh_keys_are_masked() {
        for prefix in ["sk_live_", "sk_test_", "rk_live_", "rk_test_", "ghr_"] {
            let text = format!("KEY={prefix}51Habcdefghijklmnopqrstuv");
            let masked = mask_sensitive_text(&text, false);
            assert_eq!(masked.redacted_text, "KEY=[REDACTED:API_KEY]", "{prefix}");
        }
        for text in ["sk_live_", "sk_test_mode_on", "ghr_short"] {
            assert!(
                mask_sensitive_text(text, false).redactions.is_empty(),
                "{text}"
            );
        }
    }

    #[test]
    fn a_bearer_token_with_a_tilde_is_masked_whole() {
        for (text, shown) in [
            (
                "Bearer abc~defghijklmnopqrstuvwxyz",
                "Bearer [REDACTED:BEARER_TOKEN]",
            ),
            (
                "Bearer abcdefghijklmnop~qrstuvwxyz, ok",
                "Bearer [REDACTED:BEARER_TOKEN], ok",
            ),
            // A token that ends in the word still introduces the next one.
            (
                "Bearer abcdefghijklmnop~bearer qrstuvwxyzabcdef",
                "Bearer [REDACTED:BEARER_TOKEN] [REDACTED:BEARER_TOKEN]",
            ),
        ] {
            assert_eq!(mask_sensitive_text(text, false).redacted_text, shown);
        }
    }

    #[test]
    fn a_key_prefix_inside_a_name_is_not_a_key() {
        // A `-` or `_` that follows no name does not make one.
        for before in ["-", "_", "header\n-", "a -", "a\t_"] {
            assert_eq!(
                mask_sensitive_text(&format!("{before}sk_live_51Habcdefghijkl"), false)
                    .redacted_text,
                format!("{before}[REDACTED:API_KEY]")
            );
        }
        for text in [
            "a-sk_live_51Habcdefghijkl",
            "a\nb_sk_live_51Habcdefghijkl",
            "ask_live_support_agent",
            "task_live_support_agent",
            "ask-anything-about-your-data",
        ] {
            assert!(
                mask_sensitive_text(text, false).redactions.is_empty(),
                "{text}"
            );
        }
    }

    #[test]
    fn input_that_does_not_settle_is_masked_whole() {
        let input = "-----BEGIN RSA PRIVATE KEY----- MIIBOgIBAAJBAK -----END RSA PRIVATE KEY-----\
                     AKIAIOSFODNN7EXAMPLE";
        let report = mask_within(input, false, 1);
        assert_eq!(report.redactions.len(), 1);
        let whole = &report.redactions[0];
        assert_eq!((whole.byte_offset, whole.original_len), (0, input.len()));
        assert_eq!(report.redacted_text, whole.kind.placeholder());
        assert!(
            mask_sensitive_text(&report.redacted_text, false)
                .redactions
                .is_empty()
        );
    }
}
