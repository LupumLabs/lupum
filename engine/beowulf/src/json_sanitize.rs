//! Deterministic, `#![no_std]` RFC 8259 structural JSON validator and sensitive-data
//! sanitizer for tool-call arguments.
//!
//! Invariants:
//! - Rejects malformed JSON or nesting deeper than [`MAX_JSON_NESTING_DEPTH`].
//! - Unescapes JSON string literals (including `\uXXXX` surrogate pairs) before invoking
//!   masking and optional content inspection, preventing Unicode escape smuggling.
//! - Always emits syntactically valid RFC 8259 JSON, including when masking bare numeric
//!   tokens (such as unquoted Luhn-valid payment card numbers, which are re-emitted as
//!   valid JSON strings).

use alloc::{collections::BTreeSet, string::String, vec::Vec};
use core::fmt::Write as _;

use wolves::RedactionRecord;

use crate::mask::mask_sensitive_text;

/// Maximum permitted JSON container nesting depth.
pub const MAX_JSON_NESTING_DEPTH: usize = 64;

/// Output of structurally validating and sanitizing a JSON argument payload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SanitizedJson {
    pub(crate) json: String,
    pub(crate) redactions: Vec<RedactionRecord>,
}

/// Validates RFC 8259 JSON syntax, passes every decoded string value to `on_decoded_string`,
/// and (when `mask_sensitive` is `true`) masks sensitive spans inside string and number tokens
/// while preserving valid JSON syntax.
pub(crate) fn sanitize_json_arguments(
    input: &str,
    mask_sensitive: bool,
    mask_emails: bool,
    mut on_decoded_string: impl FnMut(&str),
) -> Result<SanitizedJson, ()> {
    let mut parser = JsonSanitizer {
        src: input,
        bytes: input.as_bytes(),
        pos: 0,
        depth: 0,
        mask_sensitive,
        mask_emails,
        out: String::with_capacity(input.len()),
        redactions: Vec::new(),
        on_decoded_string: &mut on_decoded_string,
    };
    parser.skip_ws();
    parser.parse_value()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(());
    }
    Ok(SanitizedJson {
        json: parser.out,
        redactions: parser.redactions,
    })
}

struct JsonSanitizer<'a, F: FnMut(&str)> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
    mask_sensitive: bool,
    mask_emails: bool,
    out: String,
    redactions: Vec<RedactionRecord>,
    on_decoded_string: &'a mut F,
}

impl<F: FnMut(&str)> JsonSanitizer<'_, F> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<(), ()> {
        match self.peek().ok_or(())? {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => {
                let _ = self.parse_string(false)?;
                Ok(())
            }
            b't' => self.parse_literal(b"true"),
            b'f' => self.parse_literal(b"false"),
            b'n' => self.parse_literal(b"null"),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => Err(()),
        }
    }

    fn parse_object(&mut self) -> Result<(), ()> {
        if self.depth >= MAX_JSON_NESTING_DEPTH {
            return Err(());
        }
        self.depth += 1;
        self.pos += 1; // '{'
        self.out.push('{');
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.out.push('}');
            self.depth -= 1;
            return Ok(());
        }
        let mut seen_keys = BTreeSet::new();
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(());
            }
            let sanitized_key = self.parse_string(true)?;
            if !seen_keys.insert(sanitized_key) {
                // Reject duplicate keys, including distinct keys whose masking collides.
                return Err(());
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(());
            }
            self.pos += 1;
            self.out.push(':');
            self.skip_ws();
            self.parse_value()?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    self.out.push(',');
                }
                Some(b'}') => {
                    self.pos += 1;
                    self.out.push('}');
                    self.depth -= 1;
                    return Ok(());
                }
                _ => return Err(()),
            }
        }
    }

    fn parse_array(&mut self) -> Result<(), ()> {
        if self.depth >= MAX_JSON_NESTING_DEPTH {
            return Err(());
        }
        self.depth += 1;
        self.pos += 1; // '['
        self.out.push('[');
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.out.push(']');
            self.depth -= 1;
            return Ok(());
        }
        loop {
            self.skip_ws();
            self.parse_value()?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    self.out.push(',');
                }
                Some(b']') => {
                    self.pos += 1;
                    self.out.push(']');
                    self.depth -= 1;
                    return Ok(());
                }
                _ => return Err(()),
            }
        }
    }

    fn parse_literal(&mut self, lit: &[u8]) -> Result<(), ()> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.out.push_str(&self.src[self.pos..self.pos + lit.len()]);
            self.pos += lit.len();
            Ok(())
        } else {
            Err(())
        }
    }

    fn parse_number(&mut self) -> Result<(), ()> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek().ok_or(())? {
            b'0' => {
                self.pos += 1;
            }
            b'1'..=b'9' => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(()),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(());
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(());
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let raw_num = &self.src[start..self.pos];
        if self.mask_sensitive {
            let mask = mask_sensitive_text(raw_num, false);
            if !mask.redactions.is_empty() {
                for mut rec in mask.redactions {
                    rec.byte_offset = start.saturating_add(rec.byte_offset);
                    self.redactions.push(rec);
                }
                // Re-emit as a valid JSON string literal so output remains valid RFC 8259 JSON.
                write_json_escaped_string(&mask.redacted_text, &mut self.out);
                return Ok(());
            }
        }
        self.out.push_str(raw_num);
        Ok(())
    }

    fn parse_string(&mut self, return_sanitized_value: bool) -> Result<String, ()> {
        let token_start = self.pos;
        if self.peek() != Some(b'"') {
            return Err(());
        }
        self.pos += 1; // opening '"'
        let content_start = self.pos;
        let mut decoded = String::new();
        // Sparse list of escape spans only (O(escapes) memory, populated only when masking
        // is enabled) so near-limit strings with sparse escapes use O(1) bookkeeping memory.
        let mut escapes: Vec<EscapeSpan> = Vec::new();
        let mut has_escape = false;

        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'"' => {
                    let raw_inner = &self.src[content_start..self.pos];
                    self.pos += 1; // closing '"'
                    let text: &str = if has_escape { &decoded } else { raw_inner };
                    (self.on_decoded_string)(text);
                    if self.mask_sensitive {
                        let mask = mask_sensitive_text(text, self.mask_emails);
                        if !mask.redactions.is_empty() {
                            if has_escape {
                                translate_ordered_redactions(
                                    &escapes,
                                    content_start,
                                    mask.redactions,
                                    &mut self.redactions,
                                );
                            } else {
                                for mut rec in mask.redactions {
                                    rec.byte_offset = content_start.saturating_add(rec.byte_offset);
                                    self.redactions.push(rec);
                                }
                            }
                            write_json_escaped_string(&mask.redacted_text, &mut self.out);
                            return Ok(if return_sanitized_value {
                                mask.redacted_text
                            } else {
                                String::new()
                            });
                        }
                    }
                    self.out.push_str(&self.src[token_start..self.pos]);
                    return Ok(if return_sanitized_value {
                        String::from(text)
                    } else {
                        String::new()
                    });
                }
                b'\\' => {
                    if !has_escape {
                        decoded.push_str(&self.src[content_start..self.pos]);
                        has_escape = true;
                    }
                    let esc_raw_start = self.pos;
                    self.pos += 1;
                    let esc = self.peek().ok_or(())?;
                    self.pos += 1;
                    let ch = match esc {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{0008}',
                        b'f' => '\u{000C}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let code = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                // High surrogate must be followed by `\uXXXX` low surrogate.
                                if self.pos + 2 > self.bytes.len()
                                    || self.bytes[self.pos] != b'\\'
                                    || self.bytes[self.pos + 1] != b'u'
                                {
                                    return Err(());
                                }
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(());
                                }
                                let scalar = 0x10000
                                    + ((u32::from(code - 0xD800) << 10) | u32::from(low - 0xDC00));
                                char::from_u32(scalar).ok_or(())?
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(());
                            } else {
                                char::from_u32(u32::from(code)).ok_or(())?
                            }
                        }
                        _ => return Err(()),
                    };
                    let dec_start = decoded.len();
                    decoded.push(ch);
                    if self.mask_sensitive {
                        escapes.push(EscapeSpan {
                            dec_start,
                            dec_end: decoded.len(),
                            raw_start: esc_raw_start,
                            raw_end: self.pos,
                        });
                    }
                }
                0x00..=0x1F => return Err(()), // Unescaped control characters forbidden by RFC 8259.
                _ => {
                    let ch = self.src[self.pos..].chars().next().ok_or(())?;
                    let ch_len = ch.len_utf8();
                    self.pos += ch_len;
                    if has_escape {
                        decoded.push(ch);
                    }
                }
            }
        }
        Err(())
    }

    fn parse_hex4(&mut self) -> Result<u16, ()> {
        if self.pos + 4 > self.bytes.len() {
            return Err(());
        }
        let mut val = 0u16;
        for &b in &self.bytes[self.pos..self.pos + 4] {
            let nibble = match b {
                b'0'..=b'9' => b - b'0',
                b'a'..=b'f' => b - b'a' + 10,
                b'A'..=b'F' => b - b'A' + 10,
                _ => return Err(()),
            };
            val = (val << 4) | u16::from(nibble);
        }
        self.pos += 4;
        Ok(val)
    }
}

#[derive(Clone, Copy, Debug)]
struct EscapeSpan {
    dec_start: usize,
    dec_end: usize,
    raw_start: usize,
    raw_end: usize,
}

/// Translates monotonically ordered non-overlapping redaction spans from decoded string
/// coordinates back to exact raw JSON byte offsets in a single O(escapes + redactions) pass.
fn translate_ordered_redactions(
    escapes: &[EscapeSpan],
    content_start: usize,
    redactions: Vec<RedactionRecord>,
    out: &mut Vec<RedactionRecord>,
) {
    let mut esc_idx = 0usize;
    let mut dec_base = 0usize;
    let mut raw_base = content_start;

    for mut rec in redactions {
        let dec_start = rec.byte_offset;
        let dec_end = dec_start.saturating_add(rec.original_len);

        while let Some(&e) = escapes.get(esc_idx) {
            if e.dec_end <= dec_start {
                dec_base = e.dec_end;
                raw_base = e.raw_end;
                esc_idx += 1;
            } else {
                break;
            }
        }
        let raw_start = match escapes.get(esc_idx) {
            Some(&e) if dec_start >= e.dec_start => e.raw_start,
            _ => raw_base.saturating_add(dec_start.saturating_sub(dec_base)),
        };

        while let Some(&e) = escapes.get(esc_idx) {
            if e.dec_end <= dec_end {
                dec_base = e.dec_end;
                raw_base = e.raw_end;
                esc_idx += 1;
            } else {
                break;
            }
        }
        let raw_end = match escapes.get(esc_idx) {
            Some(&e) if dec_end > e.dec_start => e.raw_end,
            _ => raw_base.saturating_add(dec_end.saturating_sub(dec_base)),
        };

        rec.byte_offset = raw_start;
        rec.original_len = raw_end.saturating_sub(raw_start);
        out.push(rec);
    }
}

fn write_json_escaped_string(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
