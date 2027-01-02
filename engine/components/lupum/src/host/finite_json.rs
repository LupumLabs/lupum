//! Single-pass `#![no_std]` bounded JSON serializer rejecting non-finite floats,
//! capping emitted bytes via fallible reservations, and bounding container depth.

use alloc::{string::String, vec::Vec};
use core::fmt::{self, Write as _};
use serde::{
    Serialize, Serializer,
    ser::{
        self, SerializeMap, SerializeSeq, SerializeStruct, SerializeStructVariant, SerializeTuple,
        SerializeTupleStruct, SerializeTupleVariant,
    },
};

pub(super) const MAX_JSON_DEPTH: u8 = 64;
const MAX_WRAPPER_DEPTH: u8 = 64;
// Matches serde_json's internal protocol struct names for Number and RawValue.
const RAW_NUMBER: &str = "$serde_json::private::Number";
const RAW_VALUE: &str = "$serde_json::private::RawValue";
type Res<T = ()> = Result<T, FiniteJsonError>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FiniteJsonError {
    Size,
    Storage,
    Output,
}

impl fmt::Display for FiniteJsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Size => "json output exceeds byte limit",
            Self::Storage => "json buffer reservation failed",
            Self::Output => "json serialization failed",
        })
    }
}

impl core::error::Error for FiniteJsonError {}

impl ser::Error for FiniteJsonError {
    fn custom<T: fmt::Display>(_: T) -> Self {
        Self::Output
    }
}

pub(super) fn to_finite_json(value: &(impl Serialize + ?Sized), max_bytes: usize) -> Res<String> {
    serialize_with_protocols(value, max_bytes, None, None)
}

fn serialize_with_protocols(
    value: &(impl Serialize + ?Sized),
    max_bytes: usize,
    raw_number: Option<bool>,
    raw_value: Option<bool>,
) -> Res<String> {
    let mut buf = BoundedBuf::new(max_bytes, raw_number, raw_value);
    let res = value.serialize(&mut buf);
    buf.check_fault()?;
    res?;
    String::from_utf8(buf.out).map_err(|_| FiniteJsonError::Output)
}

fn serde_json_raw_enabled(name: &'static str) -> bool {
    match (
        serde_json::value::Serializer.serialize_struct(name, 0),
        serde_json::value::Serializer.serialize_struct("", 0),
    ) {
        (Ok(a), Ok(b)) => core::mem::discriminant(&a) != core::mem::discriminant(&b),
        _ => false,
    }
}

struct BoundedBuf {
    out: Vec<u8>,
    max_bytes: usize,
    depth: u8,
    wrappers: u8,
    raw_number: Option<bool>,
    raw_value: Option<bool>,
    fault: Option<FiniteJsonError>,
}

impl BoundedBuf {
    fn new(max_bytes: usize, raw_number: Option<bool>, raw_value: Option<bool>) -> Self {
        Self {
            out: Vec::new(),
            max_bytes,
            depth: 0,
            wrappers: 0,
            raw_number,
            raw_value,
            fault: None,
        }
    }
    fn check_fault(&self) -> Res {
        self.fault.map_or(Ok(()), Err)
    }
    fn record(&mut self, err: FiniteJsonError) -> FiniteJsonError {
        *self.fault.get_or_insert(err)
    }
    fn fail<T>(&mut self, err: FiniteJsonError) -> Res<T> {
        Err(self.record(err))
    }
    fn raw_protocol(&mut self, name: &'static str) -> bool {
        let slot = match name {
            RAW_NUMBER => &mut self.raw_number,
            RAW_VALUE => &mut self.raw_value,
            _ => return false,
        };
        *slot.get_or_insert_with(|| serde_json_raw_enabled(name))
    }
    fn room(&mut self, extra: usize) -> Res<usize> {
        self.check_fault()?;
        self.out
            .len()
            .checked_add(extra)
            .filter(|&n| n <= self.max_bytes)
            .ok_or_else(|| self.record(FiniteJsonError::Size))
    }
    fn reserve(&mut self, needed: usize, extra: usize) -> Res {
        if needed > self.out.capacity() {
            let cap = self
                .out
                .capacity()
                .max(64)
                .saturating_mul(2)
                .max(needed)
                .min(self.max_bytes);
            if self
                .out
                .try_reserve_exact(cap - self.out.len())
                .or_else(|_| self.out.try_reserve_exact(extra))
                .is_err()
            {
                return self.fail(FiniteJsonError::Storage);
            }
        }
        Ok(())
    }
    fn push(&mut self, bytes: &[u8]) -> Res {
        let needed = self.room(bytes.len())?;
        self.reserve(needed, bytes.len())?;
        self.out.extend_from_slice(bytes);
        Ok(())
    }
    fn push_ascii(&mut self, bytes: &[u8], quoted: bool) -> Res {
        if !quoted {
            return self.push(bytes);
        }
        let total = bytes
            .len()
            .checked_add(2)
            .ok_or_else(|| self.record(FiniteJsonError::Size))?;
        self.room(total)?;
        self.push(b"\"")?;
        self.push(bytes)?;
        self.push(b"\"")
    }
    fn enter(&mut self, levels: u8) -> Res {
        self.check_fault()?;
        self.depth = self
            .depth
            .checked_add(levels)
            .filter(|&d| d <= MAX_JSON_DEPTH)
            .ok_or_else(|| self.record(FiniteJsonError::Output))?;
        Ok(())
    }
    fn enter_wrapper(&mut self) -> Res {
        self.check_fault()?;
        self.wrappers = self
            .wrappers
            .checked_add(1)
            .filter(|&d| d <= MAX_WRAPPER_DEPTH)
            .ok_or_else(|| self.record(FiniteJsonError::Output))?;
        Ok(())
    }
    fn open(&mut self, levels: u8, prefix: &[u8]) -> Res {
        self.enter(levels)?;
        self.push(prefix)
    }

    fn escape_body(&mut self, s: &str) -> Res {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        self.room(s.len())?;
        let (bytes, mut start, mut hex) = (s.as_bytes(), 0, *b"\\u0000");
        for (i, &b) in bytes.iter().enumerate() {
            let esc: &[u8] = match b {
                b'"' => b"\\\"",
                b'\\' => b"\\\\",
                0x08 => b"\\b",
                0x0c => b"\\f",
                b'\n' => b"\\n",
                b'\r' => b"\\r",
                b'\t' => b"\\t",
                0x00..=0x1f => {
                    hex[4] = HEX[(b >> 4) as usize];
                    hex[5] = HEX[(b & 15) as usize];
                    &hex
                }
                _ => continue,
            };
            if start < i {
                self.push(&bytes[start..i])?;
            }
            self.push(esc)?;
            start = i + 1;
        }
        if start < bytes.len() {
            self.push(&bytes[start..])?;
        }
        Ok(())
    }

    fn quoted(&mut self, s: &str) -> Res {
        let total = s
            .len()
            .checked_add(2)
            .ok_or_else(|| self.record(FiniteJsonError::Size))?;
        self.room(total)?;
        self.push(b"\"")?;
        self.escape_body(s)?;
        self.push(b"\"")
    }

    fn int(&mut self, neg: bool, mut v: u128, quoted: bool) -> Res {
        let (mut buf, mut i) = ([0u8; 40], 40);
        loop {
            i -= 1;
            buf[i] = b'0' + (v % 10) as u8;
            v /= 10;
            if v == 0 {
                break;
            }
        }
        if neg {
            i -= 1;
            buf[i] = b'-';
        }
        self.push_ascii(&buf[i..], quoted)
    }

    fn float_val<T: zmij::Float>(&mut self, finite: bool, v: T, quoted: bool) -> Res {
        self.check_fault()?;
        if !finite {
            return self.fail(FiniteJsonError::Output);
        }
        // Uses the same no_std zmij stack formatter as serde_json for bit-exact tie-breaking.
        let mut scratch = zmij::Buffer::new();
        self.push_ascii(scratch.format_finite(v).as_bytes(), quoted)
    }
}

fn skip_ws(b: &[u8], mut i: usize) -> usize {
    while matches!(b.get(i), Some(b' ' | b'\t' | b'\r' | b'\n')) {
        i += 1;
    }
    i
}

fn take_digits(b: &[u8], i: &mut usize) -> bool {
    let start = *i;
    while b.get(*i).is_some_and(u8::is_ascii_digit) {
        *i += 1;
    }
    *i > start
}

fn scan_json_string(b: &[u8], mut i: usize) -> Option<usize> {
    (b.get(i) == Some(&b'"')).then_some(())?;
    i += 1;
    while let Some(&c) = b.get(i) {
        match c {
            b'"' => return Some(i + 1),
            b'\\' => {
                i += 1;
                match *b.get(i)? {
                    b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => i += 1,
                    b'u' if b.get(i + 1..i + 5)?.iter().all(u8::is_ascii_hexdigit) => i += 5,
                    _ => return None,
                }
            }
            0x00..=0x1f => return None,
            _ => i += 1,
        }
    }
    None
}

fn scan_json_number(b: &[u8], mut i: usize) -> Option<usize> {
    i += usize::from(b.get(i) == Some(&b'-'));
    match *b.get(i)? {
        b'0' => i += 1,
        b'1'..=b'9' => _ = take_digits(b, &mut i),
        _ => return None,
    }
    if b.get(i) == Some(&b'.') {
        i += 1;
        take_digits(b, &mut i).then_some(())?;
    }
    if matches!(b.get(i), Some(b'e' | b'E')) {
        i += 1;
        i += usize::from(matches!(b.get(i), Some(b'+' | b'-')));
        take_digits(b, &mut i).then_some(())?;
    }
    Some(i)
}

fn expect_key(b: &[u8], i: usize) -> Res<usize> {
    let i = skip_ws(b, scan_json_string(b, i).ok_or(FiniteJsonError::Output)?);
    (b.get(i) == Some(&b':'))
        .then(|| skip_ws(b, i + 1))
        .ok_or(FiniteJsonError::Output)
}

fn validate_raw_json(s: &str, base_depth: u8) -> Res {
    let b = s.as_bytes();
    let (mut i, mut stack, mut sp) = (skip_ws(b, 0), [0u8; MAX_JSON_DEPTH as usize], 0usize);
    loop {
        match *b.get(i).ok_or(FiniteJsonError::Output)? {
            c @ (b'[' | b'{') => {
                if usize::from(base_depth) + sp >= MAX_JSON_DEPTH as usize {
                    return Err(FiniteJsonError::Output);
                }
                stack[sp] = c;
                sp += 1;
                i = skip_ws(b, i + 1);
                if b.get(i) == Some(if c == b'[' { &b']' } else { &b'}' }) {
                    sp -= 1;
                    i += 1;
                } else {
                    if c == b'{' {
                        i = expect_key(b, i)?;
                    }
                    continue;
                }
            }
            b'"' => i = scan_json_string(b, i).ok_or(FiniteJsonError::Output)?,
            b'-' | b'0'..=b'9' => i = scan_json_number(b, i).ok_or(FiniteJsonError::Output)?,
            b't' if b[i..].starts_with(b"true") => i += 4,
            b'f' if b[i..].starts_with(b"false") => i += 5,
            b'n' if b[i..].starts_with(b"null") => i += 4,
            _ => return Err(FiniteJsonError::Output),
        }
        loop {
            i = skip_ws(b, i);
            if sp == 0 {
                return (i == b.len()).then_some(()).ok_or(FiniteJsonError::Output);
            }
            match (stack[sp - 1], b.get(i).copied()) {
                (b'[', Some(b']')) | (b'{', Some(b'}')) => (sp, i) = (sp - 1, i + 1),
                (b'[', Some(b',')) => {
                    i = skip_ws(b, i + 1);
                    break;
                }
                (b'{', Some(b',')) => {
                    i = expect_key(b, skip_ws(b, i + 1))?;
                    break;
                }
                _ => return Err(FiniteJsonError::Output),
            }
        }
    }
}

macro_rules! fn_one {
    ($($f:item)*) => { $($f)* };
}
macro_rules! int_ser {
    (plain) => { int_ser!(@emit |s, n, v| s.int(n, v, false)); };
    (quoted) => { int_ser!(@emit |s, n, v| s.0.int(n, v, true)); };
    (deny) => { int_ser!(@emit |_s, _n, _v| Err(FiniteJsonError::Output)); };
    (@emit |$s:ident, $n:ident, $v:ident| $e:expr) => {
        fn serialize_i8(self, x: i8) -> Res { let ($s, $n, $v) = (self, x < 0, x.unsigned_abs() as u128); $e }
        fn serialize_i16(self, x: i16) -> Res { let ($s, $n, $v) = (self, x < 0, x.unsigned_abs() as u128); $e }
        fn serialize_i32(self, x: i32) -> Res { let ($s, $n, $v) = (self, x < 0, x.unsigned_abs() as u128); $e }
        fn serialize_i64(self, x: i64) -> Res { let ($s, $n, $v) = (self, x < 0, x.unsigned_abs() as u128); $e }
        fn serialize_i128(self, x: i128) -> Res { let ($s, $n, $v) = (self, x < 0, x.unsigned_abs()); $e }
        fn serialize_u8(self, x: u8) -> Res { let ($s, $n, $v) = (self, false, x as u128); $e }
        fn serialize_u16(self, x: u16) -> Res { let ($s, $n, $v) = (self, false, x as u128); $e }
        fn serialize_u32(self, x: u32) -> Res { let ($s, $n, $v) = (self, false, x as u128); $e }
        fn serialize_u64(self, x: u64) -> Res { let ($s, $n, $v) = (self, false, x as u128); $e }
        fn serialize_u128(self, x: u128) -> Res { let ($s, $n, $v) = (self, false, x); $e }
    };
}
macro_rules! scalar_ser {
    ($q:expr, |$s:ident| $b:expr) => {
        fn serialize_bool(self, v: bool) -> Res {
            let $s = self;
            ($b).push_ascii(if v { b"true" } else { b"false" }, $q)
        }
        fn serialize_f32(self, v: f32) -> Res {
            let $s = self;
            ($b).float_val(v.is_finite(), v, $q)
        }
        fn serialize_f64(self, v: f64) -> Res {
            let $s = self;
            ($b).float_val(v.is_finite(), v, $q)
        }
        fn serialize_char(self, v: char) -> Res {
            let $s = self;
            ($b).quoted(v.encode_utf8(&mut [0u8; 4]))
        }
        fn serialize_str(self, v: &str) -> Res {
            let $s = self;
            ($b).quoted(v)
        }
        fn serialize_unit_variant(self, _: &'static str, _: u32, v: &'static str) -> Res {
            let $s = self;
            ($b).quoted(v)
        }
    };
}
macro_rules! deny_fns {
    ($($m:ident($($a:ty),*) -> $r:ty);* $(;)?) => {$(fn $m(self, $(_: $a),*) -> Res<$r> { Err(FiniteJsonError::Output) })*};
}
macro_rules! deny_compounds {
    () => {
        type Ok = ();
        type Error = FiniteJsonError;
        type SerializeSeq = ser::Impossible<(), FiniteJsonError>;
        type SerializeTuple = ser::Impossible<(), FiniteJsonError>;
        type SerializeTupleStruct = ser::Impossible<(), FiniteJsonError>;
        type SerializeTupleVariant = ser::Impossible<(), FiniteJsonError>;
        type SerializeMap = ser::Impossible<(), FiniteJsonError>;
        type SerializeStruct = ser::Impossible<(), FiniteJsonError>;
        type SerializeStructVariant = ser::Impossible<(), FiniteJsonError>;
        fn serialize_newtype_variant<T: ?Sized + Serialize>(self, _: &'static str, _: u32, _: &'static str, _: &T) -> Res { Err(FiniteJsonError::Output) }
        deny_fns!(
            serialize_bytes(&[u8]) -> (); serialize_none() -> (); serialize_unit() -> ();
            serialize_unit_struct(&'static str) -> ();
            serialize_seq(Option<usize>) -> Self::SerializeSeq;
            serialize_tuple(usize) -> Self::SerializeTuple;
            serialize_tuple_struct(&'static str, usize) -> Self::SerializeTupleStruct;
            serialize_tuple_variant(&'static str, u32, &'static str, usize) -> Self::SerializeTupleVariant;
            serialize_map(Option<usize>) -> Self::SerializeMap;
            serialize_struct(&'static str, usize) -> Self::SerializeStruct;
            serialize_struct_variant(&'static str, u32, &'static str, usize) -> Self::SerializeStructVariant;
        );
    };
}
macro_rules! seq_impl {
    ($tr:ident, $m:ident) => {
        impl $tr for SeqWriter<'_> {
            type Ok = ();
            type Error = FiniteJsonError;
            fn $m<T: ?Sized + Serialize>(&mut self, v: &T) -> Res {
                SerializeSeq::serialize_element(self, v)
            }
            fn end(self) -> Res {
                SerializeSeq::end(self)
            }
        }
    };
}

impl<'a> Serializer for &'a mut BoundedBuf {
    type Ok = ();
    type Error = FiniteJsonError;
    type SerializeSeq = SeqWriter<'a>;
    type SerializeTuple = SeqWriter<'a>;
    type SerializeTupleStruct = SeqWriter<'a>;
    type SerializeTupleVariant = SeqWriter<'a>;
    type SerializeMap = MapWriter<'a>;
    type SerializeStruct = StructWriter<'a>;
    type SerializeStructVariant = StructWriter<'a>;

    int_ser!(plain);
    scalar_ser!(false, |s| s);
    fn_one! {
        fn serialize_none(self) -> Res { self.push(b"null") }
        fn serialize_unit(self) -> Res { self.push(b"null") }
        fn serialize_unit_struct(self, _: &'static str) -> Res { self.push(b"null") }
        fn serialize_tuple(self, _: usize) -> Res<Self::SerializeTuple> { self.serialize_seq(None) }
        fn serialize_tuple_struct(self, _: &'static str, _: usize) -> Res<Self::SerializeTupleStruct> { self.serialize_seq(None) }
        fn serialize_newtype_struct<T: ?Sized + Serialize>(self, _: &'static str, v: &T) -> Res { self.serialize_some(v) }
        fn serialize_seq(self, _: Option<usize>) -> Res<Self::SerializeSeq> { self.open(1, b"[")?; Ok(SeqWriter(self, true, b"]", 1)) }
        fn serialize_map(self, _: Option<usize>) -> Res<Self::SerializeMap> { self.open(1, b"{")?; Ok(MapWriter(self, true, false)) }
        fn is_human_readable(&self) -> bool { true }
    }

    fn serialize_bytes(self, v: &[u8]) -> Res {
        let Some(min) = v
            .len()
            .checked_add(v.len().saturating_sub(1))
            .and_then(|n| n.checked_add(2))
        else {
            return self.fail(FiniteJsonError::Size);
        };
        self.room(min)?;
        self.open(1, b"[")?;
        for (i, &b) in v.iter().enumerate() {
            if i > 0 {
                self.push(b",")?;
            }
            self.int(false, b as u128, false)?;
        }
        self.push(b"]")?;
        self.depth -= 1;
        Ok(())
    }
    fn serialize_some<T: ?Sized + Serialize>(self, v: &T) -> Res {
        self.enter_wrapper()?;
        let res = v.serialize(&mut *self).map_err(|e| self.record(e));
        self.wrappers -= 1;
        res
    }
    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        _: &'static str,
        _: u32,
        var: &'static str,
        v: &T,
    ) -> Res {
        self.open(1, b"{")?;
        self.quoted(var)?;
        self.push(b":")?;
        v.serialize(&mut *self).map_err(|e| self.record(e))?;
        self.push(b"}")?;
        self.depth -= 1;
        Ok(())
    }
    fn serialize_tuple_variant(
        self,
        _: &'static str,
        _: u32,
        var: &'static str,
        _: usize,
    ) -> Res<Self::SerializeTupleVariant> {
        self.open(2, b"{")?;
        self.quoted(var)?;
        self.push(b":[")?;
        Ok(SeqWriter(self, true, b"]}", 2))
    }
    fn serialize_struct(self, name: &'static str, _: usize) -> Res<Self::SerializeStruct> {
        self.check_fault()?;
        if self.raw_protocol(name) {
            return Ok(StructWriter::Raw(self, name, false));
        }
        self.open(1, b"{")?;
        Ok(StructWriter::Obj(self, true, b"}", 1))
    }
    fn serialize_struct_variant(
        self,
        _: &'static str,
        _: u32,
        var: &'static str,
        _: usize,
    ) -> Res<Self::SerializeStructVariant> {
        self.open(2, b"{")?;
        self.quoted(var)?;
        self.push(b":{")?;
        Ok(StructWriter::Obj(self, true, b"}}", 2))
    }
    fn collect_str<T: ?Sized + fmt::Display>(self, value: &T) -> Res {
        struct Sink<'b>(&'b mut BoundedBuf);
        impl fmt::Write for Sink<'_> {
            fn write_str(&mut self, s: &str) -> fmt::Result {
                self.0.escape_body(s).map_err(|_| fmt::Error)
            }
        }
        self.push(b"\"")?;
        let mut sink = Sink(self);
        let formatted = write!(&mut sink, "{value}");
        let buf = sink.0;
        buf.check_fault()?;
        if formatted.is_err() {
            return buf.fail(FiniteJsonError::Output);
        }
        buf.push(b"\"")
    }
}

struct SeqWriter<'a>(&'a mut BoundedBuf, bool, &'static [u8], u8);
impl SerializeSeq for SeqWriter<'_> {
    type Ok = ();
    type Error = FiniteJsonError;
    fn serialize_element<T: ?Sized + Serialize>(&mut self, v: &T) -> Res {
        self.0.check_fault()?;
        if !self.1 {
            self.0.push(b",")?;
        }
        self.1 = false;
        v.serialize(&mut *self.0).map_err(|e| self.0.record(e))
    }
    fn end(self) -> Res {
        self.0.push(self.2)?;
        self.0.depth -= self.3;
        Ok(())
    }
}
seq_impl!(SerializeTuple, serialize_element);
seq_impl!(SerializeTupleStruct, serialize_field);
seq_impl!(SerializeTupleVariant, serialize_field);

struct MapWriter<'a>(&'a mut BoundedBuf, bool, bool);
impl SerializeMap for MapWriter<'_> {
    type Ok = ();
    type Error = FiniteJsonError;
    fn serialize_key<T: ?Sized + Serialize>(&mut self, k: &T) -> Res {
        self.0.check_fault()?;
        if self.2 {
            return self.0.fail(FiniteJsonError::Output);
        }
        if !self.1 {
            self.0.push(b",")?;
        }
        self.1 = false;
        k.serialize(MapKey(self.0)).map_err(|e| self.0.record(e))?;
        self.0.push(b":")?;
        self.2 = true;
        Ok(())
    }
    fn serialize_value<T: ?Sized + Serialize>(&mut self, v: &T) -> Res {
        self.0.check_fault()?;
        if !self.2 {
            return self.0.fail(FiniteJsonError::Output);
        }
        self.2 = false;
        v.serialize(&mut *self.0).map_err(|e| self.0.record(e))
    }
    fn end(self) -> Res {
        self.0.check_fault()?;
        if self.2 {
            return self.0.fail(FiniteJsonError::Output);
        }
        self.0.push(b"}")?;
        self.0.depth -= 1;
        Ok(())
    }
}

enum StructWriter<'a> {
    Obj(&'a mut BoundedBuf, bool, &'static [u8], u8),
    Raw(&'a mut BoundedBuf, &'static str, bool),
}
impl SerializeStruct for StructWriter<'_> {
    type Ok = ();
    type Error = FiniteJsonError;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, k: &'static str, v: &T) -> Res {
        match self {
            Self::Obj(buf, first, ..) => {
                buf.check_fault()?;
                if !*first {
                    buf.push(b",")?;
                }
                *first = false;
                buf.quoted(k)?;
                buf.push(b":")?;
                v.serialize(&mut **buf).map_err(|e| buf.record(e))
            }
            Self::Raw(buf, expected, written) => {
                buf.check_fault()?;
                if *written || k != *expected {
                    return buf.fail(FiniteJsonError::Output);
                }
                *written = true;
                v.serialize(RawSlice(buf, *expected == RAW_VALUE))
                    .map_err(|e| buf.record(e))
            }
        }
    }
    fn end(self) -> Res {
        match self {
            Self::Obj(buf, _, close, depth) => {
                buf.push(close)?;
                buf.depth -= depth;
                Ok(())
            }
            Self::Raw(buf, _, written) => {
                buf.check_fault()?;
                if written {
                    Ok(())
                } else {
                    buf.fail(FiniteJsonError::Output)
                }
            }
        }
    }
}
impl SerializeStructVariant for StructWriter<'_> {
    type Ok = ();
    type Error = FiniteJsonError;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, k: &'static str, v: &T) -> Res {
        SerializeStruct::serialize_field(self, k, v)
    }
    fn end(self) -> Res {
        SerializeStruct::end(self)
    }
}

struct MapKey<'a>(&'a mut BoundedBuf);
impl Serializer for MapKey<'_> {
    deny_compounds!();
    int_ser!(quoted);
    scalar_ser!(true, |s| s.0);
    fn_one! {
        fn collect_str<T: ?Sized + fmt::Display>(self, v: &T) -> Res { self.0.collect_str(v) }
        fn serialize_some<T: ?Sized + Serialize>(self, v: &T) -> Res {
            self.0.enter_wrapper()?;
            let r = v.serialize(MapKey(self.0)).map_err(|e| self.0.record(e));
            self.0.wrappers -= 1;
            r
        }
        fn serialize_newtype_struct<T: ?Sized + Serialize>(self, _: &'static str, v: &T) -> Res { self.serialize_some(v) }
    }
}

struct RawSlice<'a>(&'a mut BoundedBuf, bool);
impl Serializer for RawSlice<'_> {
    deny_compounds!();
    int_ser!(deny);
    deny_fns!(
        serialize_bool(bool) -> ();
        serialize_f32(f32) -> ();
        serialize_f64(f64) -> ();
        serialize_char(char) -> ();
        serialize_unit_variant(&'static str, u32, &'static str) -> ();
    );
    fn_one! {
        fn serialize_some<T: ?Sized + Serialize>(self, _: &T) -> Res { self.0.fail(FiniteJsonError::Output) }
        fn serialize_newtype_struct<T: ?Sized + Serialize>(self, _: &'static str, _: &T) -> Res { self.0.fail(FiniteJsonError::Output) }
        fn collect_str<T: ?Sized + fmt::Display>(self, _: &T) -> Res { self.0.fail(FiniteJsonError::Output) }
    }
    fn serialize_str(self, v: &str) -> Res {
        self.0.room(v.len())?;
        if self.1 {
            if let Err(e) = validate_raw_json(v, self.0.depth) {
                return self.0.fail(e);
            }
        } else if scan_json_number(v.as_bytes(), 0) != Some(v.len()) {
            return self.0.fail(FiniteJsonError::Output);
        }
        self.0.push(v.as_bytes())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    enum Shape<'a, T> {
        Seq(usize, &'a T),
        Wrap(usize, &'a T),
        Linked(usize),
        Swallow(&'a T),
        Err(bool),
    }
    impl<T: Serialize> Serialize for Shape<'_, T> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            match *self {
                Self::Seq(n, v) => {
                    let mut q = s.serialize_seq(Some(1))?;
                    if n > 1 {
                        q.serialize_element(&Self::Seq(n - 1, v))?;
                    } else {
                        q.serialize_element(v)?;
                    }
                    q.end()
                }
                Self::Wrap(0, v) => v.serialize(s),
                Self::Wrap(n, v) => s.serialize_some(&Self::Wrap(n - 1, v)),
                Self::Linked(n) => {
                    let mut st = s.serialize_struct("Linked", 1)?;
                    if n > 1 {
                        st.serialize_field("n", &Some(Self::Linked(n - 1)))?;
                    } else {
                        st.serialize_field("n", &None::<u8>)?;
                    }
                    st.end()
                }
                Self::Swallow(v) => {
                    let mut q = s.serialize_seq(Some(1))?;
                    let _ = q.serialize_element(v);
                    q.end()
                }
                Self::Err(true) => s
                    .serialize_str("oversized")
                    .map_err(|_| ser::Error::custom("m")),
                Self::Err(false) => Err(ser::Error::custom("boom")),
            }
        }
    }
    struct Flood(bool);
    impl fmt::Display for Flood {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            if self.0 {
                let _ = f.write_str("oversized");
                return Ok(());
            }
            for _ in 0..10_000 {
                f.write_str("abcdefghij")?;
            }
            Ok(())
        }
    }
    impl Serialize for Flood {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            s.collect_str(self)
        }
    }
    struct Map1<K, V>(K, V);
    impl<K: Serialize, V: Serialize> Serialize for Map1<K, V> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            let mut m = s.serialize_map(Some(1))?;
            m.serialize_entry(&self.0, &self.1)?;
            m.end()
        }
    }
    struct Raw(&'static str, &'static str);
    impl Serialize for Raw {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            let mut st = s.serialize_struct(self.0, 1)?;
            st.serialize_field(self.0, self.1)?;
            st.end()
        }
    }

    fn j(v: &(impl Serialize + ?Sized), max: usize) -> Res<String> {
        to_finite_json(v, max)
    }
    fn ok(v: &(impl Serialize + ?Sized), max: usize, want: &str) {
        assert_eq!(j(v, max).unwrap(), want);
    }
    fn err(v: &(impl Serialize + ?Sized), max: usize, want: FiniteJsonError) {
        assert_eq!(j(v, max), Err(want));
    }
    fn ok_r(v: &(impl Serialize + ?Sized), max: usize, rn: bool, rv: bool, want: &str) {
        assert_eq!(
            serialize_with_protocols(v, max, Some(rn), Some(rv)).unwrap(),
            want
        );
    }
    fn err_r(v: &(impl Serialize + ?Sized), max: usize, rn: bool, rv: bool, want: FiniteJsonError) {
        assert_eq!(
            serialize_with_protocols(v, max, Some(rn), Some(rv)),
            Err(want)
        );
    }
    fn check_floats<T: Serialize + Copy>(vals: &[T]) {
        for &v in vals {
            let expected = serde_json::to_string(&v).unwrap();
            ok(&v, 64, &expected);
            ok(&Map1(v, 1), 64, &alloc::format!(r#"{{"{expected}":1}}"#));
        }
    }

    #[test]
    fn enforces_byte_cap_depth_escaping_floats_keys_and_raw_protocols() {
        use super::super::RolloutError;
        use FiniteJsonError::{Output, Size, Storage};
        let a = allocation_counter::measure(|| err(&Flood(false), 128, Size));
        assert!(a.bytes_total <= 256);
        err(&Flood(true), 2, Size);
        let tiny = allocation_counter::measure(|| err(&10.0_f64, 1, Size));
        assert_eq!(tiny.bytes_total, 0);
        let fs = [0.0_f64, -0.0, 10.0, 1.5, 1e-5, 1e-6, 1e15, 1e16, -1e20];
        let arr =
            allocation_counter::measure(|| ok(&fs, 128, &serde_json::to_string(&fs).unwrap()));
        assert!(arr.bytes_total <= 256);
        let (half, half2) = (1.0_f64 + 1.0 / 131_072.0, 1.0_f64 + 3.0 / 131_072.0);
        check_floats(&[0.0_f64, -0.0, 1e-6, 1e-5, 1.234e-2, 12.34, half, -half]);
        check_floats(&[
            half2,
            1e15,
            1e16,
            f64::MIN_POSITIVE,
            f64::MAX,
            f64::from_bits(1),
        ]);
        ok(&half, 64, "1.0000076293945312");
        ok(&Map1(half, 1), 64, r#"{"1.0000076293945312":1}"#);
        check_floats(&[0.0_f32, -0.0, 1e-7, 1e-6, 1.0_f32 + 1.0 / 131_072.0]);
        check_floats(&[
            1e12_f32,
            1e13,
            f32::MIN_POSITIVE,
            f32::MAX,
            f32::from_bits(1),
        ]);
        ok(&1e13_f32, 5, "1e+13");
        err(&1e13_f32, 4, Size);
        let n64 = j(&Shape::Seq(64, &1), 256).unwrap();
        assert_eq!(n64.len(), 129);
        ok(&Shape::Seq(64, &Some(1)), 256, &n64);
        err(&Shape::Seq(65, &1), 256, Output);
        assert!(j(&Shape::<u8>::Linked(64), 2048).is_ok());
        err(&Shape::<u8>::Linked(65), 2048, Output);
        ok(&Shape::Wrap(64, &1), 64, "1");
        err(&Shape::Wrap(65, &1), 64, Output);
        ok(&Map1(Shape::Wrap(64, &"k"), 1), 64, r#"{"k":1}"#);
        err(&Map1(Shape::Wrap(65, &"k"), 1), 64, Output);
        err(&Shape::Swallow(&"oversized"), 2, Size);
        err(&Shape::Swallow(&Shape::<u8>::Err(false)), 64, Output);
        err(&Shape::<u8>::Err(true), 2, Size);
        err(&[Shape::<u8>::Err(true)], 2, Size);
        let mut oom = BoundedBuf::new(usize::MAX, Some(false), Some(false));
        assert_eq!(oom.reserve(usize::MAX, usize::MAX), Err(Storage));
        assert_eq!(oom.check_fault(), Err(Storage));
        let receipt_err = super::super::receipt::map_receipt_json_error::<()>(Storage);
        assert_eq!(receipt_err, RolloutError::Output);
        #[cfg(feature = "viewport")]
        assert_eq!(
            super::super::map_control_json_error::<()>(Storage),
            RolloutError::Output
        );
        ok(
            "\0\x07\x08\x0c\n\r\t\"\\",
            64,
            r#""\u0000\u0007\b\f\n\r\t\"\\""#,
        );
        ok(&Map1(true, 1), 64, r#"{"true":1}"#);
        ok(&Map1(Some("k"), 1), 64, r#"{"k":1}"#);
        err(&Map1(Option::<&str>::None, 1), 64, Output);
        err(&Map1(f64::NAN, 1), 64, Output);
        err(&f64::NAN, 64, Output);
        for (name, val) in [(RAW_NUMBER, "1e400"), (RAW_VALUE, r#"{"k":[1]}"#)] {
            let want = serde_json::to_string(&Raw(name, val)).unwrap();
            ok(&Raw(name, val), 128, &want);
        }
        let num_obj = r#"{"$serde_json::private::Number":"1e400"}"#;
        let val_obj = r#"{"$serde_json::private::RawValue":"[1]"}"#;
        ok_r(&Raw(RAW_NUMBER, "1e400"), 128, false, true, num_obj);
        ok_r(&Raw(RAW_VALUE, "[1]"), 128, true, false, val_obj);
        ok_r(&Raw(RAW_NUMBER, "1e400"), 64, true, false, "1e400");
        for bad in ["01", "+1", "1.", ".5", "1e", "NaN", " 1", "1,2"] {
            err_r(&Raw(RAW_NUMBER, bad), 64, true, false, Output);
        }
        let sample = r#"{"k":[1,true,null,"x\u0020"]}"#;
        ok_r(&Raw(RAW_VALUE, sample), 64, false, true, sample);
        err_r(&Raw(RAW_VALUE, "[1,2,3]"), 4, false, true, Size);
        let deep = Shape::Seq(63, &Raw(RAW_VALUE, "[1]"));
        assert!(serialize_with_protocols(&deep, 256, Some(false), Some(true)).is_ok());
        err_r(
            &Shape::Seq(64, &Raw(RAW_VALUE, "[1]")),
            256,
            false,
            true,
            Output,
        );
        for bad in ["", "[1,]", "{1:2}", "true false", "NaN", "\"\n\""] {
            err_r(&Raw(RAW_VALUE, bad), 64, false, true, Output);
        }
        let key_obj = r#"{"$serde_json::private::RawValue":7}"#;
        ok(&Map1(RAW_VALUE, 7), 64, key_obj);
    }

    #[test]
    fn raw_protocol_probe_is_zero_alloc_and_integers_match_serde_json() {
        use FiniteJsonError::Size;
        for (name, val) in [(RAW_NUMBER, "12345"), (RAW_VALUE, "[1,2]")] {
            let probe = allocation_counter::measure(|| {
                let _ = serde_json_raw_enabled(name);
            });
            assert_eq!(probe.bytes_total, 0);
            let zero = allocation_counter::measure(|| err(&Raw(name, val), 0, Size));
            assert_eq!(zero.bytes_total, 0);
            let tiny = allocation_counter::measure(|| err(&Raw(name, val), 1, Size));
            assert!(tiny.bytes_total <= 1);
        }
        for v in [0_i128, -1, i128::MIN, i128::MAX] {
            let want = serde_json::to_string(&v).unwrap();
            ok(&v, 64, &want);
            ok(&Map1(v, 1), 64, &alloc::format!(r#"{{"{want}":1}}"#));
        }
        for v in [0_u128, 1, u128::MAX] {
            let want = serde_json::to_string(&v).unwrap();
            ok(&v, 64, &want);
            ok(&Map1(v, 1), 64, &alloc::format!(r#"{{"{want}":1}}"#));
        }
        ok(&Map1(-42_i64, 1), 64, r#"{"-42":1}"#);
    }
}
