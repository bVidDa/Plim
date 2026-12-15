//! Minimal zero-dependency RFC-8259 JSON parser and writer for `pimp-rpc-1` and `--json` output.
//!
//! Preserves exact arbitrary-precision integers by storing JSON numbers verbatim as `Num(String)`
//! (zero floating-point parsing) and serializing `BigUint` values as base-10 JSON strings.

use num_bigint::BigUint;
use std::fmt::Write as _;

/// Maximum permitted container nesting depth during JSON parsing.
pub const MAX_JSON_DEPTH: usize = 64;

/// Parsed RFC-8259 JSON value preserving exact numeric lexemes verbatim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Array(Vec<JsonValue>),
    Object(Vec<(String, JsonValue)>),
}

impl JsonValue {
    /// Lookup an object field by key (last occurrence wins on duplicate keys).
    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        let Self::Object(entries) = self else { return None };
        entries.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    pub fn as_str(&self) -> Option<&str> { match self { Self::Str(s) => Some(s), _ => None } }
    pub fn as_bool(&self) -> Option<bool> { match self { Self::Bool(b) => Some(*b), _ => None } }

    /// Parse a non-negative `u64` from either a JSON integer lexeme or a base-10 string.
    pub fn as_u64(&self) -> Result<u64, String> {
        let raw = self.nonneg_int_lexeme("expected unsigned integer or base-10 string")?;
        raw.parse::<u64>().map_err(|_| format!("invalid u64 integer: {raw}"))
    }

    /// Parse an exact arbitrary-precision `BigUint` from either a JSON `Num` or base-10 `Str`.
    pub fn as_biguint(&self) -> Result<BigUint, String> {
        let raw = self.nonneg_int_lexeme("expected non-negative integer or base-10 string")?;
        BigUint::parse_bytes(raw.as_bytes(), 10).ok_or_else(|| format!("invalid big integer: {raw}"))
    }

    /// Encode a `BigUint` as an exact base-10 JSON string (IEEE-754 safe).
    pub fn biguint_str(n: &BigUint) -> Self { Self::Str(n.to_string()) }

    fn nonneg_int_lexeme(&self, expected: &str) -> Result<&str, String> {
        let raw = match self {
            Self::Num(s) | Self::Str(s) => s.as_str(),
            _ => return Err(expected.to_owned()),
        };
        if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid non-negative base-10 integer: {raw}"));
        }
        Ok(raw)
    }
}

/// Encode a `BigUint` as an exact base-10 JSON string (free-function convenience alias).
#[allow(dead_code)]
pub fn biguint_str(n: &BigUint) -> JsonValue { JsonValue::biguint_str(n) }

/// Parse a complete RFC-8259 JSON text into a [`JsonValue`].
pub fn parse_json(input: &str) -> Result<JsonValue, String> {
    let mut p = Parser { bytes: input.as_bytes(), pos: 0, depth: 0 };
    p.skip_ws();
    let val = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.bytes.len() { return Err(format!("trailing bytes at offset {}", p.pos)); }
    Ok(val)
}

/// Write a [`JsonValue`] in compact RFC-8259 format into `out`.
pub fn write_json(val: &JsonValue, out: &mut String) {
    match val {
        JsonValue::Null => out.push_str("null"),
        JsonValue::Bool(true) => out.push_str("true"),
        JsonValue::Bool(false) => out.push_str("false"),
        JsonValue::Num(s) => out.push_str(s),
        JsonValue::Str(s) => write_json_str(s, out),
        JsonValue::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 { out.push(','); }
                write_json(item, out);
            }
            out.push(']');
        }
        JsonValue::Object(entries) => {
            out.push('{');
            for (i, (k, v)) in entries.iter().enumerate() {
                if i > 0 { out.push(','); }
                write_json_str(k, out);
                out.push(':');
                write_json(v, out);
            }
            out.push('}');
        }
    }
}

/// Serialize a [`JsonValue`] to a compact RFC-8259 JSON [`String`].
pub fn to_json_string(val: &JsonValue) -> String {
    let mut out = String::new();
    write_json(val, &mut out);
    out
}

fn write_json_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => { let _ = write!(out, "\\u{:04x}", c as u32); }
            c => out.push(c),
        }
    }
    out.push('"');
}

struct Parser<'a> { bytes: &'a [u8], pos: usize, depth: usize }

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<u8> { self.bytes.get(self.pos).copied() }
    fn skip_ws(&mut self) { while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) { self.pos += 1; } }

    fn expect(&mut self, tag: &[u8]) -> Result<(), String> {
        if self.bytes.get(self.pos..self.pos + tag.len()) == Some(tag) {
            self.pos += tag.len();
            Ok(())
        } else {
            Err(format!("unexpected token at offset {}", self.pos))
        }
    }

    fn enter_container(&mut self) -> Result<(), String> {
        self.depth += 1;
        if self.depth > MAX_JSON_DEPTH { return Err("JSON nesting depth exceeded".to_owned()); }
        self.pos += 1;
        self.skip_ws();
        Ok(())
    }

    fn parse_val(&mut self) -> Result<JsonValue, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'n') => { self.expect(b"null")?; Ok(JsonValue::Null) }
            Some(b't') => { self.expect(b"true")?; Ok(JsonValue::Bool(true)) }
            Some(b'f') => { self.expect(b"false")?; Ok(JsonValue::Bool(false)) }
            Some(b'"') => self.parse_str().map(JsonValue::Str),
            Some(b'[') => self.parse_array(),
            Some(b'{') => self.parse_object(),
            Some(b'-' | b'0'..=b'9') => self.parse_num(),
            Some(_) => Err(format!("unexpected byte at offset {}", self.pos)),
            None => Err("unexpected end of JSON input".to_owned()),
        }
    }

    fn parse_array(&mut self) -> Result<JsonValue, String> {
        self.enter_container()?;
        let mut items = Vec::new();
        if self.peek() == Some(b']') { self.pos += 1; self.depth -= 1; return Ok(JsonValue::Array(items)); }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => { self.pos += 1; self.depth -= 1; return Ok(JsonValue::Array(items)); }
                _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, String> {
        self.enter_container()?;
        let mut pairs = Vec::new();
        if self.peek() == Some(b'}') { self.pos += 1; self.depth -= 1; return Ok(JsonValue::Object(pairs)); }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') { return Err(format!("expected object key at offset {}", self.pos)); }
            let key = self.parse_str()?;
            self.skip_ws();
            if self.peek() != Some(b':') { return Err(format!("expected ':' at offset {}", self.pos)); }
            self.pos += 1;
            let val = self.parse_val()?;
            pairs.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => { self.pos += 1; self.depth -= 1; return Ok(JsonValue::Object(pairs)); }
                _ => return Err(format!("expected ',' or '}}' at offset {}", self.pos)),
            }
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let slice = self.bytes.get(self.pos..self.pos + 4).ok_or_else(|| "truncated \\u escape".to_owned())?;
        let s = std::str::from_utf8(slice).map_err(|_| "invalid \\u escape")?;
        let v = u16::from_str_radix(s, 16).map_err(|_| format!("invalid hex escape: {s}"))?;
        self.pos += 4;
        Ok(v)
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.pos += 1;
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if b == b'"' { self.pos += 1; return Ok(out); }
            if b == b'\\' {
                self.pos += 1;
                match self.peek() {
                    Some(b'"') => out.push('"'),
                    Some(b'\\') => out.push('\\'),
                    Some(b'/') => out.push('/'),
                    Some(b'b') => out.push('\x08'),
                    Some(b'f') => out.push('\x0c'),
                    Some(b'n') => out.push('\n'),
                    Some(b'r') => out.push('\r'),
                    Some(b't') => out.push('\t'),
                    Some(b'u') => {
                        self.pos += 1;
                        let u1 = self.parse_hex4()?;
                        let ch = if (0xD800..=0xDBFF).contains(&u1) {
                            self.expect(b"\\u")?;
                            let u2 = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&u2) {
                                return Err("invalid UTF-16 low surrogate".to_owned());
                            }
                            let cp = 0x10000 + (((u1 as u32 - 0xD800) << 10) | (u2 as u32 - 0xDC00));
                            char::from_u32(cp).ok_or("invalid Unicode scalar")?
                        } else {
                            char::from_u32(u1 as u32).ok_or("unpaired UTF-16 surrogate")?
                        };
                        out.push(ch);
                        continue;
                    }
                    _ => return Err(format!("invalid escape at offset {}", self.pos)),
                }
                self.pos += 1;
            } else if b < 0x20 {
                return Err(format!("unescaped control char at offset {}", self.pos));
            } else {
                let start = self.pos;
                while self.peek().is_some_and(|c| c >= 0x20 && c != b'"' && c != b'\\') { self.pos += 1; }
                let chunk = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "invalid UTF-8 in JSON string")?;
                out.push_str(chunk);
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn consume_digits(&mut self) -> bool {
        let start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) { self.pos += 1; }
        self.pos > start
    }

    fn parse_num(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') { self.pos += 1; }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => { self.consume_digits(); }
            _ => return Err(format!("invalid number at offset {}", self.pos)),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !self.consume_digits() { return Err(format!("invalid fraction at offset {}", self.pos)); }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) { self.pos += 1; }
            if !self.consume_digits() { return Err(format!("invalid exponent at offset {}", self.pos)); }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| "invalid UTF-8 in number")?;
        Ok(JsonValue::Num(s.to_owned()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_escapes_surrogates_and_containers() {
        let raw = r#"{"ok":true,"nil":null,"arr":[0,"a\n\r\t\"\\\/\b\f\u0001\u03bb\ud83d\ude80"],"n":42}"#;
        let val = parse_json(raw).unwrap();
        assert_eq!(val.get("ok").and_then(JsonValue::as_bool), Some(true));
        assert_eq!(val.get("nil"), Some(&JsonValue::Null));
        assert_eq!(val.get("n").unwrap().as_u64().unwrap(), 42);
        let JsonValue::Array(items) = val.get("arr").unwrap() else { panic!("expected array"); };
        assert_eq!(items[1].as_str().unwrap(), "a\n\r\t\"\\/\x08\x0c\x01λ🚀");
        assert_eq!(parse_json(&to_json_string(&val)).unwrap(), val);
    }

    #[test]
    fn exact_biguint_10_pow_50_dual_input_and_str_output() {
        let huge = format!("1{}", "0".repeat(50));
        let expected = BigUint::parse_bytes(huge.as_bytes(), 10).unwrap();
        let raw = format!(r#"{{"num":{huge},"str":"{huge}","small":"99"}}"#);
        let val = parse_json(&raw).unwrap();
        assert_eq!(val.get("num").unwrap().as_biguint().unwrap(), expected);
        assert_eq!(val.get("str").unwrap().as_biguint().unwrap(), expected);
        assert_eq!(val.get("small").unwrap().as_u64().unwrap(), 99);
        assert_eq!(biguint_str(&expected), JsonValue::Str(huge.clone()));
        assert_eq!(to_json_string(&JsonValue::biguint_str(&expected)), format!("\"{huge}\""));
        assert!(parse_json("-5").unwrap().as_biguint().is_err());
        assert!(parse_json("1.5").unwrap().as_biguint().is_err());
        assert!(parse_json("1e5").unwrap().as_biguint().is_err());
    }

    #[test]
    fn depth_limit_and_malformed_inputs_rejected() {
        let ok_depth = "[".repeat(MAX_JSON_DEPTH) + &"]".repeat(MAX_JSON_DEPTH);
        assert!(parse_json(&ok_depth).is_ok());
        let too_deep = "[".repeat(MAX_JSON_DEPTH + 1) + &"]".repeat(MAX_JSON_DEPTH + 1);
        assert!(parse_json(&too_deep).is_err());
        for bad in ["1 2", "[1,]", "{\"a\":1,}", "01", "\"\n\"", r#""\ud800""#, ""] {
            assert!(parse_json(bad).is_err(), "should reject: {bad}");
        }
    }
}
