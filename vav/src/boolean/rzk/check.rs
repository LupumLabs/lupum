use super::{
    Error, ErrorKind, MAX_ARITY, MAX_MODULE_BYTES, Program, SUPPORT, bit, check_budget, core,
    source_value, uses_parameter,
};

pub(super) fn validate(program: &Program, text: &str) -> Result<(), Error> {
    if text.len() > MAX_MODULE_BYTES {
        return Err(Error::new(ErrorKind::ByteLimit, 0));
    }
    check_budget(program)?;
    if !text.starts_with(SUPPORT) {
        return Err(Error::new(ErrorKind::Layout, 0));
    }
    let mut cursor = Cursor {
        bytes: text.as_bytes(),
        offset: SUPPORT.len(),
    };
    let arity = program.arity();
    cursor.declaration("vav-implementation", arity, false)?;
    cursor.layout("VavBool")?;
    cursor.layout(":=")?;
    cursor.expression(&program.lower().body)?;
    cursor.declaration("vav-expected", arity, false)?;
    cursor.layout("VavBool")?;
    cursor.layout(":=")?;
    cursor.cases(program, 0, &mut [false; MAX_ARITY], false)?;
    cursor.declaration("vav-agreement", arity, false)?;
    cursor.application("vav-implementation", arity, false)?;
    cursor.layout("=_{VavBool}")?;
    cursor.application("vav-expected", arity, false)?;
    cursor.layout(":=")?;
    cursor.cases(program, 0, &mut [false; MAX_ARITY], true)?;
    cursor.declaration("vav-on-endpoints", arity, true)?;
    cursor.layout("VavBool")?;
    cursor.layout(":=")?;
    cursor.application("vav-implementation", arity, true)?;
    cursor.declaration("vav-endpoint-agreement", arity, true)?;
    cursor.layout("vav-on-endpoints")?;
    for index in 0..arity {
        cursor.layout(&format!("t{index}"))?;
    }
    cursor.layout("=_{VavBool}")?;
    cursor.application("vav-expected", arity, true)?;
    cursor.layout(":=")?;
    cursor.application("vav-agreement", arity, true)?;
    cursor.whitespace();
    if cursor.offset != cursor.bytes.len() {
        return Err(Error::new(ErrorKind::TrailingInput, cursor.offset));
    }
    Ok(())
}

struct Cursor<'a> {
    bytes: &'a [u8],
    offset: usize,
}

fn whitespace(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | b'\r')
}

impl Cursor<'_> {
    fn whitespace(&mut self) {
        while self
            .bytes
            .get(self.offset)
            .is_some_and(|byte| whitespace(*byte))
        {
            self.offset += 1;
        }
    }

    fn expect(&mut self, expected: &str, kind: ErrorKind) -> Result<(), Error> {
        self.whitespace();
        let start = self.offset;
        match self.bytes.get(start) {
            Some(b'(' | b')' | b'|') => self.offset += 1,
            Some(_) => {
                while let Some(byte) = self.bytes.get(self.offset) {
                    if whitespace(*byte) || matches!(byte, b'(' | b')' | b'|') {
                        break;
                    }
                    self.offset += 1;
                }
            }
            None => return Err(Error::new(kind, start)),
        }
        if &self.bytes[start..self.offset] != expected.as_bytes() {
            return Err(Error::new(kind, start));
        }
        Ok(())
    }

    fn layout(&mut self, token: &str) -> Result<(), Error> {
        self.expect(token, ErrorKind::Layout)
    }

    fn declaration(&mut self, name: &str, arity: usize, endpoints: bool) -> Result<(), Error> {
        self.layout("#define")?;
        self.layout(name)?;
        for index in 0..arity {
            self.layout("(")?;
            if endpoints {
                self.layout(&format!("t{index}"))?;
                self.layout(":")?;
                self.layout("vav-endpoint")?;
            } else {
                self.layout(&format!("a{index}"))?;
                self.layout(":")?;
                self.layout("VavBool")?;
            }
            self.layout(")")?;
        }
        self.layout(":")
    }

    fn application(&mut self, name: &str, arity: usize, endpoints: bool) -> Result<(), Error> {
        self.layout(name)?;
        for index in 0..arity {
            if endpoints {
                self.layout("(")?;
                self.layout("vav-endpoint-bool")?;
                self.layout(&format!("t{index}"))?;
                self.layout(")")?;
            } else {
                self.layout(&format!("a{index}"))?;
            }
        }
        Ok(())
    }

    fn expression(&mut self, term: &core::Term) -> Result<(), Error> {
        self.expect("(", ErrorKind::Constructor)?;
        match term {
            core::Term::Literal(value) => self.expect(bit(*value), ErrorKind::Literal)?,
            core::Term::Parameter(index) => {
                self.expect(&format!("a{index}"), ErrorKind::Parameter)?
            }
            core::Term::Choose(condition, yes, no) => {
                self.expect("vav-choose", ErrorKind::Constructor)?;
                self.expression(condition)?;
                self.expression(yes)?;
                self.expression(no)?;
            }
        }
        self.expect(")", ErrorKind::Constructor)
    }

    fn cases(
        &mut self,
        program: &Program,
        index: usize,
        inputs: &mut [bool; MAX_ARITY],
        proof: bool,
    ) -> Result<(), Error> {
        let kind = if proof {
            ErrorKind::Proof
        } else {
            ErrorKind::Reference
        };
        if index == program.arity() {
            return self.expect(
                if proof {
                    "refl"
                } else {
                    bit(source_value(&program.body, inputs))
                },
                kind,
            );
        }
        if !uses_parameter(&program.body, index) {
            return self.cases(program, index + 1, inputs, proof);
        }
        self.expect("match", kind)?;
        self.expect(&format!("a{index}"), kind)?;
        self.expect("(", kind)?;
        self.expect("vav-false", kind)?;
        self.expect("⇒", kind)?;
        inputs[index] = false;
        self.cases(program, index + 1, inputs, proof)?;
        self.expect("|", kind)?;
        self.expect("vav-true", kind)?;
        self.expect("⇒", kind)?;
        inputs[index] = true;
        self.cases(program, index + 1, inputs, proof)?;
        self.expect(")", kind)
    }
}
