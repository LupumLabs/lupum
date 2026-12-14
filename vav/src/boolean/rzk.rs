//! Source-bound Rzk emission for the admitted pure Boolean fragment.

use std::{borrow::Cow, error::Error as StdError, fmt, fmt::Write};

use super::{Program, core};

mod check;

/// Maximum size of a complete generated Rzk module.
pub const MAX_MODULE_BYTES: usize = 256 * 1024;
/// Maximum declared input scope, the shared admission limit.
pub const MAX_ARITY: usize = crate::admission::MAX_INPUTS;
/// Maximum referenced inputs, bounding exhaustive agreement to 16 cases.
pub const MAX_CASE_INPUTS: usize = 4;
/// Maximum lowered conditionals in this explicit-checker pilot.
///
/// Deep conditional normalization is costly in Rzk 0.11.3 even for few inputs.
/// This is a structural budget, not a bound on external checker runtime.
pub const MAX_CONDITIONALS: usize = 4;

const SUPPORT: &str = concat!(include_str!("../../rzk/Boolean.rzk"), "\n");

/// A failed source/target correspondence invariant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ErrorKind {
    /// The candidate or generated module exceeds [`MAX_MODULE_BYTES`].
    ByteLimit,
    /// The source exceeds [`MAX_ARITY`].
    ArityLimit,
    /// The lowering exceeds [`MAX_CONDITIONALS`].
    ConditionalLimit,
    /// The source references more than [`MAX_CASE_INPUTS`] distinct inputs.
    CaseInputLimit,
    /// A support declaration, binder, signature, or application differs.
    Layout,
    /// A lowered constructor or delimiter differs.
    Constructor,
    /// A lowered literal differs.
    Literal,
    /// A resolved input slot differs.
    Parameter,
    /// The exhaustive source evaluation table differs.
    Reference,
    /// The exhaustive agreement witness differs.
    Proof,
    /// Input follows the complete module.
    TrailingInput,
}

/// A bounded refusal containing no candidate text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Error {
    kind: ErrorKind,
    offset: usize,
}

impl Error {
    /// Failed invariant.
    pub fn kind(self) -> ErrorKind {
        self.kind
    }

    /// Byte offset, or zero for size/scope refusals.
    pub fn offset(self) -> usize {
        self.offset
    }

    fn new(kind: ErrorKind, offset: usize) -> Self {
        Self { kind, offset }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        let message = match self.kind {
            ErrorKind::ByteLimit => "Rzk module exceeds 256 KiB",
            ErrorKind::ArityLimit => "Rzk agreement requires at most eight inputs",
            ErrorKind::ConditionalLimit => {
                "Rzk agreement requires at most four lowered conditionals"
            }
            ErrorKind::CaseInputLimit => "Rzk agreement requires at most four referenced inputs",
            ErrorKind::Layout => "Rzk declaration differs from the source-bound layout",
            ErrorKind::Constructor => "Rzk constructor differs from the lowering",
            ErrorKind::Literal => "Rzk literal differs from the lowering",
            ErrorKind::Parameter => "Rzk parameter differs from the resolved slot",
            ErrorKind::Reference => "Rzk reference differs from source evaluation",
            ErrorKind::Proof => "Rzk witness differs from exhaustive Boolean elimination",
            ErrorKind::TrailingInput => "trailing input after the Rzk module",
        };
        write!(output, "{message} at byte {}", self.offset)
    }
}

impl StdError for Error {}

/// Immutable target text checked against its borrowed source.
///
/// Structural checking binds the lowering, source evaluation table, and tope
/// wrapper. Rzk proof checking is separate. Quotation cannot recover Rust text.
///
/// ```compile_fail
/// use vav::boolean::{Program, rzk::Module};
/// fn escape(source: Program) -> Module<'static, 'static> {
///     source.rzk().unwrap()
/// }
/// ```
pub struct Module<'program, 'text> {
    program: &'program Program,
    text: Cow<'text, str>,
}

impl Module<'_, '_> {
    /// Exact admitted or freshly quoted source model.
    pub fn program(&self) -> &Program {
        self.program
    }

    /// Structurally checked module, without a checker-result claim.
    pub fn as_str(&self) -> &str {
        &self.text
    }

    /// Quote the checked lowering as a fresh pure source model.
    ///
    /// This preserves scope and conditional syntax, not original names,
    /// operators, formatting, or a proof in another checker.
    pub fn quote(&self) -> Program {
        Program::quote(&self.program.lower())
    }
}

impl Program {
    /// Emit a checked Rzk module with exhaustive value agreement and its
    /// restriction along the endpoint-to-Boolean map.
    ///
    /// The reference table evaluates the source expression independently of
    /// conditional lowering. No arbitrary interval extension is introduced.
    ///
    /// # Errors
    /// Refuses excessive scope, referenced inputs, conditionals, output, or a failed self-check.
    pub fn rzk(&self) -> Result<Module<'_, 'static>, Error> {
        check_budget(self)?;
        let mut output = Output(String::new());
        render(self, &mut output).map_err(|_| Error::new(ErrorKind::ByteLimit, 0))?;
        check::validate(self, &output.0)?;
        Ok(Module {
            program: self,
            text: Cow::Owned(output.0),
        })
    }

    /// Check an entire Rzk candidate against this source and its exact lowering.
    ///
    /// Recursion follows the retained term or the bounded source arity, never
    /// candidate nesting. Comments are admitted only in the fixed support.
    ///
    /// # Errors
    /// Refuses altered support, bindings, syntax, reference values, witnesses,
    /// extra declarations, or excessive bytes, scope, referenced inputs, or conditionals. This does not run Rzk.
    pub fn check_rzk<'program, 'text>(
        &'program self,
        text: &'text str,
    ) -> Result<Module<'program, 'text>, Error> {
        check::validate(self, text)?;
        Ok(Module {
            program: self,
            text: Cow::Borrowed(text),
        })
    }
}

fn check_budget(program: &Program) -> Result<(), Error> {
    if program.arity() > MAX_ARITY {
        Err(Error::new(ErrorKind::ArityLimit, 0))
    } else if conditionals(&program.lower().body) > MAX_CONDITIONALS {
        Err(Error::new(ErrorKind::ConditionalLimit, 0))
    } else if (0..program.arity())
        .filter(|index| uses_parameter(&program.body, *index))
        .count()
        > MAX_CASE_INPUTS
    {
        Err(Error::new(ErrorKind::CaseInputLimit, 0))
    } else {
        Ok(())
    }
}

fn conditionals(term: &core::Term) -> usize {
    match term {
        core::Term::Literal(_) | core::Term::Parameter(_) => 0,
        core::Term::Choose(condition, yes, no) => {
            1 + conditionals(condition) + conditionals(yes) + conditionals(no)
        }
    }
}

fn uses_parameter(expression: &core::Expression, index: usize) -> bool {
    match expression {
        core::Expression::Literal(_) => false,
        core::Expression::Parameter(slot) => *slot == index,
        core::Expression::Not(value) => uses_parameter(value, index),
        core::Expression::And(left, right) | core::Expression::Or(left, right) => {
            uses_parameter(left, index) || uses_parameter(right, index)
        }
        core::Expression::If(condition, yes, no) => {
            uses_parameter(condition, index)
                || uses_parameter(yes, index)
                || uses_parameter(no, index)
        }
    }
}

fn source_value(expression: &core::Expression, inputs: &[bool; MAX_ARITY]) -> bool {
    match expression {
        core::Expression::Literal(value) => *value,
        core::Expression::Parameter(index) => inputs[*index],
        core::Expression::Not(value) => !source_value(value, inputs),
        core::Expression::And(left, right) => {
            source_value(left, inputs) && source_value(right, inputs)
        }
        core::Expression::Or(left, right) => {
            source_value(left, inputs) || source_value(right, inputs)
        }
        core::Expression::If(condition, yes, no) => {
            if source_value(condition, inputs) {
                source_value(yes, inputs)
            } else {
                source_value(no, inputs)
            }
        }
    }
}

fn bit(value: bool) -> &'static str {
    if value { "vav-true" } else { "vav-false" }
}

struct Output(String);

impl fmt::Write for Output {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if text.len() > MAX_MODULE_BYTES - self.0.len() {
            return Err(fmt::Error);
        }
        self.0.push_str(text);
        Ok(())
    }
}

fn expression(term: &core::Term, output: &mut Output) -> fmt::Result {
    output.write_char('(')?;
    match term {
        core::Term::Literal(value) => output.write_str(bit(*value))?,
        core::Term::Parameter(index) => write!(output, "a{index}")?,
        core::Term::Choose(condition, yes, no) => {
            output.write_str("vav-choose ")?;
            expression(condition, output)?;
            output.write_char(' ')?;
            expression(yes, output)?;
            output.write_char(' ')?;
            expression(no, output)?;
        }
    }
    output.write_char(')')
}

fn declaration(output: &mut Output, name: &str, arity: usize, endpoints: bool) -> fmt::Result {
    write!(output, "#define {name}")?;
    let (prefix, domain) = if endpoints {
        ("t", "vav-endpoint")
    } else {
        ("a", "VavBool")
    };
    for index in 0..arity {
        write!(output, " ({prefix}{index} : {domain})")?;
    }
    output.write_str("\n  : ")
}

fn application(output: &mut Output, name: &str, arity: usize, endpoints: bool) -> fmt::Result {
    output.write_str(name)?;
    for index in 0..arity {
        if endpoints {
            write!(output, " (vav-endpoint-bool t{index})")?;
        } else {
            write!(output, " a{index}")?;
        }
    }
    Ok(())
}

fn cases(
    program: &Program,
    index: usize,
    inputs: &mut [bool; MAX_ARITY],
    proof: bool,
    output: &mut Output,
) -> fmt::Result {
    if index == program.arity() {
        return output.write_str(if proof {
            "refl"
        } else {
            bit(source_value(&program.body, inputs))
        });
    }
    if !uses_parameter(&program.body, index) {
        return cases(program, index + 1, inputs, proof, output);
    }
    write!(output, "match a{index} (vav-false ⇒ ")?;
    inputs[index] = false;
    cases(program, index + 1, inputs, proof, output)?;
    output.write_str(" | vav-true ⇒ ")?;
    inputs[index] = true;
    cases(program, index + 1, inputs, proof, output)?;
    output.write_char(')')
}

fn render(program: &Program, output: &mut Output) -> fmt::Result {
    let arity = program.arity();
    output.write_str(SUPPORT)?;
    declaration(output, "vav-implementation", arity, false)?;
    output.write_str("VavBool\n  := ")?;
    expression(&program.lower().body, output)?;
    output.write_str("\n\n")?;
    declaration(output, "vav-expected", arity, false)?;
    output.write_str("VavBool\n  := ")?;
    cases(program, 0, &mut [false; MAX_ARITY], false, output)?;
    output.write_str("\n\n")?;
    declaration(output, "vav-agreement", arity, false)?;
    application(output, "vav-implementation", arity, false)?;
    output.write_str(" =_{VavBool} ")?;
    application(output, "vav-expected", arity, false)?;
    output.write_str("\n  := ")?;
    cases(program, 0, &mut [false; MAX_ARITY], true, output)?;
    output.write_str("\n\n")?;
    declaration(output, "vav-on-endpoints", arity, true)?;
    output.write_str("VavBool\n  := ")?;
    application(output, "vav-implementation", arity, true)?;
    output.write_str("\n\n")?;
    declaration(output, "vav-endpoint-agreement", arity, true)?;
    output.write_str("vav-on-endpoints")?;
    for index in 0..arity {
        write!(output, " t{index}")?;
    }
    output.write_str(" =_{VavBool} ")?;
    application(output, "vav-expected", arity, true)?;
    output.write_str("\n  := ")?;
    application(output, "vav-agreement", arity, true)?;
    output.write_char('\n')
}
