//! Elaborated sequence text executes on the store as its surface meaning.

use proptest::prelude::*;
use vav::{
    owned::{
        Operation, Pure,
        sequence::{First, Source, Tail},
    },
    surface::Sequence,
};
use vave::{
    continuation::sequence::{Prepared, Progress, Stop},
    desc::{self, prepared::Limits},
};

const ROOM: Limits = Limits {
    prefix: 16,
    trace: 64,
};

/// The key of the only resource a fresh store allocates.
const KEY: usize = 0;

/// Boolean syntax over numbered slots, with the entry-only position tests.
#[derive(Clone, Debug)]
enum Formula {
    Literal(bool),
    Slot(usize),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    If(Box<Formula>, Box<Formula>, Box<Formula>),
    First,
    Last,
}

/// How a formula is parenthesized; both spellings denote the same tree.
#[derive(Clone, Copy, Debug)]
enum Parens {
    /// Every `!` operand and every `&&` and `||` is parenthesized.
    Full,
    /// Only where Rust precedence requires it.
    Minimal,
}

/// The position of an entry within its record.
#[derive(Clone, Copy)]
struct At {
    index: usize,
    length: usize,
}

/// Conditions and consumers test no position.
const NOWHERE: At = At {
    index: 0,
    length: 0,
};

impl Formula {
    fn render(&self, slots: &[String], parens: Parens) -> String {
        match parens {
            Parens::Full => self.full(slots),
            Parens::Minimal => self.minimal(slots),
        }
    }

    fn full(&self, slots: &[String]) -> String {
        match self {
            Self::Literal(value) => value.to_string(),
            Self::Slot(slot) => slots[*slot].clone(),
            Self::Not(inner) => format!("!({})", inner.full(slots)),
            Self::And(left, right) => format!("({} && {})", left.full(slots), right.full(slots)),
            Self::Or(left, right) => format!("({} || {})", left.full(slots), right.full(slots)),
            Self::If(condition, yes, no) => format!(
                "if {} {{ {} }} else {{ {} }}",
                condition.full(slots),
                yes.full(slots),
                no.full(slots)
            ),
            Self::First => "is_first()".into(),
            Self::Last => "is_last()".into(),
        }
    }

    /// Rust binds `!` tighter than `&&`, and `&&` tighter than `||`.
    fn precedence(&self) -> u8 {
        match self {
            Self::Or(..) => 1,
            Self::And(..) => 2,
            Self::Not(_) => 3,
            _ => 4,
        }
    }

    fn minimal(&self, slots: &[String]) -> String {
        match self {
            Self::Not(inner) => format!("!{}", inner.operand(slots, 3)),
            // Both operators associate to the left: an equal right operand is grouped.
            Self::And(left, right) => {
                format!("{} && {}", left.leading(slots, 2), right.operand(slots, 3))
            }
            Self::Or(left, right) => {
                format!("{} || {}", left.leading(slots, 1), right.operand(slots, 2))
            }
            Self::If(condition, yes, no) => format!(
                "if {} {{ {} }} else {{ {} }}",
                condition.minimal(slots),
                yes.minimal(slots),
                no.minimal(slots)
            ),
            leaf => leaf.full(slots),
        }
    }

    /// An operand, grouped only when it binds looser than its position requires.
    fn operand(&self, slots: &[String], required: u8) -> String {
        if self.precedence() < required {
            format!("({})", self.minimal(slots))
        } else {
            self.minimal(slots)
        }
    }

    /// A left operand. A leading `if` would end an arm body or a block statement.
    fn leading(&self, slots: &[String], required: u8) -> String {
        match self {
            Self::If(..) => format!("({})", self.minimal(slots)),
            _ => self.operand(slots, required),
        }
    }

    fn evaluate(&self, slots: &[bool], at: At) -> bool {
        match self {
            Self::Literal(value) => *value,
            Self::Slot(slot) => slots[*slot],
            Self::Not(inner) => !inner.evaluate(slots, at),
            Self::And(left, right) => left.evaluate(slots, at) && right.evaluate(slots, at),
            Self::Or(left, right) => left.evaluate(slots, at) || right.evaluate(slots, at),
            Self::If(condition, yes, no) => {
                if condition.evaluate(slots, at) {
                    yes.evaluate(slots, at)
                } else {
                    no.evaluate(slots, at)
                }
            }
            Self::First => at.index == 0,
            Self::Last => at.index + 1 == at.length,
        }
    }
}

/// Formulas nested at most `depth` operators deep; `positions` admits the entry tests.
fn formula(slots: usize, positions: bool, depth: u32) -> BoxedStrategy<Formula> {
    let mut leaves = vec![
        any::<bool>().prop_map(Formula::Literal).boxed(),
        (0..slots).prop_map(Formula::Slot).boxed(),
    ];
    if positions {
        leaves.push(Just(Formula::First).boxed());
        leaves.push(Just(Formula::Last).boxed());
    }
    proptest::strategy::Union::new(leaves)
        .prop_recursive(depth, 16, 3, |inner| {
            // Binary operators dominate, so `&&` and `||` often meet unparenthesized.
            prop_oneof![
                1 => inner
                    .clone()
                    .prop_map(|formula| Formula::Not(Box::new(formula))),
                2 => (inner.clone(), inner.clone())
                    .prop_map(|(left, right)| Formula::And(Box::new(left), Box::new(right))),
                2 => (inner.clone(), inner.clone())
                    .prop_map(|(left, right)| Formula::Or(Box::new(left), Box::new(right))),
                1 => (inner.clone(), inner.clone(), inner).prop_map(|(condition, yes, no)| {
                    Formula::If(Box::new(condition), Box::new(yes), Box::new(no))
                }),
            ]
        })
        .boxed()
}

fn parens() -> impl Strategy<Value = Parens> {
    prop_oneof![Just(Parens::Full), Just(Parens::Minimal)]
}

/// How a tail's argument is written around its condition.
#[derive(Clone, Debug)]
enum Form {
    /// The condition itself.
    Direct,
    /// A labeled record of this positive length whose entries are the label.
    Record(usize),
    /// A record of length one when the label holds and empty otherwise; the one
    /// entry is the label and the empty case is false, so it selects the label.
    Dependent,
    /// A labeled record whose entry may test its position and whose length may
    /// depend on the label.
    Entries {
        /// Slots: the label, then the inputs.
        entry: Formula,
        when_false: usize,
        when_true: usize,
        empty: bool,
        /// Slots: the first entry, then the last.
        ends: Formula,
    },
}

/// One invocation after the first.
#[derive(Clone, Debug)]
struct Call {
    operation: Operation,
    form: Form,
    /// Slots: the consumed owner's readout, then the inputs.
    condition: Formula,
    parens: Parens,
}

impl Call {
    fn render(&self, owner: &str, inputs: &[String], parens: Parens) -> String {
        let slots: Vec<String> = core::iter::once(format!("{owner}.cursor_is_odd()"))
            .chain(inputs.iter().cloned())
            .collect();
        let condition = self.condition.render(&slots, parens);
        match &self.form {
            Form::Direct => condition,
            Form::Record(length) => format!(
                "{{ let label = {condition};
                   match [label; {length}] {{ [] => false, [first, .., last] => first && last }} }}"
            ),
            // Length one exactly when the label holds; the entry repeats the label.
            Form::Dependent => format!(
                "{{ let label = {condition};
                   match [label; if label {{ 1 }} else {{ 0 }}] {{ [_, .., last] => last, [] => false }} }}"
            ),
            Form::Entries {
                entry,
                when_false,
                when_true,
                empty,
                ends,
            } => {
                let labeled: Vec<String> = core::iter::once("label".to_owned())
                    .chain(inputs.iter().cloned())
                    .collect();
                let length = if when_false == when_true {
                    when_false.to_string()
                } else {
                    format!("if label {{ {when_true} }} else {{ {when_false} }}")
                };
                format!(
                    "{{ let label = {condition};
                       match [{}; {length}] {{ [] => {empty}, [first, .., last] => {} }} }}",
                    entry.render(&labeled, parens),
                    ends.render(&["first".into(), "last".into()], parens)
                )
            }
        }
    }

    /// The Boolean this tail supplies to its operation, read from the formulas alone.
    fn select(&self, readout: bool, inputs: &[bool]) -> bool {
        let observed: Vec<bool> = core::iter::once(readout)
            .chain(inputs.iter().copied())
            .collect();
        let label = self.condition.evaluate(&observed, NOWHERE);
        let Form::Entries {
            entry,
            when_false,
            when_true,
            empty,
            ends,
        } = &self.form
        else {
            return label;
        };
        let length = if label { *when_true } else { *when_false };
        if length == 0 {
            return *empty;
        }
        let slots: Vec<bool> = core::iter::once(label)
            .chain(inputs.iter().copied())
            .collect();
        let at = |index| entry.evaluate(&slots, At { index, length });
        ends.evaluate(&[at(0), at(length - 1)], NOWHERE)
    }
}

fn operation() -> impl Strategy<Value = Operation> {
    // Mostly appends, so stops fall at varied stages, usually with tails behind them.
    prop_oneof![
        6 => Just(Operation::Append),
        1 => Just(Operation::RefuseAfterAppend),
        1 => Just(Operation::FaultAfterAppend),
    ]
}

fn method(operation: Operation) -> &'static str {
    match operation {
        Operation::Append => "append",
        Operation::RefuseAfterAppend => "refuse_after_append",
        Operation::FaultAfterAppend => "fault_after_append",
    }
}

/// The stop an operation reports after writing; an append stops nothing.
fn ending(operation: Operation) -> Stop {
    match operation {
        Operation::Append => Stop::Completed,
        Operation::RefuseAfterAppend => Stop::Refused,
        Operation::FaultAfterAppend => Stop::Faulted,
    }
}

/// The event that follows the last write of a run that stopped after writing.
fn terminal(stop: Stop) -> Option<desc::Event> {
    match stop {
        Stop::Completed => None,
        Stop::Refused => Some(desc::Event::RefuseDomain),
        Stop::Faulted => Some(desc::Event::Fault),
    }
}

fn call(inputs: usize) -> impl Strategy<Value = Call> {
    let slots = inputs + 1;
    // Every text fits the budgets: a direct condition of depth 3 spends at most 56 of a
    // statement's 64 operator tokens, a record of depth-2 formulas at most 47, and four
    // tails stay below 1,024 tokens.
    let shaped = prop_oneof![
        1 => formula(slots, false, 3).prop_map(|condition| (Form::Direct, condition)),
        1 => (1usize..4, formula(slots, false, 2))
            .prop_map(|(length, condition)| (Form::Record(length), condition)),
        1 => formula(slots, false, 2).prop_map(|condition| (Form::Dependent, condition)),
        2 => (
            formula(slots, true, 2),
            0usize..4,
            0usize..4,
            any::<bool>(),
            formula(2, false, 2),
            formula(slots, false, 2),
        )
            .prop_map(|(entry, when_false, when_true, empty, ends, condition)| {
                let form = Form::Entries {
                    entry,
                    when_false,
                    when_true,
                    empty,
                    ends,
                };
                (form, condition)
            }),
    ];
    (operation(), shaped, parens()).prop_map(|(operation, (form, condition), parens)| Call {
        operation,
        form,
        condition,
        parens,
    })
}

/// The first argument precedes every return: a literal or an input.
#[derive(Clone, Copy, Debug)]
enum Argument {
    Literal(bool),
    Input(usize),
}

/// A sequence of up to the grammar's seven inputs, and the resource it runs on.
#[derive(Clone, Debug)]
struct Case {
    values: Vec<bool>,
    first: (Operation, Argument),
    calls: Vec<Call>,
    /// Writes on the resource before the sequence starts, shifting every parity.
    seeded: u64,
}

fn case() -> impl Strategy<Value = Case> {
    (0usize..=7).prop_flat_map(|inputs| {
        let literal = any::<bool>().prop_map(Argument::Literal);
        let argument = if inputs == 0 {
            literal.boxed()
        } else {
            prop_oneof![literal, (0..inputs).prop_map(Argument::Input)].boxed()
        };
        (
            proptest::collection::vec(any::<bool>(), inputs),
            (operation(), argument),
            proptest::collection::vec(call(inputs), 0..5),
            0u64..3,
        )
            .prop_map(|(values, first, calls, seeded)| Case {
                values,
                first,
                calls,
                seeded,
            })
    })
}

/// What a run shows on the store.
#[derive(Debug, PartialEq)]
struct Run {
    stop: Stop,
    /// The zero-based invocation that stopped the run, or the last one.
    stage: usize,
    receipts: usize,
    /// The whole store trace, seeded writes included.
    trace: Vec<desc::Event>,
    /// The prefix the returned owner sees; a fault returns no owner.
    prefix: Option<Vec<bool>>,
}

impl Case {
    fn invocations(&self) -> usize {
        self.calls.len() + 1
    }

    /// The text; `parens` overrides each call's own spelling.
    fn text(&self, parens: Option<Parens>) -> String {
        let names: Vec<String> = (0..self.values.len())
            .map(|index| format!("p{index}"))
            .collect();
        let parameters: String = names
            .iter()
            .map(|name| format!(", {name}: ::core::primitive::bool"))
            .collect();
        let (operation, argument) = self.first;
        let argument = match argument {
            Argument::Literal(value) => value.to_string(),
            Argument::Input(index) => names[index].clone(),
        };
        let mut body = format!("let o0 = input.{}({argument});\n", method(operation));
        for (index, call) in self.calls.iter().enumerate() {
            let owner = format!("o{index}");
            body.push_str(&format!(
                "let o{} = {owner}.{}({});\n",
                index + 1,
                method(call.operation),
                call.render(&owner, &names, parens.unwrap_or(call.parens))
            ));
        }
        format!(
            "fn run(input: ::vav::owned::Owner{parameters}) -> ::vav::owned::Owner {{ {body} o{} }}",
            self.calls.len()
        )
    }

    /// The elaborated first call the text denotes.
    fn first(&self) -> First {
        let (operation, argument) = self.first;
        let argument = match argument {
            Argument::Literal(value) => Pure::Constant(value),
            Argument::Input(index) => Pure::Parameter(u8::try_from(index).unwrap()),
        };
        First {
            operation,
            argument,
        }
    }

    /// The run the formulas predict on a resource with `seeded` earlier writes.
    fn expected(&self) -> Run {
        let mut written = vec![true; self.seeded as usize];
        let (operation, argument) = self.first;
        written.push(match argument {
            Argument::Literal(value) => value,
            Argument::Input(index) => self.values[index],
        });
        let mut stop = ending(operation);
        let mut stage = 0;
        // The stopping call writes its bit; the tails behind it write nothing.
        for call in &self.calls {
            if stop != Stop::Completed {
                break;
            }
            // The readout is the parity of every bit written so far, seeded ones included.
            let readout = !written.len().is_multiple_of(2);
            written.push(call.select(readout, &self.values));
            stop = ending(call.operation);
            stage += 1;
        }
        let mut trace: Vec<desc::Event> = written
            .iter()
            .map(|&bit| desc::Event::Write { key: KEY, bit })
            .collect();
        trace.extend(terminal(stop));
        Run {
            stop,
            stage,
            receipts: stage + 1,
            trace,
            prefix: (stop != Stop::Faulted).then_some(written),
        }
    }
}

fn elaborate(text: &str) -> Sequence {
    Sequence::parse(text.parse().unwrap()).unwrap_or_else(|error| panic!("{error}: {text}"))
}

/// The Boolean an elaborated tail selects at one readout and capture.
fn selects(tail: &Tail, readout: bool, captures: &[bool]) -> bool {
    let record = tail.template().bind(&(), readout, captures).unwrap();
    tail.consumer().apply(&record)
}

/// Every capture of `inputs` Boolean inputs; input `j` is bit `j` of the row.
fn captures(inputs: usize) -> Vec<Vec<bool>> {
    (0..1usize << inputs)
        .map(|row| (0..inputs).map(|input| (row >> input) & 1 == 1).collect())
        .collect()
}

/// The first call and, per tail, the operation and its selection at every capture and readout.
fn meaning(source: &Source) -> (First, Vec<(Operation, Vec<bool>)>) {
    let captures = captures(usize::from(source.parameters));
    let tails = source
        .tails
        .iter()
        .map(|tail| {
            let table = captures
                .iter()
                .flat_map(|captures| [false, true].map(|readout| selects(tail, readout, captures)))
                .collect();
            (tail.operation(), table)
        })
        .collect();
    (source.first, tails)
}

/// Admit, capture and run on a fresh store after the case's seeded writes.
fn run(sequence: Sequence, case: &Case) -> Run {
    let allowance = case.seeded + case.invocations() as u64;
    execute(sequence, &case.values, case.seeded, allowance)
}

/// Run on a fresh resource of `allowance` writes, `seeded` of them spent first.
fn execute(sequence: Sequence, values: &[bool], seeded: u64, allowance: u64) -> Run {
    let invocations = sequence.source().tails.len() + 1;
    let captured = sequence
        .admit(invocations)
        .unwrap()
        .capture(values.to_vec())
        .unwrap();
    let plan = Prepared::new(captured).unwrap();
    let mut store = desc::Store::new().unwrap();
    let mut owner = store.allocate(allowance);
    let seed = desc::Program::new(0, vec![desc::Step::append(desc::Term::Constant(true))]).unwrap();
    for _ in 0..seeded {
        let (outcome, renewed) = store.run(&seed, owner, &[]).unwrap();
        assert_eq!(outcome.tag, desc::Tag::Ok);
        owner = renewed.unwrap();
    }
    let Progress::Stopped(execution) = plan.start(&mut store, owner, ROOM).unwrap() else {
        panic!("the limits admit every call");
    };
    Run {
        stop: execution.stop(),
        stage: execution.stage(),
        receipts: execution.receipt_count(),
        trace: store.trace().to_vec(),
        prefix: execution
            .owner()
            .map(|owner| store.view(owner).unwrap().prefix.clone()),
    }
}

#[test]
fn minimal_parentheses_follow_rust_precedence() {
    use Formula::{And, If, Not, Or, Slot};
    let slot = |index| Box::new(Slot(index));
    let slots = ["a", "b", "c"].map(String::from);
    for (formula, full, minimal) in [
        (
            Or(Box::new(And(slot(0), slot(1))), slot(2)),
            "((a && b) || c)",
            "a && b || c",
        ),
        (
            And(slot(0), Box::new(Or(slot(1), slot(2)))),
            "(a && (b || c))",
            "a && (b || c)",
        ),
        (
            And(Box::new(Or(slot(0), slot(1))), slot(2)),
            "((a || b) && c)",
            "(a || b) && c",
        ),
        (
            And(Box::new(Not(slot(0))), slot(1)),
            "(!(a) && b)",
            "!a && b",
        ),
        (
            Not(Box::new(And(slot(0), slot(1)))),
            "!((a && b))",
            "!(a && b)",
        ),
        (
            Or(Box::new(If(slot(0), slot(1), slot(2))), slot(0)),
            "(if a { b } else { c } || a)",
            "(if a { b } else { c }) || a",
        ),
    ] {
        assert_eq!(formula.render(&slots, Parens::Full), full);
        assert_eq!(formula.render(&slots, Parens::Minimal), minimal);
    }
}

#[test]
fn an_exhausted_allowance_stops_at_the_invocation_it_refuses() {
    // With `p0` set: `p0`, the negated odd readout, then the even readout or `p0`.
    let written = [true, false, true];
    for last in [
        Operation::Append,
        Operation::RefuseAfterAppend,
        Operation::FaultAfterAppend,
    ] {
        let text = format!(
            "fn run(input: ::vav::owned::Owner, p0: ::core::primitive::bool) -> ::vav::owned::Owner {{
                 let o0 = input.append(p0);
                 let o1 = o0.append(!o0.cursor_is_odd());
                 let o2 = o1.{}(o1.cursor_is_odd() || p0);
                 o2
             }}",
            method(last)
        );
        // Allowance 0 refuses invocation 0; one short refuses the last before it writes.
        for allowance in 0..=written.len() {
            let (stop, event) = if allowance < written.len() {
                (Stop::Refused, Some(desc::Event::RefuseAllowance))
            } else {
                (ending(last), terminal(ending(last)))
            };
            let stage = allowance.min(written.len() - 1);
            let prefix = written[..allowance].to_vec();
            let mut trace: Vec<desc::Event> = prefix
                .iter()
                .map(|&bit| desc::Event::Write { key: KEY, bit })
                .collect();
            trace.extend(event);
            let expected = Run {
                stop,
                stage,
                receipts: stage + 1,
                trace,
                prefix: (stop != Stop::Faulted).then_some(prefix),
            };
            let actual = execute(elaborate(&text), &[true], 0, allowance as u64);
            assert_eq!(
                actual,
                expected,
                "{} at allowance {allowance}",
                method(last)
            );
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn elaborated_text_writes_its_surface_meaning(case in case()) {
        let text = case.text(None);
        let sequence = elaborate(&text);
        // Every tail is elaborated as written, those behind a stop included.
        let source = sequence.source();
        prop_assert_eq!(source.first, case.first(), "{}", text);
        prop_assert_eq!(source.tails.len(), case.calls.len());
        // Every capture, not only the one the run below uses.
        let rows = captures(case.values.len());
        for (index, (tail, call)) in source.tails.iter().zip(&case.calls).enumerate() {
            prop_assert_eq!(tail.operation(), call.operation, "tail {}: {}", index, text);
            for values in &rows {
                for readout in [false, true] {
                    prop_assert_eq!(
                        selects(tail, readout, values),
                        call.select(readout, values),
                        "tail {} at readout {} and capture {:?}: {}", index, readout, values, text
                    );
                }
            }
        }
        prop_assert_eq!(run(sequence, &case), case.expected(), "{}", text);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn parentheses_change_neither_meaning_nor_execution(case in case()) {
        let full = case.text(Some(Parens::Full));
        let minimal = case.text(Some(Parens::Minimal));
        let (fully, sparely) = (elaborate(&full), elaborate(&minimal));
        prop_assert_eq!(meaning(fully.source()), meaning(sparely.source()), "{}\n{}", full, minimal);
        prop_assert_eq!(run(fully, &case), run(sparely, &case), "{}\n{}", full, minimal);
    }
}
