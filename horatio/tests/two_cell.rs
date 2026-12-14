//! The two-cell profile: a second `&mut u32` beside the first, and nothing wider.
//!
//! Synthetic documents follow the compiler's two-cell signature shape: one
//! signature region per reference, numbered in parameter order.

use horatio::{
    LlbcDocument, Refusal,
    contracts::{Observation, Returned, Scalar, scalar_contract},
};
use serde_json::{Value, json};

const PATH: [&str; 2] = ["example", "sample"];

#[derive(Clone, Copy)]
enum Input {
    Entry(Scalar),
    Cell(Scalar),
}

struct Nodes(u64);

impl Nodes {
    fn node(&mut self, value: Value) -> Value {
        self.0 += 1;
        json!({"HashConsedValue": [self.0, value]})
    }

    fn scalar(&mut self, scalar: Scalar) -> Value {
        self.node(match scalar {
            Scalar::Bool => json!({"Literal": "Bool"}),
            Scalar::U32 => json!({"Literal": {"UInt": "U32"}}),
        })
    }

    fn carrier(&mut self, returned: Returned) -> Value {
        match returned {
            Returned::Bool => self.scalar(Scalar::Bool),
            Returned::Result(scalar) => {
                let arguments = [self.scalar(scalar), self.scalar(scalar)];
                self.node(json!({"Adt": {"id": {"Adt": 0}, "generics": {"regions": [],
                    "types": arguments, "const_generics": [], "trait_refs": []}}}))
            }
        }
    }

    fn reference(&mut self, region: Value, scalar: Scalar) -> Value {
        let target = self.scalar(scalar);
        self.node(json!({"Ref": [region, target, "Mut"]}))
    }
}

fn function(
    id: usize,
    name: &[&str],
    inputs: Vec<Value>,
    output: Value,
    locals: Vec<Value>,
) -> Value {
    let locals: Vec<_> = locals
        .into_iter()
        .enumerate()
        .map(|(index, ty)| json!({"index": index, "name": null, "ty": ty}))
        .collect();
    json!({
        "def_id": id,
        "item_meta": {"name": name.iter().map(|part| json!({"Ident": [part, 0]})).collect::<Vec<_>>(),
            "is_local": true, "opacity": "Transparent", "attr_info": {"attributes": []}},
        "generics": {"regions": [], "types": [], "const_generics": [], "trait_clauses": [],
            "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []},
        "signature": {"is_unsafe": false, "abi": "Rust", "is_variadic": false,
            "inputs": inputs, "output": output},
        "src": "TopLevel", "is_global_initializer": null,
        "body": {"Structured": {"bound_body_regions": 1,
            "locals": {"arg_count": locals.len() - 1, "locals": locals}}}
    })
}

/// A subject with `inputs` and `returned`, and a predicate that observes `finals`.
fn document(inputs: &[Input], returned: Returned, finals: &[Scalar], isar: bool) -> Value {
    let mut nodes = Nodes(0);
    let mut cells = 0_u64;
    let (mut signature, mut body, mut regions) = (Vec::new(), Vec::new(), Vec::new());
    for input in inputs {
        match *input {
            Input::Entry(scalar) => {
                signature.push(nodes.scalar(scalar));
                body.push(nodes.scalar(scalar));
            }
            Input::Cell(scalar) => {
                signature.push(nodes.reference(json!({"Var": {"Free": cells}}), scalar));
                body.push(nodes.reference(json!({"Body": cells}), scalar));
                regions.push(json!({"index": cells}));
                cells += 1;
            }
        }
    }
    let output = nodes.carrier(returned);
    let local = nodes.carrier(returned);
    let mut subject = function(
        0,
        &PATH,
        signature,
        output,
        [local].into_iter().chain(body).collect(),
    );
    subject["generics"]["regions"] = json!(regions);
    subject["item_meta"]["attr_info"]["attributes"] = json!([{"HasPostcondition": 1}]);
    let observed = |nodes: &mut Nodes| {
        let mut values: Vec<_> = inputs
            .iter()
            .map(|input| match *input {
                Input::Entry(scalar) | Input::Cell(scalar) => nodes.scalar(scalar),
            })
            .collect();
        values.push(nodes.carrier(returned));
        values.extend(finals.iter().map(|scalar| nodes.scalar(*scalar)));
        values
    };
    let (parameters, locals) = (observed(&mut nodes), observed(&mut nodes));
    let boolean = [nodes.scalar(Scalar::Bool), nodes.scalar(Scalar::Bool)];
    let [output, local] = boolean;
    let mut predicate = function(
        1,
        &["example", "sample", "post"],
        parameters,
        output,
        [local].into_iter().chain(locals).collect(),
    );
    let mut attributes = vec![json!({"IsPostcondition": {"Fun": 0}})];
    if isar {
        let statement: String = b"lemma sample: \"True\""
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        attributes.push(json!({"Unknown": {"path": "charon::issy::isar_v2",
            "args": format!("\"0:0:{statement}\"")}}));
    }
    predicate["item_meta"]["attr_info"]["attributes"] = json!(attributes);
    predicate["src"] = json!({"Spec": {"kind": "Postcondition", "item": {"Fun": 0}}});
    let fields = [
        nodes.node(json!({"TypeVar": {"Free": 0}})),
        nodes.node(json!({"TypeVar": {"Free": 1}})),
    ];
    let types = vec![json!({
        "def_id": 0, "src": "TopLevel",
        "item_meta": {"name": [{"Ident": ["core", 0]}, {"Ident": ["result", 0]},
            {"Ident": ["Result", 0]}], "is_local": false, "opacity": "Foreign",
            "diagnostic_item": "Result"},
        "generics": {"regions": [], "types": [{"index": 0, "name": "T", "variance": "Covariant"},
            {"index": 1, "name": "E", "variance": "Covariant"}], "const_generics": [],
            "trait_clauses": [], "regions_outlive": [], "types_outlive": [],
            "trait_type_constraints": []},
        "kind": {"Enum": [
            {"id": 0, "name": "Ok", "discriminant": {"Scalar": {"Signed": ["Isize", "0"]}},
                "fields": [{"name": null, "ty": fields[0]}]},
            {"id": 1, "name": "Err", "discriminant": {"Scalar": {"Signed": ["Isize", "1"]}},
                "fields": [{"name": null, "ty": fields[1]}]}
        ]}
    })];
    json!({"charon_version": "0.1.232", "has_errors": false, "translated": {
        "options": {"preset": "Aeneas"}, "type_decls": types, "fun_decls": [subject, predicate]}})
}

fn inspect(value: &Value) -> Result<(&'static str, Vec<Observation>), Refusal> {
    let text = value.to_string();
    let context = scalar_contract(LlbcDocument::try_from(text.as_str()).unwrap(), &PATH)?;
    Ok((context.profile(), context.observations().to_vec()))
}

fn refusal(value: &Value) -> String {
    format!("{:?}", inspect(value).unwrap_err())
}

const WORD: Scalar = Scalar::U32;
const WORDS: Returned = Returned::Result(Scalar::U32);

#[test]
fn a_second_u32_cell_selects_the_two_cell_profile() {
    use Observation::{Entry, Final, Returned as Result};
    let exchange = [
        Input::Cell(WORD),
        Input::Cell(WORD),
        Input::Entry(Scalar::Bool),
    ];
    assert_eq!(
        inspect(&document(&exchange, WORDS, &[WORD, WORD], true)).unwrap(),
        (
            "u32-result-two-cell-v1",
            vec![Entry(0), Entry(1), Entry(2), Result, Final(0), Final(1)]
        )
    );
    let spaced = [
        Input::Entry(Scalar::Bool),
        Input::Cell(WORD),
        Input::Entry(WORD),
        Input::Cell(WORD),
    ];
    assert_eq!(
        inspect(&document(&spaced, WORDS, &[WORD, WORD], true))
            .unwrap()
            .1[4..],
        [Result, Final(1), Final(3)]
    );
    // One cell keeps its profile.
    let single = [Input::Cell(WORD), Input::Entry(Scalar::Bool)];
    assert_eq!(
        inspect(&document(&single, WORDS, &[WORD], true)).unwrap().0,
        "u32-result-cell-v1"
    );
}

#[test]
fn only_two_isar_u32_cells_are_admitted() {
    let exchange = [
        Input::Cell(WORD),
        Input::Cell(WORD),
        Input::Entry(Scalar::Bool),
    ];
    for (label, value, expected) in [
        (
            "predicate lacks the second final",
            document(&exchange, WORDS, &[WORD], true),
            "predicate does not match",
        ),
        (
            "predicate lacks both finals",
            document(&exchange, WORDS, &[], true),
            "predicate does not match",
        ),
        (
            "no Isar statement",
            document(&exchange, WORDS, &[WORD, WORD], false),
            "u32 observations require",
        ),
        (
            "Boolean profile",
            document(
                &[Input::Cell(Scalar::Bool), Input::Cell(Scalar::Bool)],
                Returned::Result(Scalar::Bool),
                &[Scalar::Bool, Scalar::Bool],
                true,
            ),
            "a second cell requires",
        ),
        (
            "Boolean result",
            document(
                &[Input::Cell(Scalar::Bool), Input::Cell(Scalar::Bool)],
                Returned::Bool,
                &[Scalar::Bool, Scalar::Bool],
                true,
            ),
            "a second cell requires",
        ),
        (
            "Boolean second cell",
            document(
                &[Input::Cell(WORD), Input::Cell(Scalar::Bool)],
                WORDS,
                &[WORD, Scalar::Bool],
                true,
            ),
            "u32 observations require",
        ),
        (
            "third cell",
            document(
                &[Input::Cell(WORD), Input::Cell(WORD), Input::Cell(WORD)],
                WORDS,
                &[WORD, WORD, WORD],
                true,
            ),
            "at most two mutable parameters",
        ),
    ] {
        let message = refusal(&value);
        assert!(message.contains(expected), "{label}: {message}");
    }
}

/// A labeled document change and the refusal it must produce.
type Change = (&'static str, fn(&mut Value), &'static str);

/// The signature region of input `input`.
fn binder(value: &mut Value, input: usize) -> &mut Value {
    &mut value["translated"]["fun_decls"][0]["signature"]["inputs"][input]["HashConsedValue"][1]["Ref"]
        [0]
}

#[test]
fn each_reference_has_its_own_region_in_parameter_order() {
    let exchange = [
        Input::Cell(WORD),
        Input::Cell(WORD),
        Input::Entry(Scalar::Bool),
    ];
    let base = document(&exchange, WORDS, &[WORD, WORD], true);
    inspect(&base).unwrap();
    let changes: [Change; 5] = [
        (
            "swapped binders",
            |value| {
                *binder(value, 0) = json!({"Var": {"Free": 1}});
                *binder(value, 1) = json!({"Var": {"Free": 0}});
            },
            "lifetime binder",
        ),
        (
            "shared binder",
            |value| *binder(value, 1) = json!({"Var": {"Free": 0}}),
            "lifetime binder",
        ),
        (
            "missing region",
            |value| {
                value["translated"]["fun_decls"][0]["generics"]["regions"] = json!([{"index": 0}]);
            },
            "unsupported lifetime parameters",
        ),
        (
            "misordered regions",
            |value| {
                value["translated"]["fun_decls"][0]["generics"]["regions"] =
                    json!([{"index": 1}, {"index": 0}]);
            },
            "unsupported lifetime parameters",
        ),
        (
            "body region as binder",
            |value| *binder(value, 1) = json!({"Body": 1}),
            "lifetime binder",
        ),
    ];
    for (label, change, expected) in changes {
        let mut value = base.clone();
        change(&mut value);
        let message = refusal(&value);
        assert!(message.contains(expected), "{label}: {message}");
    }
}
