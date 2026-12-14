//! The shared observation profile table, read against Horatio's context interpretation.
//!
//! `proofs/Issy/profiles.json` is one table for three readers: belle, Horatio, and the
//! Python checker. This reader builds a synthetic LLBC document for each sample
//! signature. It compares the admitted profile, carrier, entry types, and
//! observations with the row.

use horatio::{
    LlbcDocument,
    contracts::{
        Observation, Returned, Scalar,
        lifecycle::{self, Entry, outcome_contract},
        scalar_contract,
    },
};
use serde_json::{Value, json};

const TABLE: &str = include_str!("../../proofs/Issy/profiles.json");
const PATH: [&str; 2] = ["example", "sample"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Input {
    Entry(Scalar),
    Cell(Scalar),
}

impl Input {
    const fn scalar(self) -> Scalar {
        match self {
            Self::Entry(scalar) | Self::Cell(scalar) => scalar,
        }
    }
}

fn scalar(text: &str) -> Scalar {
    match text {
        "bool" => Scalar::Bool,
        "u32" => Scalar::U32,
        _ => panic!("table scalar outside the profile vocabulary: {text}"),
    }
}

fn carrier(text: &str) -> Returned {
    match text {
        "bool" => Returned::Bool,
        "Result<bool, bool>" => Returned::Result(Scalar::Bool),
        "Result<u32, u32>" => Returned::Result(Scalar::U32),
        _ => panic!("table carrier outside the profile vocabulary: {text}"),
    }
}

/// Parameters and carrier of `fn sample(name: type, ...) -> carrier`.
fn parse(signature: &str) -> (Vec<(&str, Input)>, &str) {
    let (parameters, output) = signature
        .strip_prefix("fn sample(")
        .and_then(|rest| rest.split_once(") -> "))
        .expect("table signature shape");
    let parameters = parameters
        .split(", ")
        .map(|parameter| {
            let (name, ty) = parameter.split_once(": ").expect("named parameter");
            let input = ty
                .strip_prefix("&mut ")
                .map_or_else(|| Input::Entry(scalar(ty)), |ty| Input::Cell(scalar(ty)));
            (name, input)
        })
        .collect();
    (parameters, output)
}

/// Fresh shared-node identities; the interpretation resolves each one.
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

    fn result_declaration(&mut self) -> Value {
        let fields = [
            self.node(json!({"TypeVar": {"Free": 0}})),
            self.node(json!({"TypeVar": {"Free": 1}})),
        ];
        json!({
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
        })
    }
}

fn function(
    id: usize,
    name: &[&str],
    signature: (Vec<Value>, Value),
    locals: Vec<Value>,
    regions: Value,
    attributes: Value,
    source: Value,
) -> Value {
    let (inputs, output) = signature;
    let locals: Vec<_> = locals
        .into_iter()
        .enumerate()
        .map(|(index, ty)| json!({"index": index, "name": null, "ty": ty}))
        .collect();
    json!({
        "def_id": id,
        "item_meta": {"name": name.iter().map(|part| json!({"Ident": [part, 0]})).collect::<Vec<_>>(),
            "is_local": true, "opacity": "Transparent", "attr_info": {"attributes": attributes}},
        "generics": {"regions": regions, "types": [], "const_generics": [], "trait_clauses": [],
            "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []},
        "signature": {"is_unsafe": false, "abi": "Rust", "is_variadic": false,
            "inputs": inputs, "output": output},
        "src": source, "is_global_initializer": null,
        "body": {"Structured": {"bound_body_regions": 1,
            "locals": {"arg_count": locals.len() - 1, "locals": locals}}}
    })
}

/// A compiler-shaped document whose subject has the row's signature.
///
/// Each mutable input has its own signature region, in parameter order.
fn document(inputs: &[Input], returned: Returned) -> Value {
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
    let subject = function(
        0,
        &PATH,
        (signature, output),
        [local].into_iter().chain(body).collect(),
        json!(regions),
        json!([{"HasPostcondition": 1}]),
        json!("TopLevel"),
    );
    let observed = |nodes: &mut Nodes| {
        let mut values: Vec<_> = inputs
            .iter()
            .map(|input| nodes.scalar(input.scalar()))
            .collect();
        values.push(nodes.carrier(returned));
        values.extend(
            inputs
                .iter()
                .filter_map(|input| match input {
                    Input::Cell(scalar) => Some(*scalar),
                    Input::Entry(_) => None,
                })
                .map(|scalar| nodes.scalar(scalar))
                .collect::<Vec<_>>(),
        );
        values
    };
    let (parameters, locals) = (observed(&mut nodes), observed(&mut nodes));
    let statement: String = b"lemma sample: \"True\""
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let predicate = function(
        1,
        &["example", "sample", "post"],
        (parameters, nodes.scalar(Scalar::Bool)),
        [nodes.scalar(Scalar::Bool)]
            .into_iter()
            .chain(locals)
            .collect(),
        json!([]),
        json!([{"IsPostcondition": {"Fun": 0}},
            {"Unknown": {"path": "charon::issy::isar_v2", "args": format!("\"0:0:{statement}\"")}}]),
        json!({"Spec": {"kind": "Postcondition", "item": {"Fun": 0}}}),
    );
    let types = if matches!(returned, Returned::Result(_)) {
        vec![nodes.result_declaration()]
    } else {
        Vec::new()
    };
    json!({"charon_version": "0.1.232", "has_errors": false, "translated": {
        "options": {"preset": "Aeneas"}, "type_decls": types, "fun_decls": [subject, predicate]}})
}

/// A lifecycle outcome document: `Slot`, `Option` and `Decision` at type slots 0 to 2.
fn outcome_document(entries: &[Entry]) -> Value {
    let mut nodes = Nodes(0);
    // Each field owns its node; a shared-node definition occurs once per document.
    let words: Vec<_> = (0..3).map(|_| nodes.scalar(Scalar::U32)).collect();
    let variant = |id: usize, name: &str, fields: Value| {
        json!({"id": id, "name": name, "fields": fields,
            "discriminant": {"Scalar": {"Signed": ["Isize", id.to_string()]}}})
    };
    let payload = |ty: &Value| json!([{"name": null, "ty": ty}]);
    let none: [Value; 0] = [];
    let generics = |types: Value| {
        json!({"regions": [], "types": types, "const_generics": [], "trait_clauses": [],
            "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []})
    };
    let local = |item: &str| {
        json!({"name": [{"Ident": ["issy_lifecycle", 0]}, {"Ident": ["protocol", 0]},
            {"Ident": [item, 0]}], "is_local": true, "opacity": "Transparent"})
    };
    let variable = nodes.node(json!({"TypeVar": {"Free": 0}}));
    let types = vec![
        json!({"def_id": 0, "src": "TopLevel", "item_meta": local("Slot"), "generics": generics(json!([])),
            "kind": {"Enum": [variant(0, "Free", payload(&words[0])), variant(1, "Active", payload(&words[1])),
                variant(2, "Retiring", payload(&words[2])), variant(3, "Exhausted", json!(none))]}}),
        json!({"def_id": 1, "src": "TopLevel",
            "item_meta": {"name": [{"Ident": ["core", 0]}, {"Ident": ["option", 0]}, {"Ident": ["Option", 0]}],
                "is_local": false, "opacity": "Foreign", "diagnostic_item": "Option", "lang_item": "Option"},
            "generics": generics(json!([{"index": 0, "name": "T", "variance": "Covariant"}])),
            "kind": {"Enum": [variant(0, "None", json!(none)), variant(1, "Some", payload(&variable))]}}),
        json!({"def_id": 2, "src": "TopLevel", "item_meta": local("Decision"), "generics": generics(json!([])),
            "kind": {"Enum": [variant(0, "Stale", json!(none)), variant(1, "NeedsOwner", json!(none)),
                variant(2, "Ready", json!(none))]}}),
    ];
    let adt = |nodes: &mut Nodes, id: u64, arguments: Vec<Value>| {
        nodes.node(
            json!({"Adt": {"id": {"Adt": id}, "generics": {"regions": [], "types": arguments,
            "const_generics": [], "trait_refs": []}}}),
        )
    };
    let observed = |nodes: &mut Nodes| {
        entries
            .iter()
            .map(|entry| match entry {
                Entry::Bool => nodes.scalar(Scalar::Bool),
                Entry::U32 => nodes.scalar(Scalar::U32),
                Entry::Slot => adt(nodes, 0, Vec::new()),
                Entry::Option => {
                    let word = nodes.scalar(Scalar::U32);
                    adt(nodes, 1, vec![word])
                }
            })
            .collect::<Vec<_>>()
    };
    let (inputs, body) = (observed(&mut nodes), observed(&mut nodes));
    let (output, returned) = (
        adt(&mut nodes, 2, Vec::new()),
        adt(&mut nodes, 2, Vec::new()),
    );
    let subject = function(
        0,
        &["issy_lifecycle", "sample"],
        (inputs, output),
        [returned].into_iter().chain(body).collect(),
        json!([]),
        json!([{"HasPostcondition": 1}]),
        json!("TopLevel"),
    );
    let with_decision = |nodes: &mut Nodes| {
        let mut values = observed(nodes);
        values.push(adt(nodes, 2, Vec::new()));
        values
    };
    let (parameters, locals) = (with_decision(&mut nodes), with_decision(&mut nodes));
    let statement: String = b"lemma sample: \"True\""
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let predicate = function(
        1,
        &["issy_lifecycle", "sample", "post"],
        (parameters, nodes.scalar(Scalar::Bool)),
        [nodes.scalar(Scalar::Bool)]
            .into_iter()
            .chain(locals)
            .collect(),
        json!([]),
        json!([{"IsPostcondition": {"Fun": 0}},
            {"Unknown": {"path": "charon::issy::isar_v2", "args": format!("\"0:0:{statement}\"")}}]),
        json!({"Spec": {"kind": "Postcondition", "item": {"Fun": 0}}}),
    );
    json!({"charon_version": "0.1.232", "has_errors": false, "translated": {
        "crate_name": "issy_lifecycle", "options": {"preset": "Aeneas"}, "type_decls": types,
        "fun_decls": [subject, predicate], "global_decls": [], "trait_decls": [], "trait_impls": []}})
}

/// The lifecycle outcome row, read through `outcome_contract`.
fn outcome_row(row: &Value) {
    let (parameters, output) = row["signature"]
        .as_str()
        .and_then(|signature| signature.strip_prefix("fn sample("))
        .and_then(|rest| rest.split_once(") -> "))
        .expect("table signature shape");
    assert_eq!(output, row["carrier"], "carrier differs from its signature");
    assert_eq!(
        (output, row["cells"].as_u64(), &row["cell_scalar"]),
        ("Decision", Some(0), &Value::Null)
    );
    let parameters: Vec<_> = parameters
        .split(", ")
        .map(|parameter| {
            let (name, ty) = parameter.split_once(": ").expect("named parameter");
            let entry = match ty {
                "bool" => Entry::Bool,
                "u32" => Entry::U32,
                "Slot" => Entry::Slot,
                "Option<u32>" => Entry::Option,
                _ => panic!("table type outside the outcome vocabulary: {ty}"),
            };
            (name, entry)
        })
        .collect();
    let entries: Vec<_> = parameters.iter().map(|(_, entry)| *entry).collect();
    let text = outcome_document(&entries).to_string();
    let context = outcome_contract(
        LlbcDocument::try_from(text.as_str()).unwrap(),
        &["issy_lifecycle", "sample"],
    )
    .unwrap_or_else(|refusal| panic!("{}: {refusal:?}", lifecycle::PROFILE));
    assert_eq!(context.entries(), entries);
    // The scalar interpretation refuses every outcome signature.
    assert!(
        scalar_contract(
            LlbcDocument::try_from(text.as_str()).unwrap(),
            &["issy_lifecycle", "sample"]
        )
        .is_err()
    );
    assert_eq!(
        serde_json::to_value(context.observations()).unwrap(),
        row["observations"]
    );
    let spellings: Vec<_> = context
        .observations()
        .iter()
        .map(|observation| match observation {
            Observation::Entry(index) => format!("entry_{}", parameters[*index].0),
            Observation::Returned => String::from("returned"),
            Observation::Final(_) => panic!("an outcome context has no final observation"),
        })
        .collect();
    assert_eq!(serde_json::to_value(spellings).unwrap(), row["spellings"]);
}

#[test]
fn horatio_derives_each_table_row_from_its_signature() {
    let table: Value = serde_json::from_str(TABLE).unwrap();
    assert_eq!(table["schema"], "issy-observation-profiles-v1");
    let rows = table["profiles"].as_array().unwrap();
    let mut seen = Vec::new();
    for row in rows {
        let id = row["profile"].as_str().unwrap();
        assert!(!seen.contains(&id), "duplicate profile row {id}");
        seen.push(id);
        if id == lifecycle::PROFILE {
            assert!(row.get("pending").is_none(), "{id}");
            outcome_row(row);
            continue;
        }
        let (parameters, output) = parse(row["signature"].as_str().unwrap());
        assert_eq!(
            output, row["carrier"],
            "{id}: carrier differs from its signature"
        );
        let returned = carrier(output);
        let inputs: Vec<_> = parameters.iter().map(|(_, input)| *input).collect();
        let text = document(&inputs, returned).to_string();
        let admitted = scalar_contract(LlbcDocument::try_from(text.as_str()).unwrap(), &PATH);
        // A row names the readers that do not admit it yet; they must refuse it.
        if pending(row, "horatio") {
            assert!(admitted.is_err(), "{id}: pending row admitted");
            continue;
        }
        let context = admitted.unwrap_or_else(|refusal| panic!("{id}: {refusal:?}"));
        assert_eq!(context.profile(), id);
        assert_eq!(context.returned(), returned, "{id}");
        let entries: Vec<_> = inputs.iter().map(|input| input.scalar()).collect();
        assert_eq!(context.entries(), entries, "{id}");
        assert_eq!(
            serde_json::to_value(context.observations()).unwrap(),
            row["observations"],
            "{id}"
        );
        let finals: Vec<_> = context
            .observations()
            .iter()
            .filter_map(|observation| match observation {
                Observation::Final(index) => Some(*index),
                _ => None,
            })
            .collect();
        assert_eq!(finals.len() as u64, row["cells"].as_u64().unwrap(), "{id}");
        for index in finals {
            assert_eq!(
                Some(entries[index]),
                row["cell_scalar"].as_str().map(scalar),
                "{id}"
            );
        }
        // The row's spellings name its observations by compiler parameter name.
        let spellings: Vec<_> = context
            .observations()
            .iter()
            .map(|observation| match observation {
                Observation::Entry(index) => format!("entry_{}", parameters[*index].0),
                Observation::Returned => String::from("returned"),
                Observation::Final(index) => format!("final_{}", parameters[*index].0),
            })
            .collect();
        assert_eq!(
            serde_json::to_value(spellings).unwrap(),
            row["spellings"],
            "{id}"
        );
    }
}

fn pending(row: &Value, reader: &str) -> bool {
    row.get("pending")
        .and_then(Value::as_array)
        .is_some_and(|readers| readers.iter().any(|name| name == reader))
}
