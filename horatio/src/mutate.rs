//! Typed LLBC rewrites and their postconditions.

use serde_json::Value;

use super::graph::{count_key, definitions, redirect, references};
use super::{
    ProbeLlbc, ProductionLlbc, RecognizedDocument, Refusal, Report, RewritePlan, Rewrites,
};

impl RecognizedDocument {
    pub(super) fn rewrite(self) -> Result<Rewrites, Refusal> {
        let plan = self.plan;
        let mut production = self.document.clone();
        let mut probe = self.document;
        apply_production(&mut production, plan)?;
        apply_probe(&mut probe, plan)?;

        let production = serialize(production)?;
        let probe = serialize(probe)?;
        Ok(Rewrites {
            production: ProductionLlbc(production),
            probe: ProbeLlbc(probe),
            report: Report {
                arrow_id: plan.arrow,
                brand_id: plan.brand.node,
                redirected: plan.sanctioned_references,
            },
        })
    }
}

fn apply_production(document: &mut Value, plan: RewritePlan) -> Result<(), Refusal> {
    let replacement = serde_json::json!({
        "HashConsedValue": [
            plan.brand.node.get(),
            { "TypeVar": { "Free": plan.brand.parameter.get() } }
        ]
    });
    *marker_argument_mut(document, plan.wrapper_index)? = replacement;
    let redirected = redirect(document, plan.arrow, plan.brand.node);

    if redirected != plan.sanctioned_references.get() {
        return Err(Refusal::Postcondition(
            "redirect count changed after recognition",
        ));
    }
    if count_key(document, "FnPtr") != 0 {
        return Err(Refusal::Postcondition("an arrow node survived"));
    }
    if definitions(document, plan.arrow) != 0 || references(document, plan.arrow) != 0 {
        return Err(Refusal::Postcondition("the erased arrow id survived"));
    }
    if definitions(document, plan.brand.node) != 1 {
        return Err(Refusal::Postcondition("brand definition count changed"));
    }
    Ok(())
}

fn apply_probe(document: &mut Value, plan: RewritePlan) -> Result<(), Refusal> {
    let replacement = serde_json::json!({
        "HashConsedValue": [
            plan.arrow.get(),
            {
                "Adt": {
                    "id": { "Adt": plan.marker_declaration_id.get() },
                    "generics": {
                        "regions": [],
                        "types": [{
                            "HashConsedValue": [
                                plan.brand.node.get(),
                                { "TypeVar": { "Free": plan.brand.parameter.get() } }
                            ]
                        }],
                        "const_generics": [],
                        "trait_refs": []
                    }
                }
            }
        ]
    });
    *marker_argument_mut(document, plan.wrapper_index)? = replacement;

    if count_key(document, "FnPtr") != 0 {
        return Err(Refusal::Postcondition("the probe arrow payload survived"));
    }
    if definitions(document, plan.arrow) != 1
        || references(document, plan.arrow) != plan.sanctioned_references.get()
    {
        return Err(Refusal::Postcondition("probe arrow topology changed"));
    }
    if definitions(document, plan.brand.node) != 1 {
        return Err(Refusal::Postcondition(
            "probe brand definition count changed",
        ));
    }
    Ok(())
}

fn marker_argument_mut(document: &mut Value, wrapper_index: usize) -> Result<&mut Value, Refusal> {
    document
        .pointer_mut("/translated/type_decls")
        .and_then(|declarations| declarations.get_mut(wrapper_index))
        .and_then(|wrapper| {
            wrapper.pointer_mut("/kind/Struct/1/ty/HashConsedValue/1/Adt/generics/types/0")
        })
        .ok_or(Refusal::Postcondition("edit slot vanished"))
}

fn serialize(document: Value) -> Result<String, Refusal> {
    serde_json::to_string(&document).map_err(|error| Refusal::Document(error.to_string()))
}
