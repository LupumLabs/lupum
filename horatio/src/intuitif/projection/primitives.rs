use super::*;

impl Decoder {
    fn callback(&mut self, trait_ref: &Value, ordinal: usize, path: &str) -> Result<Value> {
        self.trait_ref(trait_ref, path, true)?;
        let impl_ref = &trait_ref["kind"]["TraitImpl"];
        let impl_row = self.lookup("trait_impls", &impl_ref["id"], path)?;
        let methods = array(&impl_row["methods"], None, path)?;
        need(
            ordinal < methods.len(),
            Code::MissingCallback,
            path,
            ordinal.to_string(),
        )?;
        let method = &methods[ordinal];
        object(method, &["params", "skip_binder", "kind"], path)?;
        let (kind, membership) = variant(&method["kind"], path)?;
        let decl = &trait_ref["trait_decl_ref"]["skip_binder"];
        need(
            kind == "TraitMethod" && *membership == projected!(self.payload, [decl["id"], ordinal]),
            Code::CallbackBinding,
            path,
            "wrong trait method",
        )?;
        let args = erase_regions(
            &self.substitute(&method["skip_binder"]["generics"], &impl_ref["generics"])?,
            &self.payload,
        )?;
        let index = self.add_instance(&method["skip_binder"]["id"], &args, path)?;
        let expected = self.payload.copy(&self.instances[index]["identity"])?;
        let callable = self.lookup("fun_decls", &method["skip_binder"]["id"], path)?;
        let source = self.substitute(&callable["src"], &args)?;
        need(
            exact(&source, &["TraitImpl"]),
            Code::CallbackBinding,
            path,
            "method lacks TraitImpl source",
        )?;
        let source = &source["TraitImpl"];
        need(
            source["impl_ref"]["id"] == impl_ref["id"]
                && self.canonical_args(&source["impl_ref"]["generics"])?
                    == self.canonical_args(&impl_ref["generics"])?
                && source["trait_ref"]["id"] == decl["id"]
                && self.canonical_args(&source["trait_ref"]["generics"])?
                    == self.canonical_args(&decl["generics"])?
                && source["item_id"] == projected!(self.payload, {"Method":ordinal}),
            Code::CallbackBinding,
            path,
            "method/source/trait instance differs",
        )?;
        Ok(
            projected!(self.payload, {"target":index,"expected":expected,"arguments":array(&expected["signature"]["inputs"],None,path)?.iter().enumerate().map(|(i,ty)|Ok(projected!(self.payload, {"ty":ty,"payload":{"callbackArgument":i}}))).collect::<Result<Vec<_>>>()?,"destination":{"ty":expected["signature"]["output"],"payload":{"callbackReturn":true}},"payload":{"traitInstance":self.canonical_trait(trait_ref)?,"method":ordinal}}),
        )
    }
    fn adt(&self, name: &str, types: &[Value]) -> Result<Value> {
        let mut args = empty_args(0);
        args["types"] = projected!(self.payload, types);
        Ok(projected!(self.payload, {"Adt":{"id":self.named_nominal(name)?,"generics":args}}))
    }
    pub(super) fn opaque(
        &mut self,
        row: &Value,
        args: &Value,
        identity: &Value,
        path: &str,
    ) -> Result<Value> {
        let named = identity["name"].as_str().unwrap_or_default();
        let sig = &identity["signature"];
        let types = array(&identity["genericArgs"]["types"], None, path)?;
        let consts = array(&identity["genericArgs"]["const_generics"], None, path)?;
        let refs = array(&args["trait_refs"], None, path)?;
        let reference = |ty: Value| -> Result<Value> {
            Ok(projected!(self.payload, {"Ref":["Erased",ty,"Shared"]}))
        };
        let mut callbacks = Vec::new();
        need(
            named.starts_with("core::") && row["item_meta"]["opacity"] == "Foreign",
            Code::UncontractedOpaque,
            path,
            named,
        )?;
        match named {
            "core::slice::{impl}::len" | "core::slice::{impl}::is_empty" => {
                need(
                    types.len() == 1 && consts.is_empty() && refs.is_empty(),
                    Code::PrimitiveInstance,
                    path,
                    if named.ends_with("::len") {
                        "slice len binding"
                    } else {
                        "slice is_empty binding"
                    },
                )?;
                let output = if named.ends_with("::len") {
                    usize_ty()
                } else {
                    bool_ty()
                };
                need(
                    *sig == projected!(self.payload, {"inputs":[reference(projected!(self.payload, {"Slice":types[0]}))?],"output":output}),
                    Code::PrimitiveInstance,
                    path,
                    if named.ends_with("::len") {
                        "slice len binding"
                    } else {
                        "slice is_empty binding"
                    },
                )?;
            }
            "core::num::{impl}::checked_add" | "core::num::{impl}::checked_mul" => {
                need(
                    types.is_empty()
                        && consts.is_empty()
                        && refs.is_empty()
                        && sig["inputs"] == projected!(self.payload, [usize_ty(), usize_ty()])
                        && Self::type_name(&sig["output"]) == Some("core::option::Option")
                        && sig["output"]["Adt"]["generics"]["types"]
                            == projected!(self.payload, [usize_ty()]),
                    Code::PrimitiveInstance,
                    path,
                    "checked usize arithmetic binding",
                )?;
            }
            "core::result::{impl}::branch" => {
                need(
                    types.len() == 2 && consts.is_empty() && refs.is_empty(),
                    Code::PrimitiveInstance,
                    path,
                    "Result branch arity",
                )?;
                let residual = self.adt(
                    "core::result::Result",
                    &[
                        self.adt("core::convert::Infallible", &[])?,
                        self.payload.copy(&types[1])?,
                    ],
                )?;
                need(
                    *sig == projected!(self.payload, {"inputs":[self.adt("core::result::Result",types)?],"output":self.adt("core::ops::control_flow::ControlFlow",&[residual,self.payload.copy(&types[0])?])?}),
                    Code::PrimitiveInstance,
                    path,
                    "Result branch exact signature",
                )?;
            }
            "core::result::{impl}::from_residual" => {
                need(
                    types.len() == 3 && consts.is_empty() && refs.len() == 1,
                    Code::PrimitiveInstance,
                    path,
                    "Result from_residual generic binding",
                )?;
                need(
                    *sig == projected!(self.payload, {"inputs":[self.adt("core::result::Result",&[self.adt("core::convert::Infallible",&[])?,self.payload.copy(&types[1])?])?],"output":self.adt("core::result::Result",&[self.payload.copy(&types[0])?,self.payload.copy(&types[2])?])?}),
                    Code::PrimitiveInstance,
                    path,
                    "Result from_residual exact signature",
                )?;
                let trait_ref = self.canonical_trait(&refs[0])?;
                need(
                    trait_ref["trait"] == "core::convert::From"
                        && trait_ref["arguments"]["types"]
                            == projected!(self.payload, [types[2], types[1]]),
                    Code::PrimitiveInstance,
                    path,
                    "wrong From callback instance",
                )?;
                callbacks.push(self.callback(&refs[0], 0, &format!("{path}.From.from"))?);
            }
            "core::convert::{impl}::from" => {
                need(
                    types.len() == 1
                        && consts.is_empty()
                        && refs.is_empty()
                        && *sig == projected!(self.payload, {"inputs":types,"output":types[0]})
                        && identity["traitBindings"]["trait"] == "core::convert::From"
                        && identity["traitBindings"]["traitArgs"]["types"]
                            == projected!(self.payload, [types[0], types[0]]),
                    Code::PrimitiveInstance,
                    path,
                    "identity From binding",
                )?;
            }
            "core::num::{impl}::MAX" => {
                let global = self.lookup("global_decls", &row["is_global_initializer"], path)?;
                need(
                    types.is_empty()
                        && consts.is_empty()
                        && refs.is_empty()
                        && *sig == projected!(self.payload, {"inputs":[],"output":usize_ty()})
                        && global["global_kind"] == "NamedConst"
                        && global["ty"] == usize_ty()
                        && name(&global["item_meta"]) == named
                        && self.provenance(&global)?
                            == self.without(&identity["provenance"], &["fullName"])?,
                    Code::PrimitiveInstance,
                    path,
                    "exact usize MAX initializer binding",
                )?;
            }
            "core::array::{impl}::index" | "core::slice::index::{impl}::index" => {
                let bindings = &identity["traitBindings"];
                let trait_name = bindings["trait"].as_str().unwrap_or_default();
                if trait_name == "core::ops::index::Index" {
                    need(
                        types.len() == 3
                            && refs.len() == 1
                            && types[2] == projected!(self.payload, {"Slice":types[0]}),
                        Code::PrimitiveInstance,
                        path,
                        "Index element/output binding",
                    )?;
                    let range_name = Self::type_name(&types[1]).unwrap_or_default();
                    need(
                        ["core::ops::range::Range", "core::ops::range::RangeTo"]
                            .contains(&range_name)
                            && types[1]["Adt"]["generics"]["types"]
                                == projected!(self.payload, [usize_ty()]),
                        Code::PrimitiveInstance,
                        path,
                        "Index range must be exact usize range",
                    )?;
                    let container = if named == "core::array::{impl}::index" {
                        need(
                            consts.len() == 1
                                && consts[0]["kind"]
                                    == projected!(self.payload, {"Literal":{"Scalar":{"Unsigned":["Usize","2"]}}})
                                && Self::type_name(&types[0]) == Some("intuitif::catalog::Probe")
                                && range_name == "core::ops::range::Range",
                            Code::PrimitiveInstance,
                            path,
                            "only captured [Probe;2]/Range instance is contracted",
                        )?;
                        projected!(self.payload, {"Array":[types[0],consts[0]]})
                    } else {
                        need(
                            consts.is_empty()
                                && ((types[0] == bool_ty()
                                    && range_name == "core::ops::range::RangeTo")
                                    || (Self::type_name(&types[0])
                                        == Some("intuitif::catalog::Probe")
                                        && range_name == "core::ops::range::Range")),
                            Code::PrimitiveInstance,
                            path,
                            "only exact Probe/Range and Bool/RangeTo slice instances are contracted",
                        )?;
                        projected!(self.payload, {"Slice":types[0]})
                    };
                    need(
                        *sig == projected!(self.payload, {"inputs":[reference(self.payload.copy(&container)?)?,types[1]],"output":reference(self.payload.copy(&types[2])?)?})
                            && bindings["traitArgs"]["types"]
                                == projected!(self.payload, [container, types[1], types[2]]),
                        Code::PrimitiveInstance,
                        path,
                        "Index signature/trait binding differs",
                    )?;
                    callbacks.push(self.callback(
                        &refs[0],
                        if named.starts_with("core::array") {
                            0
                        } else {
                            4
                        },
                        &format!("{path}.index-callback"),
                    )?);
                } else if trait_name == "core::slice::index::SliceIndex" {
                    need(
                        types.len() == 1 && consts.is_empty() && refs.is_empty(),
                        Code::PrimitiveInstance,
                        path,
                        "SliceIndex generic binding",
                    )?;
                    let tt = array(&bindings["traitArgs"]["types"], None, path)?;
                    need(
                        tt.len() == 3
                            && tt[1..]
                                == [
                                    projected!(self.payload, {"Slice":types[0]}),
                                    projected!(self.payload, {"Slice":types[0]}),
                                ]
                            && ["core::ops::range::Range", "core::ops::range::RangeTo"]
                                .contains(&Self::type_name(&tt[0]).unwrap_or_default())
                            && tt[0]["Adt"]["generics"]["types"]
                                == projected!(self.payload, [usize_ty()]),
                        Code::PrimitiveInstance,
                        path,
                        "exact SliceIndex range binding",
                    )?;
                    need(
                        *sig == projected!(self.payload, {"inputs":[tt[0],reference(self.payload.copy(&tt[1])?)?],"output":reference(self.payload.copy(&tt[2])?)?}),
                        Code::PrimitiveInstance,
                        path,
                        "SliceIndex callback exact signature",
                    )?;
                } else {
                    return Err(Error::new(
                        Code::PrimitiveInstance,
                        path,
                        format!("uncontracted Index trait {trait_name}"),
                    ));
                }
            }
            _ => return Err(Error::new(Code::UncontractedOpaque, path, named)),
        }
        let key = projected!(self.payload, {"opaque":identity});
        self.add_contract(&key, callbacks, Vec::new())?;
        Ok(projected!(self.payload, {"opaque":key}))
    }
}
