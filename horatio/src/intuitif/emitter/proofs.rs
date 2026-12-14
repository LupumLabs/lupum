use super::*;

impl Emitter<'_> {
    pub(super) fn emit_proofs(
        &mut self,
        callables: &[String],
        contracts: &[String],
        entries: &[String],
        rank_facts: Vec<String>,
    ) -> Result<()> {
        let p = self.projection;
        for c in array(&p["callables"], None, "emitter")? {
            let i = &c["instance"];
            let position = callables
                .iter()
                .position(|name| name == &format!("callable_{i}"));
            self.theorem(
                &format!("callableMember_{i}"),
                &format!("callable_{i} ∈ presented.callables"),
                &membership(position, callables)?,
            );
        }
        for (i, _) in array(&p["contracts"], None, "emitter")?.iter().enumerate() {
            let position = contracts
                .iter()
                .position(|name| name == &format!("contract_{i}"));
            self.theorem(
                &format!("contractMember_{i}"),
                &format!("contract_{i} ∈ primitives.contracts"),
                &membership(position, contracts)?,
            );
        }
        let root = &p["scope"]["root"];
        self.theorem(
            "scopeBinding",
            "ScopeValid presented certificate",
            &format!("by\n  exact ⟨rfl, ⟨callable_{root}, callableMember_{root}, rfl, rfl⟩⟩"),
        );
        self.proofs.extend(rank_facts);
        let numeric_ids = list(
            array(&p["summary"], None, "emitter")?
                .iter()
                .map(|x| x["instance"].to_string()),
        );
        self.theorem(
            "summaryIdsDistinct",
            &format!("({numeric_ids} : List Nat).Nodup"),
            "by decide +kernel",
        );
        let order = self.plan.identity.order.clone();
        let ordered_ids = list(
            order
                .iter()
                .map(|i| p["callables"][*i]["instance"].to_string()),
        );
        self.theorem("callableTable","CallableTableValid presented",&format!("by\n  constructor\n  · change {ordered_ids}.Nodup\n    decide +kernel\n  · exact identityDistinct"));
        let mut callbacks = Vec::new();
        for contract in array(&p["contracts"], None, "emitter")? {
            let mut labels = Vec::new();
            let mut proofs = Vec::new();
            for site in array(&contract["callbacks"], None, "emitter")? {
                labels.push(self.sites[&canonical(site)?].clone());
                proofs.push(self.site_valid(site)?);
            }
            callbacks.push(all_members(&labels, &proofs));
        }
        self.theorem(
            "primitiveRegistry",
            "RegistryValid presented primitives",
            &format!(
                "⟨primitiveDistinct, {}⟩",
                all_members(
                    contracts,
                    &self
                        .plan
                        .primitive
                        .order
                        .iter()
                        .map(|i| callbacks[*i].clone())
                        .collect::<Vec<_>>()
                )
            ),
        );
        let mut bodies = Vec::new();
        for c in array(&p["callables"], None, "emitter")? {
            let i = &c["instance"];
            let body = &c["body"];
            let proof = if body.get("structured").is_some() {
                format!(
                    "BodyGood.structured rfl {}",
                    self.statement_good(&body["structured"], 0)?
                )
            } else {
                let k = self.contract_index(&body["opaque"])?;
                format!("BodyGood.opaque rfl rfl ⟨contract_{k}, contractMember_{k}, rfl⟩")
            };
            bodies.push(self.theorem(
                &format!("bodyGood_{i}"),
                &format!("BodyGood presented primitives callable_{i}"),
                &proof,
            ));
        }
        self.theorem(
            "structuredBody",
            "StructuredBodiesValid presented primitives",
            &format!(
                "StructuredBodiesValid_of_bodyGood {}",
                all_members(
                    callables,
                    &order.iter().map(|i| bodies[*i].clone()).collect::<Vec<_>>()
                )
            ),
        );
        let entry_proofs = array(&p["summary"], None, "emitter")?
            .iter()
            .map(|x| {
                format!(
                    "⟨rfl, ⟨callable_{}, callableMember_{}, rfl⟩⟩",
                    x["instance"], x["instance"]
                )
            })
            .collect::<Vec<_>>();
        let callable_summary = order
            .iter()
            .map(|position| {
                let i = &p["callables"][*position]["instance"];
                let index = i.as_u64().and_then(|v| usize::try_from(v).ok());
                membership(index, entries).map(|member| format!("⟨entry_{i}, {member}, rfl, rfl⟩"))
            })
            .collect::<Result<Vec<_>>>()?;
        self.theorem("summaryBinding","SummaryValid presented certificate",&format!("by\n  refine ⟨?_, {}, {}⟩\n  apply nodup_of_observations (fun value => value.1)\n  exact summaryIdsDistinct",all_members(entries,&entry_proofs),all_members(callables,&callable_summary)));
        for summary in array(&p["summary"], None, "emitter")? {
            let i = &summary["instance"];
            let positive = &summary["mayEnter"];
            self.theorem(
                &format!("summary_{i}"),
                &format!("summary certificate {i} = {positive}"),
                "by rfl",
            );
            if *positive == false {
                self.theorem(
                    &format!("excluded_{i}"),
                    &format!("summary certificate {i} = true → False"),
                    &format!("by\n  rw [summary_{i}]\n  intro impossible\n  cases impossible"),
                );
            }
        }
        let mut bounds = Vec::new();
        let mut services = Vec::new();
        for c in array(&p["callables"], None, "emitter")? {
            let i = &c["instance"];
            let index = i.as_u64().unwrap_or_default() as usize;
            let body = &c["body"];
            let (bound, service) = if p["summary"][index]["mayEnter"] == true {
                (
                    format!("BodyBound.of_positive summary_{i}"),
                    format!("(fun _ => summary_{i})"),
                )
            } else {
                let bound = if body.get("structured").is_some() {
                    format!(
                        "BodyBound.structured ({} {i})",
                        self.statement_bound(&body["structured"])?
                    )
                } else {
                    format!(
                        "BodyBound.opaque ({} {i})",
                        self.primitive_bound(&body["opaque"])?
                    )
                };
                (
                    bound,
                    format!(
                        "(fun same => False.elim ({} same))",
                        self.excludes_service(&c["identity"])?
                    ),
                )
            };
            bounds.push(self.theorem(
                &format!("bodyBound_{i}"),
                &format!("BodyBound presented primitives certificate {i} body_{i}"),
                &bound,
            ));
            services.push(self.theorem(&format!("serviceBound_{i}"),&format!("callable_{i}.identity = presented.scope.service → summary certificate callable_{i}.instanceId = true"),&service));
        }
        self.theorem(
            "postFixedInvariant",
            "PostFixed presented primitives certificate",
            &format!(
                "PostFixed_of_bodyBound {} {}",
                all_members(
                    callables,
                    &order
                        .iter()
                        .map(|i| services[*i].clone())
                        .collect::<Vec<_>>()
                ),
                all_members(
                    callables,
                    &order.iter().map(|i| bounds[*i].clone()).collect::<Vec<_>>()
                )
            ),
        );
        Ok(())
    }
    fn contract_index(&self, key: &Value) -> Result<usize> {
        self.contract_keys
            .get(&canonical(key)?)
            .copied()
            .ok_or_else(|| {
                Error::new(
                    Code::MissingPrimitiveContract,
                    "emitter",
                    "primitive key absent",
                )
            })
    }
    fn site_valid(&mut self, value: &Value) -> Result<String> {
        let label = self.sites[&canonical(value)?].clone();
        let key = canonical(&call_validation_key(value)?)?;
        if let Some((known, fact)) = self.site_facts.get(&key) {
            return Ok(if &label == known {
                fact.clone()
            } else {
                format!(
                    "(CallValid.of_validationViewEq (site := {label}) (known := {known}) rfl {fact})"
                )
            });
        }
        let target = &value["target"];
        let fact=self.theorem(&format!("{label}Valid"),&format!("CallValid presented {label}"),&format!("CallValid_of_member presented callableTable callable_{target} callableMember_{target} rfl rfl rfl rfl"));
        self.site_facts.insert(key, (label, fact.clone()));
        Ok(fact)
    }
    fn operation_valid(&mut self, value: &Value) -> Result<String> {
        let label = self.operations[&canonical(value)?].clone();
        let key = canonical(&operation_validation_key(value)?)?;
        if let Some((known, fact)) = self.operation_facts.get(&key) {
            return Ok(if &label == known {
                fact.clone()
            } else {
                format!(
                    "(OperationValid.of_validationViewEq (operation := {label}) (known := {known}) rfl {fact})"
                )
            });
        }
        let i = self.contract_index(&value["primitive"])?;
        let fact = self.theorem(
            &format!("{label}Valid"),
            &format!("OperationValid primitives {label}"),
            &format!(
                "OperationValid_of_contract primitives contract_{i} contractMember_{i} rfl rfl rfl"
            ),
        );
        self.operation_facts.insert(key, (label, fact.clone()));
        Ok(fact)
    }
    fn statement_good(&mut self, value: &Value, depth: usize) -> Result<String> {
        let label = self.statements[&canonical(value)?].clone();
        let key = canonical(&json!([statement_validation_key(value)?, depth]))?;
        if let Some((known, fact)) = self.good_facts.get(&key) {
            return Ok(if &label == known {
                fact.clone()
            } else {
                format!(
                    "(StatementGood.of_validationViewEq (statement := {label}) (known := {known}) rfl {fact})"
                )
            });
        }
        let (tag, v) = variant(value, "emitter")?;
        let proof = match tag {
            "block" | "switch" => {
                let children = array(
                    &v[if tag == "block" {
                        "statements"
                    } else {
                        "branches"
                    }],
                    None,
                    "emitter",
                )?;
                let mut term = "StatementsGood.nil".to_owned();
                for child in children.iter().rev() {
                    term = format!(
                        "(StatementsGood.cons {} {term})",
                        self.statement_good(child, depth)?
                    );
                }
                format!(
                    "StatementGood.{tag}{} {term}",
                    if tag == "switch" {
                        " (by intro impossible; cases impossible)"
                    } else {
                        ""
                    }
                )
            }
            "loop" => format!(
                "StatementGood.loop {}",
                self.statement_good(&v["body"], depth + 1)?
            ),
            "call" => format!(
                "StatementGood.call {} {}",
                self.site_valid(&v["site"])?,
                self.statement_good(&v["onUnwind"], depth)?
            ),
            "atom" => format!("StatementGood.atom {}", self.operation_valid(v)?),
            "break" | "continue" => format!("StatementGood.{tag} (by decide +kernel)"),
            _ => "StatementGood.exit".to_owned(),
        };
        let name = format!("{label}Good_{depth}");
        let fact = self.theorem(
            &name,
            &format!("StatementGood presented primitives {depth} {label}"),
            &proof,
        );
        self.good_facts.insert(key, (label, fact));
        Ok(name)
    }
    fn excludes_service(&mut self, value: &Value) -> Result<String> {
        let label = self.identity(value)?;
        if let Some(fact) = self.not_service.get(&label) {
            return Ok(fact.clone());
        }
        let fields = identity_fields(value)?;
        let service_fields = identity_fields(&self.projection["scope"]["service"])?;
        let mut differences = Vec::new();
        for i in 0..fields.len().max(service_fields.len()) {
            let left = fields.get(i).map(String::as_str).unwrap_or_default();
            let right = service_fields
                .get(i)
                .map(String::as_str)
                .unwrap_or_default();
            if left != right {
                differences.push((left.len() + right.len(), i));
            }
        }
        helpers::need(
            !differences.is_empty(),
            Code::OutputServiceBinding,
            "emitter",
            "equal service identity with false summary",
        )?;
        differences.sort_unstable();
        let field = differences[0].1;
        let observe = format!("identityField value {field}");
        let proof = format!(
            "by\n  intro same\n  have different : (fun value : CallableIdentity => {observe}) {label} ≠ (fun value : CallableIdentity => {observe}) captureScope.service := by decide +kernel\n  exact different (congrArg (fun value : CallableIdentity => {observe}) same)"
        );
        let fact = self.theorem(
            &format!("{label}Excluded"),
            &format!("{label} ≠ captureScope.service"),
            &proof,
        );
        self.not_service.insert(label, fact.clone());
        Ok(fact)
    }
    fn primitive_bound(&mut self, value: &Value) -> Result<String> {
        let label = self.primitive(value)?;
        if let Some(fact) = self.primitive_bounds.get(&label) {
            return Ok(fact.clone());
        }
        let i = self.contract_index(value)?;
        let contract = &self.projection["contracts"][i];
        let mut direct_labels = Vec::new();
        let mut direct_proofs = Vec::new();
        for value in array(&contract["directEntries"], None, "emitter")? {
            direct_labels.push(self.identity(value)?);
            direct_proofs.push(format!(
                "(fun same => False.elim ({} same))",
                self.excludes_service(value)?
            ));
        }
        let mut callback_labels = Vec::new();
        let mut callback_proofs = Vec::new();
        for site in array(&contract["callbacks"], None, "emitter")? {
            callback_labels.push(self.sites[&canonical(site)?].clone());
            callback_proofs.push(format!(
                "(fun hit => False.elim (excluded_{} hit))",
                site["target"]
            ));
        }
        let proof = format!(
            "PrimitiveBound_of_contract primitiveRegistry contract_{i} contractMember_{i} rfl {} {}",
            all_members(&direct_labels, &direct_proofs),
            all_members(&callback_labels, &callback_proofs)
        );
        let name = format!("{label}Bound");
        self.theorem(
            &format!("{name} (caller : Nat)"),
            &format!("PrimitiveBound presented primitives certificate caller {label}"),
            &proof,
        );
        self.primitive_bounds.insert(label, name.clone());
        Ok(name)
    }
    fn statement_bound(&mut self, value: &Value) -> Result<String> {
        let label = self.statements[&canonical(value)?].clone();
        let key = canonical(&statement_entry_key(value)?)?;
        if let Some((known, fact)) = self.statement_bounds.get(&key) {
            return Ok(bound_reuse(&label, known, fact));
        }
        let (tag, v) = variant(value, "emitter")?;
        let proof = match tag {
            "block" | "switch" => {
                let mut term = "StatementsBound.nil".to_owned();
                for child in array(
                    &v[if tag == "block" {
                        "statements"
                    } else {
                        "branches"
                    }],
                    None,
                    "emitter",
                )?
                .iter()
                .rev()
                {
                    term = format!(
                        "(StatementsBound.cons ({} caller) {term})",
                        self.statement_bound(child)?
                    );
                }
                format!("StatementBound.{tag} {term}")
            }
            "loop" => format!(
                "StatementBound.loop ({} caller)",
                self.statement_bound(&v["body"])?
            ),
            "call" => format!(
                "StatementBound.call (fun hit => False.elim (excluded_{} hit)) ({} caller)",
                v["site"]["target"],
                self.statement_bound(&v["onUnwind"])?
            ),
            "atom" => format!(
                "StatementBound.atom ({} caller)",
                self.primitive_bound(&v["primitive"])?
            ),
            _ => format!("StatementBound.{tag}"),
        };
        if let Some((known, fact)) = self.statement_bounds.get(&key) {
            return Ok(bound_reuse(&label, known, fact));
        }
        let name = format!("{label}Bound");
        self.theorem(
            &format!("{name} (caller : Nat)"),
            &format!("StatementBound presented primitives certificate caller {label}"),
            &proof,
        );
        self.statement_bounds.insert(key, (label, name.clone()));
        Ok(name)
    }
}

fn membership(index: Option<usize>, values: &[String]) -> Result<String> {
    helpers::need(
        index.is_some_and(|i| i < values.len()),
        Code::OutputMembership,
        "emitter",
        index.map_or_else(|| "undefined".to_owned(), |i| i.to_string()),
    )?;
    Ok(format!(
        "(List.mem_of_getElem? (i := {}) rfl)",
        index.unwrap_or_default()
    ))
}
fn all_members(values: &[String], proofs: &[String]) -> String {
    let mut term = "(by intro value member; cases member)".to_owned();
    for i in (0..values.len().min(proofs.len())).rev() {
        term = format!("(all_cons (head := {}) {} {term})", values[i], proofs[i]);
    }
    term
}
pub(super) fn call_validation_key(value: &Value) -> Result<Value> {
    Ok(json!([
        value["target"],
        canonical(&value["expected"])?,
        array(&value["arguments"], None, "validation view")?
            .iter()
            .map(|x| canonical(&x["ty"]))
            .collect::<Result<Vec<_>>>()?,
        canonical(&value["destination"]["ty"])?
    ]))
}
pub(super) fn operation_validation_key(value: &Value) -> Result<Value> {
    Ok(json!([
        canonical(&value["primitive"])?,
        array(&value["arguments"], None, "validation view")?
            .iter()
            .map(|x| canonical(&x["ty"]))
            .collect::<Result<Vec<_>>>()?,
        canonical(&value["destination"]["ty"])?
    ]))
}
pub(super) fn statement_validation_key(statement: &Value) -> Result<Value> {
    let (tag, v) = variant(statement, "validation view")?;
    Ok(match tag {
        "block" | "switch" => json!([
            tag,
            array(
                &v[if tag == "block" {
                    "statements"
                } else {
                    "branches"
                }],
                None,
                "validation view"
            )?
            .iter()
            .map(statement_validation_key)
            .collect::<Result<Vec<_>>>()?
        ]),
        "loop" => json!([tag, statement_validation_key(&v["body"])?]),
        "call" => json!([
            tag,
            call_validation_key(&v["site"])?,
            statement_validation_key(&v["onUnwind"])?
        ]),
        "atom" => json!([tag, operation_validation_key(v)?]),
        "break" | "continue" => json!([tag, v["depth"]]),
        _ => {
            helpers::need(tag == "exit", Code::OutputStatement, "validation view", tag)?;
            json!([tag])
        }
    })
}
pub(super) fn statement_entry_key(statement: &Value) -> Result<Value> {
    let (tag, v) = variant(statement, "entry view")?;
    if ["block", "switch"].contains(&tag) {
        let mut calls = Vec::new();
        let mut keys = Vec::new();
        for child in array(
            &v[if tag == "block" {
                "statements"
            } else {
                "branches"
            }],
            None,
            "entry view",
        )? {
            let view = statement_entry_key(child)?;
            calls.extend(array(&view[0], None, "entry view")?.clone());
            keys.extend(array(&view[1], None, "entry view")?.clone());
        }
        return Ok(json!([calls, keys]));
    }
    if tag == "loop" {
        return statement_entry_key(&v["body"]);
    }
    if tag == "call" {
        let view = statement_entry_key(&v["onUnwind"])?;
        let mut calls = vec![v["site"]["target"].clone()];
        calls.extend(array(&view[0], None, "entry view")?.clone());
        return Ok(json!([calls, view[1]]));
    }
    if tag == "atom" {
        return Ok(json!([[], [canonical(&v["primitive"])?]]));
    }
    helpers::need(
        ["break", "continue", "exit"].contains(&tag),
        Code::OutputStatement,
        "entry view",
        tag,
    )?;
    Ok(json!([[], []]))
}
fn bound_reuse(label: &str, known: &str, fact: &str) -> String {
    if label == known {
        fact.to_owned()
    } else {
        format!(
            "(fun caller => StatementBound.of_entryDependenciesEq (statement := {label}) (known := {known}) rfl ({fact} caller))"
        )
    }
}
