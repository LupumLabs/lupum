use serde::{Deserialize, Serialize};
use serde_json::Value;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(transparent)]
pub struct InstanceId(pub usize);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DeclarationId(String);

impl DeclarationId {
    pub fn as_decimal(&self) -> &str {
        &self.0
    }
    pub(super) fn parse(value: &Value, path: &str) -> super::Result<Self> {
        let digits = value.as_number().map(ToString::to_string).ok_or_else(|| {
            super::Error::new(
                crate::proof_tooling::ErrorCode::Index,
                path,
                "expected natural number",
            )
        })?;
        if digits.len() > 4300 {
            return Err(super::Error::new(
                crate::proof_tooling::ErrorCode::Json,
                path,
                "JSON integer exceeds decimal digit bound",
            ));
        }
        if digits.is_empty()
            || !digits.bytes().all(|b| b.is_ascii_digit())
            || (digits.len() > 1 && digits.starts_with('0'))
        {
            return Err(super::Error::new(
                crate::proof_tooling::ErrorCode::Index,
                path,
                "expected natural number",
            ));
        }
        Ok(Self(digits))
    }
}
impl Ord for DeclarationId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0
            .len()
            .cmp(&other.0.len())
            .then_with(|| self.0.cmp(&other.0))
    }
}
impl PartialOrd for DeclarationId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl std::fmt::Display for DeclarationId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl Serialize for DeclarationId {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0
            .parse::<serde_json::Number>()
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}
impl<'de> Deserialize<'de> for DeclarationId {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Self::parse(
            &Value::Number(serde_json::Number::deserialize(deserializer)?),
            "declaration ID",
        )
        .map_err(serde::de::Error::custom)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Phase {
    ReusePreparation,
    ContinuationPreparation,
    ApplicableStep,
}

impl Phase {
    pub fn for_root(root: &str) -> Option<Self> {
        match root {
            "settled_prepare_applicable" => Some(Self::ReusePreparation),
            "continuation_prepare" => Some(Self::ContinuationPreparation),
            "applicable_prepared_step" => Some(Self::ApplicableStep),
            _ => None,
        }
    }
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ReusePreparation => "reusePreparation",
            Self::ContinuationPreparation => "continuationPreparation",
            Self::ApplicableStep => "applicableStep",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Signature {
    pub inputs: Vec<Value>,
    pub output: Value,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CallableIdentity {
    pub name: String,
    pub provenance: Value,
    pub signature: Signature,
    pub generic_args: Value,
    pub trait_bindings: Value,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PrimitiveIdentity {
    Opaque(CallableIdentity),
    Builtin {
        name: String,
        signature: Signature,
        instantiation: Value,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedOperand {
    pub ty: Value,
    pub payload: Value,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallSite {
    pub target: InstanceId,
    pub expected: CallableIdentity,
    pub arguments: Vec<TypedOperand>,
    pub destination: TypedOperand,
    pub payload: Value,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Operation {
    pub primitive: PrimitiveIdentity,
    pub arguments: Vec<TypedOperand>,
    pub destination: TypedOperand,
    pub payload: Value,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ExitKind {
    Return,
    UnwindResume,
    UndefinedBehavior,
    Abort,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Statement {
    Block {
        statements: Vec<Statement>,
        payload: Value,
    },
    Switch {
        branches: Vec<Statement>,
        payload: Value,
    },
    Loop {
        body: Box<Statement>,
        payload: Value,
    },
    Call {
        site: CallSite,
        #[serde(rename = "onUnwind")]
        on_unwind: Box<Statement>,
    },
    Atom(Operation),
    Break {
        depth: usize,
        payload: Value,
    },
    Continue {
        depth: usize,
        payload: Value,
    },
    Exit {
        kind: ExitKind,
        payload: Value,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Body {
    Structured {
        structured: Box<Statement>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        retained: Option<Value>,
    },
    Opaque {
        opaque: Box<PrimitiveIdentity>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Callable {
    pub instance: InstanceId,
    pub declaration: DeclarationId,
    pub identity: CallableIdentity,
    pub body: Body,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PrimitiveContract {
    pub key: PrimitiveIdentity,
    pub direct_entries: Vec<CallableIdentity>,
    pub callbacks: Vec<CallSite>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Scope {
    pub root: InstanceId,
    pub root_identity: CallableIdentity,
    pub phase: Phase,
    pub service: CallableIdentity,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SummaryEntry {
    pub instance: InstanceId,
    pub phase: Phase,
    pub may_enter: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Projection {
    pub callables: Vec<Callable>,
    pub contracts: Vec<PrimitiveContract>,
    pub scope: Scope,
    pub summary: Vec<SummaryEntry>,
    pub manifest: Value,
    pub source: Value,
}

pub(super) fn from_value(value: &Value) -> super::Result<Projection> {
    use super::helpers::{array, u64_index, variant};
    use crate::proof_tooling::ErrorCode;
    fn invalid() -> super::Error {
        super::Error::new(ErrorCode::MalformedSyntax, "$", "invalid typed projection")
    }
    fn text(value: &Value) -> super::Result<String> {
        value.as_str().map(str::to_owned).ok_or_else(invalid)
    }
    fn signature(value: &Value) -> super::Result<Signature> {
        Ok(Signature {
            inputs: array(&value["inputs"], None, "signature")?.clone(),
            output: value["output"].clone(),
        })
    }
    fn identity(value: &Value) -> super::Result<CallableIdentity> {
        Ok(CallableIdentity {
            name: text(&value["name"])?,
            provenance: value["provenance"].clone(),
            signature: signature(&value["signature"])?,
            generic_args: value["genericArgs"].clone(),
            trait_bindings: value["traitBindings"].clone(),
        })
    }
    fn primitive(value: &Value) -> super::Result<PrimitiveIdentity> {
        let (tag, v) = variant(value, "primitive")?;
        match tag {
            "opaque" => Ok(PrimitiveIdentity::Opaque(identity(v)?)),
            "builtin" => Ok(PrimitiveIdentity::Builtin {
                name: text(&v["name"])?,
                signature: signature(&v["signature"])?,
                instantiation: v["instantiation"].clone(),
            }),
            _ => Err(invalid()),
        }
    }
    fn operand(value: &Value) -> TypedOperand {
        TypedOperand {
            ty: value["ty"].clone(),
            payload: value["payload"].clone(),
        }
    }
    fn site(value: &Value) -> super::Result<CallSite> {
        Ok(CallSite {
            target: InstanceId(u64_index(&value["target"], "call target")? as usize),
            expected: identity(&value["expected"])?,
            arguments: array(&value["arguments"], None, "arguments")?
                .iter()
                .map(operand)
                .collect(),
            destination: operand(&value["destination"]),
            payload: value["payload"].clone(),
        })
    }
    fn statement(value: &Value) -> super::Result<Statement> {
        let (tag, v) = variant(value, "statement")?;
        Ok(match tag {
            "block" => Statement::Block {
                statements: array(&v["statements"], None, "statements")?
                    .iter()
                    .map(statement)
                    .collect::<super::Result<_>>()?,
                payload: v["payload"].clone(),
            },
            "switch" => Statement::Switch {
                branches: array(&v["branches"], None, "branches")?
                    .iter()
                    .map(statement)
                    .collect::<super::Result<_>>()?,
                payload: v["payload"].clone(),
            },
            "loop" => Statement::Loop {
                body: Box::new(statement(&v["body"])?),
                payload: v["payload"].clone(),
            },
            "call" => Statement::Call {
                site: site(&v["site"])?,
                on_unwind: Box::new(statement(&v["onUnwind"])?),
            },
            "atom" => Statement::Atom(Operation {
                primitive: primitive(&v["primitive"])?,
                arguments: array(&v["arguments"], None, "arguments")?
                    .iter()
                    .map(operand)
                    .collect(),
                destination: operand(&v["destination"]),
                payload: v["payload"].clone(),
            }),
            "break" => Statement::Break {
                depth: u64_index(&v["depth"], "break depth")? as usize,
                payload: v["payload"].clone(),
            },
            "continue" => Statement::Continue {
                depth: u64_index(&v["depth"], "continue depth")? as usize,
                payload: v["payload"].clone(),
            },
            "exit" => Statement::Exit {
                kind: match v["kind"].as_str() {
                    Some("return") => ExitKind::Return,
                    Some("unwindResume") => ExitKind::UnwindResume,
                    Some("undefinedBehavior") => ExitKind::UndefinedBehavior,
                    Some("abort") => ExitKind::Abort,
                    _ => return Err(invalid()),
                },
                payload: v["payload"].clone(),
            },
            _ => return Err(invalid()),
        })
    }
    fn phase(value: &Value) -> super::Result<Phase> {
        match value.as_str() {
            Some("reusePreparation") => Ok(Phase::ReusePreparation),
            Some("continuationPreparation") => Ok(Phase::ContinuationPreparation),
            Some("applicableStep") => Ok(Phase::ApplicableStep),
            _ => Err(invalid()),
        }
    }
    let callables = array(&value["callables"], None, "callables")?
        .iter()
        .map(|c| {
            Ok(Callable {
                instance: InstanceId(u64_index(&c["instance"], "instance")? as usize),
                declaration: DeclarationId::parse(&c["declaration"], "declaration")?,
                identity: identity(&c["identity"])?,
                body: if let Some(s) = c["body"].get("structured") {
                    Body::Structured {
                        structured: Box::new(statement(s)?),
                        retained: c["body"].get("retained").cloned(),
                    }
                } else {
                    Body::Opaque {
                        opaque: Box::new(primitive(&c["body"]["opaque"])?),
                    }
                },
            })
        })
        .collect::<super::Result<Vec<_>>>()?;
    let contracts = array(&value["contracts"], None, "contracts")?
        .iter()
        .map(|c| {
            Ok(PrimitiveContract {
                key: primitive(&c["key"])?,
                direct_entries: array(&c["directEntries"], None, "entries")?
                    .iter()
                    .map(identity)
                    .collect::<super::Result<_>>()?,
                callbacks: array(&c["callbacks"], None, "callbacks")?
                    .iter()
                    .map(site)
                    .collect::<super::Result<_>>()?,
            })
        })
        .collect::<super::Result<_>>()?;
    let scope = &value["scope"];
    Ok(Projection {
        callables,
        contracts,
        scope: Scope {
            root: InstanceId(u64_index(&scope["root"], "root")? as usize),
            root_identity: identity(&scope["rootIdentity"])?,
            phase: phase(&scope["phase"])?,
            service: identity(&scope["service"])?,
        },
        summary: array(&value["summary"], None, "summary")?
            .iter()
            .map(|s| {
                Ok(SummaryEntry {
                    instance: InstanceId(u64_index(&s["instance"], "instance")? as usize),
                    phase: phase(&s["phase"])?,
                    may_enter: s["mayEnter"].as_bool().ok_or_else(invalid)?,
                })
            })
            .collect::<super::Result<_>>()?,
        manifest: value["manifest"].clone(),
        source: value["source"].clone(),
    })
}
