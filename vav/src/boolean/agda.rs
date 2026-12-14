use super::core::Term;

/// An embedded support module from this Vav build.
pub struct AgdaModule {
    name: &'static str,
    source: &'static str,
}

impl AgdaModule {
    /// Qualified Agda module name.
    pub fn name(&self) -> &'static str {
        self.name
    }

    /// Exact packaged source, without a proof-checking claim.
    pub fn source(&self) -> &'static str {
        self.source
    }
}

/// Sources used by the Boolean target, indexed encodings, and function contracts.
pub const AGDA_MODULES: &[AgdaModule] = &[
    AgdaModule {
        name: "Vav.Boolean",
        source: include_str!("../../agda/Vav/Boolean.agda"),
    },
    AgdaModule {
        name: "Vav.Target",
        source: include_str!("../../agda/Vav/Target.agda"),
    },
    AgdaModule {
        name: "Vav.Encoding",
        source: include_str!("../../agda/Vav/Encoding.agda"),
    },
    AgdaModule {
        name: "Vav.Function",
        source: include_str!("../../agda/Vav/Function.agda"),
    },
    AgdaModule {
        name: "Vav.Scope",
        source: include_str!("../../agda/Vav/Scope.agda"),
    },
];

pub(super) fn render(term: &Term) -> String {
    match term {
        Term::Literal(value) => format!("(lit {value})"),
        Term::Parameter(index) => {
            let mut parameter = "fzero".to_owned();
            for _ in 0..*index {
                parameter = format!("(fsuc {parameter})");
            }
            format!("(param {parameter})")
        }
        Term::Choose(condition, yes, no) => {
            format!(
                "(branch {} {} {})",
                render(condition),
                render(yes),
                render(no)
            )
        }
    }
}
