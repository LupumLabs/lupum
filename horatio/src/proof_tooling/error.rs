use std::fmt;

macro_rules! categories {
    ($($variant:ident => $code:literal,)*) => {
        /// Closed refusal vocabulary shared by the recorded proof-tooling lanes.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum ErrorCode {
            $(#[doc = $code] $variant,)*
        }
        impl ErrorCode {
            /// The maintained diagnostic spelling.
            pub const fn as_str(self) -> &'static str {
                match self { $(Self::$variant => $code,)* }
            }
        }
    }
}

categories! {
    Internal => "internal",
    Json => "json",
    Unicode => "unicode",
    Number => "number",
    Fields => "fields",
    Shape => "shape",
    Index => "index",
    Tag => "tag",
    Usage => "usage",
    Crate => "crate",
    Retag => "retag",
    Preparation => "preparation",
    CausalMerge => "causal-merge",
    DeclarationSharing => "declaration-sharing",
    StructuralSharing => "structural-sharing",
    AbortEffects => "abort-effects",
    AggregateBinding => "aggregate-binding",
    AggregateEffects => "aggregate-effects",
    AmbiguousNominalIdentity => "ambiguous-nominal-identity",
    AssignmentBinding => "assignment-binding",
    BodyForm => "body-form",
    BorrowEffects => "borrow-effects",
    BuiltinBinding => "builtin-binding",
    BuiltinEffects => "builtin-effects",
    BuiltinInstance => "builtin-instance",
    CallSignatureBinding => "call-signature-binding",
    CallableIdentityCollision => "callable-identity-collision",
    CallbackBinding => "callback-binding",
    CaptureOptions => "capture-options",
    CapturePolicy => "capture-policy",
    CaptureReceipt => "capture-receipt",
    CaptureReceiptBinding => "capture-receipt-binding",
    CaptureReceiptCommand => "capture-receipt-command",
    CaptureReceiptPolicy => "capture-receipt-policy",
    CaptureSchema => "capture-schema",
    ConstantBinding => "constant-binding",
    ConstantEffects => "constant-effects",
    ConstantType => "constant-type",
    CyclicSharing => "cyclic-sharing",
    DuplicateBlockId => "duplicate-block-id",
    DuplicateDeclarationId => "duplicate-declaration-id",
    DuplicateInstance => "duplicate-instance",
    DuplicateJsonKey => "duplicate-json-key",
    DuplicatePrimitiveContract => "duplicate-primitive-contract",
    DuplicateSharingId => "duplicate-sharing-id",
    DuplicateStatementId => "duplicate-statement-id",
    DuplicateSwitchLabel => "duplicate-switch-label",
    FieldBinding => "field-binding",
    GenericArity => "generic-arity",
    GenericIndex => "generic-index",
    GlobalBinding => "global-binding",
    GlobalEffects => "global-effects",
    HigherRankTrait => "higher-rank-trait",
    IndirectDispatch => "indirect-dispatch",
    InputChanged => "input-changed",
    LiteralRange => "literal-range",
    LiteralType => "literal-type",
    LocalBinding => "local-binding",
    LoopDepth => "loop-depth",
    MalformedSyntax => "malformed-syntax",
    MissingCallback => "missing-callback",
    MissingPrimitiveContract => "missing-primitive-contract",
    MissingReference => "missing-reference",
    MissingSharingReference => "missing-sharing-reference",
    MissingSwitchBranch => "missing-switch-branch",
    NameTag => "name-tag",
    Name => "name",
    Literal => "literal",
    Mutability => "mutability",
    NominalIdentityCollision => "nominal-identity-collision",
    OperandEffects => "operand-effects",
    OutputMembership => "output-membership",
    OutputNamespace => "output-namespace",
    OutputServiceBinding => "output-service-binding",
    OutputStatement => "output-statement",
    PlaceEffects => "place-effects",
    PrimitiveInstance => "primitive-instance",
    ProductionCaptureGate => "production-capture-gate",
    ProjectionBinding => "projection-binding",
    ProjectionEffects => "projection-effects",
    ProofObservationCollision => "proof-observation-collision",
    ReceiverBinder => "receiver-binder",
    RegionScope => "region-scope",
    RegionTag => "region-tag",
    ReplayMismatch => "replay-mismatch",
    ResourceLimit => "resource-limit",
    RootIdentity => "root-identity",
    RootPhase => "root-phase",
    RvalueEffects => "rvalue-effects",
    ScalarBinding => "scalar-binding",
    ScalarEffects => "scalar-effects",
    ServiceIdentity => "service-identity",
    SignatureBodyBinding => "signature-body-binding",
    SignatureEffects => "signature-effects",
    SignatureFields => "signature-fields",
    SourceContents => "source-contents",
    SourceIdentity => "source-identity",
    SourceManifest => "source-manifest",
    SourceMismatch => "source-mismatch",
    StatementEffects => "statement-effects",
    SwitchBinding => "switch-binding",
    SwitchEffects => "switch-effects",
    TraitInstanceBinding => "trait-instance-binding",
    TypeBinding => "type-binding",
    TypeTag => "type-tag",
    TypeVariable => "type-variable",
    UncontractedOpaque => "uncontracted-opaque",
    UninstantiatedConst => "uninstantiated-const",
    UninstantiatedTrait => "uninstantiated-trait",
    UninstantiatedType => "uninstantiated-type",
    UnknownSemanticFields => "unknown-semantic-fields",
    UnresolvedDispatch => "unresolved-dispatch",
    VariableScope => "variable-scope",
}

impl fmt::Display for ErrorCode {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.as_str())
    }
}

impl PartialEq<&str> for ErrorCode {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}
