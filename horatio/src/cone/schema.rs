//! The closed world of the walked dialect: every struct shape and externally
//! tagged variant of Charon 0.1.232 that a cone may contain, and what the digest
//! erases. Inside a cone, any other member or tag refuses. The rows describe
//! that version's output only; a version bump means re-reading them.

use std::collections::BTreeMap;

use serde_json::{Map, Value};

use super::{ItemKind, MAX_DEPTH, ShapeError};

type Object = Map<String, Value>;

/// The JSON forms a member admits, as a set.
pub(super) const OBJ: u8 = 1;
pub(super) const ARR: u8 = 2;
pub(super) const STR: u8 = 4;
pub(super) const NUM: u8 = 8;
pub(super) const BOOL: u8 = 16;
pub(super) const NULL: u8 = 32;
/// An erased member: never read, any form.
const ANY: u8 = OBJ | ARR | STR | NUM | BOOL | NULL;

/// Whether `value` has one of `forms`.
pub(super) fn admits(forms: u8, value: &Value) -> bool {
    let form = match value {
        Value::Object(_) => OBJ,
        Value::Array(_) => ARR,
        Value::String(_) => STR,
        Value::Number(_) => NUM,
        Value::Bool(_) => BOOL,
        Value::Null => NULL,
    };
    forms & form != 0
}

/// Where a member is erased.
#[derive(Clone, Copy)]
pub(super) enum Scope {
    /// In every object of a cone.
    Everywhere,
    /// At the root of a declaration of these kinds; `src` is kept for types,
    /// whose origin names a closure's call implementations.
    Declaration(&'static [ItemKind]),
    /// In the items of a trait from another crate: a call that would need a
    /// default body refuses instead.
    ForeignTrait,
    /// In the struct shape named.
    In(&'static str),
}

/// What the digest ignores: each member and where. This is the whole list.
#[rustfmt::skip]
pub(super) const ERASED: &[(&str, Scope)] = &[
    ("attr_info", Scope::Everywhere),
    ("comments", Scope::In("GExprBody")),
    ("comments_before", Scope::Everywhere),
    ("def_id", Scope::Declaration(&ItemKind::ALL)),
    ("default", Scope::ForeignTrait),
    ("id", Scope::In("Block")),
    ("id", Scope::In("Statement")),
    ("is_global_initializer", Scope::Declaration(&[ItemKind::Fun])),
    ("item_meta", Scope::Everywhere),
    ("name", Scope::In("ConstGenericParam")),
    ("name", Scope::In("Local")),
    ("name", Scope::In("RegionParam")),
    ("name", Scope::In("TypeParam")),
    ("span", Scope::Everywhere),
    ("src", Scope::Declaration(&[ItemKind::Fun, ItemKind::Global])),
    ("vtable", Scope::Declaration(&[ItemKind::TraitDecl, ItemKind::TraitImpl])),
];

/// Struct shapes, one row per shape and sorted: the Charon types sharing it,
/// and each member's forms, erased ones included. An object matches a row
/// only with exactly its members.
#[rustfmt::skip]
pub(super) const STRUCTS: &[(&str, &[(&str, u8)])] = &[
    ("Assert", &[("cond", OBJ), ("expected", BOOL), ("check_kind", STR | OBJ | NULL)]),
    ("Binder", &[("params", OBJ), ("skip_binder", OBJ | ARR), ("kind", STR | OBJ)]),
    ("Block", &[("span", ANY), ("id", ANY), ("statements", ARR)]),
    ("BorrowckStatement::SetType", &[("place", OBJ), ("ty", OBJ), ("variance", STR)]),
    ("BuiltinAssertKind::BoundsCheck", &[("len", OBJ), ("index", OBJ)]),
    ("BuiltinAssertKind::MisalignedPointerDereference", &[("required", OBJ), ("found", OBJ)]),
    ("BuiltinIndexOp", &[("is_array", BOOL), ("mutability", STR), ("is_range", BOOL)]),
    ("Call", &[("func", OBJ), ("args", ARR), ("dest", OBJ)]),
    ("ClosureInfo", &[("kind", STR), ("fn_once_impl", OBJ), ("fn_mut_impl", OBJ | NULL), ("fn_impl", OBJ | NULL), ("signature", OBJ)]),
    ("ConstGenericParam", &[("index", NUM), ("name", ANY), ("ty", OBJ)]),
    ("ConstantExpr, Place", &[("kind", OBJ), ("ty", OBJ)]),
    ("Discriminator::Branch", &[("offset", NUM), ("int_ty", OBJ), ("children", ARR), ("fallback", STR | OBJ)]),
    ("DynPredicate", &[("binder", OBJ)]),
    ("Field", &[("span", ANY), ("attr_info", ANY), ("name", STR | NULL), ("ty", OBJ)]),
    ("FloatValue", &[("value", STR), ("ty", STR)]),
    ("FnPtr", &[("kind", OBJ), ("generics", OBJ)]),
    ("FunDeclRef, GlobalDeclRef, TraitDeclRef, TraitImplRef, TypeDeclRef", &[("id", NUM | STR | OBJ), ("generics", OBJ)]),
    ("FunSig", &[("is_unsafe", BOOL), ("abi", STR | OBJ), ("is_variadic", BOOL), ("inputs", ARR), ("output", OBJ)]),
    ("GExprBody", &[("span", ANY), ("bound_body_regions", NUM), ("locals", OBJ), ("body", OBJ), ("comments", ANY)]),
    ("GenericArgs", &[("regions", ARR), ("types", ARR), ("const_generics", ARR), ("trait_refs", ARR)]),
    ("GenericParams", &[("regions", ARR), ("types", ARR), ("const_generics", ARR), ("trait_clauses", ARR), ("regions_outlive", ARR), ("types_outlive", ARR), ("trait_type_constraints", ARR)]),
    ("ItemSource::Closure", &[("info", OBJ)]),
    ("ItemSource::VTableTy", &[("dyn_predicate", OBJ), ("field_map", ARR), ("supertrait_map", ARR)]),
    ("Layout", &[("size", NUM | NULL), ("align", NUM | NULL), ("discriminator", STR | OBJ | NULL), ("uninhabited", BOOL), ("variant_layouts", ARR), ("repr", OBJ)]),
    ("Local", &[("index", NUM), ("name", ANY), ("span", ANY), ("ty", OBJ)]),
    ("Locals", &[("arg_count", NUM), ("locals", ARR)]),
    ("ProjectionElem::Index", &[("offset", OBJ), ("from_end", BOOL)]),
    ("ProjectionElem::Subslice", &[("from", OBJ), ("to", OBJ), ("from_end", BOOL)]),
    ("RangeInclusive<ScalarValue>", &[("start", OBJ), ("end", OBJ)]),
    ("RegionBinder", &[("regions", ARR), ("skip_binder", OBJ | ARR)]),
    ("RegionParam", &[("index", NUM), ("name", ANY), ("variance", STR), ("mutability", STR)]),
    ("ReprOptions", &[("repr_algo", STR), ("align_modif", OBJ | NULL), ("transparent", BOOL), ("explicit_discr_type", BOOL)]),
    ("Rvalue::RawPtr, Rvalue::Ref", &[("place", OBJ), ("kind", STR), ("ptr_metadata", OBJ)]),
    ("SeqHashMap entry", &[("key", STR | OBJ), ("value", OBJ)]),
    ("Statement", &[("span", ANY), ("id", ANY), ("kind", STR | OBJ), ("comments_before", ANY)]),
    ("StatementKind::Assert", &[("assert", OBJ), ("on_failure", STR | OBJ), ("on_unwind", OBJ)]),
    ("StatementKind::Call", &[("call", OBJ), ("on_unwind", OBJ)]),
    ("StatementKind::Drop", &[("place", OBJ), ("fn_ptr", OBJ), ("kind", STR), ("on_unwind", OBJ)]),
    ("StatementKind::InlineAsm", &[("asm", STR), ("targets", ARR), ("on_unwind", OBJ)]),
    ("TraitAssocConst", &[("name", STR), ("attr_info", ANY), ("ty", OBJ), ("default", OBJ | NULL)]),
    ("TraitAssocTy", &[("name", STR), ("attr_info", ANY), ("default", OBJ | NULL), ("implied_clauses", ARR)]),
    ("TraitAssocTyImpl", &[("value", OBJ), ("implied_trait_refs", ARR)]),
    ("TraitMethod", &[("name", STR), ("item_meta", ANY), ("signature", OBJ), ("default", OBJ | NULL)]),
    ("TraitParam", &[("clause_id", NUM), ("span", ANY), ("origin", STR | OBJ), ("trait_", OBJ)]),
    ("TraitRefContents", &[("kind", STR | OBJ), ("trait_decl_ref", OBJ)]),
    ("TraitRefKind::BuiltinOrAuto", &[("builtin_data", STR), ("parent_trait_refs", ARR), ("types", ARR)]),
    ("TraitTypeConstraint", &[("trait_ref", OBJ), ("type_id", NUM), ("ty", OBJ)]),
    ("TypeParam", &[("index", NUM), ("name", ANY), ("variance", STR)]),
    ("Variant", &[("id", NUM), ("span", ANY), ("attr_info", ANY), ("name", STR), ("fields", ARR), ("discriminant", OBJ)]),
    ("VariantLayout", &[("field_offsets", ARR), ("uninhabited", BOOL), ("tagger", ARR)]),
    ("foreign trait constant", &[("constant", STR), ("ty", OBJ)]),
    ("foreign trait interface", &[("consts", ARR), ("methods", ARR), ("types", ARR)]),
    ("foreign trait method", &[("params", OBJ), ("kind", STR | OBJ), ("method", STR), ("signature", OBJ)]),
    ("foreign trait type", &[("params", OBJ), ("kind", STR | OBJ), ("associated_type", STR), ("implied_clauses", ARR)]),
];

/// Externally tagged variants, one row per tag and sorted: payload forms, and
/// the Charon enums using the tag. A tag is read by name, whichever enum holds it.
/// `Dynamic`, `Error`, `InlineAsm`, `Opaque` and `Unknown` pass here so that a
/// consumer can refuse them by kind with its own reason.
#[rustfmt::skip]
pub(super) const VARIANTS: &[(&str, u8, &str)] = &[
    ("Abort", STR | OBJ, "StatementKind"),
    ("Add", STR, "BinOp"),
    ("Adt", NUM | OBJ | ARR, "TyKind, TypeId, FieldProjKind, AggregateKind, ConstantExprKind"),
    ("Aggregate", ARR, "Rvalue"),
    ("Alias", OBJ, "TypeDeclKind"),
    ("Align", NUM, "AlignmentModifier"),
    ("Array", ARR, "TyKind, ConstantExprKind, AggregateKind"),
    ("Assert", OBJ, "StatementKind"),
    ("Assign", ARR, "StatementKind"),
    ("BinaryOp", ARR, "Rvalue"),
    ("Body", NUM, "Region"),
    ("Bool", BOOL, "Literal"),
    ("Borrowck", OBJ, "StatementKind"),
    ("Bound", ARR, "DeBruijnVar"),
    ("BoundsCheck", OBJ, "BuiltinAssertKind"),
    ("Branch", OBJ, "Discriminator"),
    ("Break", NUM, "StatementKind"),
    ("Builtin", STR | OBJ, "TypeId, FunId"),
    ("BuiltinOrAuto", OBJ, "TraitRefKind"),
    ("ByteStr", ARR, "Literal"),
    ("Call", ARR | OBJ, "ConstantExprKind, StatementKind"),
    ("Cast", OBJ, "UnOp"),
    ("Char", STR, "Literal"),
    ("Clause", OBJ, "TraitRefKind"),
    ("Closure", OBJ, "ItemSource"),
    ("Concretize", ARR, "CastKind"),
    ("Const", OBJ, "Operand"),
    ("Continue", NUM, "StatementKind"),
    ("Copy", OBJ, "Operand"),
    ("Discriminant", OBJ, "Rvalue"),
    ("Div", STR, "BinOp"),
    ("DivisionByZero", OBJ, "BuiltinAssertKind"),
    ("Drop", OBJ, "StatementKind"),
    ("DynTrait", OBJ, "TyKind"),
    ("Dynamic", OBJ, "FnOperand"),
    ("Enum", ARR, "TypeDeclKind"),
    ("Error", STR | OBJ, "TyKind, TypeDeclKind, StatementKind"),
    ("FakeRead", OBJ, "BorrowckStatement"),
    ("Field", ARR, "ProjectionElem"),
    ("Float", STR | OBJ, "LiteralTy, Literal"),
    ("FnDef", OBJ, "TyKind, ConstantExprKind"),
    ("FnPtr", OBJ | ARR, "TyKind, ConstantExprKind, CastKind"),
    ("Free", NUM, "DeBruijnVar"),
    ("Fun", OBJ, "FnPtrKind"),
    ("Function", OBJ, "Provenance"),
    ("Global", OBJ, "PlaceKind, ConstantExprKind, Provenance"),
    ("Ident", ARR, "PathElem"),
    ("If", ARR, "Switch"),
    ("Impl", OBJ, "PathElem"),
    ("Index", OBJ, "ProjectionElem, BuiltinFunId"),
    ("InheritFrom", OBJ, "PtrMetadata"),
    ("InlineAsm", OBJ, "StatementKind"),
    ("Instantiated", OBJ, "PathElem"),
    ("Int", STR, "LiteralTy"),
    ("InvalidEnumConstruction", OBJ, "BuiltinAssertKind"),
    ("ItemClause", ARR, "TraitRefKind"),
    ("Known", NUM, "Discriminator"),
    ("Len", ARR, "Rvalue"),
    ("Length", OBJ, "UnsizingMetadata"),
    ("Literal", STR | OBJ, "TyKind, ConstantExprKind"),
    ("Local", NUM, "PlaceKind"),
    ("Loop", OBJ, "StatementKind"),
    ("Match", ARR, "Switch"),
    ("Method", NUM, "VTableField"),
    ("MisalignedPointerDereference", OBJ, "BuiltinAssertKind"),
    ("Move", OBJ, "Operand"),
    ("Mul", STR, "BinOp"),
    ("Neg", STR, "UnOp"),
    ("NullaryOp", ARR, "Rvalue"),
    ("OffsetOf", ARR, "NullOp"),
    ("Opaque", STR, "ConstantExprKind"),
    ("OrPattern", ARR, "TypePattern"),
    ("Other", STR, "Abi"),
    ("Overflow", ARR, "BuiltinAssertKind"),
    ("OverflowNeg", OBJ, "BuiltinAssertKind"),
    ("Pack", NUM, "AlignmentModifier"),
    ("Panic", ARR | NULL, "AbortKind"),
    ("ParentClause", ARR, "TraitRefKind"),
    ("Pattern", ARR, "TyKind"),
    ("PlaceMention", OBJ, "StatementKind"),
    ("PredicateHolds", OBJ, "BorrowckStatement"),
    ("Projection", ARR, "PlaceKind"),
    ("Provenance", ARR, "Byte"),
    ("Ptr", ARR, "ConstantExprKind"),
    ("PtrFromParts", STR, "BuiltinFunId"),
    ("PtrMetadata", OBJ, "TyKind"),
    ("PtrNoProvenance", STR, "ConstantExprKind"),
    ("Range", ARR, "TypePattern"),
    ("RawMemory", ARR, "ConstantExprKind"),
    ("RawPtr", ARR | OBJ, "TyKind, Rvalue, CastKind, AggregateKind"),
    ("Ref", ARR | OBJ, "TyKind, Rvalue, ConstantExprKind"),
    ("Regular", NUM | OBJ, "FunId, FnOperand"),
    ("Rem", STR, "BinOp"),
    ("RemainderByZero", OBJ, "BuiltinAssertKind"),
    ("Repeat", ARR, "Rvalue"),
    ("Scalar", OBJ | ARR, "Literal, CastKind"),
    ("SetDiscriminant", ARR, "StatementKind"),
    ("SetOutlives", ARR, "BorrowckStatement"),
    ("SetType", OBJ, "BorrowckStatement"),
    ("Shl", STR, "BinOp"),
    ("Shr", STR, "BinOp"),
    ("Signed", STR | ARR, "IntegerTy, ScalarValue"),
    ("Slice", OBJ, "TyKind"),
    ("StorageDead", NUM, "StatementKind"),
    ("StorageLive", NUM, "StatementKind"),
    ("Str", STR, "Literal"),
    ("Struct", ARR, "TypeDeclKind"),
    ("Sub", STR, "BinOp"),
    ("Subslice", OBJ, "ProjectionElem"),
    ("SuperTrait", NUM, "VTableField"),
    ("Switch", OBJ, "StatementKind"),
    ("SwitchInt", ARR, "Switch"),
    ("Target", STR, "PathElem"),
    ("Trait", ARR | NUM, "FnPtrKind, ImplElem"),
    ("TraitConst", ARR, "ConstantExprKind"),
    ("TraitImpl", OBJ, "TraitRefKind"),
    ("TraitItem", NUM, "PredicateOrigin"),
    ("TraitMethod", ARR, "BinderKind"),
    ("TraitType", ARR, "TyKind, BinderKind"),
    ("Transmute", ARR, "CastKind"),
    ("Tuple", NUM, "FieldProjKind"),
    ("Ty", OBJ, "ImplElem"),
    ("TypeId", OBJ, "ConstantExprKind"),
    ("TypeVar", OBJ, "TyKind"),
    ("UInt", STR, "LiteralTy"),
    ("UnaryOp", ARR, "Rvalue"),
    ("Union", ARR, "TypeDeclKind"),
    ("Unknown", STR, "TraitRefKind"),
    ("Unsigned", STR | ARR, "IntegerTy, ScalarValue"),
    ("Unsize", ARR, "CastKind"),
    ("Use", ARR, "Rvalue"),
    ("VTable", ARR | OBJ, "UnsizingMetadata, PtrMetadata"),
    ("VTableRef", OBJ, "ConstantExprKind"),
    ("VTableTy", OBJ, "ItemSource"),
    ("VTableUpcast", ARR, "UnsizingMetadata"),
    ("Value", NUM, "Byte"),
    ("Var", OBJ, "Region, ConstantExprKind"),
];

fn erased(key: &str, scope: impl Fn(Scope) -> bool) -> bool {
    ERASED
        .iter()
        .any(|&(member, at)| member == key && scope(at))
}

/// Whether `key` is erased in every object.
pub(super) fn erased_everywhere(key: &str) -> bool {
    erased(key, |at| matches!(at, Scope::Everywhere))
}

/// Whether `key` is an erased root member of every `kind` declaration: its
/// item metadata, or a member erased there by [`Scope::Declaration`].
pub(super) fn erased_in_declaration(kind: ItemKind, key: &str) -> bool {
    key == "item_meta"
        || erased(
            key,
            |at| matches!(at, Scope::Declaration(kinds) if kinds.contains(&kind)),
        )
}

/// Whether `key` is erased in the items of a trait from another crate.
pub(super) fn erased_in_foreign_trait(key: &str) -> bool {
    erased(key, |at| matches!(at, Scope::ForeignTrait))
}

/// A struct shape some object matches.
pub(super) struct Shape {
    types: &'static str,
    members: &'static [(&'static str, u8)],
}

impl Shape {
    /// The Charon types sharing the shape.
    #[cfg(test)]
    pub(super) fn types(&self) -> &'static str {
        self.types
    }

    /// Whether the shape erases `key`.
    pub(super) fn erases(&self, key: &str) -> bool {
        erased_everywhere(key)
            || erased(
                key,
                |at| matches!(at, Scope::In(name) if self.types.split(", ").any(|ty| ty == name)),
            )
    }

    /// The forms the member `key` admits.
    pub(super) fn forms(&self, key: &str) -> Option<u8> {
        self.members
            .iter()
            .find(|&&(member, _)| member == key)
            .map(|&(_, forms)| forms)
    }
}

/// The struct shape whose members are exactly the keys of `map`.
pub(super) fn shape(map: &Object) -> Option<Shape> {
    STRUCTS.iter().find_map(|&(types, members)| {
        let exact = map.len() == members.len()
            && members.iter().all(|&(member, _)| map.contains_key(member));
        exact.then_some(Shape { types, members })
    })
}

/// Where a hash-cons node (a type or a trait reference) sits, from its owner.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Step {
    /// The member itself.
    Member(&'static str),
    /// Each element of the member.
    Elements(&'static str),
    /// One element of the `skip_binder` of each binder in the member.
    Binders(&'static str, usize),
    /// A variant's payload itself.
    Payload,
    /// One element of a variant's payload.
    Index(usize),
}

/// Every position where real deduplicated output of the pin holds a hash-cons
/// node, by owner (struct shape, variant tag or declaration), sorted; the only
/// positions where a shared node, inline `Untagged` or not, is admitted.
#[rustfmt::skip]
pub(super) const NODES: &[(&str, Step)] = &[
    ("Array", Step::Index(0)),
    ("Binder", Step::Member("skip_binder")),
    ("BorrowckStatement::SetType", Step::Member("ty")),
    ("ConstGenericParam", Step::Member("ty")),
    ("ConstantExpr, Place", Step::Member("ty")),
    ("Field", Step::Member("ty")),
    ("FnPtr", Step::Index(0)),
    ("FnPtr", Step::Index(1)),
    ("FunSig", Step::Member("output")),
    ("FunSig", Step::Elements("inputs")),
    ("GenericArgs", Step::Elements("trait_refs")),
    ("GenericArgs", Step::Elements("types")),
    ("GenericParams", Step::Binders("types_outlive", 0)),
    ("Local", Step::Member("ty")),
    ("ParentClause", Step::Index(0)),
    ("RawPtr", Step::Index(0)),
    ("RawPtr", Step::Index(1)),
    ("Ref", Step::Index(1)),
    ("Slice", Step::Payload),
    ("Trait", Step::Index(0)),
    ("TraitAssocConst", Step::Member("ty")),
    ("TraitAssocTyImpl", Step::Member("value")),
    ("TraitConst", Step::Index(0)),
    ("TraitType", Step::Index(0)),
    ("TraitTypeConstraint", Step::Member("trait_ref")),
    ("TraitTypeConstraint", Step::Member("ty")),
    ("global declaration", Step::Member("ty")),
    ("trait implementation", Step::Elements("implied_trait_refs")),
];

/// What a checked position may hold besides ordinary values.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum At {
    /// No hash-cons node.
    Other,
    /// A hash-cons node.
    Node,
    /// An array of hash-cons nodes.
    Nodes,
    /// An array holding hash-cons nodes at these indices, as a bit set.
    Tuple(u64),
    /// An array of binders whose `skip_binder` is a `Tuple` of these indices.
    Binders(u64),
    /// A binder whose `skip_binder` is a `Tuple` of these indices.
    Binder(u64),
}

impl At {
    /// The position of the member `key` of `owner`, or of its payload for `None`.
    fn of(owner: &str, key: Option<&str>) -> Self {
        NODES
            .iter()
            .filter(|&&(row, _)| row == owner)
            .fold(Self::Other, |at, &(_, step)| match (step, key) {
                (Step::Member(member), Some(key)) if member == key => Self::Node,
                (Step::Elements(member), Some(key)) if member == key => Self::Nodes,
                (Step::Binders(member, index), Some(key)) if member == key => {
                    Self::Binders(Self::bit(index))
                }
                (Step::Payload, None) => Self::Node,
                (Step::Index(index), None) => at.with(index),
                _ => at,
            })
    }

    fn bit(index: usize) -> u64 {
        u32::try_from(index)
            .ok()
            .and_then(|index| 1_u64.checked_shl(index))
            .unwrap_or(0)
    }

    fn with(self, index: usize) -> Self {
        match self {
            Self::Tuple(bits) => Self::Tuple(bits | Self::bit(index)),
            _ => Self::Tuple(Self::bit(index)),
        }
    }

    /// The position of the member `key` of a `shape` object at this position.
    fn member(self, shape: &str, key: &str) -> Self {
        match self {
            Self::Binder(bits) if key == "skip_binder" => Self::Tuple(bits),
            _ => Self::of(shape, Some(key)),
        }
    }

    /// The position of element `index` of an array at this position.
    fn element(self, index: usize) -> Self {
        let hit = |bits: u64| {
            u32::try_from(index)
                .ok()
                .and_then(|index| bits.checked_shr(index))
                .is_some_and(|bits| bits & 1 == 1)
        };
        match self {
            Self::Nodes => Self::Node,
            Self::Tuple(bits) if hit(bits) => Self::Node,
            Self::Binders(bits) => Self::Binder(bits),
            _ => Self::Other,
        }
    }
}

/// Array members whose elements must have one shape, where shapes alone are
/// ambiguous (a `RegionParam` without `mutability` reads as a `TypeParam`):
/// owning shape, member, element shape.
#[rustfmt::skip]
pub(super) const ELEMENTS: &[(&str, &str, &str)] = &[
    ("GenericParams", "const_generics", "ConstGenericParam"),
    ("GenericParams", "regions", "RegionParam"),
    ("GenericParams", "types", "TypeParam"),
    ("RegionBinder", "regions", "RegionParam"),
];

impl Shape {
    /// Whether `value` is admitted as the member `key`, element shapes included.
    pub(super) fn admits(&self, key: &str, value: &Value) -> bool {
        let element = ELEMENTS
            .iter()
            .find(|&&(owner, member, _)| owner == self.types && member == key);
        self.forms(key).is_some_and(|forms| admits(forms, value))
            && element.is_none_or(|&(_, _, element)| {
                value.as_array().is_some_and(|items| {
                    items.iter().all(|item| {
                        item.as_object()
                            .and_then(shape)
                            .is_some_and(|found| found.types == element)
                    })
                })
            })
    }
}

/// The payload forms of the variant `tag`, if it is known.
pub(super) fn variant(tag: &str) -> Option<u8> {
    VARIANTS
        .binary_search_by(|&(known, _, _)| known.cmp(tag))
        .ok()
        .map(|index| VARIANTS[index].1)
}

/// The members of a declaration besides erased ones, with their forms. All
/// must be present, with the erased ones of [`erased_in_declaration`], and no
/// other may be.
#[rustfmt::skip]
pub(super) fn declaration_members(kind: ItemKind) -> &'static [(&'static str, u8)] {
    match kind {
        ItemKind::Fun => &[("body", STR | OBJ), ("generics", OBJ), ("signature", OBJ)],
        ItemKind::Global => &[("generics", OBJ), ("global_kind", STR), ("ty", OBJ), ("value", OBJ)],
        ItemKind::Type => &[("generics", OBJ), ("kind", STR | OBJ), ("layout", ARR), ("ptr_metadata", STR | OBJ), ("src", STR | OBJ)],
        ItemKind::TraitDecl => &[("consts", ARR), ("generics", OBJ), ("implied_clauses", ARR), ("methods", ARR), ("types", ARR)],
        ItemKind::TraitImpl => &[("consts", ARR), ("generics", OBJ), ("impl_trait", OBJ), ("implied_trait_refs", ARR), ("methods", ARR), ("types", ARR)],
    }
}

/// Shared nodes already checked, each with the nesting its payload adds below
/// a reference, so a later reference is bounded as if checked again.
pub(super) type Heights = BTreeMap<u64, usize>;

/// Checks one declaration against the tables, without following references,
/// and each shared node it reaches once per `seen`.
pub(super) fn check_declaration(
    pool: &BTreeMap<u64, Value>,
    kind: ItemKind,
    declaration: &Object,
    local: bool,
    seen: &mut Heights,
) -> Result<(), ShapeError> {
    let malformed = ShapeError::Construct("missing or malformed declaration member");
    let known = declaration_members(kind);
    let owner = match kind {
        ItemKind::Global => "global declaration",
        ItemKind::TraitImpl => "trait implementation",
        _ => "",
    };
    for (key, value) in declaration {
        let forms = known
            .iter()
            .find(|&&(member, _)| member == key)
            .map(|&(_, forms)| forms);
        match forms {
            Some(_) if key == "body" => check_body(pool, value, seen)?,
            Some(forms) if admits(forms, value) => {
                check(pool, value, 1, seen, At::of(owner, Some(key)))?;
            }
            Some(_) => return Err(malformed),
            None if erased_in_declaration(kind, key) => {}
            None => return Err(ShapeError::Construct("unknown declaration member")),
        }
    }
    let erased = ERASED
        .iter()
        .map(|&(member, _)| member)
        .chain(["item_meta"])
        .filter(|&member| erased_in_declaration(kind, member));
    if known
        .iter()
        .map(|&(member, _)| member)
        .chain(erased)
        .any(|member| !declaration.contains_key(member))
    {
        return Err(malformed);
    }
    match declaration
        .get("item_meta")
        .and_then(|meta| meta.get("name"))
    {
        Some(name) if !local => check(pool, name, 1, seen, At::Other).map(drop),
        _ => Ok(()),
    }
}

/// A function body: `Opaque` or `Missing`, an `Extern` name, an `Intrinsic`
/// name and argument names, an `Error` message, or `Structured` holding a
/// `GExprBody` one level below the body member.
fn check_body(
    pool: &BTreeMap<u64, Value>,
    body: &Value,
    seen: &mut Heights,
) -> Result<(), ShapeError> {
    let malformed = ShapeError::Construct("malformed function body");
    let text = |payload: &Object, key: &str| payload.get(key).is_some_and(Value::is_string);
    let intrinsic = |payload: &Object| {
        let names = payload.get("arg_names").and_then(Value::as_array);
        payload.len() == 2
            && text(payload, "name")
            && names
                .is_some_and(|names| names.iter().all(|name| name.is_string() || name.is_null()))
    };
    let error = |payload: &Object| {
        payload.len() == 2 && payload.contains_key("span") && text(payload, "msg")
    };
    match body {
        Value::String(form) if form == "Opaque" || form == "Missing" => Ok(()),
        Value::Object(map) if map.len() == 1 => match map.iter().next() {
            Some((tag, payload)) if tag == "Structured" => {
                match payload.as_object().and_then(shape) {
                    Some(found) if found.types == "GExprBody" => {
                        check(pool, payload, 2, seen, At::Other).map(drop)
                    }
                    _ => Err(malformed),
                }
            }
            Some((tag, Value::String(_))) if tag == "Extern" => Ok(()),
            Some((tag, Value::Object(payload))) if tag == "Intrinsic" && intrinsic(payload) => {
                Ok(())
            }
            Some((tag, Value::Object(payload))) if tag == "Error" && error(payload) => Ok(()),
            _ => Err(malformed),
        },
        _ => Err(malformed),
    }
}

/// Checks a value at position `at` against the tables without following
/// references, and returns the deepest nesting reached; a shared node is
/// checked where it is first reached in `seen` and costs its recorded height at
/// every reference. A shared node, inline `Untagged` or not, must sit at a
/// hash-cons position.
pub(super) fn check(
    pool: &BTreeMap<u64, Value>,
    value: &Value,
    depth: usize,
    seen: &mut Heights,
    at: At,
) -> Result<usize, ShapeError> {
    if depth > MAX_DEPTH {
        return Err(ShapeError::Depth);
    }
    let map = match value {
        Value::Object(map) => map,
        Value::Array(items) => {
            return items
                .iter()
                .enumerate()
                .try_fold(depth, |deepest, (index, item)| {
                    Ok(deepest.max(check(pool, item, depth + 1, seen, at.element(index))?))
                });
        }
        _ => return Ok(depth),
    };
    if let Some(shape) = shape(map) {
        let mut deepest = depth;
        for (key, member) in map {
            if shape.erases(key) {
                continue;
            }
            if !shape.admits(key, member) {
                return Err(ShapeError::Construct("malformed member"));
            }
            let at = at.member(shape.types, key);
            deepest = deepest.max(check(pool, member, depth + 1, seen, at)?);
        }
        return Ok(deepest);
    }
    match map.iter().next() {
        Some((tag, id)) if map.len() == 1 && tag == "Deduplicated" => {
            let (id, payload) = id
                .as_u64()
                .and_then(|id| Some((id, pool.get(&id)?)))
                .ok_or(ShapeError::Construct("undefined shared node"))?;
            if at != At::Node {
                return Err(ShapeError::Construct(
                    "shared node outside a hash-cons position",
                ));
            }
            let height = match seen.get(&id) {
                Some(&height) => height,
                None => {
                    let height = check(pool, payload, depth + 1, seen, At::Other)? - depth;
                    seen.insert(id, height);
                    height
                }
            };
            match depth + height {
                deepest if deepest > MAX_DEPTH => Err(ShapeError::Depth),
                deepest => Ok(deepest),
            }
        }
        Some((tag, inner)) if map.len() == 1 => match variant(tag) {
            Some(forms) if admits(forms, inner) => {
                check(pool, inner, depth + 1, seen, At::of(tag, None))
            }
            Some(_) => Err(ShapeError::Construct("malformed variant")),
            None => Err(ShapeError::Construct("unknown variant")),
        },
        _ => Err(ShapeError::Construct("unknown shape")),
    }
}
