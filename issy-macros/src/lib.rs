//! Procedural macro implementations re-exported by the Issy frontend.
//!
//! Depend on `issy`, which re-exports [`issy!`], [`post`] and [`settle`] at the
//! same paths under its `macros` feature.

use proc_macro::TokenStream;

/// Emit a Boolean definition, finite assertion, or expression in Rust's scope.
///
/// `definition` emits a private function with up to eight explicit `bool`
/// parameters. `term` copies Boolean identifiers from the invocation scope in
/// source order, including identifiers in unselected branches. Each occurrence
/// occupies one of the eight parameter positions, even for repeated names. Rust
/// resolves the admitted identifiers and checks their types.
///
/// Raw and Unicode identifiers are allowed up to 64 UTF-8 bytes in the token
/// spelling, including `r#`. The reserved spellings `definition`, `where`,
/// `if`, `then`, `else`, `True`, `False`, and `bool` are checked after stripping
/// `r#`.
///
/// The expression language consists of `True`, `False`, identifiers,
/// parentheses, and total `if ... then ... else ...` expressions. Nesting is
/// limited to 32 levels including the outermost expression. Vav checks
/// admission at expansion time. The emitted code uses primitive Rust Booleans.
///
/// ```
/// # extern crate issy_macros as issy;
/// use issy::issy;
///
/// issy! {
///     definition choose (condition :: bool) (value :: bool) where
///         if condition then value else False
/// }
///
/// fn main() {
///     let enabled = true;
///     let ready = false;
///     let allowed = issy! { term if enabled then ready else False };
///     assert_eq!(allowed, choose(enabled, ready));
/// }
/// ```
///
/// `assert definition` makes the definition const-callable and checks all Boolean
/// assignments during Rust constant evaluation, with at most 256 calls. A false
/// case fails compilation. With `core`'s own `panic!`, the error gives the
/// definition name and assignment; if a stand-in `panic!` returns, the path-free
/// index check still fails the case, without the assignment.
///
/// ```
/// # extern crate issy_macros as issy;
/// use issy::issy;
///
/// issy! {
///     assert definition reflexive (value :: bool) where
///         if value then value else True
/// }
///
/// fn main() {
///     const CHECKED: bool = reflexive(false);
///     assert!(CHECKED);
/// }
/// ```
///
/// ```compile_fail,E0308
/// # extern crate issy_macros as issy;
/// use issy::issy;
/// fn main() {
///     let count = 3_u32;
///     let _ = issy! { term count };
/// }
/// ```
///
/// ```compile_fail,E0425
/// # extern crate issy_macros as issy;
/// use issy::issy;
/// fn main() {
///     let _ = issy! { term missing };
/// }
/// ```
#[proc_macro]
pub fn issy(input: TokenStream) -> TokenStream {
    match belle::frontend::expand(input.into()) {
        Ok(rust) => rust.into(),
        Err(error) => error.to_compile_error().into(),
    }
}

/// Declare a postcondition for compiler-linked verification.
///
/// Use a safe, synchronous function with a body, a nongeneric signature, and
/// Rust's default ABI. Omit `extern` and `where`. The one to eight parameters
/// use distinct names or `mut name` bindings, with elided lifetimes on mutable
/// references. Receivers and parameter attributes are refused. Parameter names
/// and closure binders are limited to 64 UTF-8 bytes including `r#`. A closure
/// predicate reference may use 66 bytes to include a raw prefix.
///
/// Both forms observe entry values, the complete Rust return, and the final
/// values of admitted mutable parameters. An `Err` return retains its payload
/// and the cell state produced by the function.
///
/// # Boolean predicate
///
/// The closure form accepts `bool` inputs, up to one `&mut bool`, and a `bool`
/// or `Result<bool, bool>` return. Its binder denotes the return. A mutable
/// parameter name denotes its final value, and `old(parameter)` denotes its
/// entry value. Other parameter names denote entry values. Use Boolean literals,
/// `!`, `&&`, `||`, `==`, `!=`, total `if` expressions, and matches on a
/// `Result` return binder. Each match has one unguarded `Ok(value)` arm and one
/// unguarded `Err(error)` arm. Several matches can appear in separate
/// subexpressions outside other match arms. Payload names are local to their
/// arms and distinct from the parameters and return binder.
///
/// ```
/// # extern crate issy_macros as issy;
/// #[issy::post(|outcome|
///     (match outcome {
///         Ok(value) => allowed && value == old(cell),
///         Err(error) => !allowed && error == old(cell),
///     }) && (match outcome {
///         Ok(_value) => cell == requested,
///         Err(_error) => cell == old(cell),
///     })
/// )]
/// fn try_replace(cell: &mut bool, requested: bool, allowed: bool) -> Result<bool, bool> {
///     let before = *cell;
///     if allowed {
///         *cell = requested;
///         Ok(before)
///     } else {
///         Err(before)
///     }
/// }
///
/// fn main() {
///     let mut cell = false;
///     assert_eq!((try_replace(&mut cell, true, false), cell), (Err(false), false));
///     assert_eq!((try_replace(&mut cell, true, true), cell), (Ok(false), true));
/// }
/// ```
///
/// # Isar statement
///
/// A string literal contains a named `lemma` or `theorem`. It offers
/// `entry_<parameter>`, `returned`, and `final_<parameter>` for each mutable
/// parameter. Parameter names must be ASCII. Expansion checks the header and
/// observation names. Scalar annotations can include a restricted Isar proof
/// body. The workspace verifier supplies `execution` to structured scalar
/// proofs and checks the proposition against the extracted function.
///
/// In addition to the Boolean signatures, this form accepts `bool` and `u32`
/// value inputs with one or two `&mut u32` parameters and a `Result<u32, u32>`
/// return. Two-cell observations follow parameter order. The named-outcome form
/// accepts `bool`, `u32`, `Option<u32>`, and single-identifier named value types
/// with a named return. It requires a statement header by itself. Verification
/// of this form is specific to the workspace's lifecycle dispatch fixture.
///
/// ```
/// # extern crate issy_macros as issy;
/// #[issy::post(r#"lemma replace: "returned = entry_cell \<and> final_cell = entry_requested""#)]
/// fn replace(cell: &mut bool, requested: bool) -> bool {
///     let before = *cell;
///     *cell = requested;
///     before
/// }
///
/// fn main() {
///     let mut cell = false;
///     assert_eq!((replace(&mut cell, true), cell), (false, true));
/// }
/// ```
///
/// # Verification
///
/// Verification uses the workspace's pinned Charon and Aeneas tools and Lean.
/// Isar postconditions in the scalar profiles also use Isabelle. Under
/// `cfg(issy_verify)` the attribute emits an isolated predicate marked for
/// Charon. The standalone runner supplies the configuration and tool
/// registration. It builds submitted source with the checkout's Issy path
/// dependency and workspace lockfile. The proof concerns the extracted
/// function from that build. The annotation adds no runtime calls or snapshots.
///
/// The predicate copies each observation type from the signature, names `Ok`
/// and `Err` through the signature's `Result` path, and returns the bare
/// `bool`; the expansion writes no `::core` path. A module item named `bool`
/// or `Result` reaches the predicate as it reaches the signature, so the two
/// agree. If that item is not the builtin `bool` or `core::result::Result`,
/// the verification build fails to compile or the workspace verifier refuses
/// the capture. The macro reads the profile it admits from tokens and the
/// verifier reads its own from resolved types; an alias such as
/// `type u32 = bool` can make them differ, and the proof concerns the
/// verifier's.
///
/// Predicate syntax and the signature use the shared budget. Isar source has a
/// separate 16 KiB decoded-byte limit. The original attributes and body tokens
/// are retained. The body's statements get their own scope, so its items do
/// not reach the predicate's copied names.
/// The scalar verifier requires exactly one linked predicate for the selected
/// function. During expansion, the macro rejects another attribute on the item
/// when it is spelled `post`, `issy::post`, or `::issy::post`.
#[proc_macro_attribute]
pub fn post(attribute: TokenStream, item: TokenStream) -> TokenStream {
    match belle::frontend::expand_post(attribute.into(), item.into()) {
        Ok(rust) => rust.into(),
        Err(error) => error.to_compile_error().into(),
    }
}

/// Attach an Agda contract to an admitted Boolean function.
///
/// In this version compilation settles admission only: the function lies in
/// the closed Boolean fragment below and is emitted with only a type check
/// added. The named proof
/// is settled by Agda checking the obligation that `issy settle emit`
/// writes for the source file, never by compilation. Settling it at compile time from a
/// checker-issued receipt is not implemented.
///
/// `module` names a dotted Agda module, imported as `Spec`. `predicate` names
/// a predicate on the curried function `Bool → ... → Bool`, and `proof` a
/// definition that must inhabit it at the generated implementation. Each is
/// required exactly once as a plain string literal of at most 128 ASCII bytes.
/// Other keys are refused.
///
/// ```
/// # extern crate issy_macros as issy;
/// #[issy::settle(module = "VavBoolSpec", predicate = "Meet", proof = "meet-contract")]
/// pub const fn meet(
///     x: ::core::primitive::bool,
///     y: ::core::primitive::bool,
/// ) -> ::core::primitive::bool {
///     x && y
/// }
///
/// fn main() {
///     const BOTH: bool = meet(true, true);
///     assert!(BOTH && !meet(true, false));
/// }
/// ```
///
/// Admitted functions are safe, synchronous, and monomorphic, optionally
/// `const`, with at most eight by-value parameters and a return type, each
/// spelled `::core::primitive::bool`. Bodies contain Boolean literals,
/// parameters, `!`, `&&`, `||`, parentheses, and total `if` expressions.
/// Of the attributes Rust passes to the macro, those other than documentation
/// are refused, as are calls, statements, macros, aliases, references, and
/// unclassified syntax. An attribute Rust has already evaluated, such as a true
/// `#[cfg(...)]` written above `#[issy::settle]`, never reaches the macro;
/// `issy settle emit`, which reads the source file, refuses it. The annotated
/// function is limited to 1,024 tokens, 32 group levels and 32 expression
/// levels. Admission is syntactic; the type check fails to compile
/// unless each spelled type is the primitive `bool`, so a crate renamed to
/// `core` cannot supply another `bool`.
///
/// The expansion is the original function preceded by a `doc` attribute that
/// holds the generated Agda module, with the type check as a constant first in
/// its body. It adds no other paths and no runtime code.
/// Expansion reads no files or environment and runs no checker.
///
/// A refusal replaces the function with a `compile_error!` at the offending
/// tokens. Such diagnostics carry no rustc error code. A spelled type that
/// resolves to anything but the primitive `bool` passes admission and fails the
/// type check, which rustc reports as E0308.
///
/// ```compile_fail
/// # extern crate issy_macros as issy;
/// #[issy::settle(module = "Spec", predicate = "Law", proof = "law")]
/// fn unsupported(x: u64) -> u64 { x + 1 }
/// ```
///
/// ```compile_fail
/// # extern crate issy_macros as issy;
/// #[issy::settle(module = "Spec", predicate = "Law", proof = "law")]
/// fn effect() -> ::core::primitive::bool { panic!("effect") }
/// ```
///
/// ```compile_fail
/// # extern crate issy_macros as issy;
/// #[issy::settle(module = "Spec", predicate = "Law", proof = "law", receipt = "r")]
/// fn unknown(x: ::core::primitive::bool) -> ::core::primitive::bool { x }
/// ```
#[doc(alias = "contract")]
#[proc_macro_attribute]
pub fn settle(attribute: TokenStream, item: TokenStream) -> TokenStream {
    match belle::frontend::contract::expand(attribute.into(), item.into()) {
        Ok(rust) => rust.into(),
        Err(error) => error.to_compile_error().into(),
    }
}
