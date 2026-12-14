use alloc::{boxed::Box, format, string::ToString, vec::Vec};
use proc_macro2::{Ident, Span, TokenStream};
use quote::{ToTokens, quote, quote_spanned};
use syn::{
    Token,
    ext::IdentExt,
    parenthesized,
    parse::{Parse, ParseStream},
    token,
};
use vav::admission::Depth;

use super::bounded_identifier;

mod keyword {
    syn::custom_keyword!(definition);
    syn::custom_keyword!(assert);
    syn::custom_keyword!(term);
    syn::custom_keyword!(then);
    syn::custom_keyword!(True);
    syn::custom_keyword!(False);
}

pub(super) enum Input {
    Definition(Definition),
    Assertion(Definition),
    Term(Term),
}

impl Parse for Input {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        if input.peek(keyword::definition) {
            input.parse().map(Self::Definition)
        } else if input.peek(keyword::assert) {
            input.parse::<keyword::assert>()?;
            input.parse().map(Self::Assertion)
        } else if input.peek(keyword::term) {
            let term = input.parse::<keyword::term>()?;
            let mut body = Expression::parse(input, Depth::ROOT)?;
            let mut bindings = Vec::new();
            body.capture(&mut bindings);
            Ok(Self::Term(Term {
                span: term.span,
                bindings,
                body,
            }))
        } else {
            Err(input.error("expected definition, assert definition, or term"))
        }
    }
}

pub(super) struct Term {
    span: Span,
    bindings: Vec<(Ident, Ident)>,
    body: Expression,
}

impl Term {
    /// The first captured occurrence beyond Vav's parameter limit.
    pub(super) fn excess_capture(&self) -> Option<&Ident> {
        self.bindings
            .get(vav::admission::MAX_INPUTS)
            .map(|(capture, _)| capture)
    }

    pub(super) fn definition(&self) -> TokenStream {
        let name = Ident::new("__issy_term", self.span);
        let parameters = self.parameters();
        let body = &self.body;
        quote! { fn #name(#parameters) -> ::core::primitive::bool { #body } }
    }

    pub(super) fn rust(&self) -> TokenStream {
        let parameters = self.parameters();
        let captures = self.bindings.iter().map(|(capture, _)| capture);
        let body = &self.body;
        quote! { (|#parameters| -> ::core::primitive::bool { #body })(#(#captures),*) }
    }

    fn parameters(&self) -> TokenStream {
        let parameters = self.bindings.iter().map(|(_, parameter)| parameter);
        quote! { #(#parameters: ::core::primitive::bool),* }
    }
}

pub(super) struct Definition {
    pub(super) name: Ident,
    parameters: Vec<Ident>,
    body: Expression,
}

impl Parse for Definition {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        input.parse::<keyword::definition>()?;
        let name = identifier(input)?;
        let mut parameters = Vec::new();
        while input.peek(token::Paren) {
            let binder;
            parenthesized!(binder in input);
            parameters.push(identifier(&binder)?);
            binder.parse::<Token![::]>()?;
            let ty: Ident = binder.parse()?;
            if ty != "bool" || !binder.is_empty() {
                return Err(syn::Error::new(ty.span(), "expected one bool parameter"));
            }
        }
        input.parse::<Token![where]>()?;
        Ok(Self {
            name,
            parameters,
            body: Expression::parse(input, Depth::ROOT)?,
        })
    }
}

impl Definition {
    // Called only after Vav has admitted at most eight explicit parameters.
    pub(super) fn assertion(&self) -> TokenStream {
        let function = self.rust();
        let name = &self.name;
        let cases = (0..(1_usize << self.parameters.len())).map(|bits| {
            let values: Vec<bool> = (0..self.parameters.len())
                .map(|index| bits & (1 << index) != 0)
                .collect();
            let mut message = format!("Belle assertion {name} failed:");
            for (parameter, value) in self.parameters.iter().zip(&values) {
                message.push_str(&format!(" {parameter}={value}"));
            }
            if values.is_empty() {
                message.push_str(" closed definition");
            }
            // The index names no path, and the block confines the replaceable
            // diagnostic, so a stand-in `core::panic` cannot pass a false case.
            quote_spanned!(name.span()=>
                let () = [()][if #name(#(#values),*) {
                    0
                } else {
                    if true { ::core::panic!(#message); }
                    1
                }];
            )
        });
        quote! {
            const #function
            const _: () = { #(#cases)* };
        }
    }

    pub(super) fn rust(&self) -> TokenStream {
        let Self {
            name,
            parameters,
            body,
        } = self;
        let parameters = parameters.iter().map(local_name);
        quote! {
            fn #name(#(#parameters: ::core::primitive::bool),*) -> ::core::primitive::bool {
                #body
            }
        }
    }
}

fn local_name(name: &Ident) -> Ident {
    // Vav resolves locals by spelling, so emitted bindings and uses share hygiene.
    let mut local = name.clone();
    local.set_span(Span::mixed_site().located_at(name.span()));
    local
}

fn identifier(input: ParseStream<'_>) -> syn::Result<Ident> {
    let identifier: Ident = input.parse()?;
    bounded_identifier(&identifier)?;
    if matches!(
        identifier.unraw().to_string().as_str(),
        "definition" | "where" | "if" | "then" | "else" | "True" | "False" | "bool"
    ) {
        return Err(syn::Error::new(
            identifier.span(),
            "reserved Belle identifier",
        ));
    }
    Ok(identifier)
}

enum Expression {
    Literal(bool, Span),
    Parameter(Ident),
    If {
        span: Span,
        condition: Box<Self>,
        yes: Box<Self>,
        no: Box<Self>,
    },
}

impl Expression {
    fn capture(&mut self, bindings: &mut Vec<(Ident, Ident)>) {
        match self {
            Self::Literal(..) => {}
            Self::Parameter(name) => {
                // Spelling alone cannot identify bindings from different macro contexts.
                let parameter = Ident::new(
                    &format!("__issy_capture_{}", bindings.len()),
                    Span::mixed_site().located_at(name.span()),
                );
                bindings.push((name.clone(), parameter.clone()));
                *name = parameter;
            }
            Self::If {
                condition, yes, no, ..
            } => {
                condition.capture(bindings);
                yes.capture(bindings);
                no.capture(bindings);
            }
        }
    }

    fn parse(input: ParseStream<'_>, depth: Depth) -> syn::Result<Self> {
        // A refused level is reported where its expression would begin.
        let nested = |input: ParseStream<'_>| {
            depth
                .nested()
                .ok_or_else(|| input.error("Belle expression exceeds depth 32"))
        };
        if input.peek(Token![if]) {
            let branch = input.parse::<Token![if]>()?;
            let depth = nested(input)?;
            let condition = Box::new(Self::parse(input, depth)?);
            input.parse::<keyword::then>()?;
            let yes = Box::new(Self::parse(input, depth)?);
            input.parse::<Token![else]>()?;
            let no = Box::new(Self::parse(input, depth)?);
            Ok(Self::If {
                span: branch.span,
                condition,
                yes,
                no,
            })
        } else if input.peek(keyword::True) {
            Ok(Self::Literal(true, input.parse::<keyword::True>()?.span))
        } else if input.peek(keyword::False) {
            Ok(Self::Literal(false, input.parse::<keyword::False>()?.span))
        } else if input.peek(token::Paren) {
            let grouped;
            parenthesized!(grouped in input);
            let expression = Self::parse(&grouped, nested(&grouped)?)?;
            if !grouped.is_empty() {
                return Err(grouped.error("expected one Boolean expression"));
            }
            Ok(expression)
        } else if input.peek(syn::LitBool) {
            let literal: syn::LitBool = input.parse()?;
            let spelling = if literal.value { "True" } else { "False" };
            Err(syn::Error::new(
                literal.span,
                format!("expected `{spelling}`; Belle capitalizes Boolean literals"),
            ))
        } else {
            identifier(input).map(Self::Parameter)
        }
    }
}

impl ToTokens for Expression {
    fn to_tokens(&self, output: &mut TokenStream) {
        output.extend(match self {
            Self::Literal(value, span) => quote_spanned!(*span=> #value),
            Self::Parameter(name) => {
                let name = local_name(name);
                quote!(#name)
            }
            Self::If {
                span,
                condition,
                yes,
                no,
            } => {
                // Preserve DSL locations while keeping generated control flow in macro context.
                quote_spanned!(Span::mixed_site().located_at(*span)=>
                    if #condition { #yes } else { #no }
                )
            }
        });
    }
}
