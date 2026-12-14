//! Every public type implements `Debug`; telescope values also compare and clone.

use core::fmt::Debug;

use vav::{
    admission, assignment, boolean, cell, finite, fragment, owned, record, sequence_family,
    surface, syntax, telescope, vector,
};

fn assert_debug<T: Debug + ?Sized>() {}

#[test]
fn every_public_type_is_debug() {
    assert_debug::<admission::Binder>();
    assert_debug::<admission::Depth>();
    assert_debug::<admission::Parameter<'static>>();
    assert_debug::<admission::Signature<'static>>();
    assert_debug::<admission::Spelling>();
    assert_debug::<assignment::Declaration<'static>>();
    assert_debug::<assignment::Error>();
    assert_debug::<assignment::Lengths>();
    assert_debug::<assignment::Quotation>();
    assert_debug::<boolean::AgdaModule>();
    assert_debug::<boolean::ArityError>();
    assert_debug::<boolean::CheckedBytes<'static>>();
    assert_debug::<boolean::Encoding<'static>>();
    assert_debug::<boolean::EncodingError>();
    assert_debug::<boolean::EncodingErrorKind>();
    assert_debug::<boolean::Program>();
    assert_debug::<boolean::Quotation>();
    assert_debug::<boolean::Term>();
    assert_debug::<boolean::rzk::Error>();
    assert_debug::<boolean::rzk::ErrorKind>();
    assert_debug::<boolean::rzk::Module<'static, 'static>>();
    assert_debug::<cell::Replace<bool>>();
    assert_debug::<finite::Budget>();
    assert_debug::<finite::Code>();
    assert_debug::<finite::Error>();
    assert_debug::<finite::JoinRefusal>();
    assert_debug::<finite::Normal>();
    assert_debug::<finite::Resource>();
    assert_debug::<finite::Value>();
    assert_debug::<fragment::Construct>();
    assert_debug::<fragment::Function>();
    assert_debug::<fragment::Kind>();
    assert_debug::<fragment::Path>();
    assert_debug::<fragment::Refusal>();
    assert_debug::<owned::Argument>();
    assert_debug::<owned::Body>();
    assert_debug::<owned::Error>();
    assert_debug::<owned::Invocation>();
    assert_debug::<owned::Operation>();
    assert_debug::<owned::Owner>();
    assert_debug::<owned::Program>();
    assert_debug::<owned::Pure>();
    assert_debug::<owned::ReindexError>();
    assert_debug::<owned::Site>();
    assert_debug::<owned::Source>();
    assert_debug::<owned::continuation::Captured>();
    assert_debug::<owned::continuation::Error>();
    assert_debug::<owned::continuation::Program>();
    assert_debug::<owned::continuation::SubstitutionError>();
    assert_debug::<owned::continuation::TailView<'static>>();
    assert_debug::<owned::sequence::AdmissionError>();
    assert_debug::<owned::sequence::AdmissionFailure>();
    assert_debug::<owned::sequence::CaptureError>();
    assert_debug::<owned::sequence::CaptureFailure>();
    assert_debug::<owned::sequence::Captured>();
    assert_debug::<owned::sequence::First>();
    assert_debug::<owned::sequence::Program>();
    assert_debug::<owned::sequence::Source>();
    assert_debug::<owned::sequence::Tail>();
    assert_debug::<record::Body>();
    assert_debug::<record::Error>();
    assert_debug::<record::Program>();
    assert_debug::<record::Record<'static, bool>>();
    assert_debug::<record::SubstitutionError>();
    assert_debug::<record::continuation::Continuation>();
    assert_debug::<record::continuation::ScopeError>();
    assert_debug::<sequence_family::BoundNormal<'static, 'static, bool>>();
    assert_debug::<sequence_family::Error>();
    assert_debug::<sequence_family::Family<'static>>();
    assert_debug::<sequence_family::Refusal>();
    assert_debug::<surface::JoinError>();
    assert_debug::<surface::JoinFailure>();
    assert_debug::<surface::Joined>();
    assert_debug::<surface::JoinedCaptureFailure>();
    assert_debug::<surface::JoinedCaptured>();
    assert_debug::<surface::JoinedNames>();
    assert_debug::<surface::NamedAdmissionFailure>();
    assert_debug::<surface::NamedSequence>();
    assert_debug::<surface::Phase>();
    assert_debug::<surface::Sequence>();
    assert_debug::<surface::Stage>();
    assert_debug::<syntax::BoundedFunction>();
    assert_debug::<syntax::BoundedTokens>();
    assert_debug::<telescope::Context>();
    assert_debug::<telescope::ContextError>();
    assert_debug::<telescope::Environment<'static>>();
    assert_debug::<telescope::Error>();
    assert_debug::<telescope::Field>();
    assert_debug::<telescope::Value>();
    assert_debug::<telescope::substitution::Error>();
    assert_debug::<telescope::substitution::ExpansionError>();
    assert_debug::<telescope::substitution::Length>();
    assert_debug::<telescope::substitution::Substitution<'static, 'static>>();
    assert_debug::<telescope::substitution::Term>();
    assert_debug::<telescope::substitution::View<'static, 'static>>();
    assert_debug::<vector::Application<'static>>();
    assert_debug::<vector::Captured>();
    assert_debug::<vector::CapturedView<'static, 'static>>();
    assert_debug::<vector::Environment>();
    assert_debug::<vector::LengthError>();
    assert_debug::<vector::Program>();
    assert_debug::<vector::ScopeError>();
    assert_debug::<vector::ViewApplication<'static, 'static, 'static>>();
}

#[cfg(feature = "quiver")]
#[test]
fn every_public_quiver_type_is_debug() {
    use vav::quiver;
    assert_debug::<quiver::BindingError>();
    assert_debug::<quiver::InterpretError>();
    assert_debug::<quiver::Interpreted<'static, 'static, 'static, 1, 0, 0>>();
    assert_debug::<quiver::Telescope<'static, 'static, 1, 0>>();
    assert_debug::<quiver::ViewError>();
}

#[test]
fn debug_shows_public_state_and_elides_the_rest() {
    let program = boolean::Program::parse(quote::quote! {
        fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool)
            -> ::core::primitive::bool { x && y }
    })
    .unwrap();
    assert_eq!(format!("{program:?}"), "Program { arity: 2, .. }");
    assert_eq!(format!("{:?}", program.lower()), "Term { arity: 2, .. }");
    let error = boolean::Program::parse(quote::quote! { fn f() {} }).unwrap_err();
    assert!(!error.to_string().is_empty());

    let context = telescope::Context::new(vec![telescope::Field::Length]).unwrap();
    assert_eq!(format!("{context:?}"), "Context { fields: [Length], .. }");
}

#[test]
fn telescope_values_clone_and_compare_by_content() {
    use telescope::Value;
    let values = [
        Value::Boolean(true),
        Value::Length(2),
        Value::Vector(vec![true, false]),
    ];
    for (left, value) in values.iter().enumerate() {
        assert_eq!(&value.clone(), value);
        for (right, other) in values.iter().enumerate() {
            assert_eq!(value == other, left == right);
        }
    }
    assert_ne!(Value::Vector(vec![true]), Value::Vector(vec![false]));
    assert_eq!(format!("{:?}", values[2]), "Vector([true, false])");
}
