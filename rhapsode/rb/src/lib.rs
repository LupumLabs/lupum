//! Ruby owners for Rhapsode text and Rhapsody byte collections.
//!
//! No replica is borrowed while Ruby code or another thread can run. Arguments
//! are converted before a borrow, and records and errors are built after it.

mod collections;
mod convert;
mod error;
mod text;

// Private, because the generated entry point carries no documentation.
mod entry {
    use magnus::{Error, RClass, RModule, Ruby, Value, function, prelude::*};

    use crate::{collections, text};

    #[magnus::init]
    fn init(ruby: &Ruby) -> Result<(), Error> {
        let module = ruby.define_module("Rhapsode")?;
        text::define(owner(ruby, module, "Text")?)?;
        collections::define(
            owner(ruby, module, "MultiValueRegister")?,
            owner(ruby, module, "ObservedSet")?,
        )?;
        collections::define_limits(module.const_get("Limits")?)
    }

    /// A class whose instances come only from its own constructors. Without an
    /// allocator, `allocate`, `dup`, `clone` and `Marshal` cannot make a writer.
    fn owner(ruby: &Ruby, module: RModule, name: &str) -> Result<RClass, Error> {
        let class = module.define_class(name, ruby.class_object())?;
        class.undef_default_alloc_func();
        class.define_singleton_method("inherited", function!(sealed, 1))?;
        Ok(class)
    }

    fn sealed(ruby: &Ruby, _subclass: Value) -> Result<(), Error> {
        Err(Error::new(
            ruby.exception_type_error(),
            "a replica class cannot be subclassed",
        ))
    }
}
