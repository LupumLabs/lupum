//! Ruby owners for replicated text, and for registers, sets and maps of bytes.
//!
//! No replica is borrowed while Ruby code or another thread can run. Arguments
//! are converted before a borrow, and records and errors are built after it. A
//! change checks that its writer is not frozen before it decodes a frame, and
//! again at the moment it borrows it. Every owner's class is looked
//! up while the extension loads, because that lookup can run Ruby code and must
//! not be entered twice.

mod collections;
mod convert;
#[cfg(unix)]
mod durable;
mod error;
mod manifest;
mod text;

// Private, because the generated entry point carries no documentation.
mod entry {
    use magnus::{Error, RClass, RModule, Ruby, Value, function, prelude::*};

    #[cfg(unix)]
    use crate::durable;
    use crate::{collections, convert, manifest, text};

    #[magnus::init]
    fn init(ruby: &Ruby) -> Result<(), Error> {
        let module = ruby.define_module("Rhapsode")?;
        module.define_singleton_method("peek", function!(convert::peek, 1))?;
        text::define(owner(ruby, module, "Text")?)?;
        #[cfg(unix)]
        durable::define(owner(ruby, module, "DurableText")?)?;
        convert::define_scope(module.const_get("Scope")?)?;
        convert::define_view(module.const_get("ViewVersion")?)?;
        manifest::define(module.const_get("Manifest")?)?;
        collections::define(
            owner(ruby, module, "MultiValueRegister")?,
            owner(ruby, module, "ObservedSet")?,
            owner(ruby, module, "ObservedMap")?,
        )?;
        collections::records::init(ruby);
        collections::define_limits(module.const_get("CollectionLimits")?)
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
