//! Emit the fixed subject or a bounded Boolean assertion caller.

use std::{env, error::Error, fs, io, io::Read, path::PathBuf};

use proc_macro2::Ident;
use quote::quote;
use syn::ext::IdentExt;

use belle::frontend::Definition;

const SOURCE: &str = include_str!("../../proofs/Issy/emitted/source.issy");

fn main() -> Result<(), Box<dyn Error>> {
    let mut arguments = env::args_os().skip(1);
    let first = arguments.next();
    if first.as_deref() == Some(std::ffi::OsStr::new("--assertion")) {
        let source = arguments.next().map(PathBuf::from);
        let output = arguments.next().map(PathBuf::from);
        if let (Some(source), Some(output), None) = (source, output, arguments.next()) {
            return assertion(source, output);
        }
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "usage: emit_subject --assertion SOURCE NEW_OUTPUT_DIRECTORY",
        )
        .into());
    }
    let output = first.map(PathBuf::from);
    let Some(output) = output.filter(|_| arguments.next().is_none()) else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "usage: emit_subject NEW_OUTPUT_DIRECTORY",
        )
        .into());
    };
    let definition = Definition::parse(SOURCE.parse()?)?;
    let rust = format!("{}\n", definition.rust());
    let lowered = definition.into_program().lower();
    let bytes = lowered.agda()?.as_str().as_bytes().to_vec();
    let quotation = vav::boolean::Quotation::new(lowered, bytes)?;
    let checked = quotation.checked_bytes();
    let arity = format!("{}\n", checked.term().arity());

    fs::create_dir(&output)?;
    fs::write(output.join("subject.rs"), rust)?;
    fs::write(output.join("subject.agda"), checked.as_bytes())?;
    fs::write(output.join("arity.txt"), arity)?;
    Ok(())
}

fn assertion(source: PathBuf, output: PathBuf) -> Result<(), Box<dyn Error>> {
    let file = open_source(&source)?;
    let mut source = String::new();
    file.take(65537).read_to_string(&mut source)?;
    if source.len() > 65536 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "assertion source exceeds 64 KiB",
        )
        .into());
    }
    let tokens: proc_macro2::TokenStream = source.parse()?;
    let definition = Definition::parse(tokens.clone())?;
    let name = definition.name();
    let entry = if name.unraw() == "__issy_assertion" {
        "__issy_assertion_"
    } else {
        "__issy_assertion"
    };
    let entry_name = Ident::new(entry, name.span());
    let parameters: Vec<Ident> = (0..definition.program().arity())
        .map(|index| Ident::new(&format!("input_{index}"), name.span()))
        .collect();
    let rust = quote! {
        #![allow(dead_code, unused_variables)]
        issy::issy! { assert #tokens }
        pub fn #entry_name(#(#parameters: ::core::primitive::bool),*) -> ::core::primitive::bool {
            self::#name(#(#parameters),*)
        }
    };
    fs::create_dir(&output)?;
    fs::write(output.join("source.issy"), source)?;
    fs::write(output.join("root.rs"), format!("{rust}\n"))?;
    fs::write(output.join("arity.txt"), format!("{}\n", parameters.len()))?;
    fs::write(output.join("entry.txt"), format!("{entry}\n"))?;
    Ok(())
}

#[cfg(unix)]
fn open_source(source: &std::path::Path) -> io::Result<fs::File> {
    use std::os::unix::fs::OpenOptionsExt;
    let file = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(source)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "assertion source must be a regular file",
        ));
    }
    Ok(file)
}

#[cfg(not(unix))]
fn open_source(_source: &std::path::Path) -> io::Result<fs::File> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "assertion extraction requires Unix",
    ))
}
