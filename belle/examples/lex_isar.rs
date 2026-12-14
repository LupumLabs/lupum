//! Stable test protocol for comparing the text lexer with pinned Isabelle.

use std::{fs::File, io::Read};

use belle::isar::{MAX_SOURCE_BYTES, Statement, lex, parse_obligation, parse_statement};

fn print_statement(statement: &Statement<'_>) {
    println!("OK");
    for token in [
        statement.command(),
        statement.name(),
        statement.proposition(),
    ] {
        print_hex(token.content());
    }
}

fn print_hex(bytes: &[u8]) {
    for byte in bytes {
        print!("{byte:02x}");
    }
    println!();
}

enum Mode {
    Lex,
    Statement,
    Obligation,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut arguments = std::env::args_os().skip(1);
    let path = arguments.next().ok_or("expected a source file")?;
    let mode = match arguments.next() {
        None => Mode::Lex,
        Some(mode) if mode == "--statement" => Mode::Statement,
        Some(mode) if mode == "--obligation" => Mode::Obligation,
        Some(_) => return Err("expected --statement or --obligation".into()),
    };
    if arguments.next().is_some() {
        return Err("unexpected argument".into());
    }
    let mut bytes = Vec::new();
    File::open(path)?
        .take((MAX_SOURCE_BYTES + 1) as u64)
        .read_to_end(&mut bytes)?;
    if bytes.len() > MAX_SOURCE_BYTES {
        println!("ERR\tSourceLimit\t0");
        return Ok(());
    }
    let source = std::str::from_utf8(&bytes)?;
    if matches!(mode, Mode::Obligation) {
        match parse_obligation(source) {
            Ok(obligation) => {
                print_statement(obligation.statement());
                match obligation.proof() {
                    Some(proof) => print_hex(proof.as_bytes()),
                    None => println!("-"),
                }
            }
            Err(error) => println!("ERR\t{error}"),
        }
        return Ok(());
    }
    if matches!(mode, Mode::Statement) {
        match parse_statement(source) {
            Ok(statement) => print_statement(&statement),
            Err(error) => println!("ERR\t{error}"),
        }
        return Ok(());
    }
    match lex(source) {
        Ok(tokens) => {
            println!("OK");
            for token in tokens {
                print!(
                    "{:?}\t{}\t{}\t",
                    token.kind(),
                    token.range().start,
                    token.range().end
                );
                for byte in token.content() {
                    print!("{byte:02x}");
                }
                println!();
            }
        }
        Err(error) => println!("ERR\t{:?}\t{}", error.kind(), error.offset()),
    }
    Ok(())
}
