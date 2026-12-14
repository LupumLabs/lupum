use super::{
    BorrowKind, Context, Function, Operation, Place, PlaceKind, Reason, Result, Statement, Ty,
};

fn place(value: &Place) -> String {
    match &value.kind {
        PlaceKind::Local(index) => format!("(.local {index})"),
        PlaceKind::Deref(base) => format!("(.deref {})", place(base)),
        PlaceKind::Field {
            base,
            declaration,
            field,
        } => format!("(.field {} {declaration} {field})", place(base)),
    }
}

fn block(statements: &[Statement]) -> String {
    let mut output = String::from("[");
    for (index, statement) in statements.iter().enumerate() {
        if index != 0 {
            output.push_str(",\n  ");
        }
        let id = statement.id;
        output.push_str(&match &statement.operation {
            Operation::StorageLive(local) => format!(".live {id} {local}"),
            Operation::StorageDead(local) => format!(".dead {id} {local}"),
            Operation::Borrow {
                destination,
                kind,
                place: source,
            } => {
                let kind = match kind {
                    BorrowKind::Mut => ".mutable",
                    BorrowKind::TwoPhaseMut => ".reserved",
                };
                format!(".borrow {id} {destination} {kind} {}", place(source))
            }
            Operation::Call {
                function,
                moved,
                destination,
                unwind,
                ..
            } => format!(
                ".call {id} {function} {moved} {destination} {}",
                block(unwind)
            ),
            Operation::Return => format!(".ret {id}"),
            Operation::UnwindResume => format!(".unwind {id}"),
        });
    }
    output.push(']');
    output
}

fn receiver_declaration(function: &Function) -> Result<usize> {
    match &function.receiver {
        Ty::Reference { target, .. } => match target.as_ref() {
            Ty::Record { declaration, .. } => Ok(*declaration),
            _ => Err(Reason::Type),
        },
        _ => Err(Reason::Type),
    }
}

pub(super) fn render(context: &Context<'_>) -> Result<String> {
    let borrowed_type = receiver_declaration(&context.borrowed)?;
    let retiring_type = receiver_declaration(&context.retiring)?;
    Ok(format!(
        "-- Generated from the admitted LLBC context by Horatio.\n\
         -- Normal reference origins only; no loan-validity or native-adequacy claim.\n\
         import Minerva.Verification.Issy.BorrowOrigins\n\n\
         namespace Issy.Lifecycle.ReferenceBodies\n\n\
         open Minerva.Verification.Issy.BorrowOrigins\n\n\
         def borrowedType : Nat := {borrowed_type}\n\
         def retiringType : Nat := {retiring_type}\n\
         def borrowedDeclaration : Nat := {}\n\
         def retiringDeclaration : Nat := {}\n\n\
         def borrowed : Body := {}\n\n\
         def retiring : Body := {}\n\n\
         end Issy.Lifecycle.ReferenceBodies",
        context.borrowed.declaration,
        context.retiring.declaration,
        block(&context.borrowed.statements),
        block(&context.retiring.statements),
    ))
}
