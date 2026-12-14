#[issy::post(
    r#"lemma replace: "(returned, final_target) =
  (if entry_allowed then (Inl entry_target, entry_requested)
   else (Inr entry_target, entry_target))"
proof -
  from execution show ?thesis by auto
qed"#
)]
pub fn try_replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> {
    let mut context = Context {
        values: Values {
            previous: *target,
            requested,
            after: *target,
            allowed,
            commit: false,
        },
    };
    let select = || {
        if context.values.allowed {
            context.values.requested
        } else {
            context.values.previous
        }
    };
    context.values.commit = context.values.allowed;
    context.values.after = select();
    if context.values.commit {
        *target = context.values.after;
        Ok(context.values.previous)
    } else {
        Err(context.values.previous)
    }
}

struct Values<T, U> {
    previous: T,
    requested: T,
    after: T,
    allowed: U,
    commit: U,
}

struct Context<T, U> {
    values: Values<T, U>,
}
