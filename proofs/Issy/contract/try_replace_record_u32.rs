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
        previous: *target,
        requested,
        allowed,
        commit: false,
    };
    let select = || {
        if context.allowed {
            context.requested
        } else {
            context.previous
        }
    };
    context.commit = context.allowed;
    let after = select();
    if context.commit {
        *target = after;
        Ok(context.previous)
    } else {
        Err(context.previous)
    }
}

struct Context {
    previous: u32,
    requested: u32,
    allowed: bool,
    commit: bool,
}
