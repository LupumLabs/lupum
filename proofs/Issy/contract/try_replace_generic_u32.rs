#[issy::post(
    r#"lemma replace: "(returned, final_target) =
  (if entry_allowed then (Inl entry_target, entry_requested)
   else (Inr entry_target, entry_target))"
proof -
  from execution show ?thesis by auto
qed"#
)]
pub fn try_replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> {
    let before = Context {
        previous: *target,
        requested: allowed,
    };
    let mut next = Context {
        previous: allowed,
        requested,
    };
    let permissions = Context {
        previous: false,
        requested: true,
    };
    let select = || {
        if before.requested {
            next.requested
        } else {
            before.previous
        }
    };
    next.previous = if before.requested {
        permissions.requested
    } else {
        permissions.previous
    };
    let after = select();
    if next.previous {
        *target = after;
        Ok(before.previous)
    } else {
        Err(before.previous)
    }
}

struct Context<T, U> {
    previous: T,
    requested: U,
}
