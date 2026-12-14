#[issy::post(
    r#"lemma replace_twice: "(returned, final_target) =
  (if entry_first_allowed
   then (if entry_second_allowed then (Inl entry_first, entry_second)
         else (Inr entry_first, entry_first))
   else (Inr entry_target, entry_target))"
proof -
  from execution show ?thesis by auto
qed"#
)]
pub fn replace_twice(
    target: &mut bool,
    first: bool,
    second: bool,
    first_allowed: bool,
    second_allowed: bool,
) -> Result<bool, bool> {
    match try_replace(target, first, first_allowed) {
        Err(error) => Err(error),
        Ok(_) => try_replace(target, second, second_allowed),
    }
}

fn try_replace(target: &mut bool, requested: bool, allowed: bool) -> Result<bool, bool> {
    let previous = *target;
    if allowed {
        *target = requested;
        Ok(previous)
    } else {
        Err(previous)
    }
}
