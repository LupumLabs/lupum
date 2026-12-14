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
    target: &mut u32,
    first: u32,
    second: u32,
    first_allowed: bool,
    second_allowed: bool,
) -> Result<u32, u32> {
    match try_replace(target, first, first_allowed) {
        Err(error) => Err(error),
        Ok(_) => try_replace(target, second, second_allowed),
    }
}

fn try_replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> {
    let previous = *target;
    if allowed {
        *target = requested;
        Ok(previous)
    } else {
        Err(previous)
    }
}
