#[issy::post(
    r#"lemma replace: "(returned, final_target) =
  (if entry_allowed then (Inl entry_target, entry_requested)
   else (Inr entry_target, entry_target))"
proof -
  from execution show ?thesis by auto
qed"#
)]
pub fn try_replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> {
    let previous = *target;
    let replacement = selected(allowed, requested, previous);
    let retained = preserved(allowed, requested, previous);
    if allowed {
        *target = replacement;
        Ok(retained)
    } else {
        Err(previous)
    }
}

fn selected(allowed: bool, requested: u32, previous: u32) -> u32 {
    if allowed { requested } else { previous }
}

fn preserved(allowed: bool, requested: u32, previous: u32) -> u32 {
    if allowed { previous } else { requested }
}
