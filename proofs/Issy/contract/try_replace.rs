#[issy::post(
    r#"lemma replace: "(returned, final_target) =
  (if entry_allowed then (Inl entry_target, entry_requested)
   else (Inr entry_target, entry_target))"
proof -
  from execution show ?thesis by auto
qed"#
)]
pub fn try_replace(target: &mut bool, requested: bool, allowed: bool) -> Result<bool, bool> {
    let previous = *target;
    if allowed {
        *target = requested;
        Ok(previous)
    } else {
        Err(previous)
    }
}
