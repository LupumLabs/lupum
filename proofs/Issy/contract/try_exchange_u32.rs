#[issy::post(
    r#"lemma exchange: "(returned, final_left, final_right) =
  (if entry_allowed then (Inl entry_left, entry_right, entry_left)
   else (Inr entry_left, entry_left, entry_right))"
proof -
  from execution show ?thesis by auto
qed"#
)]
pub fn try_exchange(left: &mut u32, right: &mut u32, allowed: bool) -> Result<u32, u32> {
    let previous = *left;
    if allowed {
        *left = *right;
        *right = previous;
        Ok(previous)
    } else {
        Err(previous)
    }
}
