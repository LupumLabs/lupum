#[issy::post(
    r#"lemma bounds: "returned =
  (if entry_policy then
     (if entry_requested_lower \<le> entry_requested_upper then Inl entry_lower else Inr entry_lower)
   else Inr entry_lower) \<and>
  (isl returned \<longrightarrow> final_lower = entry_requested_lower \<and>
    final_upper = entry_requested_upper) \<and>
  (\<not> isl returned \<longrightarrow> final_lower = entry_lower \<and>
    final_upper = entry_upper)"
proof -
  from execution show ?thesis by (auto split: if_splits)
qed"#
)]
pub fn try_bounds(
    lower: &mut u32,
    upper: &mut u32,
    requested_lower: u32,
    requested_upper: u32,
    policy: bool,
) -> Result<u32, u32> {
    let previous = *lower;
    if policy && requested_lower <= requested_upper {
        *lower = requested_lower;
        *upper = requested_upper;
        Ok(previous)
    } else {
        Err(previous)
    }
}
