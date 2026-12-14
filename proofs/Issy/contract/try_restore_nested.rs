#[issy::post(
    r#"lemma restore_nested: "(returned, final_target) = (Inl entry_target, entry_target)"
proof -
  from execution show ?thesis by auto
qed"#
)]
pub fn restore_nested(target: &mut bool) -> Result<bool, bool> {
    match retain(target) {
        Ok(previous) => {
            *target = previous;
            match retain(target) {
                Ok(value) => Ok(value),
                Err(value) => {
                    *target = previous;
                    Ok(value)
                }
            }
        }
        Err(value) => Ok(value),
    }
}

fn retain(target: &mut bool) -> Result<bool, bool> {
    Ok(*target)
}
