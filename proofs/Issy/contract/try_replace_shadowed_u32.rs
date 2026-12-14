#[issy::post(
    r#"lemma replace: "(returned, final_target) =
  (if entry_allowed then (Inl entry_target, entry_requested)
   else (Inr entry_target, entry_target))"
proof -
  from execution show ?thesis by auto
qed"#
)]
pub fn try_replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> {
    let (previous, requested) = (*target, requested);
    let selected = || {
        let (previous, requested) = (requested, previous);
        if allowed {
            previous
        } else {
            requested
        }
    };
    let after = selected();
    if allowed {
        *target = after;
        Ok(previous)
    } else {
        Err(previous)
    }
}
