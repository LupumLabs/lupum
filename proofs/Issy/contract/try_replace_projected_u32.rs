#[issy::post(
    r#"lemma replace: "(returned, final_target) =
  (if entry_allowed then (Inl entry_target, entry_requested)
   else (Inr entry_target, entry_target))"
proof -
  from execution show ?thesis by auto
qed"#
)]
pub fn try_replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> {
    let mut context = (*target, requested, allowed, false);
    let select = || {
        if context.2 {
            context.1
        } else {
            context.0
        }
    };
    context.3 = context.2;
    let after = select();
    if context.3 {
        *target = after;
        Ok(context.0)
    } else {
        Err(context.0)
    }
}
