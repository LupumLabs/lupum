#[issy::post(
    r#"lemma update_or_restore: "(returned, final_target) =
  (if entry_authorized \<and> \<not> entry_maintenance \<and>
      entry_valid \<and> \<not> entry_cancelled
   then (Inl entry_target, entry_candidate)
   else (Inr entry_target, entry_target))"
proof -
  from execution show ?thesis by (auto split: if_splits)
qed"#
)]
/// Install the candidate only when both policies accept.
pub fn update(
    target: &mut u32,
    candidate: u32,
    authorized: bool,
    maintenance: bool,
    valid: bool,
    cancelled: bool,
) -> Result<u32, u32> {
    match stage(target, candidate, authorized, maintenance) {
        Err(previous) => Err(previous),
        Ok(previous) => commit_or_restore(target, previous, valid, cancelled),
    }
}

fn stage(
    target: &mut u32,
    candidate: u32,
    authorized: bool,
    maintenance: bool,
) -> Result<u32, u32> {
    let allowed = issy::issy! {
        term if authorized then if maintenance then False else True else False
    };
    let previous = *target;
    if allowed {
        *target = candidate;
        Ok(previous)
    } else {
        Err(previous)
    }
}

fn commit_or_restore(
    target: &mut u32,
    previous: u32,
    valid: bool,
    cancelled: bool,
) -> Result<u32, u32> {
    let accepted = issy::issy! {
        term if valid then if cancelled then False else True else False
    };
    if accepted {
        Ok(previous)
    } else {
        *target = previous;
        Err(previous)
    }
}
