#[issy::post(
    r#"lemma update_contract: "(\<not> isl returned \<longrightarrow> final_target = entry_target) \<and>
  (isl returned \<longrightarrow> returned = Inl entry_target)"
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

#[issy::post(
    r#"lemma stage_contract: "(isl returned \<longrightarrow> returned = Inl entry_target) \<and>
  (\<not> isl returned \<longrightarrow> final_target = entry_target)"
proof -
  from execution show ?thesis by (auto split: if_splits)
qed"#
)]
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

#[issy::post(
    r#"lemma restore_contract: "(isl returned \<longrightarrow> returned = Inl entry_previous) \<and>
  (\<not> isl returned \<longrightarrow> final_target = entry_previous)"
proof -
  from execution show ?thesis by (auto split: if_splits)
qed"#
)]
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
