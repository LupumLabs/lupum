#[issy::post(
    r#"lemma observe: "returned = (if entry_local \<le> entry_remote then Inl entry_local else Inr entry_local)
  \<and> final_local = max entry_local entry_remote"
proof -
  from execution show ?thesis by (auto simp: max_def)
qed"#
)]
/// Join a remote reading into the local cell. `Ok` reports that the cell now holds
/// the remote reading; `Err` reports a strictly older remote and an unchanged cell.
pub fn observe(local: &mut u32, remote: u32) -> Result<u32, u32> {
    let previous = *local;
    if previous <= remote {
        *local = remote;
        Ok(previous)
    } else {
        Err(previous)
    }
}
