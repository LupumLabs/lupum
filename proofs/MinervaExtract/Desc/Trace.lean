import Desc.Store

open Aeneas Aeneas.Std Result ControlFlow Error WP
open affectio

namespace Desc

def writeBits : List desc.Event → List Bool
  | [] => []
  | .Write _ bit :: events => bit :: writeBits events
  | _ :: events => writeBits events

theorem writeBits_append (left right : List desc.Event) :
    writeBits (left ++ right) = writeBits left ++ writeBits right := by
  induction left with
  | nil => rfl
  | cons event events ih => cases event <;> simp [writeBits, ih]

/-- Fault replay retains writes without manufacturing a returned resource. -/
structure FaultReplay (before after : desc.State) (events : List desc.Event) : Prop where
  key : after.key = before.key
  live : after.live = before.live
  prefix_eq : after.prefix.val = before.prefix.val ++ writeBits events
  epoch : after.epoch = (writeBits events).foldl
    (fun epoch _ => core.num.U64.saturating_add epoch 1#u64) before.epoch
  allowance : after.allowance = (writeBits events).foldl
    (fun allowance _ => core.num.U64.saturating_sub allowance 1#u64) before.allowance

theorem FaultReplay.no_writes (state : desc.State) {events : List desc.Event}
    (h : writeBits events = []) : FaultReplay state state events :=
  ⟨rfl, rfl, by simp [h], by simp [h], by simp [h]⟩

theorem FaultReplay.trans {before middle after : desc.State} {left right : List desc.Event}
    (hl : FaultReplay before middle left) (hr : FaultReplay middle after right) :
    FaultReplay before after (left ++ right) := by
  refine ⟨hr.key.trans hl.key, hr.live.trans hl.live, ?_, ?_, ?_⟩
  · simp [hr.prefix_eq, hl.prefix_eq, writeBits_append, List.append_assoc]
  · simp [hr.epoch, hl.epoch, writeBits_append, List.foldl_append]
  · simp [hr.allowance, hl.allowance, writeBits_append, List.foldl_append]

theorem FaultReplay.unique {before left right : desc.State} {events : List desc.Event}
    (hl : FaultReplay before left events) (hr : FaultReplay before right events) : left = right := by
  have hk := hl.key.trans hr.key.symm
  have he := hl.epoch.trans hr.epoch.symm
  have hp : left.prefix = right.prefix := Subtype.ext (hl.prefix_eq.trans hr.prefix_eq.symm)
  have ha := hl.allowance.trans hr.allowance.symm
  have hv := hl.live.trans hr.live.symm
  cases left
  cases right
  congr 1

theorem private_fault_loop (outcome : desc.Outcome) (before : desc.State) (index : Std.Usize)
    (hi : index.val ≤ outcome.trace.val.length)
    (hroom : before.prefix.val.length + (writeBits (outcome.trace.val.drop index.val)).length ≤
      Usize.max) :
    ∃ after, desc.private_after_fault_loop outcome before index = ok after ∧
      FaultReplay before after (outcome.trace.val.drop index.val) := by
  unfold desc.private_after_fault_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (state, pos) =>
      pos.val ≤ outcome.trace.val.length ∧ state.key = before.key ∧ state.live = before.live ∧
      state.prefix.val ++ writeBits (outcome.trace.val.drop pos.val) =
        before.prefix.val ++ writeBits (outcome.trace.val.drop index.val) ∧
      (writeBits (outcome.trace.val.drop pos.val)).foldl
          (fun epoch _ => core.num.U64.saturating_add epoch 1#u64) state.epoch =
        (writeBits (outcome.trace.val.drop index.val)).foldl
          (fun epoch _ => core.num.U64.saturating_add epoch 1#u64) before.epoch ∧
      (writeBits (outcome.trace.val.drop pos.val)).foldl
          (fun allowance _ => core.num.U64.saturating_sub allowance 1#u64) state.allowance =
        (writeBits (outcome.trace.val.drop index.val)).foldl
          (fun allowance _ => core.num.U64.saturating_sub allowance 1#u64) before.allowance)
    (measure := fun (_, pos) => outcome.trace.val.length - pos.val)
  · rintro ⟨state, pos⟩ ⟨hpos, hk, hl, hp, he, ha⟩
    dsimp only at hpos hk hl hp he ha ⊢
    rw [desc.private_after_fault_loop.body]
    by_cases hlt : pos.val < outcome.trace.val.length
    · have hn : pos < alloc.vec.Vec.len outcome.trace := by simpa using hlt
      simp only [if_pos hn, vec_index _ _ hlt, bind_tc_ok]
      obtain ⟨next, hnxt, hnval⟩ := spec_imp_exists
        (Usize.add_spec (x := pos) (y := 1#usize)
          (by have := outcome.trace.property; scalar_tac))
      have hnv : next.val = pos.val + 1 := by simpa using hnval
      rw [List.drop_eq_getElem_cons hlt] at hp he ha
      cases event : outcome.trace.val[pos.val] with
      | Write key bit =>
        erw [event] at hp he ha
        simp only [writeBits, List.foldl_cons] at hp he ha
        have hlen := congrArg List.length hp
        simp only [List.length_append, List.length_cons] at hlen
        obtain ⟨bits, hpush, hbits⟩ := vec_push state.prefix bit (by omega)
        simp only [lift, bind_tc_ok, hpush, hnxt]
        change (next.val ≤ outcome.trace.val.length ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧
          outcome.trace.val.length - next.val < outcome.trace.val.length - pos.val
        refine ⟨⟨by omega, hk, hl, ?_, ?_, ?_⟩, by omega⟩
        · simpa only [hbits, hnv, List.append_assoc, List.singleton_append] using hp
        · simpa only [hnv] using he
        · simpa only [hnv] using ha
      | RefuseAllowance | RefuseEpoch | RefuseDomain | Fault | Close =>
        erw [event] at hp he ha
        simp only [writeBits] at hp he ha
        simp only [hnxt, bind_tc_ok]
        change (next.val ≤ outcome.trace.val.length ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧
          outcome.trace.val.length - next.val < outcome.trace.val.length - pos.val
        exact ⟨⟨by omega, hk, hl, by simpa only [hnv] using hp,
          by simpa only [hnv] using he, by simpa only [hnv] using ha⟩, by omega⟩
    · have hn : ¬ pos < alloc.vec.Vec.len outcome.trace := by simpa using hlt
      simp only [if_neg hn, spec_ok]
      have hdrop : outcome.trace.val.drop pos.val = [] := List.drop_of_length_le (by omega)
      simp only [hdrop, writeBits, List.append_nil, List.foldl_nil] at hp he ha
      exact ⟨hk, hl, hp, he, ha⟩
  · exact ⟨hi, rfl, rfl, rfl, rfl, rfl⟩

theorem private_fault_total (outcome : desc.Outcome) (before : desc.State)
    (hroom : before.prefix.val.length + (writeBits outcome.trace.val).length ≤ Usize.max) :
    ∃ after, desc.private_after_fault outcome before = ok after ∧
      FaultReplay before after outcome.trace.val := by
  obtain ⟨after, hr, hp⟩ := private_fault_loop outcome before 0#usize (by simp) (by simpa using hroom)
  exact ⟨after, by simp only [desc.private_after_fault, state_clone, bind_tc_ok, hr], by simpa using hp⟩

end Desc

/-- info: 'Desc.writeBits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.writeBits

/-- info: 'Desc.writeBits_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.writeBits_append

/-- info: 'Desc.FaultReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FaultReplay

/-- info: 'Desc.FaultReplay.no_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FaultReplay.no_writes

/-- info: 'Desc.FaultReplay.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FaultReplay.trans

/-- info: 'Desc.FaultReplay.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FaultReplay.unique

/-- info: 'Desc.private_fault_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.private_fault_loop

/-- info: 'Desc.private_fault_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.private_fault_total
