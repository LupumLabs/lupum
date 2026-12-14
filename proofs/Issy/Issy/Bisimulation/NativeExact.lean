import Issy.Bisimulation.NativeAcceptance
import Issy.Bisimulation.Quotient

/-! The extracted checker enforces exactness on the graph decoded from the caller's
slices. Reply windows need not be contiguous with one another or disjoint. -/

namespace Issy.Bisimulation.Native

open Aeneas Aeneas.Std Result WP MinervaOrder.Spine

namespace WireRecord

variable {left right : List Rel} {challenges : List Chal} {replies : List Std.Usize}
  {ls rs i : ℕ} {c : Chal}

private theorem window_length (h : WireRecord left right challenges replies ls rs i c) :
    (window replies c).length = c.replies_len.val := by
  have := h.window_le
  simp only [window, List.length_map, List.length_take, List.length_drop]
  omega

private theorem window_at {k : ℕ} (hk : k < (window replies c).length) :
    (window replies c)[k] = cite replies c k := by
  have bound : c.replies_start.val + k < replies.length := by
    simp only [window, List.length_map, List.length_take, List.length_drop] at hk
    omega
  rw [cite_eq bound]
  simp only [window, List.getElem_map, List.getElem_take, List.getElem_drop]

private theorem nodup (h : WireRecord left right challenges replies ls rs i c) :
    (window replies c).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro k l hk hl hkl he
  rw [window_at hk, window_at hl] at he
  apply h.reply_unique k l hkl (by rwa [h.window_length] at hl)
  rw [citedAnswer, citedAnswer, he]

private theorem legal (h : WireRecord left right challenges replies ls rs i c)
    (hi : i < challenges.length) {j : ℕ} (hj : j ∈ window replies c) :
    ∃ bound : j < challenges.length,
      Quotient.Responds (machine left) (machine right) c.left.val c.right.val
        (toRecord replies c).challenge challenges[j].left.val challenges[j].right.val := by
  obtain ⟨k, hk, len, rfl⟩ := mem_window.mp hj
  rw [← cite_eq len]
  have bound := lt_trans (h.cited_prior k hk) hi
  refine ⟨bound, ?_⟩
  have keyOk := h.cited_key k hk
  have step := (h.defender_exact (reply c (citedAnswer challenges replies c k)).val).mpr
    ⟨k, hk, rfl⟩
  cases side : c.from_left <;>
    simp only [citedAnswer, at'_eq bound, key, reply, toRecord, side, Bool.false_eq_true,
      ↓reduceIte, Quotient.Responds, usize_eq_iff] at step keyOk ⊢ <;>
    exact ⟨keyOk, step⟩

private theorem depth (h : WireRecord left right challenges replies ls rs i c)
    (hi : i < challenges.length) :
    c.depth.val = 1 + ((window replies c).map fun j =>
      (((challenges.map (toRecord replies))[j]?).map Record.depth).getD 0).foldl max 0 := by
  rw [h.depth_eq, citedDepth_eq_foldl]
  congr 2
  apply List.ext_getElem
  · simp [h.window_length]
  · intro k hl hr
    have hk : k < (window replies c).length := by simpa using hr
    have bound := lt_trans (h.cited_prior k (by rwa [h.window_length] at hk)) hi
    simp only [List.getElem_map, List.getElem_range]
    rw [window_at hk, citedAnswer, at'_eq bound, List.getElem?_map, List.getElem?_eq_getElem bound]
    rfl

end WireRecord

/-- Every strong wire has distinct pair keys, exactly the legal replies without
duplication, and a depth one greater than the maximum child depth in each row. -/
theorem StrongWire.exact {left right : Slice Rel} {challenges : Slice Chal}
    {replies : Slice Std.Usize} {root ls rs : Std.Usize}
    (wire : StrongWire left right challenges replies root ls rs) :
    Quotient.Exact (machine left.val) (machine right.val) (toGraph challenges.val replies.val root) := by
  constructor
  · have hs := check_parts_spec left right challenges replies root
    have accepted := wire.accepts
    unfold issy.bisimulation.spoiler_check_extraction_root at accepted
    rw [accepted, spec_ok] at hs
    exact (hs _ rfl).choose_spec.1
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    simp only [toGraph, List.length_map] at hi hj
    apply wire.pair_unique i j hi hj hij
    simpa only [toGraph, List.getElem_map, toRecord, Prod.mk.injEq, usize_eq_iff] using he
  · intro i hi
    have bound : i < challenges.length := by simpa [toGraph] using hi
    rw [getElem_toGraph _ _ _ bound]
    exact (wire.record i bound).nodup
  · intro i hi j hj
    have bound : i < challenges.length := by simpa [toGraph] using hi
    rw [getElem_toGraph _ _ _ bound] at hj ⊢
    obtain ⟨len, legal⟩ := (wire.record i bound).legal bound hj
    refine ⟨by simpa [toGraph] using len, ?_⟩
    rw [getElem_toGraph _ _ _ len]
    exact legal
  · intro i hi
    have bound : i < challenges.length := by simpa [toGraph] using hi
    rw [getElem_toGraph _ _ _ bound]
    exact (wire.record i bound).depth bound

/-- An accepted certificate denotes an exact graph on the actual input machines. -/
theorem accepted_exact (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (root depth : Std.Usize)
    (accepted : issy.bisimulation.spoiler_check_extraction_root left right challenges replies root =
      ok (issy.bisimulation.Verdict.Apart depth)) :
    Quotient.Exact (machine left.val) (machine right.val) (toGraph challenges.val replies.val root) := by
  obtain ⟨_, _, _, _, wire⟩ := accepted_strongWire left right challenges replies root depth accepted
  exact wire.exact

end Issy.Bisimulation.Native

/-- info: 'Issy.Bisimulation.Native.StrongWire.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.StrongWire.exact

/-- info: 'Issy.Bisimulation.Native.accepted_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.accepted_exact
