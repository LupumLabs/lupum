import Issy.Bisimulation.Native
import FixedBitRows

open Aeneas Aeneas.Std Result ControlFlow WP
open MinervaOrder.Spine

namespace Issy.Bisimulation.Native

theorem citedDepth_eq_foldl (challenges : List Chal) (replies : List Std.Usize) (c : Chal)
    (count : ℕ) : citedDepth challenges replies c count =
      ((List.range count).map fun k => (citedAnswer challenges replies c k).depth.val).foldl max 0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [citedDepth, ih, List.range_succ, List.map_append, List.foldl_append]
    rfl

private theorem same_states_accepts (sys : Slice Rel) (states : Std.Usize)
    (hall : ∀ a, (h : a < sys.length) → sys.val[a].states = states) :
    issy.bisimulation.same_states sys states = ok true := by
  obtain ⟨b, hb, hiff⟩ := spec_imp_exists (same_states_spec sys states)
  rw [hb, hiff.mpr hall]

private theorem shape_accepts {left right : Slice Rel} {records root ls rs : Std.Usize}
    (hshape : Shaped left right records root ls rs) :
    issy.bisimulation.shape left right records root = ok (core.result.Result.Ok (ls, rs)) := by
  have hrpos : 0 < right.length := by rw [hshape.right_len]; exact hshape.left_pos
  have hlabels : Slice.len left ≠ 0#usize := by
    rw [ne_eq, usize_eq_iff, Slice.len_val]
    simpa using Nat.ne_of_gt hshape.left_pos
  have hlen : Slice.len right = Slice.len left := by
    rw [usize_eq_iff, Slice.len_val, Slice.len_val]
    exact hshape.right_len
  obtain ⟨l, hl, hlv⟩ :=
    spec_imp_exists (Slice.index_usize_spec left 0#usize (by simpa using hshape.left_pos))
  obtain ⟨r, hr, hrv⟩ :=
    spec_imp_exists (Slice.index_usize_spec right 0#usize (by simpa using hrpos))
  have hls : l.states = ls := by rw [hlv]; simpa using (hshape.ls_eq hshape.left_pos).symm
  have hrs : r.states = rs := by rw [hrv]; simpa using (hshape.rs_eq hrpos).symm
  have hls0 : ls ≠ 0#usize := by rw [ne_eq, usize_eq_iff]; simpa using Nat.ne_of_gt hshape.ls_pos
  have hrs0 : rs ≠ 0#usize := by rw [ne_eq, usize_eq_iff]; simpa using Nat.ne_of_gt hshape.rs_pos
  have hls64 : ¬ls > issy.bisimulation.SPOILER_MAX_STATES := by
    rw [gt_iff_lt, UScalar.lt_equiv]
    simpa [issy.bisimulation.SPOILER_MAX_STATES] using Nat.not_lt.mpr hshape.ls_le
  have hrs64 : ¬rs > issy.bisimulation.SPOILER_MAX_STATES := by
    rw [gt_iff_lt, UScalar.lt_equiv]
    simpa [issy.bisimulation.SPOILER_MAX_STATES] using Nat.not_lt.mpr hshape.rs_le
  have hroot : ¬root ≥ records := by
    rw [ge_iff_le, usize_le_iff]
    exact Nat.not_le.mpr hshape.root_lt
  simp only [gt_iff_lt, UScalar.lt_equiv] at hls64 hrs64
  simp [issy.bisimulation.shape, hlabels, hlen, hl, hr, hls, hrs, hls0, hrs0, hls64, hrs64, hroot,
    same_states_accepts left ls hshape.left_states, same_states_accepts right rs hshape.right_states,
    bind_tc_ok]

private theorem cited_accepts {left right : List Rel} {ls rs : ℕ}
    (challenges : Slice Chal) (replies : Slice Std.Usize) (index : Std.Usize)
    (c : Chal) (defender : Std.U64)
    (hidx : index.val < challenges.length)
    (hrec : WireRecord left right challenges.val replies.val ls rs index.val c)
    (hprev : ∀ j, j < index.val → (hj : j < challenges.length) →
      challenges.val[j].left.val < 64 ∧ challenges.val[j].right.val < 64)
    (hdef : ∀ b, defender.val.testBit b = true ↔
      ∃ k, k < c.replies_len.val ∧ (reply c (citedAnswer challenges.val replies.val c k)).val = b) :
    ∃ deepest : Std.Usize, issy.bisimulation.cited c challenges replies index defender =
      ok (core.result.Result.Ok (defender, deepest)) ∧
      deepest.val = citedDepth challenges.val replies.val c c.replies_len.val := by
  let hasReply (b k : ℕ) : Prop := (reply c (citedAnswer challenges.val replies.val c k)).val = b
  have hspec : issy.bisimulation.cited c challenges replies index defender ⦃ result =>
      ∃ d : Std.Usize, result = core.result.Result.Ok (defender, d) ∧
        d.val = citedDepth challenges.val replies.val c c.replies_len.val ⦄ := by
    unfold issy.bisimulation.cited issy.bisimulation.cited_loop
    apply loop.spec_decr_nat
      (measure := fun (st : Chal × Std.U64 × Std.Usize × Std.Usize) =>
        c.replies_len.val - st.2.2.2.val)
      (inv := fun st => st.1 = c ∧ st.2.2.2.val ≤ c.replies_len.val ∧
        st.2.2.1.val = citedDepth challenges.val replies.val c st.2.2.2.val ∧
        ∀ b, st.2.1.val.testBit b = true ↔ ∃ k, k < st.2.2.2.val ∧ hasReply b k)
      (post := fun result => ∃ d : Std.Usize, result = core.result.Result.Ok (defender, d) ∧
        d.val = citedDepth challenges.val replies.val c c.replies_len.val)
      (body := fun st => issy.bisimulation.cited_loop.body challenges replies index defender
        st.1 st.2.1 st.2.2.1 st.2.2.2)
      (x := (c, 0#u64, 0#usize, 0#usize))
    · rintro ⟨rec, cov, dp, off⟩ hinv
      simp only at hinv
      obtain ⟨rfl, hoff, hdp, hcov⟩ := hinv
      unfold issy.bisimulation.cited_loop.body
      by_cases hlt : off.val < rec.replies_len.val
      · have hlt' : off < rec.replies_len := (UScalar.lt_equiv _ _).2 hlt
        rw [if_pos hlt']
        have hmax : replies.length ≤ Std.Usize.max := Slice.length_ineq replies
        have hrange : rec.replies_start.val + rec.replies_len.val ≤ replies.length := hrec.window_le
        obtain ⟨i, hi, hiv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := rec.replies_start) (y := off) (by scalar_tac))
        have hilt : i.val < replies.length := by rw [hiv]; omega
        obtain ⟨ci, hci, hciv⟩ := spec_imp_exists (Slice.index_usize_spec replies i hilt)
        have hcite : cite replies.val rec off.val = ci.val := by
          rw [hciv]
          simp only [cite, List.getD_eq_getElem?_getD]
          rw [← hiv, List.getElem?_eq_getElem hilt]
          rfl
        have hcilt : ci.val < index.val := by rw [← hcite]; exact hrec.cited_prior _ hlt
        have hcidx : ci.val < challenges.length := Nat.lt_trans hcilt hidx
        have hci' : ¬ci ≥ index := by
          rw [ge_iff_le, usize_le_iff]; exact Nat.not_le.mpr hcilt
        simp only [hi, hci, bind_tc_ok, if_neg hci']
        obtain ⟨answer, hans, hansv⟩ := spec_imp_exists (Slice.index_usize_spec challenges ci hcidx)
        have hanswer : citedAnswer challenges.val replies.val rec off.val = answer := by
          rw [citedAnswer, hcite, at'_eq hcidx, hansv]
        have hbranch : (if rec.from_left then (ok (true, answer.left, answer.right) :
              Result (Bool × Std.Usize × Std.Usize))
            else ok (false, answer.right, answer.left)) =
            ok (rec.from_left, key rec answer, reply rec answer) := by
          cases hb : rec.from_left <;> simp [key, reply, hb]
        have hkey : key rec answer = rec.target := by rw [← hanswer]; exact hrec.cited_key _ hlt
        obtain ⟨hl64, hr64⟩ := hprev ci.val hcilt hcidx
        have hreply64 : (reply rec answer).val < 64 := by
          rw [hansv]
          cases hb : rec.from_left
          · simpa [reply, hb] using hl64
          · simpa [reply, hb] using hr64
        obtain ⟨bit, hbit, hbitv⟩ := FixedBitRows.shift_one_val (reply rec answer) hreply64
        have hdef_bit : defender.val.testBit (reply rec answer).val = true :=
          (hdef _).2 ⟨off.val, hlt, by rw [hanswer]⟩
        have hnot_invented : defender &&& bit ≠ 0#u64 := by
          rw [ne_eq, and_pow_eq_zero defender bit hbitv, hdef_bit]
          decide
        have hcov_bit : cov.val.testBit (reply rec answer).val = false := by
          apply Bool.eq_false_iff.2
          intro hset
          obtain ⟨k, hk, hkr⟩ := (hcov _).1 hset
          apply hrec.reply_unique k off.val hk hlt
          rw [hanswer]
          exact (UScalar.eq_equiv _ _).2 hkr
        have hnot_duplicate : cov &&& bit = 0#u64 :=
          (and_pow_eq_zero cov bit hbitv).2 hcov_bit
        let deepest := if answer.depth > dp then answer.depth else dp
        have hselect : (if answer.depth > dp then (ok answer.depth : Result Std.Usize)
            else ok dp) = ok deepest := by
          by_cases h : answer.depth > dp <;> simp only [deepest, h, ↓reduceIte]
        have hmax_depth : deepest.val = max dp.val answer.depth.val := by
          by_cases h : answer.depth > dp
          · have hd : dp.val < answer.depth.val := (UScalar.lt_equiv _ _).1 h
            simp [deepest, h, Nat.max_eq_right (Nat.le_of_lt hd)]
          · have hd : answer.depth.val ≤ dp.val := by
              rw [gt_iff_lt, UScalar.lt_equiv] at h
              exact Nat.le_of_not_lt h
            simp [deepest, h, Nat.max_eq_left hd]
        obtain ⟨next, hnext, hnextv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := off) (y := 1#usize) (by scalar_tac))
        have hnext' : next.val = off.val + 1 := by simpa using hnextv
        simp only [hans, hbranch, bind_tc_ok]
        simp only [Aeneas.Std.uncurry]
        simp only [hkey, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbit, lift,
          if_neg hnot_invented, hnot_duplicate, hselect, hnext, bind_tc_ok, spec_ok]
        refine ⟨⟨trivial, by omega, ?_, ?_⟩, by omega⟩
        · rw [hnext', citedDepth, hanswer, hmax_depth, hdp]
        · intro b
          rw [testBit_or_pow cov bit hbitv, hcov]
          constructor
          · rintro (⟨k, hk, hkb⟩ | hbr)
            · exact ⟨k, by omega, hkb⟩
            · exact ⟨off.val, by omega, by simpa [hasReply, hanswer] using hbr.symm⟩
          · rintro ⟨k, hk, hkb⟩
            rcases Nat.lt_or_ge k off.val with hbefore | hafter
            · exact Or.inl ⟨k, hbefore, hkb⟩
            · have he : k = off.val := by omega
              subst k
              exact Or.inr (by simpa [hasReply, hanswer] using hkb.symm)
      · have hlt' : ¬off < rec.replies_len := by rw [UScalar.lt_equiv]; exact hlt
        rw [if_neg hlt']
        have he : off.val = rec.replies_len.val := by omega
        have hmask : cov = defender := by
          apply (UScalar.eq_equiv _ _).2
          apply Nat.eq_of_testBit_eq
          intro b
          apply Bool.eq_iff_iff.2
          rw [hcov, hdef, he]
        simp only [spec_ok]
        exact ⟨dp, by rw [hmask], he ▸ hdp⟩
    · simp [citedDepth]
  obtain ⟨result, hresult, d, hd, hdv⟩ := spec_imp_exists hspec
  exact ⟨d, hresult.trans (congrArg ok hd), hdv⟩

private theorem check_record_accepts
    {left right : Slice Rel} {challenges : Slice Chal} {replies : Slice Std.Usize}
    {root ls rs : Std.Usize} (hwire : StrongWire left right challenges replies root ls rs)
    (index : Std.Usize) (seen : Array Std.U64 64#usize)
    (hidx : index.val < challenges.length) (hprefix : SeenPrefix challenges.val seen index.val) :
    issy.bisimulation.check_record left right challenges replies index seen =
      ok (core.result.Result.Ok ()) := by
  unfold issy.bisimulation.check_record
  have hshape := hwire.shape
  have hlpos := hshape.left_pos
  have hrpos : 0 < right.length := by rw [hshape.right_len]; exact hlpos
  obtain ⟨c, hc, hcv⟩ := spec_imp_exists (Slice.index_usize_spec challenges index hidx)
  obtain ⟨l, hl, hlv⟩ := spec_imp_exists (Slice.index_usize_spec left 0#usize (by simpa using hlpos))
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (Slice.index_usize_spec right 0#usize (by simpa using hrpos))
  have hls : l.states = ls := by rw [hlv]; simpa using (hshape.ls_eq hlpos).symm
  have hrs : r.states = rs := by rw [hrv]; simpa using (hshape.rs_eq hrpos).symm
  have hrec := hwire.record index.val hidx
  rw [← hcv] at hrec
  have hcl : ¬c.left ≥ l.states := by
    rw [ge_iff_le, usize_le_iff, hls]
    exact Nat.not_le.mpr hrec.left_lt
  have hcr : ¬c.right ≥ r.states := by
    rw [ge_iff_le, usize_le_iff, hrs]
    exact Nat.not_le.mpr hrec.right_lt
  have hlabel : ¬c.label ≥ Slice.len left := by
    rw [ge_iff_le, usize_le_iff, Slice.len_val]
    exact Nat.not_le.mpr hrec.label_lt
  have hcl64 := Nat.lt_of_lt_of_le hrec.left_lt hshape.ls_le
  have hcr64 := Nat.lt_of_lt_of_le hrec.right_lt hshape.rs_le
  obtain ⟨seenrow, hseen, hseenv⟩ := FixedBitRows.index_eq_arow seen c.left hcl64
  obtain ⟨bit, hbit, hbitv⟩ := FixedBitRows.shift_one_val c.right hcr64
  have hseen_bit : seenrow.val.testBit c.right.val = false := by
    apply Bool.eq_false_iff.2
    rw [hseenv]
    intro hset
    obtain ⟨j, hj, hbefore, hx, hy⟩ := (hprefix _ _).1 hset
    apply hwire.pair_unique j index.val hj hidx hbefore
    rw [← hcv]
    exact Prod.ext ((usize_eq_iff _ _).2 hx) ((usize_eq_iff _ _).2 hy)
  have hseen_mask : seenrow &&& bit = 0#u64 := (and_pow_eq_zero seenrow bit hbitv).2 hseen_bit
  simp only [hc, hl, hr, bind_tc_ok, if_neg hcl, if_neg hcr, if_neg hlabel,
    hseen, hbit, lift, hseen_mask, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hlabelL := hrec.label_lt
  have hlabelR : c.label.val < right.length := by rw [hshape.right_len]; exact hlabelL
  obtain ⟨lr, hlr, hlrv⟩ := spec_imp_exists (Slice.index_usize_spec left c.label hlabelL)
  obtain ⟨rr, hrr, hrrv⟩ := spec_imp_exists (Slice.index_usize_spec right c.label hlabelR)
  obtain ⟨lm, hlm, hlmv⟩ := FixedBitRows.index_eq_arow lr.rows c.left hcl64
  obtain ⟨rm, hrm, hrmv⟩ := FixedBitRows.index_eq_arow rr.rows c.right hcr64
  have hrowL : lm = row left.val[c.label.val] c.left.val := by rw [hlmv, hlrv]; rfl
  have hrowR : rm = row right.val[c.label.val] c.right.val := by rw [hrmv, hrrv]; rfl
  have hleftBit (b : ℕ) :
      (machine left.val).step c.left.val c.label.val b ↔ lm.val.testBit b = true := by
    rw [hrowL]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hlabelL, h⟩⟩
  have hrightBit (b : ℕ) :
      (machine right.val).step c.right.val c.label.val b ↔ rm.val.testBit b = true := by
    rw [hrowR]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hlabelR, h⟩⟩
  let mover := if c.from_left then lm else rm
  let defender := if c.from_left then rm else lm
  let bound := if c.from_left then l.states else r.states
  have hbranch :
      (if c.from_left then (do
        let lr ← Slice.index_usize left c.label
        let lm ← Array.index_usize lr.rows c.left
        let rr ← Slice.index_usize right c.label
        let rm ← Array.index_usize rr.rows c.right
        ok (true, lm, rm, l.states) : Result (Bool × Std.U64 × Std.U64 × Std.Usize))
      else do
        let rr ← Slice.index_usize right c.label
        let rm ← Array.index_usize rr.rows c.right
        let lr ← Slice.index_usize left c.label
        let lm ← Array.index_usize lr.rows c.left
        ok (false, rm, lm, r.states)) = ok (c.from_left, mover, defender, bound) := by
    cases hb : c.from_left <;> simp [hb, hlr, hrr, hlm, hrm, mover, defender, bound, bind_tc_ok]
  simp only [hbranch, bind_tc_ok]
  simp only [Aeneas.Std.uncurry]
  have hbound64 : bound.val ≤ 64 := by
    cases hb : c.from_left
    · simpa [bound, hb, hrs] using hshape.rs_le
    · simpa [bound, hb, hls] using hshape.ls_le
  have htarget : c.target.val < bound.val := by
    cases hb : c.from_left <;> simpa [bound, hb, hls, hrs] using hrec.target_lt
  have htarget' : ¬c.target ≥ bound := by
    rw [ge_iff_le, usize_le_iff]
    exact Nat.not_le.mpr htarget
  have hmove : mover.val.testBit c.target.val = true := by
    have h := hrec.mover_step
    cases hb : c.from_left <;> simpa [mover, hb, hleftBit, hrightBit] using h
  obtain ⟨target_bit, htarget_bit, htarget_bitv⟩ :=
    FixedBitRows.shift_one_val c.target (Nat.lt_of_lt_of_le htarget hbound64)
  have hmover_mask : mover &&& target_bit ≠ 0#u64 := by
    rw [ne_eq, and_pow_eq_zero mover target_bit htarget_bitv, hmove]
    decide
  have hwindow : c.replies_start.val + c.replies_len.val ≤ replies.length := hrec.window_le
  have hstart : c.replies_start.val ≤ replies.length := by omega
  have hstart' : ¬c.replies_start > Slice.len replies := by
    rw [gt_iff_lt, UScalar.lt_equiv, Slice.len_val]
    exact Nat.not_lt.mpr hstart
  obtain ⟨remaining, hremaining, hremainingv⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := Slice.len replies) (y := c.replies_start) (by simpa using hstart))
  have hremaining' : remaining.val = replies.length - c.replies_start.val := by
    simpa only [Slice.len_val] using hremainingv.1
  have hlen : ¬c.replies_len > remaining := by
    rw [gt_iff_lt, UScalar.lt_equiv, hremaining']
    omega
  have hdef (b : ℕ) : defender.val.testBit b = true ↔
      ∃ k, k < c.replies_len.val ∧ (reply c (citedAnswer challenges.val replies.val c k)).val = b := by
    have h := hrec.defender_exact b
    cases hb : c.from_left <;> simpa [defender, hb, hleftBit, hrightBit] using h
  have hprev (j : ℕ) (_ : j < index.val) (hj : j < challenges.length) :
      challenges.val[j].left.val < 64 ∧ challenges.val[j].right.val < 64 :=
    ⟨Nat.lt_of_lt_of_le (hwire.record j hj).left_lt hshape.ls_le,
      Nat.lt_of_lt_of_le (hwire.record j hj).right_lt hshape.rs_le⟩
  obtain ⟨deepest, hcited, hdeepest⟩ :=
    cited_accepts challenges replies index c defender hidx hrec hprev hdef
  have hdepth := hrec.depth_eq
  have hdepth0 : c.depth ≠ 0#usize := by
    rw [ne_eq, usize_eq_iff]
    simp; omega
  obtain ⟨depth, hsub, hsubv⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := c.depth) (y := 1#usize) (by simp; omega))
  have hsub' : depth = deepest := by
    rw [usize_eq_iff, hsubv.1, hdeepest]
    simp; omega
  simp only [if_neg htarget', htarget_bit, bind_tc_ok, if_neg hmover_mask, if_neg hstart',
    hremaining, if_neg hlen, hcited, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, if_neg hdepth0, hsub, hsub']

private theorem check_records_accepts
    {left right : Slice Rel} {challenges : Slice Chal} {replies : Slice Std.Usize}
    {root ls rs : Std.Usize} (hwire : StrongWire left right challenges replies root ls rs) :
    issy.bisimulation.check_records left right challenges replies = ok (core.result.Result.Ok ()) := by
  have hspec : issy.bisimulation.check_records left right challenges replies ⦃ r =>
      r = core.result.Result.Ok () ⦄ := by
    unfold issy.bisimulation.check_records issy.bisimulation.check_records_loop
    apply loop.spec_decr_nat
      (measure := fun st : Array Std.U64 64#usize × Std.Usize => challenges.length - st.2.val)
      (inv := fun st => st.2.val ≤ challenges.length ∧ SeenPrefix challenges.val st.1 st.2.val)
      (post := fun r => r = core.result.Result.Ok ())
      (body := fun st => issy.bisimulation.check_records_loop.body left right challenges replies st.1 st.2)
      (x := (Array.repeat 64#usize 0#u64, 0#usize))
    · rintro ⟨seen, index⟩ hinv
      simp only at hinv
      obtain ⟨hle, hp⟩ := hinv
      unfold issy.bisimulation.check_records_loop.body
      by_cases hlt : index < Slice.len challenges
      · rw [if_pos hlt]
        have hidx : index.val < challenges.length := by
          rwa [UScalar.lt_equiv, Slice.len_val] at hlt
        have hcheck := check_record_accepts hwire index seen hidx hp
        obtain ⟨c, hc, hcv⟩ := spec_imp_exists (Slice.index_usize_spec challenges index hidx)
        have hrec := hwire.record index.val hidx
        rw [← hcv] at hrec
        have hcl64 := Nat.lt_of_lt_of_le hrec.left_lt hwire.shape.ls_le
        have hcr64 := Nat.lt_of_lt_of_le hrec.right_lt hwire.shape.rs_le
        obtain ⟨bit, hbit, hbitv⟩ := FixedBitRows.shift_one_val c.right hcr64
        obtain ⟨seenrow, hseen, hseenv⟩ := FixedBitRows.index_eq_arow seen c.left hcl64
        obtain ⟨updated, hupdate, hupdatev⟩ := spec_imp_exists
          (Array.update_spec seen c.left (seenrow ||| bit) (by simpa using hcl64))
        have hmax : challenges.length ≤ Std.Usize.max := Slice.length_ineq challenges
        obtain ⟨next, hnext, hnextv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hnext' : next.val = index.val + 1 := by simpa using hnextv
        simp only [hcheck, hc, hbit, hseen, hupdate, hnext, bind_tc_ok, lift, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hupdatev, hseenv, hnext']
        exact seenPrefix_set seen index.val hidx c hcv hcl64 bit hbitv hp
      · rw [if_neg hlt]
        simp only [spec_ok]
    · refine ⟨by simp, ?_⟩
      intro x y
      rw [FixedBitRows.arow_repeat]
      split <;> simp
  obtain ⟨result, hresult, hval⟩ := spec_imp_exists hspec
  rw [hresult, hval]

private theorem StrongWire.root_lt
    {left right : Slice Rel} {challenges : Slice Chal} {replies : Slice Std.Usize}
    {root ls rs : Std.Usize} (wire : StrongWire left right challenges replies root ls rs) :
    root.val < challenges.length := by
  simpa only [Slice.len_val] using wire.shape.root_lt

/-- The extracted spoiler checker accepts every strong wire certificate and returns the
depth stored at its actual root. -/
theorem StrongWire.accepts
    {left right : Slice Rel} {challenges : Slice Chal} {replies : Slice Std.Usize}
    {root ls rs : Std.Usize} (wire : StrongWire left right challenges replies root ls rs) :
    issy.bisimulation.spoiler_check_extraction_root left right challenges replies root =
      ok (issy.bisimulation.Verdict.Apart (challenges.val[root.val]'wire.root_lt).depth) := by
  unfold issy.bisimulation.spoiler_check_extraction_root issy.bisimulation.check_parts
  obtain ⟨c, hc, hcv⟩ := spec_imp_exists (Slice.index_usize_spec challenges root wire.root_lt)
  simp only [shape_accepts wire.shape, check_records_accepts wire, hc, hcv, bind_tc_ok]

end Issy.Bisimulation.Native

/-- info: 'Issy.Bisimulation.Native.StrongWire.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.StrongWire.accepts

/-- info: 'Issy.Bisimulation.Native.citedDepth_eq_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.citedDepth_eq_foldl
