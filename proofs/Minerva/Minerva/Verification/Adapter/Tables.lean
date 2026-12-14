/- The generated `check_tables` decides `Static`.

   Each checker of `Adapter.Funs` has one total specification: it returns `ok`, and it
   accepts exactly when its part of `Static` holds. `row_counts` gives the number of rows
   of each state. This number decides the `alone` and `marks` fields. `busy` decides the
   `cuts` field. -/
import Minerva.Verification.Adapter.Sets

open Aeneas Aeneas.Std Result ControlFlow Error WP

namespace Minerva.Verification.Adapter

abbrev Checked := core.result.Result Unit adapter.Defect

theorem rejected {d : adapter.Defect} {P : Prop} (h : ¬ P) :
    ∃ r, (ok (.Err d) : Result Checked) = ok r ∧ (r = .Ok () ↔ P) :=
  ⟨_, rfl, iff_of_false (fun h => nomatch h) h⟩

/-! ## Generic scans -/

/-- A first-failure scan returns `Ok` exactly when every index below `n` passes. -/
theorem scan_check (n : ℕ) (P : ℕ → Prop)
    (body : Option adapter.Defect × Std.Usize × Bool →
      Result (ControlFlow (Option adapter.Defect × Std.Usize × Bool) (Option adapter.Defect)))
    (hstep : ∀ (found : Option adapter.Defect) (i : Std.Usize), i.val < n →
      (P i.val ∧ ∃ i1 : Std.Usize, i1.val = i.val + 1 ∧
          body (found, i, false) = ok (cont (found, i1, false))) ∨
        (¬ P i.val ∧ ∃ d, body (found, i, false) = ok (cont (some d, i, true))))
    (hstop : ∀ (found : Option adapter.Defect) (i : Std.Usize), i.val < n →
      body (found, i, true) = ok (done found))
    (hdone : ∀ (found : Option adapter.Defect) (i : Std.Usize) stop, n ≤ i.val →
      body (found, i, stop) = ok (done found)) :
    ∃ r, (do
        let found ← loop body (none, 0#usize, false)
        match found with
        | none => ok (core.result.Result.Ok ())
        | some defect => ok (core.result.Result.Err defect) : Result Checked) = ok r ∧
      (r = .Ok () ↔ ∀ j < n, P j) := by
  obtain ⟨x, hx, hnone, -⟩ := scan_spec n P (fun _ _ => True) body
    (fun found i hi => (hstep found i hi).imp id fun ⟨h, d, hd⟩ => ⟨h, d, trivial, hd⟩)
    hstop hdone
  simp only [hx, bind_tc_ok]
  cases x with
  | none => exact ⟨_, rfl, iff_of_true rfl (hnone.mp rfl)⟩
  | some d => exact rejected fun h => nomatch hnone.mpr h

theorem vec_len_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length :=
  alloc.vec.Vec.len_val v

theorem forall_index {α : Type} (l : List α) (Q : α → Prop) :
    (∀ j < l.length, ∀ h : j < l.length, Q l[j]) ↔ ∀ x ∈ l, Q x := by
  constructor
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact h j hj hj
  · intro h j _ hj
    exact h _ (List.getElem_mem hj)

/-! ## Transducer tables -/

/-- `check_memories` accepts exactly the tables whose entries are memories. -/
theorem check_memories_spec (entries : alloc.vec.Vec Std.U16) (memories : Std.Usize)
    (table : adapter.Table) :
    ∃ r, adapter.check_memories entries memories table = ok r ∧
      (r = .Ok () ↔ ∀ e ∈ entries.val, e.val < memories.val) := by
  unfold adapter.check_memories adapter.check_memories_loop
  obtain ⟨r, hr, hp⟩ := scan_check entries.val.length
    (fun j => ∀ h : j < entries.val.length, entries.val[j].val < memories.val)
    (fun (found1, entry1, stop1) =>
      adapter.check_memories_loop.body entries memories table found1 entry1 stop1)
    (fun found j hj => by
      simp only [adapter.check_memories_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ hj]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, lift_ok]
      by_cases h : entries.val[j.val].val < memories.val
      · obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
        refine Or.inl ⟨fun _ => h, j1, hj1v, ?_⟩
        rw [if_neg (by scalar_tac), hj1]
        rfl
      · rw [if_pos (by scalar_tac)]
        exact Or.inr ⟨fun h' => h (h' hj), _, rfl⟩)
    (fun _ _ _ => by simp only [adapter.check_memories_loop.body]; rw [if_pos (by scalar_tac)]; rfl)
    (fun _ _ _ _ => by simp only [adapter.check_memories_loop.body]; rw [if_neg (by scalar_tac)])
  exact ⟨r, hr, hp.trans (forall_index _ fun e : Std.U16 => e.val < memories.val)⟩

theorem pick_fault_spec (pick : adapter.Pick) (memories encodings : Std.Usize) :
    ∃ o, adapter.pick_fault pick memories encodings = ok o ∧
      (o = none ↔ pick.encoding.val < encodings.val ∧ pick.next.val < memories.val) := by
  unfold adapter.pick_fault
  simp only [lift_ok, bind_tc_ok]
  split
  · exact ⟨_, rfl, iff_of_false (fun h => nomatch h) fun ⟨h, _⟩ => by scalar_tac⟩
  · split
    · exact ⟨_, rfl, iff_of_false (fun h => nomatch h) fun ⟨_, h⟩ => by scalar_tac⟩
    · exact ⟨_, rfl, iff_of_true rfl ⟨by scalar_tac, by scalar_tac⟩⟩

/-- `check_picks` accepts exactly the picks with an encoding and a memory in range. -/
theorem check_picks_spec (entries : alloc.vec.Vec adapter.Pick) (memories encodings : Std.Usize) :
    ∃ r, adapter.check_picks entries memories encodings = ok r ∧
      (r = .Ok () ↔ ∀ e ∈ entries.val,
        e.encoding.val < encodings.val ∧ e.next.val < memories.val) := by
  unfold adapter.check_picks adapter.check_picks_loop
  obtain ⟨r, hr, hp⟩ := scan_check entries.val.length
    (fun j => ∀ h : j < entries.val.length,
      entries.val[j].encoding.val < encodings.val ∧ entries.val[j].next.val < memories.val)
    (fun (found1, entry1, stop1) =>
      adapter.check_picks_loop.body entries memories encodings found1 entry1 stop1)
    (fun found j hj => by
      simp only [adapter.check_picks_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ hj]
      obtain ⟨o, ho, hop⟩ := pick_fault_spec entries.val[j.val] memories encodings
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, ho]
      cases o with
      | none =>
        obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
        exact Or.inl ⟨fun _ => hop.mp rfl, j1, hj1v, by rw [hj1]; rfl⟩
      | some f => exact Or.inr ⟨(fun h => nomatch hop.mpr (h hj)), _, rfl⟩)
    (fun _ _ _ => by simp only [adapter.check_picks_loop.body]; rw [if_pos (by scalar_tac)]; rfl)
    (fun _ _ _ _ => by simp only [adapter.check_picks_loop.body]; rw [if_neg (by scalar_tac)])
  exact ⟨r, hr, hp.trans (forall_index _ fun e : adapter.Pick =>
    e.encoding.val < encodings.val ∧ e.next.val < memories.val)⟩

theorem eq_mul_iff_mod {a m c : ℕ} (hm : 0 < m) : a = m * c ↔ a % m = 0 ∧ a / m = c := by
  constructor
  · rintro rfl
    exact ⟨Nat.mul_mod_right m c, Nat.mul_div_cancel_left c hm⟩
  · rintro ⟨h1, h2⟩
    rw [← h2, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)]

/-- `product_is` decides `len = outer * inner` without overflow. -/
theorem product_is_spec (len outer inner : Std.Usize) :
    ∃ b, adapter.product_is len outer inner = ok b ∧
      (b = true ↔ len.val = outer.val * inner.val) := by
  unfold adapter.product_is
  split
  · rename_i h
    refine ⟨_, rfl, ?_⟩
    have h0 : outer.val = 0 := by scalar_tac
    rw [h0, Nat.zero_mul, decide_eq_true_iff]
    exact UScalar.eq_equiv _ _
  · rename_i h
    have h0 : 0 < outer.val := by scalar_tac
    obtain ⟨m, hm, hmv⟩ := spec_imp_exists (Usize.rem_spec len (y := outer) (by omega))
    simp only [hm, bind_tc_ok]
    rw [eq_mul_iff_mod h0]
    split
    · rename_i hz
      have hz' : m.val = 0 := by scalar_tac
      obtain ⟨q, hq, hqv⟩ := spec_imp_exists (Usize.div_spec len (y := outer) (by omega))
      simp only [hq, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      rw [decide_eq_true_iff, UScalar.eq_equiv, hqv, ← hmv, hz']
      exact (and_iff_right rfl).symm
    · rename_i hz
      have hz' : m.val ≠ 0 := by scalar_tac
      exact ⟨_, rfl, iff_of_false (fun h => nomatch h) fun ⟨h, _⟩ => hz' (hmv ▸ h)⟩

/-- The transducer checks of `check_transducer`, in the order of the code. -/
def TransducerOK (al : adapter.Alphabet) (tr : adapter.Transducer) : Prop :=
  tr.init.val.length = al.initial_views.val ∧ (∀ e ∈ tr.init.val, e.val < tr.memories.val) ∧
    tr.observe.val.length = tr.memories.val * al.deliveries.val ∧
    (∀ e ∈ tr.observe.val, e.val < tr.memories.val) ∧
    tr.choose.val.length = tr.memories.val * (al.views.val * al.privates.val) ∧
    (∀ e ∈ tr.choose.val,
      e.encoding.val < al.encodings.val ∧ e.next.val < tr.memories.val) ∧
    tr.receipt.val.length = tr.memories.val * al.receipts.val ∧
    (∀ e ∈ tr.receipt.val, e.val < tr.memories.val)

theorem usize_bne (a b : Std.Usize) : (a != b) = true ↔ a.val ≠ b.val := by
  simp only [bne_iff_ne, ne_eq, UScalar.neq_to_neq_val]

/-- `check_transducer` accepts exactly the transducers that pass `TransducerOK`. -/
theorem check_transducer_spec (al : adapter.Alphabet) (tr : adapter.Transducer)
    (hm : 0 < tr.memories.val) :
    ∃ r, adapter.check_transducer al tr = ok r ∧ (r = .Ok () ↔ TransducerOK al tr) := by
  unfold adapter.check_transducer TransducerOK
  simp only []
  split
  · rename_i h
    rw [usize_bne, vec_len_val] at h
    exact rejected fun hc => h hc.1
  rename_i hinit
  rw [usize_bne, vec_len_val, not_not] at hinit
  obtain ⟨r, hr, hp⟩ := check_memories_spec tr.init tr.memories .Init
  simp only [hr, bind_tc_ok]
  cases r with
  | Err d => exact rejected fun hc => nomatch hp.mpr hc.2.1
  | Ok u =>
  have hinit' := hp.mp rfl
  obtain ⟨b, hb, hbp⟩ :=
    product_is_spec (alloc.vec.Vec.len tr.observe) tr.memories al.deliveries
  rw [vec_len_val] at hbp
  simp only [hb, bind_tc_ok]
  cases b with
  | false => exact rejected fun hc => nomatch hbp.mpr hc.2.2.1
  | true =>
  have hobs := hbp.mp rfl
  obtain ⟨r, hr, hp⟩ := check_memories_spec tr.observe tr.memories .Observe
  simp only [↓reduceIte, hr, bind_tc_ok]
  cases r with
  | Err d => exact rejected fun hc => nomatch hp.mpr hc.2.2.2.1
  | Ok u =>
  have hobs' := hp.mp rfl
  obtain ⟨m2, hm2, hm2v⟩ := spec_imp_exists
    (Usize.rem_spec (alloc.vec.Vec.len tr.choose) (y := tr.memories) (by omega))
  rw [vec_len_val] at hm2v
  simp only [hm2, bind_tc_ok]
  split
  · rename_i h
    rw [usize_bne] at h
    refine rejected fun hc => h ?_
    rw [hm2v, hc.2.2.2.2.1, Nat.mul_mod_right]
    rfl
  rename_i h0
  rw [usize_bne, not_not] at h0
  obtain ⟨q, hq, hqv⟩ := spec_imp_exists
    (Usize.div_spec (alloc.vec.Vec.len tr.choose) (y := tr.memories) (by omega))
  rw [vec_len_val] at hqv
  obtain ⟨b, hb, hbp⟩ := product_is_spec q al.views al.privates
  have hch : b = true ↔
      tr.choose.val.length = tr.memories.val * (al.views.val * al.privates.val) := by
    rw [hbp, hqv, eq_mul_iff_mod hm, ← hm2v, h0]
    exact (and_iff_right rfl).symm
  simp only [hq, hb, bind_tc_ok]
  cases b with
  | false => exact rejected fun hc => nomatch hch.mpr hc.2.2.2.2.1
  | true =>
  obtain ⟨r, hr, hp⟩ := check_picks_spec tr.choose tr.memories al.encodings
  simp only [↓reduceIte, hr, bind_tc_ok]
  cases r with
  | Err d => exact rejected fun hc => nomatch hp.mpr hc.2.2.2.2.2.1
  | Ok u =>
  have hpk := hp.mp rfl
  obtain ⟨b, hb, hbp⟩ := product_is_spec (alloc.vec.Vec.len tr.receipt) tr.memories al.receipts
  rw [vec_len_val] at hbp
  simp only [hb, bind_tc_ok]
  cases b with
  | false => exact rejected fun hc => nomatch hbp.mpr hc.2.2.2.2.2.2.1
  | true =>
  obtain ⟨r, hr, hp⟩ := check_memories_spec tr.receipt tr.memories .Receipt
  simp only [↓reduceIte]
  exact ⟨r, hr, hp.trans
    ⟨fun h => ⟨hinit, hinit', hobs, hobs', hch.mp rfl, hpk, hbp.mp rfl, h⟩,
    fun h => h.2.2.2.2.2.2.2⟩⟩

/-! ## Anchors and the alphabet -/

/-- The anchor range check of `anchor_fault`. -/
def AnchorOK (i : Inst) (a : adapter.Anchor) : Prop :=
  a.canonical.val < i.canonical.states.val ∧ a.candidate.val < i.candidate.states.val ∧
    a.initial_view.val < i.alphabet.initial_views.val

theorem anchor_fault_spec (i : Inst) (a : adapter.Anchor) :
    ∃ o, adapter.anchor_fault i a = ok o ∧ (o = none ↔ AnchorOK i a) := by
  unfold adapter.anchor_fault AnchorOK
  simp only [lift_ok, bind_tc_ok]
  split
  · exact ⟨_, rfl, iff_of_false (fun h => nomatch h) fun ⟨h, _⟩ => by scalar_tac⟩
  · split
    · exact ⟨_, rfl, iff_of_false (fun h => nomatch h) fun ⟨_, h, _⟩ => by scalar_tac⟩
    · split
      · exact ⟨_, rfl, iff_of_false (fun h => nomatch h) fun ⟨_, _, h⟩ => by scalar_tac⟩
      · exact ⟨_, rfl, iff_of_true rfl ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩⟩

/-- `check_anchors` accepts exactly the anchors that pass `AnchorOK`. -/
theorem check_anchors_spec (i : Inst) :
    ∃ r, adapter.check_anchors i = ok r ∧
      (r = .Ok () ↔ ∀ a ∈ i.anchors.val, AnchorOK i a) := by
  unfold adapter.check_anchors adapter.check_anchors_loop
  obtain ⟨r, hr, hp⟩ := scan_check i.anchors.val.length
    (fun j => ∀ h : j < i.anchors.val.length, AnchorOK i i.anchors.val[j])
    (fun (found1, anchor1, stop1) => adapter.check_anchors_loop.body i found1 anchor1 stop1)
    (fun found j hj => by
      simp only [adapter.check_anchors_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ hj]
      obtain ⟨o, ho, hop⟩ := anchor_fault_spec i i.anchors.val[j.val]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, ho]
      cases o with
      | none =>
        obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
        exact Or.inl ⟨fun _ => hop.mp rfl, j1, hj1v, by rw [hj1]; rfl⟩
      | some f => exact Or.inr ⟨(fun h => nomatch hop.mpr (h hj)), _, rfl⟩)
    (fun _ _ _ => by simp only [adapter.check_anchors_loop.body]; rw [if_pos (by scalar_tac)]; rfl)
    (fun _ _ _ _ => by simp only [adapter.check_anchors_loop.body]; rw [if_neg (by scalar_tac)])
  exact ⟨r, hr, hp.trans (forall_index _ (AnchorOK i))⟩

/-- The domain and envelope checks of `check_alphabet`. -/
def AlphabetOK (i : Inst) : Prop :=
  i.alphabet.letters.val ≤ 65536 ∧ i.alphabet.inputs.val ≤ i.alphabet.letters.val ∧
    0 < i.adapter.memories.val ∧ i.canonical.states.val ≤ 64 ∧
    i.adapter.memories.val ≤ 64 ∧
    i.candidate.states.val * i.adapter.memories.val ≤ 64 ∧ 0 < i.anchors.val.length

/-- `check_alphabet` accepts exactly the instances that pass `AlphabetOK`. -/
theorem check_alphabet_spec (i : Inst) :
    ∃ r, adapter.check_alphabet i = ok r ∧ (r = .Ok () ↔ AlphabetOK i) := by
  have hl := max_letters_val
  have hs := max_states_val
  unfold adapter.check_alphabet AlphabetOK
  split
  · exact rejected fun ⟨h, _⟩ => by scalar_tac
  split
  · exact rejected fun ⟨_, h, _⟩ => by scalar_tac
  split
  · exact rejected fun ⟨_, _, h, _⟩ => by scalar_tac
  have hm : 0 < i.adapter.memories.val := by scalar_tac
  split
  · exact rejected fun ⟨_, _, _, h, _⟩ => by scalar_tac
  split
  · exact rejected fun ⟨_, _, _, _, h, _⟩ => by scalar_tac
  obtain ⟨q, hq, hqv⟩ := spec_imp_exists
    (Usize.div_spec adapter.MAX_STATES (y := i.adapter.memories) (by omega))
  rw [hs] at hqv
  simp only [hq, bind_tc_ok]
  split
  · rename_i h
    have h' : ¬ i.candidate.states.val ≤ 64 / i.adapter.memories.val := by scalar_tac
    rw [Nat.le_div_iff_mul_le hm] at h'
    exact rejected fun ⟨_, _, _, _, _, h, _⟩ => h' h
  rename_i h
  have h' : i.candidate.states.val ≤ 64 / i.adapter.memories.val := by scalar_tac
  rw [Nat.le_div_iff_mul_le hm] at h'
  split
  · exact rejected fun ⟨_, _, _, _, _, _, h⟩ => by scalar_tac
  · exact ⟨_, rfl, iff_of_true rfl ⟨by scalar_tac, by scalar_tac, hm, by scalar_tac,
      by scalar_tac, h', by scalar_tac⟩⟩

/-! ## Rows -/

/-- `check_step` decides `StepOK` once the rank table has one entry per state. -/
theorem check_step_spec (pl : adapter.Plant) (side : adapter.Side) (index source : Std.Usize)
    (target : Std.U16) (hrank : pl.rank.val.length = pl.states.val)
    (hsrc : source.val < pl.states.val) :
    ∃ r, adapter.check_step pl side index source target = ok r ∧
      (r = .Ok () ↔ StepOK pl source.val target.val) := by
  unfold adapter.check_step StepOK rankOf
  simp only [lift_ok, bind_tc_ok, adapter.row_fault]
  split
  · exact rejected fun ⟨h, _⟩ => by scalar_tac
  rename_i ht
  have ht' : target.val < pl.states.val := by scalar_tac
  rw [vec_index _ _ (by rw [cast_usize]; omega), vec_index _ _ (by omega)]
  simp only [bind_tc_ok]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  simp only [cast_usize]
  split
  · exact rejected fun ⟨_, h⟩ => by scalar_tac
  · exact ⟨_, rfl, iff_of_true rfl ⟨ht', by scalar_tac⟩⟩

/-- `check_targets` decides `StepOK` for every target of a Choose row. -/
theorem check_targets_spec (pl : adapter.Plant) (index source : Std.Usize)
    (targets : alloc.vec.Vec Std.U16) (hrank : pl.rank.val.length = pl.states.val)
    (hsrc : source.val < pl.states.val) :
    ∃ r, adapter.check_targets pl index source targets = ok r ∧
      (r = .Ok () ↔ ∀ t ∈ targets.val, StepOK pl source.val t.val) := by
  unfold adapter.check_targets adapter.check_targets_loop
  obtain ⟨r, hr, hp⟩ := scan_check targets.val.length
    (fun j => ∀ h : j < targets.val.length, StepOK pl source.val targets.val[j].val)
    (fun (found1, encoding1, stop1) =>
      adapter.check_targets_loop.body pl index source targets found1 encoding1 stop1)
    (fun found j hj => by
      simp only [adapter.check_targets_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ hj]
      obtain ⟨o, ho, hop⟩ := check_step_spec pl .Candidate index source targets.val[j.val]
        hrank hsrc
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, ho]
      cases o with
      | Ok u =>
        obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
        exact Or.inl ⟨fun _ => hop.mp rfl, j1, hj1v, by rw [hj1]; rfl⟩
      | Err d => exact Or.inr ⟨(fun h => nomatch hop.mpr (h hj)), _, rfl⟩)
    (fun _ _ _ => by simp only [adapter.check_targets_loop.body]; rw [if_pos (by scalar_tac)]; rfl)
    (fun _ _ _ _ => by simp only [adapter.check_targets_loop.body]; rw [if_neg (by scalar_tac)])
  exact ⟨r, hr, hp.trans (forall_index _ fun t : Std.U16 => StepOK pl source.val t.val)⟩

/-- `check_row` decides `RowOK` for the row at `index`. -/
theorem check_row_spec (al : adapter.Alphabet) (pl : adapter.Plant) (side : adapter.Side)
    (index : Std.Usize) (hidx : index.val < pl.rows.val.length)
    (hrank : pl.rank.val.length = pl.states.val) :
    ∃ r, adapter.check_row al pl side index = ok r ∧
      (r = .Ok () ↔ RowOK al pl side pl.rows.val[index.val]) := by
  unfold adapter.check_row
  rw [vec_index _ _ hidx]
  simp only [bind_tc_ok, lift_ok, adapter.row_fault]
  generalize pl.rows.val[index.val] = row
  obtain ⟨source, kind⟩ := row
  unfold RowOK
  dsimp only
  split
  · exact rejected fun ⟨h, _⟩ => by scalar_tac
  have hs : source.val < pl.states.val := by scalar_tac
  have hcs : (UScalar.cast .Usize source).val < pl.states.val := by rw [cast_usize]; exact hs
  have step := fun s t => check_step_spec pl s index (UScalar.cast .Usize source) t hrank hcs
  simp only [cast_usize] at step
  cases kind with
  | Letter l t =>
    dsimp only
    split
    · exact rejected fun ⟨_, h, _⟩ => by scalar_tac
    split
    · exact rejected fun ⟨_, _, h⟩ => by scalar_tac
    exact ⟨_, rfl, iff_of_true rfl ⟨hs, by scalar_tac, by scalar_tac⟩⟩
  | Silent t =>
    obtain ⟨r, hr, hp⟩ := step side t
    exact ⟨r, hr, hp.trans (and_iff_right hs).symm⟩
  | Observe d t =>
    cases side with
    | Canonical => exact rejected fun ⟨_, h, _⟩ => nomatch h
    | Candidate =>
      dsimp only
      split
      · exact rejected fun ⟨_, _, h, _⟩ => by scalar_tac
      rename_i hd
      obtain ⟨r, hr, hp⟩ := step .Candidate t
      exact ⟨r, hr, hp.trans ⟨fun h => ⟨hs, rfl, by scalar_tac, h⟩, fun h => h.2.2.2⟩⟩
  | Choose v z ts =>
    cases side with
    | Canonical => exact rejected fun ⟨_, h, _⟩ => nomatch h
    | Candidate =>
      dsimp only
      split
      · exact rejected fun ⟨_, _, h, _⟩ => by scalar_tac
      split
      · exact rejected fun ⟨_, _, _, h, _⟩ => by scalar_tac
      split
      · rename_i hw
        rw [usize_bne, vec_len_val] at hw
        exact rejected fun ⟨_, _, _, _, h, _⟩ => hw h
      rename_i hw
      rw [usize_bne, vec_len_val, not_not] at hw
      obtain ⟨r, hr, hp⟩ :=
        check_targets_spec pl index (UScalar.cast .Usize source) ts hrank hcs
      simp only [cast_usize] at hp
      exact ⟨r, hr, hp.trans ⟨fun h => ⟨hs, rfl, by scalar_tac, by scalar_tac, hw, h⟩,
        fun h => h.2.2.2.2.2⟩⟩
  | Receipt d t =>
    cases side with
    | Canonical => exact rejected fun ⟨_, h, _⟩ => nomatch h
    | Candidate =>
      dsimp only
      split
      · exact rejected fun ⟨_, _, h, _⟩ => by scalar_tac
      obtain ⟨r, hr, hp⟩ := step .Candidate t
      exact ⟨r, hr, hp.trans ⟨fun h => ⟨hs, rfl, by scalar_tac, h⟩, fun h => h.2.2.2⟩⟩

/-- `check_rows` decides `RowOK` for every row. -/
theorem check_rows_spec (al : adapter.Alphabet) (pl : adapter.Plant) (side : adapter.Side)
    (hrank : pl.rank.val.length = pl.states.val) :
    ∃ r, adapter.check_rows al pl side = ok r ∧
      (r = .Ok () ↔ ∀ x ∈ pl.rows.val, RowOK al pl side x) := by
  unfold adapter.check_rows adapter.check_rows_loop
  obtain ⟨r, hr, hp⟩ := scan_check pl.rows.val.length
    (fun j => ∀ h : j < pl.rows.val.length, RowOK al pl side pl.rows.val[j])
    (fun (found1, index1, stop1) => adapter.check_rows_loop.body al pl side found1 index1 stop1)
    (fun found j hj => by
      simp only [adapter.check_rows_loop.body]
      rw [if_pos (by scalar_tac)]
      obtain ⟨o, ho, hop⟩ := check_row_spec al pl side j hj hrank
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, ho]
      cases o with
      | Ok u =>
        obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
        exact Or.inl ⟨fun _ => hop.mp rfl, j1, hj1v, by rw [hj1]; rfl⟩
      | Err d => exact Or.inr ⟨(fun h => nomatch hop.mpr (h hj)), _, rfl⟩)
    (fun _ _ _ => by simp only [adapter.check_rows_loop.body]; rw [if_pos (by scalar_tac)]; rfl)
    (fun _ _ _ _ => by simp only [adapter.check_rows_loop.body]; rw [if_neg (by scalar_tac)])
  exact ⟨r, hr, hp.trans (forall_index _ (RowOK al pl side))⟩

/-! ## Row counts -/

/-- The number of rows with source `c`. -/
def rowCount (rows : List adapter.Row) (c : ℕ) : ℕ := rows.countP fun r => r.source.val = c

theorem zeros_spec (len : Std.Usize) :
    ∃ v, adapter.zeros len = ok v ∧ v.val = List.replicate len.val 0#usize := by
  unfold adapter.zeros adapter.zeros_loop
  exact fold_spec len.val (fun acc j => acc.val = List.replicate j 0#usize)
    (fun (counts1, index1) => adapter.zeros_loop.body len counts1 index1)
    (fun acc j hj hinv => by
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec acc 0#usize (by rw [hinv, List.length_replicate]; scalar_tac))
      obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
      refine ⟨v1, j1, hj1v, ?_, ?_⟩
      · simp only [adapter.zeros_loop.body]
        rw [if_pos (by scalar_tac)]
        simp only [hv1, hj1, bind_tc_ok]
      · rw [hv1v, hinv, List.replicate_succ'])
    (fun _ _ _ => by simp only [adapter.zeros_loop.body]; rw [if_neg (by scalar_tac)])
    (alloc.vec.Vec.new Std.Usize) 0#usize (by simp) (by simp)

/-- `row_counts` gives the number of rows of each state, when every source is in range. -/
theorem row_counts_spec (pl : adapter.Plant)
    (hsrc : ∀ r ∈ pl.rows.val, r.source.val < pl.states.val) :
    ∃ v, adapter.row_counts pl = ok v ∧ v.val.length = pl.states.val ∧
      ∀ c (h : c < v.val.length), v.val[c].val = rowCount pl.rows.val c := by
  unfold adapter.row_counts adapter.row_counts_loop
  obtain ⟨z, hz, hzv⟩ := zeros_spec pl.states
  simp only [hz, bind_tc_ok]
  obtain ⟨v, hv, hlen, hc⟩ := fold_spec pl.rows.val.length
    (fun acc j => acc.val.length = pl.states.val ∧
      ∀ c (h : c < acc.val.length), acc.val[c].val = rowCount (pl.rows.val.take j) c)
    (fun (counts1, index1) => adapter.row_counts_loop.body pl.rows counts1 index1)
    (fun acc j hj ⟨hlen, hc⟩ => by
      have hs := hsrc _ (List.getElem_mem hj)
      have hcs : (UScalar.cast .Usize pl.rows.val[j.val].source).val < acc.val.length := by
        rw [cast_usize, hlen]; exact hs
      have hle : acc.val[(UScalar.cast .Usize pl.rows.val[j.val].source).val].val ≤ j.val := by
        rw [hc _ hcs, rowCount]
        exact le_trans List.countP_le_length (List.length_take_le _ _)
      obtain ⟨x1, hx1, hx1v⟩ := spec_imp_exists
        (Usize.add_spec (x := acc.val[(UScalar.cast .Usize pl.rows.val[j.val].source).val])
          (y := 1#usize) (by scalar_tac))
      obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
      refine ⟨acc.set (UScalar.cast .Usize pl.rows.val[j.val].source) x1, j1, hj1v, ?_, ?_, ?_⟩
      · simp only [adapter.row_counts_loop.body]
        rw [if_pos (by scalar_tac), vec_index _ _ hj]
        simp only [bind_tc_ok, lift_ok, alloc.vec.Vec.index_mut_slice_index]
        obtain ⟨⟨a, back⟩, hm, ha, hback⟩ := spec_imp_exists
          (alloc.vec.Vec.index_mut_usize_spec acc _ hcs)
        simp only [hm, bind_tc_ok]
        subst ha hback
        simp only [uncurry_apply_pair, hx1, hj1, bind_tc_ok]
      · rw [alloc.vec.Vec.set_val_eq, List.length_set, hlen]
      · intro c h
        have hc' : c < acc.val.length := by
          rw [alloc.vec.Vec.set_val_eq, List.length_set] at h; exact h
        have htake : rowCount (pl.rows.val.take (j.val + 1)) c =
            rowCount (pl.rows.val.take j.val) c +
            if pl.rows.val[j.val].source.val = c then 1 else 0 := by
          rw [← List.take_append_getElem hj, rowCount, rowCount, List.countP_append,
            List.countP_singleton]
          simp
        simp only [alloc.vec.Vec.set_val_eq, List.getElem_set, cast_usize]
        rw [htake, ← hc c hc']
        split
        · rename_i heq
          subst heq
          simp only [hx1v, cast_usize]
          rfl
        · rfl)
    (fun _ _ _ => by simp only [adapter.row_counts_loop.body]; rw [if_neg (by scalar_tac)])
    z 0#usize (by simp) ⟨by rw [hzv, List.length_replicate], fun c h => by
      simp only [hzv, List.getElem_replicate, rowCount]; rfl⟩
  rw [List.take_length] at hc
  exact ⟨v, hv, hlen, hc⟩

/-! ## Shared states and marks -/

theorem shared_spec (row : adapter.Row) (counts : alloc.vec.Vec Std.Usize)
    (h : row.source.val < counts.val.length) :
    ∃ b, adapter.shared row counts = ok b ∧
      (b = true ↔ isChoose row.kind = true ∧ (counts.val[row.source.val]).val ≠ 1) := by
  unfold adapter.shared
  rw [show adapter.is_choose row.kind = ok (isChoose row.kind) by cases row.kind <;> rfl]
  simp only [bind_tc_ok, lift_ok]
  cases isChoose row.kind
  · exact ⟨_, rfl, iff_of_false (fun h => nomatch h) fun ⟨h, _⟩ => nomatch h⟩
  · simp only [↓reduceIte]
    rw [vec_index _ _ (by rw [cast_usize]; exact h)]
    simp only [bind_tc_ok, cast_usize]
    exact ⟨_, rfl, by simp⟩

/-- `check_shared` accepts exactly when every Choose row is the only row of its state. -/
theorem check_shared_spec (pl : adapter.Plant) (counts : alloc.vec.Vec Std.Usize)
    (side : adapter.Side) (hlen : counts.val.length = pl.states.val)
    (hsrc : ∀ r ∈ pl.rows.val, r.source.val < pl.states.val)
    (hc : ∀ c (h : c < counts.val.length), counts.val[c].val = rowCount pl.rows.val c) :
    ∃ r, adapter.check_shared pl counts side = ok r ∧
      (r = .Ok () ↔ ∀ x ∈ pl.rows.val,
        isChoose x.kind = true → rowCount pl.rows.val x.source.val = 1) := by
  unfold adapter.check_shared adapter.check_shared_loop
  obtain ⟨r, hr, hp⟩ := scan_check pl.rows.val.length
    (fun j => ∀ h : j < pl.rows.val.length, isChoose pl.rows.val[j].kind = true →
      rowCount pl.rows.val pl.rows.val[j].source.val = 1)
    (fun (found1, index1, stop1) =>
      adapter.check_shared_loop.body pl counts side found1 index1 stop1)
    (fun found j hj => by
      simp only [adapter.check_shared_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ hj]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      have hs : pl.rows.val[j.val].source.val < counts.val.length := by
        rw [hlen]; exact hsrc _ (List.getElem_mem hj)
      obtain ⟨b, hb, hbp⟩ := shared_spec pl.rows.val[j.val] counts hs
      rw [hc _ hs] at hbp
      simp only [hb, bind_tc_ok]
      cases b with
      | false =>
        obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
        refine Or.inl ⟨fun _ hch => ?_, j1, hj1v, ?_⟩
        · by_contra hne
          exact nomatch hbp.mpr ⟨hch, hne⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, hj1, bind_tc_ok]
      | true =>
        obtain ⟨hch, hne⟩ := hbp.mp rfl
        simp only [↓reduceIte, adapter.row_fault, bind_tc_ok]
        exact Or.inr ⟨(fun h => hne (h hj hch)), _, rfl⟩)
    (fun _ _ _ => by simp only [adapter.check_shared_loop.body]; rw [if_pos (by scalar_tac)]; rfl)
    (fun _ _ _ _ => by simp only [adapter.check_shared_loop.body]; rw [if_neg (by scalar_tac)])
  exact ⟨r, hr, hp.trans (forall_index _ fun x : adapter.Row =>
    isChoose x.kind = true → rowCount pl.rows.val x.source.val = 1)⟩

/-- `check_marks` accepts exactly when the states without rows are the marked states. -/
theorem check_marks_spec (pl : adapter.Plant) (counts : alloc.vec.Vec Std.Usize)
    (side : adapter.Side) (hlen : counts.val.length = pl.states.val)
    (hend : pl.endpoint.val.length = pl.states.val)
    (hc : ∀ c (h : c < counts.val.length), counts.val[c].val = rowCount pl.rows.val c) :
    ∃ r, adapter.check_marks pl counts side = ok r ∧
      (r = .Ok () ↔ ∀ c < pl.states.val,
        (rowCount pl.rows.val c = 0 ↔ (pl.endpoint.val.getD c none).isSome = true)) := by
  unfold adapter.check_marks adapter.check_marks_loop
  exact scan_check pl.states.val
    (fun c => rowCount pl.rows.val c = 0 ↔ (pl.endpoint.val.getD c none).isSome = true)
    (fun (found1, state1, stop1) =>
      adapter.check_marks_loop.body pl counts side found1 state1 stop1)
    (fun found j hj => by
      simp only [adapter.check_marks_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ (by omega), vec_index _ _ (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      have hm : ∀ t m, ∃ o, adapter.mark_fault t m = ok o ∧
          (o = none ↔ (t = true ↔ m.isSome = true)) := by
        intro t m; cases m <;> cases t <;> exact ⟨_, rfl, by simp⟩
      obtain ⟨o, ho, hop⟩ := hm (decide (counts.val[j.val] = 0#usize)) pl.endpoint.val[j.val]
      simp only [ho, bind_tc_ok]
      have hiff :
          (rowCount pl.rows.val j.val = 0 ↔ (pl.endpoint.val.getD j.val none).isSome = true) ↔
            (decide (counts.val[j.val] = 0#usize) = true ↔
              pl.endpoint.val[j.val].isSome = true) := by
        rw [decide_eq_true_iff, UScalar.eq_equiv, hc _ (by omega),
          List.getD_eq_getElem _ _ (by omega)]
        rfl
      cases o with
      | none =>
        obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
        refine Or.inl ⟨hiff.mpr (hop.mp rfl), j1, hj1v, ?_⟩
        simp only [hj1, bind_tc_ok]
      | some f => exact Or.inr ⟨(fun h => nomatch hop.mpr (hiff.mp h)), _, rfl⟩)
    (fun _ _ _ => by simp only [adapter.check_marks_loop.body]; rw [if_pos (by scalar_tac)]; rfl)
    (fun _ _ _ _ => by simp only [adapter.check_marks_loop.body]; rw [if_neg (by scalar_tac)])

/-! ## Input cuts -/

theorem off_cut_spec (row : adapter.Row) (inputs : Std.Usize) (busy : Std.U64)
    (hr : row.source.val < 64) :
    ∃ b, adapter.off_cut row inputs busy = ok b ∧
      (b = true ↔ ∃ l t, row.kind = .Letter l t ∧ l.val < inputs.val ∧
        bits busy row.source.val) := by
  obtain ⟨source, kind⟩ := row
  unfold adapter.off_cut
  dsimp only at hr ⊢
  cases kind with
  | Letter l t =>
    simp only [lift_ok, bind_tc_ok]
    split
    · rename_i hl
      obtain ⟨x, hx, hxv⟩ :=
        shift_one_spec (UScalar.cast .Usize source) (by rw [cast_usize]; exact hr)
      rw [cast_usize] at hxv
      simp only [hx, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      rw [and_pow_ne_zero busy x hxv]
      exact ⟨fun h => ⟨l, t, rfl, by scalar_tac, h⟩, fun ⟨_, _, _, _, h⟩ => h⟩
    · rename_i hl
      refine ⟨_, rfl, iff_of_false Bool.false_ne_true ?_⟩
      rintro ⟨l', t', he, hl', -⟩
      cases he
      exact hl (by scalar_tac)
  | Silent t => exact ⟨_, rfl, iff_of_false Bool.false_ne_true fun ⟨_, _, he, _⟩ => nomatch he⟩
  | Observe d t => exact ⟨_, rfl, iff_of_false Bool.false_ne_true fun ⟨_, _, he, _⟩ => nomatch he⟩
  | Choose v z ts =>
    exact ⟨_, rfl, iff_of_false Bool.false_ne_true fun ⟨_, _, he, _⟩ => nomatch he⟩
  | Receipt d t => exact ⟨_, rfl, iff_of_false Bool.false_ne_true fun ⟨_, _, he, _⟩ => nomatch he⟩

/-- `check_cuts` accepts exactly when no input Letter row shares its state with a non-Letter
row, when every source is in range and the plant has at most 64 states. -/
theorem check_cuts_spec (pl : adapter.Plant) (inputs : Std.Usize) (side : adapter.Side)
    (hsrc : ∀ r ∈ pl.rows.val, r.source.val < pl.states.val) (h64 : pl.states.val ≤ 64) :
    ∃ r, adapter.check_cuts pl inputs side = ok r ∧
      (r = .Ok () ↔ ∀ x ∈ pl.rows.val, ∀ l t, x.kind = .Letter l t → l.val < inputs.val →
        ∀ y ∈ pl.rows.val, y.source.val = x.source.val → isLetter y.kind = true) := by
  have h64' : ∀ r ∈ pl.rows.val, r.source.val < 64 := fun r hr =>
    lt_of_lt_of_le (hsrc r hr) h64
  obtain ⟨b, hb, hbv⟩ := busy_plant_spec pl h64'
  unfold adapter.check_cuts adapter.check_cuts_loop
  simp only [hb, bind_tc_ok]
  obtain ⟨r, hr, hp⟩ := scan_check pl.rows.val.length
    (fun j => ∀ h : j < pl.rows.val.length, ¬ ∃ l t, pl.rows.val[j].kind = .Letter l t ∧
      l.val < inputs.val ∧ bits b pl.rows.val[j].source.val)
    (fun (found1, index1, stop1) =>
      adapter.check_cuts_loop.body pl inputs side b found1 index1 stop1)
    (fun found j hj => by
      simp only [adapter.check_cuts_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ hj]
      obtain ⟨o, ho, hop⟩ := off_cut_spec pl.rows.val[j.val] inputs b
        (h64' _ (List.getElem_mem hj))
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, ho]
      cases o with
      | false =>
        obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
        refine Or.inl ⟨(fun _ h => nomatch hop.mpr h), j1, hj1v, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hj1, bind_tc_ok]
      | true =>
        simp only [↓reduceIte, adapter.row_fault, bind_tc_ok]
        exact Or.inr ⟨(fun h => h hj (hop.mp rfl)), _, rfl⟩)
    (fun _ _ _ => by simp only [adapter.check_cuts_loop.body]; rw [if_pos (by scalar_tac)]; rfl)
    (fun _ _ _ _ => by simp only [adapter.check_cuts_loop.body]; rw [if_neg (by scalar_tac)])
  refine ⟨r, hr, hp.trans ((forall_index _ fun x : adapter.Row => ¬ ∃ l t,
    x.kind = .Letter l t ∧ l.val < inputs.val ∧ bits b x.source.val).trans ?_)⟩
  refine forall₂_congr fun x hx => ?_
  rw [hbv]
  constructor
  · intro h l t hk hl y hy hys
    cases hyl : isLetter y.kind
    · exact absurd ⟨l, t, hk, hl, y, hy, hyl, hys⟩ h
    · rfl
  · rintro h ⟨l, t, hk, hl, y, hy, hyl, hys⟩
    rw [h l t hk hl y hy hys] at hyl
    exact Bool.noConfusion hyl

/-! ## Plants -/

theorem countP_eq_one {α : Type} (p : α → Bool) :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length), p l[j] = true →
      (l.countP p = 1 ↔ ∀ j' (hj' : j' < l.length), p l[j'] = true → j' = j)
  | [], _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | a :: t, 0, _, hp => by
    rw [List.getElem_cons_zero] at hp
    rw [List.countP_cons_of_pos hp, show ∀ n : ℕ, n + 1 = 1 ↔ n = 0 by omega,
      List.countP_eq_zero]
    constructor
    · intro h j' hj' hpj'
      cases j' with
      | zero => rfl
      | succ k => exact absurd hpj' (h _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj')))
    · intro h x hx hpx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact Nat.succ_ne_zero k (h (k + 1) (Nat.succ_lt_succ hk) hpx)
  | a :: t, k + 1, hj, hp => by
    rw [List.getElem_cons_succ] at hp
    have ih := countP_eq_one p t k (Nat.lt_of_succ_lt_succ hj) hp
    by_cases ha : p a = true
    · have hpos : 0 < t.countP p := List.countP_pos_iff.mpr ⟨_, List.getElem_mem _, hp⟩
      rw [List.countP_cons_of_pos ha]
      exact iff_of_false (by omega) fun h => Nat.succ_ne_zero k (h 0 (Nat.succ_pos _) ha).symm
    · rw [List.countP_cons_of_neg ha, ih]
      constructor
      · intro h j' hj' hpj'
        cases j' with
        | zero => exact absurd hpj' ha
        | succ k' => exact congrArg (· + 1) (h k' (Nat.lt_of_succ_lt_succ hj') hpj')
      · intro h k' hk' hpk'
        exact Nat.succ.inj (h (k' + 1) (Nat.succ_lt_succ hk') hpk')

theorem alone_iff (rows : List adapter.Row) :
    (∀ x ∈ rows, isChoose x.kind = true → rowCount rows x.source.val = 1) ↔
      ∀ j (hj : j < rows.length), isChoose (rows[j]).kind = true →
        ∀ j' (hj' : j' < rows.length), (rows[j']).source = (rows[j]).source → j' = j := by
  constructor
  · intro h j hj hch j' hj' hs
    exact (countP_eq_one _ rows j hj (by simp)).mp (h _ (List.getElem_mem hj) hch) j' hj'
      (by simp [hs])
  · intro h x hx hch
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    refine (countP_eq_one _ rows j hj (by simp)).mpr fun j' hj' hp => h j hj hch j' hj' ?_
    exact (u16_eq_iff _ _).mpr (by simpa using hp)

/-- The per-plant fields of `Static`, as `check_plant` decides them for one side. -/
structure PlantOK (al : adapter.Alphabet) (pl : adapter.Plant) (s : adapter.Side) : Prop where
  endpoints : pl.endpoint.val.length = pl.states.val
  ranks : pl.rank.val.length = pl.states.val
  rows : ∀ r ∈ pl.rows.val, RowOK al pl s r
  alone : ∀ j (hj : j < pl.rows.val.length), isChoose (pl.rows.val[j]).kind = true →
    ∀ j' (hj' : j' < pl.rows.val.length), (pl.rows.val[j']).source = (pl.rows.val[j]).source →
      j' = j
  cuts : ∀ r ∈ pl.rows.val, ∀ l t, r.kind = .Letter l t → l.val < al.inputs.val →
    ∀ r' ∈ pl.rows.val, r'.source.val = r.source.val → isLetter r'.kind = true
  marks : ∀ c < pl.states.val,
    ((∀ r ∈ pl.rows.val, r.source.val ≠ c) ↔ (pl.endpoint.val.getD c none).isSome = true)

/-- `check_plant` accepts exactly the plants that pass `PlantOK`, for a plant with at most 64
states; `check_alphabet` ensures the bound first. -/
theorem check_plant_spec (al : adapter.Alphabet) (pl : adapter.Plant) (s : adapter.Side)
    (h64 : pl.states.val ≤ 64) :
    ∃ r, adapter.check_plant al pl s = ok r ∧ (r = .Ok () ↔ PlantOK al pl s) := by
  unfold adapter.check_plant
  simp only []
  split
  · rename_i h
    rw [usize_bne, vec_len_val] at h
    exact rejected fun hp => h hp.endpoints
  rename_i hend
  rw [usize_bne, vec_len_val, not_not] at hend
  split
  · rename_i h
    rw [usize_bne, vec_len_val] at h
    exact rejected fun hp => h hp.ranks
  rename_i hrank
  rw [usize_bne, vec_len_val, not_not] at hrank
  obtain ⟨r, hr, hp⟩ := check_rows_spec al pl s hrank
  simp only [hr, bind_tc_ok]
  cases r with
  | Err d => exact rejected fun h => nomatch hp.mpr h.rows
  | Ok u =>
  have hrows := hp.mp rfl
  have hsrc : ∀ r ∈ pl.rows.val, r.source.val < pl.states.val := fun r h => (hrows r h).1
  obtain ⟨v, hv, hvlen, hvc⟩ := row_counts_spec pl hsrc
  obtain ⟨r, hr, hp⟩ := check_shared_spec pl v s hvlen hsrc hvc
  simp only [hv, hr, bind_tc_ok]
  rw [alone_iff] at hp
  cases r with
  | Err d => exact rejected fun h => nomatch hp.mpr h.alone
  | Ok u =>
  obtain ⟨r, hr, hc⟩ := check_cuts_spec pl al.inputs s hsrc h64
  simp only [hr, bind_tc_ok]
  cases r with
  | Err d => exact rejected fun h => nomatch hc.mpr h.cuts
  | Ok u =>
  obtain ⟨r, hr, hp'⟩ := check_marks_spec pl v s hvlen hend hvc
  simp only [rowCount, List.countP_eq_zero, decide_eq_true_eq] at hp'
  exact ⟨r, hr, hp'.trans
    ⟨fun h => ⟨hend, hrank, hrows, hp.mp rfl, hc.mp rfl, h⟩, fun h => h.marks⟩⟩

/-! ## The static checks -/

/-- `Static` splits into the six checks of `check_tables`, in the order of the code. -/
theorem static_iff (i : Inst) :
    Static i ↔ AlphabetOK i ∧ PlantOK i.alphabet i.canonical .Canonical ∧
      PlantOK i.alphabet i.candidate .Candidate ∧ TransducerOK i.alphabet i.adapter ∧
      (∀ a ∈ i.anchors.val, AnchorOK i a) ∧ 0 < i.budget.val := by
  constructor
  · intro h
    have hp : ∀ s, PlantOK i.alphabet (plant s i) s := fun s =>
      ⟨h.endpoints s, h.ranks s, h.rows s, h.alone s, h.cuts s, h.marks s⟩
    exact ⟨⟨h.letters, h.inputs, h.memories, h.canonical_envelope, h.memories_envelope,
        h.candidate_envelope, h.anchors⟩, hp .Canonical, hp .Candidate,
      ⟨h.init_length, h.init_entries, h.observe_length, h.observe_entries, h.choose_length,
        h.choose_entries, h.receipt_length, h.receipt_entries⟩, h.anchor_ranges, h.budget⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hc, hd,
      ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ha, hb⟩
    have hp : ∀ s, PlantOK i.alphabet (plant s i) s := fun s => by
      cases s
      · exact hc
      · exact hd
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun s => (hp s).endpoints, fun s => (hp s).ranks,
      fun s => (hp s).rows, fun s => (hp s).alone, fun s => (hp s).cuts, fun s => (hp s).marks,
      t1, t2, t3, t4, t5, t6, t7, t8, ha, hb⟩

/-- `check_tables` always returns, and it accepts exactly the instances that satisfy
`Static`. -/
theorem check_tables_spec (i : Inst) :
    ∃ r, adapter.check_tables i = ok r ∧ match r with
      | .Ok _ => Static i
      | .Err _ => ¬ Static i := by
  rw [static_iff]
  unfold adapter.check_tables
  obtain ⟨r, hr, hp⟩ := check_alphabet_spec i
  simp only [hr, bind_tc_ok]
  cases r with
  | Err d => exact ⟨_, rfl, fun h => nomatch hp.mpr h.1⟩
  | Ok u =>
  have ha := hp.mp rfl
  have hcand : i.candidate.states.val ≤ 64 :=
    le_trans (Nat.le_mul_of_pos_right _ ha.2.2.1) ha.2.2.2.2.2.1
  obtain ⟨r, hr, hp⟩ := check_plant_spec i.alphabet i.canonical .Canonical ha.2.2.2.1
  simp only [hr, bind_tc_ok]
  cases r with
  | Err d => exact ⟨_, rfl, fun h => nomatch hp.mpr h.2.1⟩
  | Ok u =>
  have hc := hp.mp rfl
  obtain ⟨r, hr, hp⟩ := check_plant_spec i.alphabet i.candidate .Candidate hcand
  simp only [hr, bind_tc_ok]
  cases r with
  | Err d => exact ⟨_, rfl, fun h => nomatch hp.mpr h.2.2.1⟩
  | Ok u =>
  have hd := hp.mp rfl
  obtain ⟨r, hr, hp⟩ := check_transducer_spec i.alphabet i.adapter ha.2.2.1
  simp only [hr, bind_tc_ok]
  cases r with
  | Err d => exact ⟨_, rfl, fun h => nomatch hp.mpr h.2.2.2.1⟩
  | Ok u =>
  have ht := hp.mp rfl
  obtain ⟨r, hr, hp⟩ := check_anchors_spec i
  simp only [hr, bind_tc_ok]
  cases r with
  | Err d => exact ⟨_, rfl, fun h => nomatch hp.mpr h.2.2.2.2.1⟩
  | Ok u =>
  have han := hp.mp rfl
  by_cases h0 : i.budget = 0#usize
  · rw [if_pos h0]
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rintro ⟨-, -, -, -, -, hb⟩
    scalar_tac
  · rw [if_neg h0]
    exact ⟨_, rfl, ha, hc, hd, ht, han, by scalar_tac⟩

end Minerva.Verification.Adapter

/-- info: 'Minerva.Verification.Adapter.Checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Checked

/-- info: 'Minerva.Verification.Adapter.rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.rejected

/-- info: 'Minerva.Verification.Adapter.scan_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.scan_check

/-- info: 'Minerva.Verification.Adapter.vec_len_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.vec_len_val

/-- info: 'Minerva.Verification.Adapter.forall_index' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.forall_index

/-- info: 'Minerva.Verification.Adapter.check_memories_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_memories_spec

/-- info: 'Minerva.Verification.Adapter.pick_fault_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.pick_fault_spec

/-- info: 'Minerva.Verification.Adapter.check_picks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_picks_spec

/-- info: 'Minerva.Verification.Adapter.eq_mul_iff_mod' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.eq_mul_iff_mod

/-- info: 'Minerva.Verification.Adapter.product_is_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.product_is_spec

/-- info: 'Minerva.Verification.Adapter.TransducerOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.TransducerOK

/-- info: 'Minerva.Verification.Adapter.usize_bne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.usize_bne

/-- info: 'Minerva.Verification.Adapter.check_transducer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_transducer_spec

/-- info: 'Minerva.Verification.Adapter.AnchorOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.AnchorOK

/-- info: 'Minerva.Verification.Adapter.anchor_fault_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.anchor_fault_spec

/-- info: 'Minerva.Verification.Adapter.check_anchors_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_anchors_spec

/-- info: 'Minerva.Verification.Adapter.AlphabetOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.AlphabetOK

/-- info: 'Minerva.Verification.Adapter.check_alphabet_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_alphabet_spec

/-- info: 'Minerva.Verification.Adapter.check_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_step_spec

/-- info: 'Minerva.Verification.Adapter.check_targets_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_targets_spec

/-- info: 'Minerva.Verification.Adapter.check_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_row_spec

/-- info: 'Minerva.Verification.Adapter.check_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_rows_spec

/-- info: 'Minerva.Verification.Adapter.rowCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.rowCount

/-- info: 'Minerva.Verification.Adapter.zeros_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.zeros_spec

/-- info: 'Minerva.Verification.Adapter.row_counts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.row_counts_spec

/-- info: 'Minerva.Verification.Adapter.shared_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.shared_spec

/-- info: 'Minerva.Verification.Adapter.check_shared_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_shared_spec

/-- info: 'Minerva.Verification.Adapter.check_marks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_marks_spec

/-- info: 'Minerva.Verification.Adapter.off_cut_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.off_cut_spec

/-- info: 'Minerva.Verification.Adapter.check_cuts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_cuts_spec

/-- info: 'Minerva.Verification.Adapter.countP_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.countP_eq_one

/-- info: 'Minerva.Verification.Adapter.alone_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.alone_iff

/-- info: 'Minerva.Verification.Adapter.PlantOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.PlantOK

/-- info: 'Minerva.Verification.Adapter.check_plant_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_plant_spec

/-- info: 'Minerva.Verification.Adapter.static_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.static_iff

/-- info: 'Minerva.Verification.Adapter.check_tables_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_tables_spec
