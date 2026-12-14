/- What each verdict of the generated `adapter.validate` means, and that it always gives one.

   `Static` and the receptiveness rule come from `Semantics.lean`. The verdict theorems
   state what an `ok` result means. `validate_total` states that `validate` returns `ok`
   on every instance: each loop has a decreasing measure, and the search pushes a pair
   only while fewer than `budget` pairs are visited. `Exhausted` is the only inconclusive
   verdict; it reports the budget. A budget of at least the number of pairs reachable at an
   anchor never gives `Exhausted` at that anchor (`complete_budget`). Conversely, an `Exact`
   verdict bounds that number by the budget at every anchor (`budget_of_complete`), and
   `Exhausted` names the least anchor whose number is above the budget. The closed form
   `widthBound` of the table header is a complete budget (`validate_decides_width`). -/
import Minerva.Verification.Adapter.Tables
import Minerva.Verification.Adapter.Search

open Aeneas Aeneas.Std Result ControlFlow Error WP

namespace Minerva.Verification.Adapter

/-! ## From visited pairs to the semantics -/

theorem receptive_of_passes {i : Inst}
    (h : ∀ a < i.anchors.val.length, ∀ w, Passes i (R i .Canonical a w) (R i .Candidate a w)) :
    Receptive i := by
  intro a ha s w p q hp hq hqp hqq x hx
  obtain ⟨hc, hd, -, -⟩ := h a ha w
  cases s
  · exact hc x hx p q hp hq hqp hqq
  · exact hd x hx p q hp hq hqp hqq

theorem languages_of_passes {i : Inst} (hs : Static i) {a : ℕ} (ha : a < i.anchors.val.length)
    (h : ∀ w, Passes i (R i .Canonical a w) (R i .Candidate a w)) (w : List ℕ) :
    (Open i .Canonical a w ↔ Open i .Candidate a w) ∧
      ∀ m, (Marked i .Canonical a w m ↔ Marked i .Candidate a w m) := by
  refine ⟨?_, fun m => ?_⟩
  · rcases List.eq_nil_or_concat w with rfl | ⟨v, l, rfl⟩
    · exact ⟨fun _ => ⟨_, .nil⟩, fun _ => ⟨_, .nil⟩⟩
    · have hlet := (h v).2.2.1
      rw [List.concat_eq_append, Open, Open, open_snoc_iff, open_snoc_iff]
      constructor
      · intro hc
        obtain ⟨_, _, _, hstep⟩ := id hc
        exact (hlet l (hs.letterStep_lt hstep)).mp hc
      · intro hd
        obtain ⟨_, _, _, hstep⟩ := id hd
        exact (hlet l (hs.letterStep_lt hstep)).mpr hd
  · rw [← markIn_iff_marked hs ha, ← markIn_iff_marked hs ha]
    exact (h w).2.2.2 m

theorem validate_cases (i : Inst) (v : adapter.Verdict) (h : adapter.validate i = ok v) :
    (¬ Static i ∧ ∃ d, v = .Invalid d) ∨ (Static i ∧ adapter.explore_anchors i = ok v) := by
  unfold adapter.validate at h
  obtain ⟨r, hr, hm⟩ := check_tables_spec i
  rw [hr] at h
  simp only [bind_tc_ok] at h
  cases r with
  | Ok _ => exact Or.inr ⟨hm, h⟩
  | Err d =>
    injection h with h
    exact Or.inl ⟨hm, d, h.symm⟩

/-! ## The verdicts -/

/-- An `Exact` verdict: the tables pass every static check, the instance meets the
receptiveness rule at every anchor, and at every anchor the open prefix languages and each
marked endpoint language of H and of C x T agree. This is language equality of the supplied
tables; it does not state exactness for bounded contexts, and it relies on translation
adequacy of the extracted code. -/
theorem validate_sound (i : Inst) (h : adapter.validate i = ok .Exact) :
    Static i ∧ Receptive i ∧ LanguagesEqual i := by
  rcases validate_cases i _ h with ⟨-, d, hd⟩ | ⟨hs, he⟩
  · cases hd
  rcases explore_anchors_spec hs _ he with ⟨-, hall⟩ | ⟨a, -, hv⟩
  · exact ⟨hs, receptive_of_passes hall, fun a ha w => languages_of_passes hs ha (hall a ha) w⟩
  · exact hv.elim

/-- A `NonExact` verdict: the tables pass the static checks, the anchor is in range, and
the word is common to both sides at that anchor while the mismatch holds on one side only.
It does not state receptiveness; `validate_nonexact_shortest` states that the word is
shortest. -/
theorem validate_nonexact (i : Inst) (a : Std.Usize) (w : alloc.vec.Vec Std.U16)
    (m : adapter.Mismatch) (h : adapter.validate i = ok (.NonExact a w m)) :
    Static i ∧ a.val < i.anchors.val.length ∧ Distinguishes i a.val (w.val.map (·.val)) m := by
  rcases validate_cases i _ h with ⟨-, d, hd⟩ | ⟨hs, he⟩
  · cases hd
  rcases explore_anchors_spec hs _ he with ⟨hex, -⟩ | ⟨a', ha', hv⟩
  · cases hex
  · obtain ⟨heq, hd, -⟩ := hv
    rw [heq]
    exact ⟨hs, ha', hd⟩

/-- A `NonExact` word is shortest at its anchor: no shorter word distinguishes the two sides
there, with any mismatch. The search appends pairs in breadth-first order, so every common
word shorter than the witness reaches a pair that passes the checks, and a distinguishing
word reaches a pair that fails them. Receptiveness is not needed. -/
theorem validate_nonexact_shortest (i : Inst) (a : Std.Usize) (w : alloc.vec.Vec Std.U16)
    (m : adapter.Mismatch) (h : adapter.validate i = ok (.NonExact a w m)) :
    ∀ w' m', Distinguishes i a.val w' m' → (w.val.map (·.val)).length ≤ w'.length := by
  rcases validate_cases i _ h with ⟨-, d, hd⟩ | ⟨hs, he⟩
  · cases hd
  rcases explore_anchors_spec hs _ he with ⟨hex, -⟩ | ⟨a', -, hv⟩
  · cases hex
  · obtain ⟨heq, -, hshort⟩ := hv
    rw [heq]
    exact hshort

/-- An `Invalid` verdict: the instance is not well formed. Either a static check fails,
or after one word two quiescent states of one side disagree on an input, so the
receptiveness rule fails. Nothing about language equality follows. -/
theorem validate_invalid (i : Inst) (d : adapter.Defect)
    (h : adapter.validate i = ok (.Invalid d)) : ¬ WellFormed i := by
  rcases validate_cases i _ h with ⟨hns, -⟩ | ⟨hs, he⟩
  · exact fun hw => hns hw.1
  rcases explore_anchors_spec hs _ he with ⟨hex, -⟩ | ⟨a, ha, hv⟩
  · cases hex
  · cases d with
    | Enabling a' s w x e r =>
      obtain ⟨-, hx, he', hr', hqe, hqr, hen, hnot⟩ := hv
      exact fun hw => hnot ((hw.2 a ha s _ e.val r.val he' hr' hqe hqr x.val hx).mp hen)
    | _ => exact hv.elim

/-- An `Exhausted` verdict: the tables pass the static checks, the anchor is in range, and
the reported count is the budget. Nothing about exactness follows. -/
theorem validate_exhausted (i : Inst) (a n : Std.Usize)
    (h : adapter.validate i = ok (.Exhausted a n)) :
    Static i ∧ a.val < i.anchors.val.length ∧ n.val = i.budget.val := by
  rcases validate_cases i _ h with ⟨-, d, hd⟩ | ⟨hs, he⟩
  · cases hd
  rcases explore_anchors_spec hs _ he with ⟨hex, -⟩ | ⟨a', ha', hv⟩
  · cases hex
  · obtain ⟨heq, hn, -⟩ := hv
    rw [heq]
    exact ⟨hs, ha', hn⟩

/-- An `Exhausted a n` verdict: the budget is below the number of pairs reachable at `a`, the
pairs of `u64` state sets that H and C x T reach on one word that both sides admit at `a`. The
visited pairs are distinct and reachable, and the pair that finds the queue full is a new one.
`reachable_ncard_le_width` bounds that number by `widthBound`; no theorem computes it. -/
theorem validate_exhausted_count (i : Inst) (a n : Std.Usize)
    (h : adapter.validate i = ok (.Exhausted a n)) :
    i.budget.val < (reachablePairs i a.val).ncard := by
  rcases validate_cases i _ h with ⟨-, d, hd⟩ | ⟨hs, he⟩
  · cases hd
  rcases explore_anchors_spec hs _ he with ⟨hex, -⟩ | ⟨a', -, hv⟩
  · cases hex
  · obtain ⟨heq, -, hlt⟩ := hv
    rw [heq]
    exact hlt

/-- Completeness: on a well-formed instance whose languages agree, every `ok` verdict is
`Exact` or `Exhausted`. `validate_total` states that the verdict exists. -/
theorem validate_complete (i : Inst) (v : adapter.Verdict) (hs : Static i) (hr : Receptive i)
    (heq : LanguagesEqual i) (h : adapter.validate i = ok v) :
    v = .Exact ∨ ∃ a n, v = .Exhausted a n := by
  rcases validate_cases i _ h with ⟨hns, -⟩ | ⟨-, he⟩
  · exact absurd hs hns
  rcases explore_anchors_spec hs _ he with ⟨hex, -⟩ | ⟨a, ha, hv⟩
  · exact Or.inl hex
  · cases v with
    | Exact => exact Or.inl rfl
    | Exhausted a' n => exact Or.inr ⟨a', n, rfl⟩
    | NonExact a' w m =>
      obtain ⟨-, hd, -⟩ := hv
      cases m with
      | Letter l s =>
        obtain ⟨-, -, hin, hout⟩ := hd
        have hlang := (heq a ha (w.val.map (·.val) ++ [l.val])).1
        cases s
        · exact absurd (hlang.mp hin) hout
        · exact absurd (hlang.mpr hin) hout
      | Mark mk s =>
        obtain ⟨-, -, hin, hout⟩ := hd
        have hlang := (heq a ha (w.val.map (·.val))).2 mk
        cases s
        · exact absurd (hlang.mp hin) hout
        · exact absurd (hlang.mpr hin) hout
    | Invalid d =>
      cases d with
      | Enabling a' s w x e r =>
        obtain ⟨-, hx, he', hr', hqe, hqr, hen, hnot⟩ := hv
        exact absurd ((hr a ha s _ e.val r.val he' hr' hqe hqr x.val hx).mp hen) hnot
      | _ => exact hv.elim

/-! ## Totality -/

/-- A loop returns `ok` when its body returns `ok` and each continuing step keeps the
invariant and decreases the measure. -/
theorem loop_total {α β : Type} (body : α → Result (ControlFlow α β)) (measure : α → ℕ)
    (inv : α → Prop)
    (hbody : ∀ x, inv x → (∃ r, body x = ok r) ∧
      ∀ x', body x = ok (.cont x') → inv x' ∧ measure x' < measure x) :
    ∀ x, inv x → ∃ y, loop body x = ok y := by
  intro x hx
  induction hm : measure x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [loop.eq_def]
    obtain ⟨⟨r, hr⟩, hstep⟩ := hbody x hx
    rw [hr]
    cases r with
    | cont x' =>
      obtain ⟨hx', hlt⟩ := hstep x' hr
      exact ih (measure x') (hm ▸ hlt) x' hx' rfl
    | done y => exact ⟨y, rfl⟩

theorem bind_total {α β : Type} {m : Result α} {f : α → Result β} (hm : ∃ x, m = ok x)
    (hf : ∀ x, m = ok x → ∃ y, f x = ok y) : ∃ y, (m >>= f) = ok y := by
  obtain ⟨x, hx⟩ := hm
  rw [hx]
  exact hf x hx

/-- `expand` returns `ok`: a push needs fewer than `budget` entries, so it never meets the
length limit. -/
theorem expand_total {i : Inst} (hs : Static i) (pairs : alloc.vec.Vec adapter.Pair)
    (index : Std.Usize) (hidx : index.val < pairs.val.length) :
    ∃ out, adapter.expand i pairs index = ok out := by
  unfold adapter.expand adapter.expand_loop
  rw [vec_index _ _ hidx]
  simp only [bind_tc_ok]
  refine loop_total _
    (fun st => 2 * (i.alphabet.letters.val - st.2.1.val) + if st.2.2 then 0 else 1)
    (fun _ => True) (fun ⟨ps, l, ex⟩ _ => ?_) _ trivial
  by_cases hlt : l.val < i.alphabet.letters.val
  · cases ex with
    | true =>
      have hbody : adapter.expand_loop.body i i.canonical i.candidate i.budget index i.alphabet
          i.adapter.memories i.adapter.init i.adapter.observe i.adapter.choose i.adapter.receipt
          pairs.val[index.val] ps l true = ok (done (true, ps)) := by
        simp only [adapter.expand_loop.body]
        rw [if_pos (by scalar_tac)]
        simp only [↓reduceIte]
      rw [hbody]
      exact ⟨⟨_, rfl⟩, fun x' h => nomatch h⟩
    | false =>
      have hcast : (UScalar.cast .U16 l).val = l.val :=
        cast_u16 l (by have := hs.letters; omega)
      obtain ⟨y, hy, -⟩ := letter_targets_spec hs .Canonical 1#usize (by simp [mems])
        pairs.val[index.val].canonical (UScalar.cast .U16 l)
      obtain ⟨z, hz, -⟩ := letter_targets_spec hs .Candidate i.adapter.memories rfl
        pairs.val[index.val].candidate (UScalar.cast .U16 l)
      obtain ⟨l1, hl1, hl1v⟩ := usize_succ l (by scalar_tac)
      obtain ⟨c1, hc1, -⟩ := closure_spec hs .Canonical 1#usize (by simp [mems])
        { memories := i.adapter.memories, init := i.adapter.init, observe := i.adapter.observe,
          choose := i.adapter.choose, receipt := i.adapter.receipt } rfl y
      obtain ⟨d1, hd1, -⟩ := closure_spec hs .Candidate i.adapter.memories rfl
        { memories := i.adapter.memories, init := i.adapter.init, observe := i.adapter.observe,
          choose := i.adapter.choose, receipt := i.adapter.receipt } rfl z
      obtain ⟨b, hbk, -⟩ := known_spec ps c1 d1
      have hbody : ∃ pe : alloc.vec.Vec adapter.Pair × Bool,
          adapter.expand_loop.body i i.canonical i.candidate i.budget index i.alphabet
            i.adapter.memories i.adapter.init i.adapter.observe i.adapter.choose
            i.adapter.receipt pairs.val[index.val] ps l false = ok (cont (pe.1, l1, pe.2)) := by
        simp only [adapter.expand_loop.body]
        rw [if_pos (by scalar_tac)]
        simp only [Bool.false_eq_true, ↓reduceIte, lift_ok, bind_tc_ok]
        rw [show adapter.letter_targets i.canonical 1#usize pairs.val[index.val].canonical
          (UScalar.cast .U16 l) = ok y from hy, show adapter.letter_targets i.candidate
          i.adapter.memories pairs.val[index.val].candidate (UScalar.cast .U16 l) = ok z from hz]
        simp only [bind_tc_ok]
        by_cases hyc : (y != 0#u64) = true
        · by_cases hzc : (z != 0#u64) = true
          · simp only [hyc, hzc, ↓reduceIte]
            rw [show adapter.closure i.alphabet i.canonical 1#usize _ y = ok c1 from hc1,
              show adapter.closure i.alphabet i.candidate i.adapter.memories _ z = ok d1 from hd1]
            simp only [bind_tc_ok, hbk]
            cases b with
            | true =>
              simp only [↓reduceIte, bind_tc_ok, uncurry_apply_pair, hl1]
              exact ⟨(ps, false), rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hroom : ps.val.length < i.budget.val
              · rw [if_pos (by scalar_tac)]
                obtain ⟨w, hw, -⟩ := push_ok ps ⟨c1, d1, some ⟨index, UScalar.cast .U16 l⟩⟩
                  (by scalar_tac)
                simp only [bind_tc_ok, hw, uncurry_apply_pair, hl1]
                exact ⟨(w, false), rfl⟩
              · rw [if_neg (by scalar_tac)]
                simp only [bind_tc_ok, uncurry_apply_pair, hl1]
                exact ⟨(ps, true), rfl⟩
          · simp only [hyc, hzc, ↓reduceIte, Bool.false_eq_true, bind_tc_ok, uncurry_apply_pair,
              hl1]
            exact ⟨(ps, false), rfl⟩
        · simp only [hyc, ↓reduceIte, Bool.false_eq_true, bind_tc_ok, uncurry_apply_pair, hl1]
          exact ⟨(ps, false), rfl⟩
      obtain ⟨pe, hpe⟩ := hbody
      rw [hpe]
      refine ⟨⟨_, rfl⟩, fun x' hx' => ?_⟩
      injection hx' with hx'
      injection hx' with hx'
      subst hx'
      simp only [hl1v, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, by split <;> omega⟩
  · have hbody : adapter.expand_loop.body i i.canonical i.candidate i.budget index i.alphabet
        i.adapter.memories i.adapter.init i.adapter.observe i.adapter.choose i.adapter.receipt
        pairs.val[index.val] ps l ex = ok (done (ex, ps)) := by
      simp only [adapter.expand_loop.body]
      rw [if_neg (by scalar_tac)]
    rw [hbody]
    exact ⟨⟨_, rfl⟩, fun x' h => nomatch h⟩

/-- The shape of a continuing step of `search_loop`: the queue only grows, and the cursor
advances, or the search stops at the cursor. -/
theorem search_cont {i : Inst} (hs : Static i) {a : Std.Usize}
    (ha : a.val < i.anchors.val.length) {qc qd : Std.U64} (hqc : QuietSet i .Canonical qc)
    (hqd : QuietSet i .Candidate qd) {pairs : alloc.vec.Vec adapter.Pair}
    {found : Option adapter.Verdict} {cursor : Std.Usize} {stop : Bool}
    (hinv : SearchInv i a.val pairs found cursor stop) {pairs' found' cursor' stop'}
    (hb : adapter.search_loop.body i a qc qd pairs found cursor stop =
      ok (cont (pairs', found', cursor', stop'))) :
    stop = false ∧ cursor.val < pairs.val.length ∧ (∃ new, pairs'.val = pairs.val ++ new) ∧
      (cursor'.val = cursor.val + 1 ∧ stop' = false ∨ cursor' = cursor ∧ stop' = true) := by
  simp only [adapter.search_loop.body] at hb
  by_cases hlt : cursor.val < pairs.val.length
  · rw [if_pos (by scalar_tac)] at hb
    cases stop with
    | true => simp only [↓reduceIte] at hb; cases hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, vec_index _ _ hlt, bind_tc_ok] at hb
      obtain ⟨hrc, hrd⟩ := search_inRange hs ha hinv cursor.val hlt
      obtain ⟨o, ho, -, -⟩ := check_pair_spec hs qc qd hqc hqd _ hrc hrd
      rw [ho] at hb
      simp only [bind_tc_ok] at hb
      refine ⟨rfl, hlt, ?_⟩
      cases o with
      | some f =>
        obtain ⟨v, hv, -⟩ := trail_spec pairs hinv.parents cursor hlt
        obtain ⟨word, hw, -⟩ := reversed_spec v
        simp only [hv, hw, bind_tc_ok] at hb
        obtain ⟨v1, -, hb⟩ := bind_ok hb
        injection hb with hb
        injection hb with hb
        simp only [Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
        exact ⟨⟨[], by simp⟩, Or.inr ⟨rfl, rfl⟩⟩
      | none =>
        obtain ⟨⟨ex, out⟩, hout, hb⟩ := bind_ok hb
        obtain ⟨new, hnew, -⟩ := expand_spec hs pairs cursor hlt hinv.budget_le _ hout
        simp only [uncurry_apply_pair] at hb
        cases ex with
        | true =>
          simp only [↓reduceIte] at hb
          injection hb with hb
          injection hb with hb
          simp only [Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
          exact ⟨⟨new, hnew⟩, Or.inr ⟨rfl, rfl⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          obtain ⟨c1, hc1, hc1v⟩ := usize_succ cursor (by scalar_tac)
          simp only [hc1, bind_tc_ok] at hb
          injection hb with hb
          injection hb with hb
          simp only [Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
          exact ⟨⟨new, hnew⟩, Or.inl ⟨hc1v, rfl⟩⟩
  · rw [if_neg (by scalar_tac)] at hb
    cases hb

/-- `search_loop` returns `ok`. The measure `2 * (budget - length) + (length - cursor)`, plus
one before a stop, decreases on each continuing step: the queue stays within the budget. -/
theorem search_loop_total {i : Inst} (hs : Static i) (a : Std.Usize)
    (ha : a.val < i.anchors.val.length) (qc qd : Std.U64) (hqc : QuietSet i .Canonical qc)
    (hqd : QuietSet i .Candidate qd) (pairs : alloc.vec.Vec adapter.Pair)
    (found : Option adapter.Verdict) (cursor : Std.Usize) (stop : Bool)
    (hinv : SearchInv i a.val pairs found cursor stop) :
    ∃ r, adapter.search_loop i a qc qd pairs found cursor stop = ok r := by
  unfold adapter.search_loop
  refine loop_total _
    (fun st => 2 * (i.budget.val - st.1.val.length) + (st.1.val.length - st.2.2.1.val) +
      if st.2.2.2 then 0 else 1)
    (fun st => SearchInv i a.val st.1 st.2.1 st.2.2.1 st.2.2.2)
    (fun ⟨ps, fd, cur, stp⟩ hinv' => ?_) _ hinv
  simp only at hinv' ⊢
  refine ⟨?_, fun ⟨ps', fd', cur', stp'⟩ hb => ?_⟩
  · simp only [adapter.search_loop.body]
    by_cases hlt : cur.val < ps.val.length
    · rw [if_pos (by scalar_tac)]
      cases stp with
      | true =>
        simp only [↓reduceIte]
        exact ⟨_, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, vec_index _ _ hlt, bind_tc_ok]
        obtain ⟨hrc, hrd⟩ := search_inRange hs ha hinv' cur.val hlt
        obtain ⟨o, ho, -, -⟩ := check_pair_spec hs qc qd hqc hqd _ hrc hrd
        rw [ho]
        simp only [bind_tc_ok]
        cases o with
        | some f =>
          obtain ⟨v, hv, -⟩ := trail_spec ps hinv'.parents cur hlt
          obtain ⟨word, hw, -⟩ := reversed_spec v
          simp only [hv, hw, bind_tc_ok, failed_eq]
          exact ⟨_, rfl⟩
        | none =>
          obtain ⟨⟨ex, out⟩, hout⟩ := expand_total hs ps cur hlt
          rw [hout]
          simp only [bind_tc_ok, uncurry_apply_pair]
          cases ex with
          | true =>
            simp only [↓reduceIte]
            exact ⟨_, rfl⟩
          | false =>
            obtain ⟨c1, hc1, -⟩ := usize_succ cur (by scalar_tac)
            simp only [Bool.false_eq_true, ↓reduceIte, hc1, bind_tc_ok]
            exact ⟨_, rfl⟩
    · rw [if_neg (by scalar_tac)]
      exact ⟨_, rfl⟩
  · have hinv'' := search_step hs ha hqc hqd hinv' hb
    obtain ⟨rfl, hlt, ⟨new, hnew⟩, hshape⟩ := search_cont hs ha hqc hqd hinv' hb
    have hle := hinv''.budget_le
    have hlen : ps'.val.length = ps.val.length + new.length := by rw [hnew]; simp
    refine ⟨hinv'', ?_⟩
    rcases hshape with ⟨hcur, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega

theorem search_total {i : Inst} (hs : Static i) (a : Std.Usize)
    (ha : a.val < i.anchors.val.length) (qc qd : Std.U64) (hqc : QuietSet i .Canonical qc)
    (hqd : QuietSet i .Candidate qd) (st : adapter.Pair) (hstep : st.step = none)
    (hc : bits st.canonical = R i .Canonical a.val [])
    (hd : bits st.candidate = R i .Candidate a.val []) :
    ∃ r, adapter.search i a qc qd st = ok r := by
  unfold adapter.search
  obtain ⟨ps, hps, -⟩ := push_ok (alloc.vec.Vec.new adapter.Pair) st (by simp; scalar_tac)
  have hpsv := push_eq hps
  simp only [List.nil_append] at hpsv
  rw [hps]
  simp only [bind_tc_ok]
  exact search_loop_total hs a ha qc qd hqc hqd ps none 0#usize false
    (search_start_inv hs.budget st hstep hc hd ps hpsv)

theorem explore_total {i : Inst} (hs : Static i) (a : Std.Usize)
    (ha : a.val < i.anchors.val.length) : ∃ r, adapter.explore i a = ok r := by
  obtain ⟨q6, q7, c, d, hq6, hq7, hc, hd, he⟩ := explore_eq hs a ha
  rw [he]
  exact search_total hs a ha q6 q7 hq6 hq7 _ rfl hc hd

theorem explore_anchors_total {i : Inst} (hs : Static i) :
    ∃ v, adapter.explore_anchors i = ok v := by
  unfold adapter.explore_anchors adapter.explore_anchors_loop
  refine loop_total _
    (fun st => 2 * (i.anchors.val.length - st.2.1.val) + if st.2.2 then 0 else 1)
    (fun st => st.2.1.val ≤ i.anchors.val.length)
    (fun ⟨vd, an, stp⟩ hle => ?_) _ (by simp)
  simp only at hle ⊢
  by_cases hlt : an.val < i.anchors.val.length
  · cases stp with
    | true =>
      have hb : adapter.explore_anchors_loop.body i vd an true = ok (done vd) := by
        simp only [adapter.explore_anchors_loop.body]
        rw [if_pos (by scalar_tac)]
        simp
      rw [hb]
      exact ⟨⟨_, rfl⟩, fun x' h => nomatch h⟩
    | false =>
      obtain ⟨an1, han1, han1v⟩ := usize_succ an (by scalar_tac)
      have hb : adapter.explore_anchors_loop.body i vd an false =
          (adapter.explore i an >>= fun o => match o with
            | none => ok (cont (vd, an1, false))
            | some found => ok (cont (found, an, true))) := by
        simp only [adapter.explore_anchors_loop.body]
        rw [if_pos (by scalar_tac)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        funext o
        cases o <;> simp [han1]
      rw [hb]
      refine ⟨bind_total (explore_total hs an hlt) (fun o _ => by cases o <;> exact ⟨_, rfl⟩),
        fun x' hx' => ?_⟩
      obtain ⟨o, -, hx'⟩ := bind_ok hx'
      cases o with
      | none =>
        injection hx' with hx'
        injection hx' with hx'
        subst hx'
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      | some found =>
        injection hx' with hx'
        injection hx' with hx'
        subst hx'
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
  · have hb : adapter.explore_anchors_loop.body i vd an stp = ok (done vd) := by
      simp only [adapter.explore_anchors_loop.body]
      rw [if_neg (by scalar_tac)]
    rw [hb]
    exact ⟨⟨_, rfl⟩, fun x' h => nomatch h⟩

/-- Total correctness: `validate` returns `ok` on every instance. Each loop has a decreasing
measure, and a push needs fewer than `budget` visited pairs, so no push meets `Usize.max`. The
theorems above state what each verdict means; the only inconclusive verdict is
`Exhausted` (`validate_exhausted`). -/
theorem validate_total (i : Inst) : ∃ v, adapter.validate i = ok v := by
  unfold adapter.validate
  obtain ⟨r, hr, hm⟩ := check_tables_spec i
  rw [hr]
  simp only [bind_tc_ok]
  cases r with
  | Ok _ => exact explore_anchors_total hm
  | Err d => exact ⟨_, rfl⟩

/-- `validate` never diverges; a corollary of `validate_total`. -/
theorem validate_ne_div (i : Inst) : adapter.validate i ≠ div := by
  obtain ⟨v, hv⟩ := validate_total i; rw [hv]; simp

/-! ## The complete budget -/

/-- The complete budget: a budget of at least the number of pairs reachable at anchor `a`
never gives `Exhausted` at `a`. The hypothesis is on the natural value of the `usize` budget,
so nothing is claimed when the number is above `Usize.max`. -/
theorem complete_budget (i : Inst) (a n : Std.Usize)
    (hb : (reachablePairs i a.val).ncard ≤ i.budget.val) :
    adapter.validate i ≠ ok (.Exhausted a n) := fun h =>
  absurd (validate_exhausted_count i a n h) (Nat.not_lt.mpr hb)

/-- A budget of at least the number of reachable pairs at every anchor in range never gives
`Exhausted`. Nothing is claimed when one of the numbers is above `Usize.max`. -/
theorem validate_not_exhausted (i : Inst)
    (hb : ∀ a < i.anchors.val.length, (reachablePairs i a).ncard ≤ i.budget.val) :
    ∀ a n, adapter.validate i ≠ ok (.Exhausted a n) := by
  intro a n h
  obtain ⟨-, ha, -⟩ := validate_exhausted i a n h
  exact complete_budget i a n (hb a.val ha) h

/-- Decision: on an instance that passes the static checks and the receptiveness rule and
whose languages agree, a budget of at least the number of reachable pairs at every anchor in
range gives `Exact`. Nothing is claimed when one of the numbers is above `Usize.max`. -/
theorem validate_decides (i : Inst) (hs : Static i) (hr : Receptive i)
    (heq : LanguagesEqual i)
    (hb : ∀ a < i.anchors.val.length, (reachablePairs i a).ncard ≤ i.budget.val) :
    adapter.validate i = ok .Exact := by
  obtain ⟨v, hv⟩ := validate_total i
  rcases validate_complete i v hs hr heq hv with rfl | ⟨a, n, rfl⟩
  · exact hv
  · exact absurd hv (validate_not_exhausted i hb a n)

/-! ## The converse of the complete budget -/

/-- Every verdict of `validate` on an instance that satisfies `Static`: each anchor before the
stop anchor has at most `budget` reachable pairs. The statement is on the natural value of
the `usize` budget. -/
theorem validate_count_before (i : Inst) (v : adapter.Verdict) (hs : Static i)
    (h : adapter.validate i = ok v) :
    ∀ b < stopAnchor i v, (reachablePairs i b).ncard ≤ i.budget.val := by
  rcases validate_cases i _ h with ⟨hns, -⟩ | ⟨-, he⟩
  · exact absurd hs hns
  · exact explore_anchors_count hs v he

/-- The converse of `validate_not_exhausted`: an `Exact` verdict states that at every anchor
in range the number of reachable pairs is at most the budget. A completed search visits
exactly the reachable pairs, and it pushes a pair only while the queue holds fewer than
`budget`. `validate_sound` gives `Static`, so no premise is necessary. -/
theorem budget_of_complete (i : Inst) (h : adapter.validate i = ok .Exact) :
    ∀ a < i.anchors.val.length, (reachablePairs i a).ncard ≤ i.budget.val :=
  validate_count_before i _ (validate_sound i h).1 h

/-- A `NonExact a w m` verdict: each anchor before `a` has at most `budget` reachable pairs.
The search at `a` stops at a failed pair, so nothing about the count at `a` follows. -/
theorem budget_before_nonexact (i : Inst) (a : Std.Usize) (w : alloc.vec.Vec Std.U16)
    (m : adapter.Mismatch) (h : adapter.validate i = ok (.NonExact a w m)) :
    ∀ b < a.val, (reachablePairs i b).ncard ≤ i.budget.val :=
  validate_count_before i _ (validate_nonexact i a w m h).1 h

/-- An `Exhausted a n` verdict: each anchor before `a` has at most `budget` reachable pairs,
and `a` has more. Thus `a` is the least anchor whose count is above the budget. -/
theorem budget_before_exhausted (i : Inst) (a n : Std.Usize)
    (h : adapter.validate i = ok (.Exhausted a n)) :
    (∀ b < a.val, (reachablePairs i b).ncard ≤ i.budget.val) ∧
      i.budget.val < (reachablePairs i a.val).ncard :=
  ⟨validate_count_before i _ (validate_exhausted i a n h).1 h,
    validate_exhausted_count i a n h⟩

/-- An `Enabling` defect that the search finds at anchor `a` of an instance that satisfies
`Static`: each anchor before `a` has at most `budget` reachable pairs. The premise stays,
because no theorem excludes an `Enabling` defect from `check_tables`. -/
theorem budget_before_enabling (i : Inst) (hs : Static i) (a : Std.Usize) (s : adapter.Side)
    (w : alloc.vec.Vec Std.U16) (x e r : Std.U16)
    (h : adapter.validate i = ok (.Invalid (.Enabling a s w x e r))) :
    ∀ b < a.val, (reachablePairs i b).ncard ≤ i.budget.val :=
  validate_count_before i _ hs h

/-- The decision with its converse: on an instance that satisfies `Static` and `Receptive` and
whose languages agree, the verdict is `Exact` exactly when the budget is at least the number
of reachable pairs at every anchor in range. -/
theorem validate_exact_iff (i : Inst) (hs : Static i) (hr : Receptive i)
    (heq : LanguagesEqual i) :
    adapter.validate i = ok .Exact ↔
      ∀ a < i.anchors.val.length, (reachablePairs i a).ncard ≤ i.budget.val :=
  ⟨budget_of_complete i, validate_decides i hs hr heq⟩

/-- On an instance that satisfies `Static` and `Receptive` and whose languages agree, the
verdict is `Exhausted a n` exactly when `a` is the least anchor in range whose count of
reachable pairs is above the budget, and `n` is the budget. -/
theorem validate_exhausted_iff (i : Inst) (hs : Static i) (hr : Receptive i)
    (heq : LanguagesEqual i) (a n : Std.Usize) :
    adapter.validate i = ok (.Exhausted a n) ↔
      a.val < i.anchors.val.length ∧ n.val = i.budget.val ∧
        i.budget.val < (reachablePairs i a.val).ncard ∧
        ∀ b < a.val, (reachablePairs i b).ncard ≤ i.budget.val := by
  constructor
  · intro h
    obtain ⟨-, ha, hn⟩ := validate_exhausted i a n h
    obtain ⟨hbef, hlt⟩ := budget_before_exhausted i a n h
    exact ⟨ha, hn, hlt, hbef⟩
  · rintro ⟨ha, hn, hlt, hbef⟩
    obtain ⟨v, hv⟩ := validate_total i
    rcases validate_complete i v hs hr heq hv with rfl | ⟨a', n', rfl⟩
    · exact absurd (budget_of_complete i hv a.val ha) (Nat.not_le.mpr hlt)
    · obtain ⟨hbef', hlt'⟩ := budget_before_exhausted i a' n' hv
      have hn' := (validate_exhausted i a' n' hv).2.2
      have haa : a'.val = a.val := by
        rcases Nat.lt_trichotomy a'.val a.val with h' | h' | h'
        · exact absurd (hbef a'.val h') (Nat.not_le.mpr hlt')
        · exact h'
        · exact absurd (hbef' a.val h') (Nat.not_le.mpr hlt)
      have ha' : a' = a := (UScalar.eq_equiv a' a).mpr haa
      have hn'' : n' = n := (UScalar.eq_equiv n' n).mpr (hn'.trans hn.symm)
      rw [← ha', ← hn'']
      exact hv

/-! ## Budgets from the table header -/

/-- A budget of at least `widthBound` never gives `Exhausted`. An `Exhausted` verdict gives
`Static`, so no premise is necessary. `widthBound` is a natural number and `budget` is a
`usize`: the hypothesis fails when `widthBound` is above `Usize.max`. -/
theorem validate_not_exhausted_width (i : Inst) (hb : widthBound i ≤ i.budget.val) :
    ∀ a n, adapter.validate i ≠ ok (.Exhausted a n) := by
  intro a n h
  obtain ⟨hs, ha, -⟩ := validate_exhausted i a n h
  exact complete_budget i a n ((reachable_ncard_le_width hs ha).trans hb) h

/-- `validate_decides` with `widthBound` in place of the count: on an instance that satisfies
`Static` and `Receptive` and whose languages agree, a budget of at least `widthBound` gives
`Exact`. Nothing is claimed when `widthBound` is above `Usize.max`. -/
theorem validate_decides_width (i : Inst) (hs : Static i) (hr : Receptive i)
    (heq : LanguagesEqual i) (hb : widthBound i ≤ i.budget.val) :
    adapter.validate i = ok .Exact :=
  validate_decides i hs hr heq fun _ ha => (reachable_ncard_le_width hs ha).trans hb

/-- `validate_decides` with the one-sided product `pairBound` in place of the count. No Lean
function computes `pairBound`. -/
theorem validate_decides_pair (i : Inst) (hs : Static i) (hr : Receptive i)
    (heq : LanguagesEqual i) (hb : ∀ a < i.anchors.val.length, pairBound i a ≤ i.budget.val) :
    adapter.validate i = ok .Exact :=
  validate_decides i hs hr heq fun a ha => (ncard_le_prod i a).trans (hb a ha)

/-- A budget of `Usize.max` with `width i .Canonical + width i .Candidate ≤ 32`, that is
`N_H + N_C k ≤ 32`: then `widthBound` is at most the budget on every platform, so the verdict
is `Exact` on an instance that satisfies `Static` and `Receptive` and whose languages
agree. -/
theorem validate_decides_max (i : Inst) (hs : Static i) (hr : Receptive i)
    (heq : LanguagesEqual i) (hmax : i.budget.val = Usize.max)
    (hw : width i .Canonical + width i .Candidate ≤ 32) :
    adapter.validate i = ok .Exact := by
  refine validate_decides_width i hs hr heq ?_
  have h1 := widthBound_lt i
  have h2 : 2 ^ (width i .Canonical + width i .Candidate) ≤ 2 ^ 32 :=
    Nat.pow_le_pow_right (by norm_num) hw
  have h3 : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  omega

end Minerva.Verification.Adapter

/-- info: 'Minerva.Verification.Adapter.receptive_of_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.receptive_of_passes

/-- info: 'Minerva.Verification.Adapter.languages_of_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.languages_of_passes

/-- info: 'Minerva.Verification.Adapter.validate_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_cases

/-- info: 'Minerva.Verification.Adapter.validate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_sound

/-- info: 'Minerva.Verification.Adapter.validate_nonexact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_nonexact

/-- info: 'Minerva.Verification.Adapter.validate_nonexact_shortest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_nonexact_shortest

/-- info: 'Minerva.Verification.Adapter.validate_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_invalid

/-- info: 'Minerva.Verification.Adapter.validate_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_exhausted

/-- info: 'Minerva.Verification.Adapter.validate_exhausted_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_exhausted_count

/-- info: 'Minerva.Verification.Adapter.validate_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_complete

/-- info: 'Minerva.Verification.Adapter.loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.loop_total

/-- info: 'Minerva.Verification.Adapter.bind_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.bind_total

/-- info: 'Minerva.Verification.Adapter.expand_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.expand_total

/-- info: 'Minerva.Verification.Adapter.search_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.search_cont

/-- info: 'Minerva.Verification.Adapter.search_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.search_loop_total

/-- info: 'Minerva.Verification.Adapter.search_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.search_total

/-- info: 'Minerva.Verification.Adapter.explore_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.explore_total

/-- info: 'Minerva.Verification.Adapter.explore_anchors_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.explore_anchors_total

/-- info: 'Minerva.Verification.Adapter.validate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_total

/-- info: 'Minerva.Verification.Adapter.validate_ne_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_ne_div

/-- info: 'Minerva.Verification.Adapter.complete_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.complete_budget

/-- info: 'Minerva.Verification.Adapter.validate_not_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_not_exhausted

/-- info: 'Minerva.Verification.Adapter.validate_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_decides

/-- info: 'Minerva.Verification.Adapter.validate_count_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_count_before

/-- info: 'Minerva.Verification.Adapter.budget_of_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.budget_of_complete

/-- info: 'Minerva.Verification.Adapter.budget_before_nonexact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.budget_before_nonexact

/-- info: 'Minerva.Verification.Adapter.budget_before_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.budget_before_exhausted

/-- info: 'Minerva.Verification.Adapter.budget_before_enabling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.budget_before_enabling

/-- info: 'Minerva.Verification.Adapter.validate_exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_exact_iff

/-- info: 'Minerva.Verification.Adapter.validate_exhausted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_exhausted_iff

/-- info: 'Minerva.Verification.Adapter.validate_not_exhausted_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_not_exhausted_width

/-- info: 'Minerva.Verification.Adapter.validate_decides_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_decides_width

/-- info: 'Minerva.Verification.Adapter.validate_decides_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_decides_pair

/-- info: 'Minerva.Verification.Adapter.validate_decides_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_decides_max
