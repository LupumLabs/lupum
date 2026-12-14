/- What an `ok` result of the generated search means.

   `Proofs.lean` shows that each search returns `ok`. The search visits pairs of closed
   state sets; each visited pair is the pair of sets that both sides reach on the word
   along its parent chain. The pairs are appended in breadth-first order: the word
   lengths along the queue do not decrease, and every common word shorter than the word
   at the cursor reaches a visited pair. Thus a failed check carries a shortest
   distinguishing word. A push needs fewer than `budget` pairs in the queue; a new pair
   that finds the queue full stops the search with `Exhausted`. The visited pairs are
   distinct and reachable, so at an exhaustion the budget is below the number of pairs
   reachable at the anchor. A completed search visits exactly the reachable pairs, so their
   count is at most the budget. The count is at most the product of the two one-sided counts
   and at most `widthBound`, a closed form of the table header; it is below `widthBound` with
   two or more memories or with a non-Letter row. -/
import Minerva.Verification.Adapter.Sets

open Aeneas Aeneas.Std Result ControlFlow Error WP

namespace Minerva.Verification.Adapter

/-! ## Partial correctness of loops -/

/-- An invariant of a loop body holds of every `ok` result of the loop. -/
theorem loop_ok_induct {α β : Type} (body : α → Result (ControlFlow α β)) (inv : α → Prop)
    (post : β → Prop)
    (hdone : ∀ x y, inv x → body x = ok (.done y) → post y)
    (hcont : ∀ x x', inv x → body x = ok (.cont x') → inv x') :
    ∀ x y, inv x → loop body x = ok y → post y := by
  apply loop.fixpoint_induct body (fun f => ∀ x y, inv x → f x = ok y → post y)
  · apply Lean.Order.admissible_pi_apply (fun x (r : Result β) => ∀ y, inv x → r = ok y → post y)
    intro x
    exact Lean.Order.admissible_flatOrder (b := (div : Result β)) _ (fun y _ h => nomatch h)
  · intro f ih x y hx h
    dsimp only at h
    cases hb : body x with
    | ok r =>
      rw [hb] at h
      cases r with
      | cont x' => exact ih x' y (hcont x x' hx hb) h
      | done y' =>
        have : y' = y := by injection h
        subst this
        exact hdone x y' hx hb
    | fail e => rw [hb] at h; cases h
    | div => rw [hb] at h; cases h

theorem push_eq {α : Type} {v w : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · injection h with h; rw [← h]; simp
  · cases h

/-! ## Runs -/

section Reach

variable {i : Inst} {s : adapter.Side} {st : ℕ}

theorem reach_star {w : List ℕ} {p q : ℕ} (hp : Reach i s st w p) (hpq : SilentStar i s p q) :
    Reach i s st w q := by
  induction hpq with
  | refl => exact hp
  | tail _ hstep ih => exact .silent ih hstep

theorem reach_nil_iff (q : ℕ) : Reach i s st [] q ↔ SilentStar i s st q := by
  constructor
  · intro h
    generalize hw : ([] : List ℕ) = w at h
    induction h with
    | nil => exact .refl
    | silent _ hstep ih => exact (ih hw).tail hstep
    | letter _ _ _ => simp at hw
  · intro h
    exact reach_star .nil h

theorem reach_snoc_iff (w : List ℕ) (a q : ℕ) :
    Reach i s st (w ++ [a]) q ↔
      ∃ p r, Reach i s st w p ∧ LetterStep i s a p r ∧ SilentStar i s r q := by
  constructor
  · intro h
    generalize hw : w ++ [a] = w' at h
    induction h with
    | nil => simp at hw
    | silent _ hstep ih =>
      obtain ⟨p, r, hp, hpr, hrq⟩ := ih hw
      exact ⟨p, r, hp, hpr, hrq.tail hstep⟩
    | @letter w'' a' p' q' hp hstep _ =>
      obtain ⟨h1, h2⟩ := List.append_inj' hw rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h1; subst h2
      exact ⟨p', q', hp, hstep, .refl⟩
  · rintro ⟨p, r, hp, hpr, hrq⟩
    exact reach_star (.letter hp hpr) hrq

theorem open_snoc_iff (w : List ℕ) (a : ℕ) :
    (∃ q, Reach i s st (w ++ [a]) q) ↔ Hits i s (Reach i s st w) a := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨p, r, hp, hpr, -⟩ := (reach_snoc_iff w a q).mp hq
    exact ⟨p, r, hp, hpr⟩
  · rintro ⟨p, r, hp, hpr⟩
    exact ⟨r, .letter hp hpr⟩

end Reach

/-- A run from the start of an anchor stays in the plant of its side. -/
theorem reach_inRange {i : Inst} (hs : Static i) {a : ℕ} (ha : a < i.anchors.val.length)
    (s : adapter.Side) : InRange i s (Reach i s (start i s a) w) := by
  have hk := hs.mems_pos s
  intro p hp
  induction hp with
  | nil =>
    have han := hs.anchor_ranges _ (List.getElem_mem ha)
    cases s with
    | Canonical =>
      simp only [start, stateOf, mems, plant, Nat.div_one, getD_eq _ ha]
      exact han.1
    | Candidate =>
      have hiv : (i.anchors.val[a]).initial_view.val < i.adapter.init.val.length := by
        rw [hs.init_length]; exact han.2.2
      have hm := hs.init_entries _ (List.getElem_mem hiv)
      simp only [start, getD_eq _ ha, getD_eq _ hiv]
      rw [stateOf_pid (by simpa [mems] using hm)]
      exact han.2.1
  | @silent w p q _ hstep ih =>
    obtain ⟨r, hr, hsrc, ht⟩ := hstep
    obtain ⟨hsrcl, hok⟩ := hs.row_ok hr
    have hm := memOf_lt hk p
    revert ht hok
    cases r.kind with
    | Letter _ _ => intro ht; simp [silentTarget] at ht
    | Silent t =>
      intro ht hok
      simp only [silentTarget, Option.some_inj] at ht
      subst ht
      rw [stateOf_pid hm]; exact hok.1
    | Observe d t =>
      rintro ht ⟨rfl, hd, hok⟩
      simp only [silentTarget, Option.some_inj] at ht
      subst ht
      have hn : (i.adapter.observe.val.getD (memOf (mems .Candidate i) p *
          i.alphabet.deliveries.val + d.val) 0#u16).val < mems .Candidate i := by
        rw [List.getD_eq_getElem?_getD]
        cases hg : i.adapter.observe.val[memOf (mems .Candidate i) p *
            i.alphabet.deliveries.val + d.val]? with
        | none => simpa using hk
        | some e => exact hs.observe_entries e (List.mem_of_getElem? hg)
      rw [stateOf_pid hn]; exact hok.1
    | Choose v z ts =>
      rintro ht ⟨rfl, hv, hz, hlen, hts⟩
      simp only [silentTarget, Option.some_inj] at ht
      subst ht
      set pick := i.adapter.choose.val.getD ((memOf (mems .Candidate i) p * i.alphabet.views.val +
        v.val) * i.alphabet.privates.val + z.val) noPick with hpick
      have hpk : pick.next.val < mems .Candidate i ∧
          (pick.encoding.val < ts.val.length ∨ pick.encoding.val = 0) := by
        rw [hpick, List.getD_eq_getElem?_getD]
        cases hg : i.adapter.choose.val[(memOf (mems .Candidate i) p * i.alphabet.views.val +
            v.val) * i.alphabet.privates.val + z.val]? with
        | none => exact ⟨by simpa [noPick] using hk, Or.inr (by simp [noPick])⟩
        | some e =>
          have := hs.choose_entries e (List.mem_of_getElem? hg)
          exact ⟨this.2, Or.inl (by rw [hlen]; exact this.1)⟩
      rw [stateOf_pid hpk.1]
      rw [List.getD_eq_getElem?_getD]
      rcases hpk.2 with henc | henc
      · rw [List.getElem?_eq_getElem henc, Option.getD_some]
        exact (hts _ (List.getElem_mem henc)).1
      · cases hg : ts.val[pick.encoding.val]? with
        | none => simp only [Option.getD_none]; simp; omega
        | some t => exact (hts t (List.mem_of_getElem? hg)).1
    | Receipt d t =>
      rintro ht ⟨rfl, hd, hok⟩
      simp only [silentTarget, Option.some_inj] at ht
      subst ht
      have hn : (i.adapter.receipt.val.getD (memOf (mems .Candidate i) p *
          i.alphabet.receipts.val + d.val) 0#u16).val < mems .Candidate i := by
        rw [List.getD_eq_getElem?_getD]
        cases hg : i.adapter.receipt.val[memOf (mems .Candidate i) p *
            i.alphabet.receipts.val + d.val]? with
        | none => simpa using hk
        | some e => exact hs.receipt_entries e (List.mem_of_getElem? hg)
      rw [stateOf_pid hn]; exact hok.1
  | @letter w a p q _ hstep ih =>
    obtain ⟨r, hr, hsrc, t, ht, rfl⟩ := hstep
    rw [stateOf_pid (memOf_lt hk p)]
    exact (hs.letter_target_lt hr ht).1

/-! ## Expansion of one pair -/

theorem bind_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ok x => exact ⟨x, rfl, h⟩
  | fail e => cases h
  | div => cases h

/-- `e` holds the closed successor sets of `src` on letter `l`. -/
def IsSucc (i : Inst) (src : adapter.Pair) (l : ℕ) (e : adapter.Pair) : Prop :=
  (∀ q, bits e.canonical q ↔ ∃ p r, bits src.canonical p ∧ LetterStep i .Canonical l p r ∧
    SilentStar i .Canonical r q) ∧
  (∀ q, bits e.candidate q ↔ ∃ p r, bits src.candidate p ∧ LetterStep i .Candidate l p r ∧
    SilentStar i .Candidate r q)

/-- Both sets of `src` enable letter `l`. -/
def Both (i : Inst) (src : adapter.Pair) (l : ℕ) : Prop :=
  Hits i .Canonical (bits src.canonical) l ∧ Hits i .Candidate (bits src.candidate) l

/-- The two sets of a pair. -/
def key (e : adapter.Pair) : Std.U64 × Std.U64 := (e.canonical, e.candidate)

/-- `known` returned `false`: the sets are not the key of any listed pair. -/
theorem key_not_mem {ps : List adapter.Pair} {c d : Std.U64}
    (h : ¬ ∃ j, ∃ hj : j < ps.length, ps[j].canonical = c ∧ ps[j].candidate = d) :
    (c, d) ∉ ps.map key := by
  intro hm
  obtain ⟨e, he, hek⟩ := List.mem_map.mp hm
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  simp only [key, Prod.mk.injEq] at hek
  exact h ⟨j, hj, hek.1, hek.2⟩

/-- A push of a new key keeps the keys distinct. -/
theorem nodup_push {ps : List adapter.Pair} (hnd : (ps.map key).Nodup) (e : adapter.Pair)
    (he : key e ∉ ps.map key) : ((ps ++ [e]).map key).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
  subst hy hxy
  exact he hx

/-- The letter of the discovery step of a pair. -/
def stepLetter (e : adapter.Pair) : ℕ :=
  match e.step with
  | some st => st.letter.val
  | none => 0

/-- Entries appended by `expand` at `index` for letters below `bound`, in letter order. -/
def Appended (i : Inst) (src : adapter.Pair) (index : Std.Usize) (bound : ℕ)
    (new : List adapter.Pair) : Prop :=
  (∀ e ∈ new, ∃ l : Std.U16, l.val < bound ∧ e.step = some ⟨index, l⟩ ∧ Both i src l.val ∧
    IsSucc i src l.val e) ∧
  new.Pairwise (fun e e' => stepLetter e < stepLetter e')

/-- The state of `expand_loop` after the letters below `bound`. Each push keeps `pairs` within
the budget. While `exhausted` is false, each letter below `bound` that both sets enable has its
successor in `pairs`; once it is true, `pairs` holds `budget` entries. Each push adds a new
key, so distinct keys stay distinct. At an exhaustion, a letter below `bound` that both sets
enable has a successor whose key is not in `pairs`. -/
def ExpandInv (i : Inst) (pairs0 : alloc.vec.Vec adapter.Pair) (index : Std.Usize)
    (src : adapter.Pair) (bound : ℕ) (exhausted : Bool) (pairs : alloc.vec.Vec adapter.Pair) :
    Prop :=
  ∃ new, pairs.val = pairs0.val ++ new ∧ Appended i src index bound new ∧
    pairs.val.length ≤ i.budget.val ∧
    (exhausted = false → ∀ l < bound, Both i src l → ∃ e ∈ pairs.val, IsSucc i src l e) ∧
    (exhausted = true → pairs.val.length = i.budget.val) ∧
    ((pairs0.val.map key).Nodup → (pairs.val.map key).Nodup) ∧
    (exhausted = true → ∃ l < bound, Both i src l ∧
      ∃ e, IsSucc i src l e ∧ key e ∉ pairs.val.map key)

theorem succ_of_closure {i : Inst} {s : adapter.Side} {set y c : Std.U64}
    {l : ℕ} (hy : ∀ q, bits y q ↔ ∃ p, bits set p ∧ LetterStep i s l p q)
    (hc : ∀ q, bits c q ↔ ∃ p, bits y p ∧ SilentStar i s p q) :
    ∀ q, bits c q ↔ ∃ p r, bits set p ∧ LetterStep i s l p r ∧ SilentStar i s r q := by
  intro q
  rw [hc q]
  constructor
  · rintro ⟨r, hr, hrq⟩
    obtain ⟨p, hp, hpr⟩ := (hy r).mp hr
    exact ⟨p, r, hp, hpr, hrq⟩
  · rintro ⟨p, r, hp, hpr, hrq⟩
    exact ⟨r, (hy r).mpr ⟨p, hp, hpr⟩, hrq⟩

theorem appended_snoc {i : Inst} {src : adapter.Pair} {index : Std.Usize} {bound : ℕ}
    {new : List adapter.Pair} (h : Appended i src index bound new) (e : adapter.Pair)
    (l : Std.U16) (hl : l.val = bound) (he : e.step = some ⟨index, l⟩) (hb : Both i src l.val)
    (hsucc : IsSucc i src l.val e) : Appended i src index (bound + 1) (new ++ [e]) := by
  obtain ⟨hall, hsorted⟩ := h
  refine ⟨fun e' he' => ?_, ?_⟩
  · rcases List.mem_append.mp he' with h' | h'
    · obtain ⟨l', hl', h1, h2, h3⟩ := hall e' h'
      exact ⟨l', by omega, h1, h2, h3⟩
    · simp only [List.mem_singleton] at h'
      subst h'
      exact ⟨l, by omega, he, hb, hsucc⟩
  · rw [List.pairwise_append]
    refine ⟨hsorted, List.pairwise_singleton _ _, fun a ha b hb' => ?_⟩
    simp only [List.mem_singleton] at hb'
    subst hb'
    obtain ⟨l', hl', h1, -, -⟩ := hall a ha
    simp only [stepLetter, h1, he]
    omega

theorem appended_mono {i : Inst} {src : adapter.Pair} {index : Std.Usize} {bound bound' : ℕ}
    {new : List adapter.Pair} (h : Appended i src index bound new) (hle : bound ≤ bound') :
    Appended i src index bound' new :=
  ⟨fun e he => by obtain ⟨l, hl, h1⟩ := h.1 e he; exact ⟨l, by omega, h1⟩, h.2⟩

/-- `expand_loop` appends the new closed successors of `src` in letter order, and stops when a
new successor finds `pairs` full. -/
theorem expand_loop_spec {i : Inst} (hs : Static i) (pairs0 : alloc.vec.Vec adapter.Pair)
    (index : Std.Usize) (src : adapter.Pair) (pairs : alloc.vec.Vec adapter.Pair)
    (letter : Std.Usize) (hle : letter.val ≤ i.alphabet.letters.val)
    (hinv : ExpandInv i pairs0 index src letter.val false pairs)
    (out : Bool × alloc.vec.Vec adapter.Pair)
    (h : adapter.expand_loop i i.canonical i.candidate i.budget pairs index i.alphabet
      i.adapter.memories i.adapter.init i.adapter.observe i.adapter.choose i.adapter.receipt src
      letter false = ok out) :
    ExpandInv i pairs0 index src i.alphabet.letters.val out.1 out.2 := by
  unfold adapter.expand_loop at h
  refine loop_ok_induct
    (fun (pairs1, letter1, exhausted1) => adapter.expand_loop.body i i.canonical i.candidate
      i.budget index i.alphabet i.adapter.memories i.adapter.init i.adapter.observe
      i.adapter.choose i.adapter.receipt src pairs1 letter1 exhausted1)
    (fun st => st.2.1.val ≤ i.alphabet.letters.val ∧
      ExpandInv i pairs0 index src st.2.1.val st.2.2 st.1)
    (fun out => ExpandInv i pairs0 index src i.alphabet.letters.val out.1 out.2)
    ?_ ?_ (pairs, letter, false) out ⟨hle, hinv⟩ h
  · rintro ⟨ps, l, ex⟩ y ⟨hl, hinv'⟩ hb
    simp only at hl hinv'
    simp only [adapter.expand_loop.body] at hb
    by_cases hlt : l.val < i.alphabet.letters.val
    · rw [if_pos (by scalar_tac)] at hb
      cases ex with
      | true =>
        simp only [↓reduceIte] at hb
        injection hb with hb
        injection hb with hb
        subst hb
        obtain ⟨new, hnew, happ, hlen, -, hfull, hnd, hfresh⟩ := hinv'
        exact ⟨new, hnew, appended_mono happ (by omega), hlen, (fun h => nomatch h), hfull, hnd,
          fun h => by
            obtain ⟨l2, hl2, hb2, e, he, hk⟩ := hfresh h
            exact ⟨l2, by omega, hb2, e, he, hk⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift_ok, bind_tc_ok] at hb
        obtain ⟨_, _, hb⟩ := bind_ok hb
        obtain ⟨_, _, hb⟩ := bind_ok hb
        obtain ⟨⟨_, _⟩, _, hb⟩ := bind_ok hb
        obtain ⟨_, _, hb⟩ := bind_ok hb
        cases hb
    · rw [if_neg (by scalar_tac)] at hb
      injection hb with hb
      injection hb with hb
      subst hb
      have : l.val = i.alphabet.letters.val := by omega
      rw [← this]; exact hinv'
  · rintro ⟨ps, l, ex⟩ ⟨ps', l', ex'⟩ ⟨hl, new, hnew, happ, hlen, hcover, -, hnodup, -⟩ hb
    simp only at hl hnew happ hlen hcover hnodup ⊢
    simp only [adapter.expand_loop.body] at hb
    by_cases hlt : l.val < i.alphabet.letters.val
    · rw [if_pos (by scalar_tac)] at hb
      cases ex with
      | true => simp only [↓reduceIte] at hb; cases hb
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      have hcover := hcover rfl
      have hcast : (UScalar.cast .U16 l).val = l.val :=
        cast_u16 l (by have := hs.letters; omega)
      obtain ⟨y, hy, hyv⟩ := letter_targets_spec hs .Canonical 1#usize (by simp [mems])
        src.canonical (UScalar.cast .U16 l)
      obtain ⟨z, hz, hzv⟩ := letter_targets_spec hs .Candidate i.adapter.memories rfl
        src.candidate (UScalar.cast .U16 l)
      rw [hcast] at hyv hzv
      obtain ⟨l1, hl1, hl1v⟩ := usize_succ l (by scalar_tac)
      simp only [lift_ok, bind_tc_ok] at hb
      rw [show adapter.letter_targets i.canonical 1#usize src.canonical (UScalar.cast .U16 l) =
        ok y from hy, show adapter.letter_targets i.candidate i.adapter.memories src.candidate
        (UScalar.cast .U16 l) = ok z from hz] at hb
      simp only [bind_tc_ok] at hb
      have hyb := hits_iff_ne hyv
      have hzb := hits_iff_ne hzv
      have hkeep : ∀ (ps1 : alloc.vec.Vec adapter.Pair) (ex1 : Bool), ps' = ps1 → l' = l1 →
          ex' = ex1 → ExpandInv i pairs0 index src (l.val + 1) ex1 ps1 →
            l'.val ≤ i.alphabet.letters.val ∧ ExpandInv i pairs0 index src l'.val ex' ps' := by
        rintro ps1 ex1 rfl rfl rfl hinv1
        exact ⟨by omega, by rw [hl1v]; exact hinv1⟩
      by_cases hboth : Both i src l.val
      · rw [if_pos (hyb.mpr hboth.1), if_pos (hzb.mpr hboth.2)] at hb
        obtain ⟨c1, hc1, hc1v⟩ := closure_spec hs .Canonical 1#usize (by simp [mems])
          { memories := i.adapter.memories, init := i.adapter.init, observe := i.adapter.observe,
            choose := i.adapter.choose, receipt := i.adapter.receipt } rfl y
        obtain ⟨d1, hd1, hd1v⟩ := closure_spec hs .Candidate i.adapter.memories rfl
          { memories := i.adapter.memories, init := i.adapter.init, observe := i.adapter.observe,
            choose := i.adapter.choose, receipt := i.adapter.receipt } rfl z
        have hsucc : IsSucc i src l.val ⟨c1, d1, some ⟨index, UScalar.cast .U16 l⟩⟩ :=
          ⟨succ_of_closure hyv hc1v, succ_of_closure hzv hd1v⟩
        obtain ⟨b, hbk, hbv⟩ := known_spec ps c1 d1
        rw [show adapter.closure i.alphabet i.canonical 1#usize _ y = ok c1 from hc1,
          show adapter.closure i.alphabet i.candidate i.adapter.memories _ z = ok d1 from hd1]
          at hb
        simp only [bind_tc_ok, hbk] at hb
        cases b with
        | true =>
          simp only [↓reduceIte, bind_tc_ok, hl1] at hb
          injection hb with hb
          injection hb with hb
          simp only [Prod.mk.injEq] at hb
          refine hkeep ps false hb.1.symm hb.2.1.symm hb.2.2.symm ⟨new, hnew,
            appended_mono happ (by omega), hlen, fun _ l2 hl2 hb2 => ?_, (fun h => nomatch h),
            hnodup, (fun h => nomatch h)⟩
          rcases Nat.lt_or_ge l2 l.val with h' | h'
          · exact hcover l2 h' hb2
          · have : l2 = l.val := by omega
            subst this
            obtain ⟨j, hj, hjc, hjd⟩ := hbv.mp rfl
            refine ⟨ps.val[j], List.getElem_mem hj, fun q => ?_, fun q => ?_⟩
            · rw [hjc]; exact hsucc.1 q
            · rw [hjd]; exact hsucc.2 q
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          by_cases hroom : ps.val.length < i.budget.val
          · rw [if_pos (by scalar_tac)] at hb
            obtain ⟨w, hw, hwv⟩ := push_ok ps ⟨c1, d1, some ⟨index, UScalar.cast .U16 l⟩⟩
              (by scalar_tac)
            simp only [bind_tc_ok, hw, hl1] at hb
            injection hb with hb
            injection hb with hb
            simp only [Prod.mk.injEq] at hb
            refine hkeep w false hb.1.symm hb.2.1.symm hb.2.2.symm
              ⟨new ++ [⟨c1, d1, some ⟨index, UScalar.cast .U16 l⟩⟩],
                by rw [hwv, hnew, List.append_assoc], appended_snoc happ _ _ hcast rfl
                  (hcast ▸ hboth) (hcast ▸ hsucc),
                by rw [hwv, List.length_append]; simp only [List.length_singleton]; omega,
                fun _ l2 hl2 hb2 => ?_, (fun h => nomatch h),
                fun hn => by
                  rw [hwv]
                  exact nodup_push (hnodup hn) _
                    (key_not_mem (fun hex => Bool.false_ne_true (hbv.mpr hex))),
                (fun h => nomatch h)⟩
            rcases Nat.lt_or_ge l2 l.val with h' | h'
            · obtain ⟨e, he, hes⟩ := hcover l2 h' hb2
              exact ⟨e, by rw [hwv]; exact List.mem_append_left _ he, hes⟩
            · have : l2 = l.val := by omega
              subst this
              exact ⟨_, by rw [hwv]; exact List.mem_append_right _ (List.mem_singleton_self _),
                hsucc⟩
          · rw [if_neg (by scalar_tac)] at hb
            simp only [bind_tc_ok, hl1] at hb
            injection hb with hb
            injection hb with hb
            simp only [Prod.mk.injEq] at hb
            exact hkeep ps true hb.1.symm hb.2.1.symm hb.2.2.symm ⟨new, hnew,
              appended_mono happ (by omega), hlen, (fun h => nomatch h), fun _ => by omega,
              hnodup, fun _ => ⟨l.val, by omega, hboth, _, hsucc,
                key_not_mem (fun hex => Bool.false_ne_true (hbv.mpr hex))⟩⟩
      · have hfin : ps' = ps ∧ l' = l1 ∧ ex' = false := by
          by_cases hyc : (y != 0#u64) = true
          · rw [if_pos hyc, if_neg (fun hzc => hboth ⟨hyb.mp hyc, hzb.mp hzc⟩)] at hb
            simp only [bind_tc_ok, hl1] at hb
            injection hb with hb
            injection hb with hb
            simp only [Prod.mk.injEq] at hb
            exact ⟨hb.1.symm, hb.2.1.symm, hb.2.2.symm⟩
          · rw [if_neg hyc] at hb
            simp only [bind_tc_ok, hl1] at hb
            injection hb with hb
            injection hb with hb
            simp only [Prod.mk.injEq] at hb
            exact ⟨hb.1.symm, hb.2.1.symm, hb.2.2.symm⟩
        refine hkeep ps false hfin.1 hfin.2.1 hfin.2.2 ⟨new, hnew, appended_mono happ (by omega),
          hlen, fun _ l2 hl2 hb2 => ?_, (fun h => nomatch h), hnodup, (fun h => nomatch h)⟩
        rcases Nat.lt_or_ge l2 l.val with h' | h'
        · exact hcover l2 h' hb2
        · have : l2 = l.val := by omega
          subst this
          exact absurd hb2 hboth
    · rw [if_neg (by scalar_tac)] at hb
      cases hb

/-- `expand` appends the new closed successors of `pairs[index]` in letter order while `pairs`
holds fewer than `budget` entries. -/
theorem expand_spec {i : Inst} (hs : Static i) (pairs : alloc.vec.Vec adapter.Pair)
    (index : Std.Usize) (hidx : index.val < pairs.val.length)
    (hlen : pairs.val.length ≤ i.budget.val) (out : Bool × alloc.vec.Vec adapter.Pair)
    (h : adapter.expand i pairs index = ok out) :
    ExpandInv i pairs index pairs.val[index.val] i.alphabet.letters.val out.1 out.2 := by
  unfold adapter.expand at h
  rw [vec_index _ _ hidx] at h
  simp only [bind_tc_ok] at h
  exact expand_loop_spec hs pairs index _ pairs 0#usize (by simp)
    ⟨[], by simp, ⟨fun e he => by simp at he, List.Pairwise.nil⟩, hlen,
      fun _ l hl => by simp at hl, (fun h => nomatch h), id, (fun h => nomatch h)⟩ out h

/-! ## Parent chains -/

theorem wordAt_zero (pairs : List adapter.Pair) : wordAt pairs 0 = [] := by
  rw [wordAt]
  cases pairs[0]? with
  | none => rfl
  | some e =>
    simp only
    cases e.step with
    | none => rfl
    | some st => simp

theorem wordAt_append (L N : List adapter.Pair) (j : ℕ) (hj : j < L.length) :
    wordAt (L ++ N) j = wordAt L j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [wordAt, wordAt, List.getElem?_append_left hj]
    cases L[j]? with
    | none => rfl
    | some e =>
      simp only
      cases e.step with
      | none => rfl
      | some st =>
        simp only
        by_cases hp : st.parent.val < j
        · rw [if_pos hp, if_pos hp, ih _ hp (by omega)]
        · rw [if_neg hp, if_neg hp]

theorem wordAt_ge {pairs : List adapter.Pair} {j : ℕ} (h : pairs.length ≤ j) :
    wordAt pairs j = [] := by
  rw [wordAt, List.getElem?_eq_none h]

/-! ## The search loop -/

/-- The set that side `s` reaches on word `w` from anchor `a`. -/
abbrev R (i : Inst) (s : adapter.Side) (a : ℕ) (w : List ℕ) : ℕ → Prop :=
  Reach i s (start i s a) w

/-- The pairs of bitsets that hold the sets both sides reach on one common word at anchor
`a`. Each pair that a search at `a` visits is one of these pairs. -/
def reachablePairs (i : Inst) (a : ℕ) : Set (Std.U64 × Std.U64) :=
  {k | ∃ w, Open i .Canonical a w ∧ Open i .Candidate a w ∧
    bits k.1 = R i .Canonical a w ∧ bits k.2 = R i .Candidate a w}

/-- The reachable pairs are finite: they are pairs of `u64` values. -/
theorem reachablePairs_finite (i : Inst) (a : ℕ) : (reachablePairs i a).Finite := by
  haveI : Finite Std.U64 :=
    Finite.of_injective (fun x : Std.U64 => (⟨x.val, u64_lt x⟩ : Fin (2 ^ 64)))
      (fun x y h => (UScalar.eq_equiv x y).mpr (Fin.mk.inj_iff.mp h))
  exact Set.toFinite _

/-- A duplicate-free list inside a finite set is no longer than its count. -/
theorem length_le_ncard {S : Set (Std.U64 × Std.U64)} (hS : S.Finite)
    {L : List (Std.U64 × Std.U64)} (hnd : L.Nodup) (hsub : ∀ k ∈ L, k ∈ S) :
    L.length ≤ S.ncard := by
  classical
  have hle : ((L.toFinset : Finset _) : Set _).ncard ≤ S.ncard :=
    Set.ncard_le_ncard (fun k hk => hsub k (List.mem_toFinset.mp hk)) hS
  rwa [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd] at hle

/-- One more element of the set outside such a list: the list is shorter than the count. -/
theorem length_lt_ncard {S : Set (Std.U64 × Std.U64)} (hS : S.Finite)
    {L : List (Std.U64 × Std.U64)} (hnd : L.Nodup) (hsub : ∀ k ∈ L, k ∈ S)
    {k : Std.U64 × Std.U64} (hk : k ∈ S) (hkL : k ∉ L) : L.length < S.ncard := by
  have := length_le_ncard hS (List.nodup_cons.mpr ⟨hkL, hnd⟩)
    (fun k' hk' => by
      rcases List.mem_cons.mp hk' with rfl | h
      · exact hk
      · exact hsub k' h)
  simp only [List.length_cons] at this
  omega

/-- A pair whose sets are those that both sides reach on `w`, both nonempty, is reachable. -/
theorem key_mem_reachable {i : Inst} {a : ℕ} {e : adapter.Pair} {w : List ℕ}
    (hc : bits e.canonical = R i .Canonical a w) (hd : bits e.candidate = R i .Candidate a w)
    (hnc : ∃ q, bits e.canonical q) (hnd : ∃ q, bits e.candidate q) :
    key e ∈ reachablePairs i a := by
  obtain ⟨p, hp⟩ := hnc
  obtain ⟨q, hq⟩ := hnd
  refine ⟨w, ⟨p, ?_⟩, ⟨q, ?_⟩, hc, hd⟩
  · rw [hc] at hp; exact hp
  · rw [hd] at hq; exact hq

/-- Every key of a list whose entries meet the `sets` clause of `SearchInv` is reachable. -/
theorem keys_reachable {i : Inst} {a : ℕ} {L : List adapter.Pair}
    (hsets : ∀ j (h : j < L.length),
      bits L[j].canonical = R i .Canonical a (wordAt L j) ∧
        bits L[j].candidate = R i .Candidate a (wordAt L j) ∧
        (∃ q, bits L[j].canonical q) ∧ (∃ q, bits L[j].candidate q)) :
    ∀ k ∈ L.map key, k ∈ reachablePairs i a := by
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨h1, h2, h3, h4⟩ := hsets j hj
  exact key_mem_reachable h1 h2 h3 h4

/-- The count at an exhaustion: a full queue of distinct reachable pairs and one more
reachable pair outside it. The budget is below the number of reachable pairs. -/
theorem budget_lt_ncard {i : Inst} {a : ℕ} {L : List adapter.Pair}
    (hsets : ∀ j (h : j < L.length),
      bits L[j].canonical = R i .Canonical a (wordAt L j) ∧
        bits L[j].candidate = R i .Candidate a (wordAt L j) ∧
        (∃ q, bits L[j].canonical q) ∧ (∃ q, bits L[j].candidate q))
    (hnd : (L.map key).Nodup) (hfull : L.length = i.budget.val)
    {e : adapter.Pair} (he : key e ∈ reachablePairs i a) (hout : key e ∉ L.map key) :
    i.budget.val < (reachablePairs i a).ncard := by
  have := length_lt_ncard (reachablePairs_finite i a) hnd (keys_reachable hsets) he hout
  rw [List.length_map, hfull] at this
  exact this

/-- What a verdict of the search at anchor `a` states. A `NonExact` word distinguishes the
sides at `a`, and no shorter word does. An `Exhausted` verdict names `a`, reports the budget
as the visited count, and states that the budget is below the number of pairs reachable at `a`;
it states nothing about the languages. -/
def Verd (i : Inst) (a : ℕ) : adapter.Verdict → Prop
  | .NonExact a' w m => a'.val = a ∧ Distinguishes i a (w.val.map (·.val)) m ∧
    ∀ w' m', Distinguishes i a w' m' → (w.val.map (·.val)).length ≤ w'.length
  | .Invalid (.Enabling a' s w x e r) =>
    a'.val = a ∧ x.val < i.alphabet.inputs.val ∧
      R i s a (w.val.map (·.val)) e.val ∧ R i s a (w.val.map (·.val)) r.val ∧
      Quiescent i s e.val ∧ Quiescent i s r.val ∧
      Enables i s e.val x.val ∧ ¬ Enables i s r.val x.val
  | .Exhausted a' n => a'.val = a ∧ n.val = i.budget.val ∧
      i.budget.val < (reachablePairs i a).ncard
  | _ => False

/-- The invariant of `search_loop` at anchor `a`. The fields `mono` to `short` give
breadth-first order: the word lengths along the queue do not decrease, no entry is more than
one letter longer than the entry at the cursor, each visited pair has its successor entries at
most one letter longer, and each common word shorter than the word at the cursor reaches a
visited pair whose word is no longer. The queue stays within the budget, and its keys are
distinct. -/
structure SearchInv (i : Inst) (a : ℕ) (pairs : alloc.vec.Vec adapter.Pair)
    (found : Option adapter.Verdict) (cursor : Std.Usize) (stop : Bool) : Prop where
  pos : 0 < pairs.val.length
  parents : Parents pairs.val
  sets : ∀ j (h : j < pairs.val.length),
    bits pairs.val[j].canonical = R i .Canonical a (wordAt pairs.val j) ∧
      bits pairs.val[j].candidate = R i .Candidate a (wordAt pairs.val j) ∧
      (∃ q, bits pairs.val[j].canonical q) ∧ (∃ q, bits pairs.val[j].candidate q)
  cursor_le : cursor.val ≤ pairs.val.length
  visited : ∀ j (h : j < pairs.val.length), j < cursor.val →
    Passes i (bits pairs.val[j].canonical) (bits pairs.val[j].candidate) ∧
      ∀ l, Both i pairs.val[j] l → ∃ e ∈ pairs.val, IsSucc i pairs.val[j] l e
  idle : stop = false → found = none
  stopped : stop = true → cursor.val < pairs.val.length ∧ ∃ v, found = some v ∧ Verd i a v
  mono : ∀ j j', j ≤ j' → j' < pairs.val.length →
    (wordAt pairs.val j).length ≤ (wordAt pairs.val j').length
  bound : cursor.val < pairs.val.length → ∀ j, j < pairs.val.length →
    (wordAt pairs.val j).length ≤ (wordAt pairs.val cursor.val).length + 1
  succ_len : ∀ j (h : j < pairs.val.length), j < cursor.val → ∀ l, Both i pairs.val[j] l →
    ∃ k, ∃ hk : k < pairs.val.length, IsSucc i pairs.val[j] l pairs.val[k] ∧
      (wordAt pairs.val k).length ≤ (wordAt pairs.val j).length + 1
  short : ∀ u, Open i .Canonical a u → Open i .Candidate a u →
    u.length < (wordAt pairs.val cursor.val).length →
      ∃ k, ∃ hk : k < pairs.val.length, k < cursor.val ∧
        bits pairs.val[k].canonical = R i .Canonical a u ∧
          bits pairs.val[k].candidate = R i .Candidate a u ∧
            (wordAt pairs.val k).length ≤ u.length
  budget_le : pairs.val.length ≤ i.budget.val
  nodup : (pairs.val.map key).Nodup

/-- The search queue holds distinct reachable pairs, so it is no longer than their count. -/
theorem visited_length_le {i : Inst} {a : ℕ} {pairs : alloc.vec.Vec adapter.Pair}
    {found : Option adapter.Verdict} {cursor : Std.Usize} {stop : Bool}
    (hinv : SearchInv i a pairs found cursor stop) :
    pairs.val.length ≤ (reachablePairs i a).ncard := by
  have := length_le_ncard (reachablePairs_finite i a) hinv.nodup (keys_reachable hinv.sets)
  simpa using this

theorem passes_empty (i : Inst) {S T : ℕ → Prop} (hS : ∀ p, ¬ S p) (hT : ∀ p, ¬ T p) :
    Passes i S T :=
  ⟨fun _ _ p _ hp => absurd hp (hS p), fun _ _ p _ hp => absurd hp (hT p),
    fun _ _ => ⟨fun ⟨p, _, hp, _⟩ => absurd hp (hS p), fun ⟨p, _, hp, _⟩ => absurd hp (hT p)⟩,
    fun _ => ⟨fun ⟨p, hp, _⟩ => absurd hp (hS p), fun ⟨p, hp, _⟩ => absurd hp (hT p)⟩⟩

theorem succ_reach {i : Inst} {s : adapter.Side} {a : ℕ} {w : List ℕ} {l : ℕ} {S X : Std.U64}
    (hS : bits S = R i s a w)
    (hX : ∀ q, bits X q ↔ ∃ p r, bits S p ∧ LetterStep i s l p r ∧ SilentStar i s r q) :
    bits X = R i s a (w ++ [l]) := by
  funext q
  apply propext
  rw [hX q, show R i s a (w ++ [l]) q = Reach i s (start i s a) (w ++ [l]) q from rfl,
    reach_snoc_iff, hS]

/-- The successor of a pair on a letter that both sets enable is reachable. -/
theorem succ_mem_reachable {i : Inst} {a : ℕ} {src e : adapter.Pair} {w : List ℕ} {l : ℕ}
    (hc : bits src.canonical = R i .Canonical a w) (hd : bits src.candidate = R i .Candidate a w)
    (hb : Both i src l) (hs : IsSucc i src l e) : key e ∈ reachablePairs i a := by
  refine key_mem_reachable (succ_reach hc hs.1) (succ_reach hd hs.2) ?_ ?_
  · obtain ⟨p, r, hp, hpr⟩ := hb.1
    exact ⟨r, (hs.1 r).mpr ⟨p, r, hp, hpr, .refl⟩⟩
  · obtain ⟨p, r, hp, hpr⟩ := hb.2
    exact ⟨r, (hs.2 r).mpr ⟨p, r, hp, hpr, .refl⟩⟩

/-- A completely explored search covers every word: each pair of reached sets passes. -/
theorem explored_passes {i : Inst} (hs : Static i) (a : ℕ) (pairs : List adapter.Pair)
    (hpos : 0 < pairs.length)
    (hsets : ∀ j (h : j < pairs.length), bits pairs[j].canonical = R i .Canonical a (wordAt pairs j) ∧
      bits pairs[j].candidate = R i .Candidate a (wordAt pairs j))
    (hdone : ∀ j (h : j < pairs.length),
      Passes i (bits pairs[j].canonical) (bits pairs[j].candidate) ∧
        ∀ l, Both i pairs[j] l → ∃ e ∈ pairs, IsSucc i pairs[j] l e) :
    ∀ w, Passes i (R i .Canonical a w) (R i .Candidate a w) := by
  have hcover : ∀ w, ((∃ q, R i .Canonical a w q) ∨ (∃ q, R i .Candidate a w q)) →
      ∃ j, ∃ h : j < pairs.length, bits pairs[j].canonical = R i .Canonical a w ∧
        bits pairs[j].candidate = R i .Candidate a w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨0, hpos, ?_⟩
      have := hsets 0 hpos
      rw [wordAt_zero] at this
      exact this
    | append_singleton w l ih =>
      intro hopen
      have hw : (∃ q, R i .Canonical a w q) ∨ (∃ q, R i .Candidate a w q) := by
        rcases hopen with h | h
        · obtain ⟨p, _, hp, _⟩ := (open_snoc_iff w l).mp h
          exact Or.inl ⟨p, hp⟩
        · obtain ⟨p, _, hp, _⟩ := (open_snoc_iff w l).mp h
          exact Or.inr ⟨p, hp⟩
      obtain ⟨j, hj, hjc, hjd⟩ := ih hw
      obtain ⟨hpass, hsucc⟩ := hdone j hj
      have hlet := hpass.2.2.1
      rw [hjc, hjd] at hlet
      have hboth : Both i pairs[j] l := by
        rw [Both, hjc, hjd]
        rcases hopen with h | h
        · have hc := (open_snoc_iff w l).mp h
          obtain ⟨_, _, _, hstep⟩ := id hc
          exact ⟨hc, (hlet l (hs.letterStep_lt hstep)).mp hc⟩
        · have hd := (open_snoc_iff w l).mp h
          obtain ⟨_, _, _, hstep⟩ := id hd
          exact ⟨(hlet l (hs.letterStep_lt hstep)).mpr hd, hd⟩
      obtain ⟨e, he, hes⟩ := hsucc l hboth
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨k, hk, succ_reach hjc hes.1, succ_reach hjd hes.2⟩
  intro w
  by_cases hopen : (∃ q, R i .Canonical a w q) ∨ (∃ q, R i .Candidate a w q)
  · obtain ⟨j, hj, hjc, hjd⟩ := hcover w hopen
    have := (hdone j hj).1
    rw [hjc, hjd] at this
    exact this
  · simp only [not_or, not_exists] at hopen
    exact passes_empty i hopen.1 hopen.2

/-- Under the static checks, a reached state with a mark is terminal. -/
theorem markIn_iff_marked {i : Inst} (hs : Static i) {a : ℕ} (ha : a < i.anchors.val.length)
    (s : adapter.Side) (w : List ℕ) (m : adapter.Mark) :
    MarkIn i s (R i s a w) m ↔ Marked i s a w m := by
  constructor
  · rintro ⟨p, hp, hm⟩
    refine ⟨p, hp, ?_, hm⟩
    have hr := reach_inRange hs ha s p hp
    have : ((plant s i).endpoint.val.getD (stateOf (mems s i) p) none).isSome = true := by
      simp only [markOf] at hm; rw [hm]; rfl
    exact (hs.marks s _ hr).mpr this
  · rintro ⟨p, hp, _, hm⟩
    exact ⟨p, hp, hm⟩

/-- A distinguishing word is common to both sides. -/
theorem Distinguishes.common {i : Inst} {a : ℕ} {w : List ℕ} {m : adapter.Mismatch}
    (hd : Distinguishes i a w m) : Open i .Canonical a w ∧ Open i .Candidate a w := by
  cases m with
  | Letter _ _ => exact ⟨hd.1, hd.2.1⟩
  | Mark _ _ => exact ⟨hd.1, hd.2.1⟩

/-- The pair of sets that a distinguishing word reaches fails the checks. -/
theorem not_passes_of_distinguishes {i : Inst} (hs : Static i) {a : ℕ}
    (ha : a < i.anchors.val.length) {w : List ℕ} {m : adapter.Mismatch}
    (hd : Distinguishes i a w m) : ¬ Passes i (R i .Canonical a w) (R i .Candidate a w) := by
  rintro ⟨-, -, hlet, hmk⟩
  cases m with
  | Letter l s =>
    obtain ⟨-, -, hin, hout⟩ := hd
    have hhit := (open_snoc_iff w l.val).mp hin
    obtain ⟨_, _, _, hstep⟩ := id hhit
    have hl := hs.letterStep_lt hstep
    cases s
    · exact hout ((open_snoc_iff w l.val).mpr ((hlet l.val hl).mp hhit))
    · exact hout ((open_snoc_iff w l.val).mpr ((hlet l.val hl).mpr hhit))
  | Mark mk s =>
    obtain ⟨-, -, hin, hout⟩ := hd
    have hmk' := hmk mk
    rw [markIn_iff_marked hs ha, markIn_iff_marked hs ha] at hmk'
    cases s
    · exact hout (hmk'.mp hin)
    · exact hout (hmk'.mpr hin)

/-- The meaning of a failed check at a visited pair, transported to the word. When every
common word shorter than the word reaches sets that pass, the word is a shortest
distinguishing word. -/
theorem verd_of_fails {i : Inst} (hs : Static i) {a : Std.Usize}
    (ha : a.val < i.anchors.val.length) {w : List ℕ} (word : alloc.vec.Vec Std.U16)
    (hword : word.val.map (·.val) = w) {S T : Std.U64}
    (hS : bits S = R i .Canonical a.val w) (hT : bits T = R i .Candidate a.val w)
    (hSn : ∃ q, bits S q) (hTn : ∃ q, bits T q)
    (hlow : ∀ u, Open i .Canonical a.val u → Open i .Candidate a.val u → u.length < w.length →
      Passes i (R i .Canonical a.val u) (R i .Candidate a.val u))
    {f : adapter.Failure} (hf : Fails i (bits S) (bits T) f) {v : adapter.Verdict}
    (hv : adapter.failed a word f = ok v) : Verd i a.val v := by
  rw [failed_eq] at hv
  injection hv with hv
  subst hv
  rw [hS, hT] at hf
  have hoc : Open i .Canonical a.val w := by
    obtain ⟨q, hq⟩ := hSn; rw [hS] at hq; exact ⟨q, hq⟩
  have hod : Open i .Candidate a.val w := by
    obtain ⟨q, hq⟩ := hTn; rw [hT] at hq; exact ⟨q, hq⟩
  have hmarked : ∀ s m, MarkIn i s (R i s a.val w) m ↔ Marked i s a.val w m :=
    fun s m => markIn_iff_marked hs ha s w m
  have hopen : ∀ s l, Hits i s (R i s a.val w) l ↔ Open i s a.val (w ++ [l]) :=
    fun s l => (open_snoc_iff w l).symm
  cases f with
  | Enabling side sp =>
    cases side with
    | Canonical =>
      obtain ⟨hx, he, hr, hqe, hqr, hen, hnot⟩ := hf
      exact ⟨rfl, hx, hword ▸ he, hword ▸ hr, hqe, hqr, hen, hnot⟩
    | Candidate =>
      obtain ⟨-, hx, he, hr, hqe, hqr, hen, hnot⟩ := hf
      exact ⟨rfl, hx, hword ▸ he, hword ▸ hr, hqe, hqr, hen, hnot⟩
  | Mismatch mm =>
    refine ⟨rfl, ?_, fun w' m' hd => ?_⟩
    swap
    · rw [hword]
      by_contra hlt
      obtain ⟨hc', hd'⟩ := hd.common
      exact not_passes_of_distinguishes hs ha hd (hlow w' hc' hd' (by omega))
    rw [hword]
    cases mm with
    | Letter l s =>
      obtain ⟨-, -, -, -, hhit, hmiss⟩ := hf
      refine ⟨hoc, hod, ?_, ?_⟩
      · cases s
        · exact (hopen _ _).mp hhit
        · exact (hopen _ _).mp hhit
      · cases s
        · exact fun h => hmiss ((hopen _ _).mpr h)
        · exact fun h => hmiss ((hopen _ _).mpr h)
    | Mark m s =>
      obtain ⟨-, -, -, hin, hout⟩ := hf
      refine ⟨hoc, hod, ?_, ?_⟩
      · cases s
        · exact (hmarked _ _).mp hin
        · exact (hmarked _ _).mp hin
      · cases s
        · exact fun h => hout ((hmarked _ _).mpr h)
        · exact fun h => hout ((hmarked _ _).mpr h)

/-- The post-condition of a search at anchor `a`. -/
def SearchPost (i : Inst) (a : ℕ) : Option adapter.Verdict → Prop
  | none => ∀ w, Passes i (R i .Canonical a w) (R i .Candidate a w)
  | some v => Verd i a v

theorem search_inRange {i : Inst} (hs : Static i) {a : Std.Usize}
    (ha : a.val < i.anchors.val.length) {pairs : alloc.vec.Vec adapter.Pair} {found cursor stop}
    (hinv : SearchInv i a.val pairs found cursor stop) (j : ℕ) (hj : j < pairs.val.length) :
    InRange i .Canonical (bits pairs.val[j].canonical) ∧
      InRange i .Candidate (bits pairs.val[j].candidate) := by
  obtain ⟨hc, hd, -, -⟩ := hinv.sets j hj
  rw [hc, hd]
  exact ⟨reach_inRange hs ha .Canonical, reach_inRange hs ha .Candidate⟩

/-- One continuing step of `search_loop` keeps the invariant. -/
theorem search_step {i : Inst} (hs : Static i) {a : Std.Usize}
    (ha : a.val < i.anchors.val.length) {qc qd : Std.U64} (hqc : QuietSet i .Canonical qc)
    (hqd : QuietSet i .Candidate qd) {pairs : alloc.vec.Vec adapter.Pair}
    {found : Option adapter.Verdict} {cursor : Std.Usize} {stop : Bool}
    (hinv : SearchInv i a.val pairs found cursor stop) {pairs' found' cursor' stop'}
    (hb : adapter.search_loop.body i a qc qd pairs found cursor stop =
      ok (cont (pairs', found', cursor', stop'))) :
    SearchInv i a.val pairs' found' cursor' stop' := by
  simp only [adapter.search_loop.body] at hb
  by_cases hlt : cursor.val < pairs.val.length
  · rw [if_pos (by scalar_tac)] at hb
    cases stop with
    | true => simp only [↓reduceIte] at hb; cases hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, vec_index _ _ hlt, bind_tc_ok] at hb
      obtain ⟨hrc, hrd⟩ := search_inRange hs ha hinv cursor.val hlt
      obtain ⟨o, ho, honone, hosome⟩ := check_pair_spec hs qc qd hqc hqd _ hrc hrd
      rw [ho] at hb
      simp only [bind_tc_ok] at hb
      have hfound := hinv.idle rfl
      obtain ⟨hSc, hSd, hSnc, hSnd⟩ := hinv.sets cursor.val hlt
      cases o with
      | some f =>
        obtain ⟨v, hv, hvv⟩ := trail_spec pairs hinv.parents cursor hlt
        obtain ⟨word, hw, hwv⟩ := reversed_spec v
        simp only [hv, hw, bind_tc_ok] at hb
        obtain ⟨v1, hv1, hb⟩ := bind_ok hb
        injection hb with hb
        injection hb with hb
        simp only [Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
        have hword : word.val.map (·.val) = wordAt pairs.val cursor.val := by
          rw [hwv, List.map_reverse, hvv, List.reverse_reverse]
        have hlow : ∀ u, Open i .Canonical a.val u → Open i .Candidate a.val u →
            u.length < (wordAt pairs.val cursor.val).length →
              Passes i (R i .Canonical a.val u) (R i .Candidate a.val u) := by
          intro u hcu hdu hlu
          obtain ⟨k, hk, hkc, hkC, hkD, -⟩ := hinv.short u hcu hdu hlu
          have hpass := (hinv.visited k hk hkc).1
          rwa [hkC, hkD] at hpass
        exact { pos := hinv.pos, parents := hinv.parents, sets := hinv.sets,
                cursor_le := hinv.cursor_le, visited := hinv.visited,
                idle := (fun h => nomatch h), mono := hinv.mono, bound := hinv.bound,
                succ_len := hinv.succ_len, short := hinv.short, budget_le := hinv.budget_le,
                nodup := hinv.nodup,
                stopped := fun _ => ⟨hlt, _, rfl,
                  verd_of_fails hs ha word hword hSc hSd hSnc hSnd hlow (hosome f rfl) hv1⟩ }
      | none =>
        have hpass := honone.mp rfl
        obtain ⟨out, hout, hb⟩ := bind_ok hb
        obtain ⟨new, hnew, ⟨happ, -⟩, hlenB, hcover, hfull, hnodup, hfresh⟩ :=
          expand_spec hs pairs cursor hlt hinv.budget_le out hout
        rcases out with ⟨ex, ⟨outl, houtl⟩⟩
        simp only at hnew hcover hfull hlenB hnodup hfresh ⊢
        simp only [uncurry_apply_pair] at hb
        subst hnew
        have hnd' := hnodup hinv.nodup
        have hold : ∀ j (hj : j < pairs.val.length),
            (pairs.val ++ new)[j]'(by simp only [List.length_append]; omega) = pairs.val[j] :=
          fun j hj => List.getElem_append_left hj
        have hnewj : ∀ j (hj : j < (pairs.val ++ new).length), pairs.val.length ≤ j →
            (pairs.val ++ new)[j] ∈ new := fun j hj hge => by
          rw [List.getElem_append_right (by omega)]
          exact List.getElem_mem _
        have hparents : Parents (pairs.val ++ new) := by
          intro j hj st hst
          by_cases hjl : j < pairs.val.length
          · rw [hold j hjl] at hst
            exact hinv.parents j hjl st hst
          · obtain ⟨l, -, he, -⟩ := happ _ (hnewj j hj (by omega))
            rw [he] at hst
            cases hst
            simp only
            omega
        have hwold : ∀ j, j < pairs.val.length →
            wordAt (pairs.val ++ new) j = wordAt pairs.val j :=
          fun j hj => wordAt_append _ _ _ hj
        have hlnew : ∀ j (hj : j < (pairs.val ++ new).length), pairs.val.length ≤ j →
            (wordAt (pairs.val ++ new) j).length = (wordAt pairs.val cursor.val).length + 1 := by
          intro j hj hge
          obtain ⟨l, -, he, -⟩ := happ _ (hnewj j hj hge)
          rw [wordAt_some hj he (by simp only; omega), wordAt_append _ _ _ hlt]
          simp
        have hall : ∀ j, j < (pairs.val ++ new).length →
            (wordAt (pairs.val ++ new) j).length ≤ (wordAt pairs.val cursor.val).length + 1 := by
          intro j hj
          by_cases hjl : j < pairs.val.length
          · rw [hwold j hjl]
            exact hinv.bound hlt j hjl
          · rw [hlnew j hj (by omega)]
        have hmono : ∀ j j', j ≤ j' → j' < (pairs.val ++ new).length →
            (wordAt (pairs.val ++ new) j).length ≤ (wordAt (pairs.val ++ new) j').length := by
          intro j j' hjj hj'
          by_cases hjl : j' < pairs.val.length
          · rw [hwold j (by omega), hwold j' hjl]
            exact hinv.mono j j' hjj hjl
          · rw [hlnew j' hj' (by omega)]
            exact hall j (by omega)
        have hsets : ∀ j (h : j < (pairs.val ++ new).length),
            bits (pairs.val ++ new)[j].canonical =
                R i .Canonical a.val (wordAt (pairs.val ++ new) j) ∧
              bits (pairs.val ++ new)[j].candidate =
                R i .Candidate a.val (wordAt (pairs.val ++ new) j) ∧
              (∃ q, bits (pairs.val ++ new)[j].canonical q) ∧
                ∃ q, bits (pairs.val ++ new)[j].candidate q := by
          intro j hj
          by_cases hjl : j < pairs.val.length
          · rw [hold j hjl, wordAt_append _ _ _ hjl]
            exact hinv.sets j hjl
          · obtain ⟨l, -, he, hboth, hsucc⟩ := happ _ (hnewj j hj (by omega))
            have hw : wordAt (pairs.val ++ new) j = wordAt pairs.val cursor.val ++ [l.val] := by
              rw [wordAt_some hj he (by simp only; omega), wordAt_append _ _ _ hlt]
            rw [hw]
            refine ⟨succ_reach hSc hsucc.1, succ_reach hSd hsucc.2, ?_, ?_⟩
            · obtain ⟨p, r, hp, hpr⟩ := hboth.1
              exact ⟨r, (hsucc.1 r).mpr ⟨p, r, hp, hpr, .refl⟩⟩
            · obtain ⟨p, r, hp, hpr⟩ := hboth.2
              exact ⟨r, (hsucc.2 r).mpr ⟨p, r, hp, hpr, .refl⟩⟩
        cases ex with
        | true =>
          simp only [↓reduceIte] at hb
          injection hb with hb
          injection hb with hb
          simp only [Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
          refine { pos := by simp only [List.length_append]; omega, parents := hparents,
                   sets := hsets, cursor_le := by simp only [List.length_append]; omega,
                   visited := ?_, idle := (fun h => nomatch h), mono := hmono,
                   bound := fun _ j hj => by rw [hwold _ hlt]; exact hall j hj,
                   succ_len := ?_, short := ?_, budget_le := hlenB, nodup := hnd',
                   stopped := fun _ => ⟨by simp only [List.length_append]; omega, _, rfl, rfl,
                     by simp only [alloc.vec.Vec.len_val]; exact hfull rfl, by
                       obtain ⟨l, -, hbl, e, hse, hk⟩ := hfresh rfl
                       exact budget_lt_ncard hsets hnd' (by simpa using hfull rfl)
                         (succ_mem_reachable hSc hSd hbl hse) hk⟩ }
          · intro j hj hjc
            have hjl : j < pairs.val.length := by omega
            rw [hold j hjl]
            obtain ⟨hp, hsucc⟩ := hinv.visited j hjl hjc
            exact ⟨hp, fun l hb => by
              obtain ⟨e, he, hes⟩ := hsucc l hb
              exact ⟨e, List.mem_append_left _ he, hes⟩⟩
          · intro j hj hjc l hb
            have hjl : j < pairs.val.length := by omega
            rw [hold j hjl] at hb ⊢
            obtain ⟨k, hk, hsk, hlk⟩ := hinv.succ_len j hjl hjc l hb
            refine ⟨k, by simp only [List.length_append]; omega, ?_, ?_⟩
            · rw [hold k hk]; exact hsk
            · rw [hwold k hk, hwold j hjl]; exact hlk
          · intro u hcu hdu hlu
            rw [hwold _ hlt] at hlu
            obtain ⟨k, hk, hkc, h1, h2, h3⟩ := hinv.short u hcu hdu hlu
            refine ⟨k, by simp only [List.length_append]; omega, hkc, ?_, ?_, ?_⟩
            · rw [hold k hk]; exact h1
            · rw [hold k hk]; exact h2
            · rw [hwold k hk]; exact h3
        | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        have hcover := hcover rfl
        obtain ⟨c1, hc1, hc1v⟩ := usize_succ cursor (by scalar_tac)
        simp only [hc1, bind_tc_ok] at hb
        injection hb with hb
        injection hb with hb
        simp only [Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
        refine { pos := by simp only [List.length_append]; omega, parents := hparents,
                 sets := hsets, cursor_le := by simp only [List.length_append]; omega,
                 visited := ?_, idle := fun _ => hfound, mono := hmono, bound := ?_,
                 succ_len := ?_, short := ?_, budget_le := hlenB, nodup := hnd',
                 stopped := fun h => nomatch h }
        · intro j hj hjc
          have hjl : j < pairs.val.length := by omega
          rw [hold j hjl]
          by_cases hjcur : j < cursor.val
          · obtain ⟨hp, hsucc⟩ := hinv.visited j hjl hjcur
            exact ⟨hp, fun l hb => by
              obtain ⟨e, he, hes⟩ := hsucc l hb
              exact ⟨e, List.mem_append_left _ he, hes⟩⟩
          · have : j = cursor.val := by omega
            subst this
            refine ⟨hpass, fun l hb => ?_⟩
            obtain ⟨_, _, _, hstep⟩ := id hb.1
            exact hcover l (hs.letterStep_lt hstep) hb
        · dsimp only
          intro hc j hj
          rw [hc1v]
          have := hall j hj
          have := hmono cursor.val (cursor.val + 1) (by omega) (by rw [← hc1v]; exact hc)
          rw [hwold _ hlt] at this
          omega
        · dsimp only
          intro j hj hjc l hb
          have hjl : j < pairs.val.length := by omega
          rw [hold j hjl] at hb ⊢
          by_cases hjcur : j < cursor.val
          · obtain ⟨k, hk, hsk, hlk⟩ := hinv.succ_len j hjl hjcur l hb
            refine ⟨k, by simp only [List.length_append]; omega, ?_, ?_⟩
            · rw [hold k hk]
              exact hsk
            · rw [hwold k hk, hwold j hjl]
              exact hlk
          · have : j = cursor.val := by omega
            subst this
            obtain ⟨_, _, _, hstep⟩ := id hb.1
            obtain ⟨e, he, hes⟩ := hcover l (hs.letterStep_lt hstep) hb
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
            exact ⟨k, hk, hes, by rw [hwold _ hlt]; exact hall k hk⟩
        · dsimp only
          intro u hcu hdu hlu
          rw [hc1v] at hlu ⊢
          have hc1 : cursor.val + 1 < (pairs.val ++ new).length := by
            by_contra hge
            rw [wordAt_ge (by omega)] at hlu
            simp at hlu
          have hM := hall _ hc1
          by_cases hu : u.length < (wordAt pairs.val cursor.val).length
          · obtain ⟨k, hk, hkc, h1, h2, h3⟩ := hinv.short u hcu hdu hu
            refine ⟨k, by simp only [List.length_append]; omega, by omega, ?_, ?_, ?_⟩
            · rw [hold k hk]; exact h1
            · rw [hold k hk]; exact h2
            · rw [hwold k hk]; exact h3
          · rcases List.eq_nil_or_concat u with rfl | ⟨u', l, rfl⟩
            · have h0 := hinv.sets 0 hinv.pos
              rw [wordAt_zero] at h0
              refine ⟨0, by simp only [List.length_append]; omega, by omega, ?_, ?_, ?_⟩
              · rw [hold 0 hinv.pos]; exact h0.1
              · rw [hold 0 hinv.pos]; exact h0.2.1
              · rw [wordAt_zero]
            · rw [List.concat_eq_append] at hcu hdu hlu hu ⊢
              have hhc := (open_snoc_iff u' l).mp hcu
              have hhd := (open_snoc_iff u' l).mp hdu
              obtain ⟨pc, -, hpc, -⟩ := id hhc
              obtain ⟨pd, -, hpd, -⟩ := id hhd
              simp only [List.length_append, List.length_singleton] at hlu hu ⊢
              obtain ⟨k', hk', hk'c, h1, h2, h3⟩ :=
                hinv.short u' ⟨pc, hpc⟩ ⟨pd, hpd⟩ (by omega)
              have hb : Both i pairs.val[k'] l := by
                rw [Both, h1, h2]
                exact ⟨hhc, hhd⟩
              obtain ⟨k, hk, hsk, hlk⟩ := hinv.succ_len k' hk' hk'c l hb
              have hkc : k < cursor.val + 1 := by
                by_contra hge
                have := hmono (cursor.val + 1) k (by omega)
                  (by simp only [List.length_append]; omega)
                rw [hwold k hk] at this
                omega
              refine ⟨k, by omega, hkc, ?_, ?_, ?_⟩
              · rw [hold k hk]; exact succ_reach h1 hsk.1
              · rw [hold k hk]; exact succ_reach h2 hsk.2
              · rw [hwold k hk]; omega
  · rw [if_neg (by scalar_tac)] at hb
    cases hb

/-- `search_loop` keeps its invariant, so an `ok` result meets the search post-condition. -/
theorem search_loop_spec {i : Inst} (hs : Static i) (a : Std.Usize)
    (ha : a.val < i.anchors.val.length) (qc qd : Std.U64) (hqc : QuietSet i .Canonical qc)
    (hqd : QuietSet i .Candidate qd) (pairs : alloc.vec.Vec adapter.Pair)
    (found : Option adapter.Verdict) (cursor : Std.Usize) (stop : Bool)
    (hinv : SearchInv i a.val pairs found cursor stop) (r : Option adapter.Verdict)
    (h : adapter.search_loop i a qc qd pairs found cursor stop = ok r) :
    SearchPost i a.val r := by
  unfold adapter.search_loop at h
  refine loop_ok_induct
    (fun (pairs1, found1, cursor1, stop1) => adapter.search_loop.body i a qc qd pairs1 found1
      cursor1 stop1)
    (fun st => SearchInv i a.val st.1 st.2.1 st.2.2.1 st.2.2.2) (SearchPost i a.val)
    ?_ ?_ (pairs, found, cursor, stop) r hinv h
  · rintro ⟨ps, fd, cur, stp⟩ y hinv' hb
    simp only at hinv'
    simp only [adapter.search_loop.body] at hb
    by_cases hlt : cur.val < ps.val.length
    · rw [if_pos (by scalar_tac)] at hb
      cases stp with
      | true =>
        simp only [↓reduceIte] at hb
        injection hb with hb
        injection hb with hb
        subst hb
        obtain ⟨-, v, rfl, hv⟩ := hinv'.stopped rfl
        exact hv
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, vec_index _ _ hlt, bind_tc_ok] at hb
        obtain ⟨hrc, hrd⟩ := search_inRange hs ha hinv' cur.val hlt
        obtain ⟨o, ho, -, -⟩ := check_pair_spec hs qc qd hqc hqd _ hrc hrd
        rw [ho] at hb
        simp only [bind_tc_ok] at hb
        cases o with
        | none =>
          obtain ⟨⟨b, ps1⟩, -, hb⟩ := bind_ok hb
          simp only [uncurry_apply_pair] at hb
          cases b with
          | true => simp only [↓reduceIte] at hb; cases hb
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hb
            obtain ⟨_, _, hb⟩ := bind_ok hb
            cases hb
        | some f =>
          repeat (obtain ⟨_, _, hb⟩ := bind_ok hb; try beta_reduce at hb)
          cases hb
    · rw [if_neg (by scalar_tac)] at hb
      injection hb with hb
      injection hb with hb
      subst hb
      cases stp with
      | true => exact absurd (hinv'.stopped rfl).1 hlt
      | false =>
        rw [hinv'.idle rfl]
        refine explored_passes hs a.val ps.val hinv'.pos
          (fun j hj => ⟨(hinv'.sets j hj).1, (hinv'.sets j hj).2.1⟩)
          (fun j hj => hinv'.visited j hj (by have := hinv'.cursor_le; omega))
  · rintro ⟨ps, fd, cur, stp⟩ ⟨ps', fd', cur', stp'⟩ hinv' hb
    exact search_step hs ha hqc hqd hinv' hb

/-- The search starts with one pair: the closed start sets of anchor `a`. -/
theorem search_start_inv {i : Inst} {a : ℕ} (hb : 0 < i.budget.val) (st : adapter.Pair)
    (hstep : st.step = none) (hc : bits st.canonical = R i .Canonical a [])
    (hd : bits st.candidate = R i .Candidate a []) (ps : alloc.vec.Vec adapter.Pair)
    (hps : ps.val = [st]) : SearchInv i a ps none 0#usize false := by
  rcases ps with ⟨psl, hpsl⟩
  simp only at hps
  subst hps
  have hnil : ∀ s, ∃ q, R i s a [] q := fun s => ⟨_, .nil⟩
  refine { pos := by simp, parents := ?_, sets := ?_, cursor_le := by simp,
           visited := fun j _ hj => by simp at hj, idle := fun _ => rfl, mono := ?_,
           bound := ?_, succ_len := fun j _ hj => by simp at hj, short := ?_,
           budget_le := by simp only [List.length_singleton]; omega,
           nodup := by simp,
           stopped := fun h => nomatch h }
  · intro j hj st' hst
    simp only [List.length_singleton] at hj
    have : j = 0 := by omega
    subst this
    simp only [List.getElem_singleton] at hst
    rw [hstep] at hst
    cases hst
  · intro j hj
    simp only [List.length_singleton] at hj
    have : j = 0 := by omega
    subst this
    simp only [List.getElem_singleton, wordAt_zero]
    refine ⟨hc, hd, ?_, ?_⟩
    · rw [hc]; exact hnil _
    · rw [hd]; exact hnil _
  · intro j j' hjj hj'
    simp only [List.length_singleton] at hj'
    obtain rfl : j' = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact le_rfl
  · intro _ j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    simp [wordAt_zero]
  · intro u _ _ hu
    simp [wordAt_zero] at hu

/-- `search` from the start pair of anchor `a`: an `ok` result meets the search
post-condition. -/
theorem search_spec {i : Inst} (hs : Static i) (a : Std.Usize)
    (ha : a.val < i.anchors.val.length) (qc qd : Std.U64) (hqc : QuietSet i .Canonical qc)
    (hqd : QuietSet i .Candidate qd) (st : adapter.Pair) (hstep : st.step = none)
    (hc : bits st.canonical = R i .Canonical a.val [])
    (hd : bits st.candidate = R i .Candidate a.val []) (r : Option adapter.Verdict)
    (h : adapter.search i a qc qd st = ok r) : SearchPost i a.val r := by
  unfold adapter.search at h
  obtain ⟨ps, hps, h⟩ := bind_ok h
  have hpsv := push_eq hps
  simp only [List.nil_append] at hpsv
  exact search_loop_spec hs a ha qc qd hqc hqd ps none 0#usize false
    (search_start_inv hs.budget st hstep hc hd ps hpsv) r h

theorem bits_pow {x : Std.U64} {n : ℕ} (hx : x.val = 2 ^ n) (p : ℕ) : bits x p ↔ p = n := by
  rw [bits, hx, testBit_pow, decide_eq_true_eq]

theorem closure_of_bit {i : Inst} {s : adapter.Side} {b c : Std.U64} {n : ℕ} {a : ℕ}
    (hb : b.val = 2 ^ n) (hc : ∀ q, bits c q ↔ ∃ p, bits b p ∧ SilentStar i s p q)
    (hn : n = start i s a) : bits c = R i s a [] := by
  funext q
  apply propext
  rw [hc q, show R i s a [] q = Reach i s (start i s a) [] q from rfl, reach_nil_iff, ← hn]
  constructor
  · rintro ⟨p, hp, hpq⟩
    rw [bits_pow hb] at hp
    subst hp
    exact hpq
  · intro h
    exact ⟨n, (bits_pow hb n).mpr rfl, h⟩

/-- `explore` closes the start of anchor `a` on both sides and searches from there. -/
theorem explore_eq {i : Inst} (hs : Static i) (a : Std.Usize)
    (ha : a.val < i.anchors.val.length) :
    ∃ q6 q7 c d, QuietSet i .Canonical q6 ∧ QuietSet i .Candidate q7 ∧
      bits c = R i .Canonical a.val [] ∧ bits d = R i .Candidate a.val [] ∧
      adapter.explore i a = adapter.search i a q6 q7 ⟨c, d, none⟩ := by
  unfold adapter.explore
  rw [vec_index _ _ ha]
  simp only [lift_ok, bind_tc_ok]
  have han := hs.anchor_ranges _ (List.getElem_mem ha)
  have hiv : (UScalar.cast .Usize (i.anchors.val[a.val]).initial_view).val <
      i.adapter.init.val.length := by
    rw [cast_usize, hs.init_length]; exact han.2.2
  rw [vec_index _ _ hiv]
  simp only [bind_tc_ok]
  have hm := hs.init_entries _ (List.getElem_mem hiv)
  have hpl := hs.candidate_envelope
  have hcl := hs.canonical_envelope
  obtain ⟨b3, hb3, hb3v⟩ := bit_spec (UScalar.cast .Usize (i.anchors.val[a.val]).canonical)
    0#usize 1#usize (by simp only [cast_usize]; simp; omega)
  obtain ⟨c, hcc, hcv⟩ := closure_spec hs .Canonical 1#usize (by simp [mems]) i.adapter rfl b3
  obtain ⟨b5, hb5, hb5v⟩ := bit_spec (UScalar.cast .Usize (i.anchors.val[a.val]).candidate)
    (UScalar.cast .Usize i.adapter.init.val[(UScalar.cast .Usize
      (i.anchors.val[a.val]).initial_view).val]) i.adapter.memories
    (by simp only [cast_usize] at hm ⊢
        exact lt_of_lt_of_le (pid_lt han.2.1 hm) hpl)
  obtain ⟨d, hdc, hdv⟩ := closure_spec hs .Candidate i.adapter.memories rfl i.adapter rfl b5
  obtain ⟨q6, hq6, hq6v⟩ := quiet_spec hs .Canonical 1#usize (by simp [mems])
  obtain ⟨q7, hq7, hq7v⟩ := quiet_spec hs .Candidate i.adapter.memories rfl
  rw [hb3]
  simp only [bind_tc_ok]
  rw [show adapter.closure i.alphabet i.canonical 1#usize i.adapter b3 = ok c from hcc]
  simp only [bind_tc_ok]
  rw [hb5]
  simp only [bind_tc_ok]
  rw [show adapter.closure i.alphabet i.candidate i.adapter.memories i.adapter b5 = ok d from hdc]
  simp only [bind_tc_ok]
  rw [show adapter.quiet i.canonical 1#usize = ok q6 from hq6]
  simp only [bind_tc_ok]
  rw [show adapter.quiet i.candidate i.adapter.memories = ok q7 from hq7]
  simp only [bind_tc_ok]
  refine ⟨q6, q7, c, d, fun p => ?_, hq7v, ?_, ?_, rfl⟩
  · rw [hq6v p]; simp [mems]
  · refine closure_of_bit hb3v hcv ?_
    simp only [start, cast_usize, getD_eq _ ha]
    simp
  · refine closure_of_bit hb5v hdv ?_
    have hiv' : (i.anchors.val[a.val]).initial_view.val < i.adapter.init.val.length := by
      rw [hs.init_length]; exact han.2.2
    simp only [start, cast_usize, getD_eq _ ha, getD_eq _ hiv', pid, mems]

/-- `explore` at anchor `a`: an `ok` result meets the search post-condition. -/
theorem explore_spec {i : Inst} (hs : Static i) (a : Std.Usize)
    (ha : a.val < i.anchors.val.length) (r : Option adapter.Verdict)
    (h : adapter.explore i a = ok r) : SearchPost i a.val r := by
  obtain ⟨q6, q7, c, d, hq6, hq7, hc, hd, he⟩ := explore_eq hs a ha
  rw [he] at h
  exact search_spec hs a ha q6 q7 hq6 hq7 _ rfl hc hd r h

/-- Each anchor in order: `Exact` after every anchor passes, or the first failing anchor's
verdict. -/
theorem explore_anchors_spec {i : Inst} (hs : Static i) (v : adapter.Verdict)
    (h : adapter.explore_anchors i = ok v) :
    (v = .Exact ∧ ∀ a < i.anchors.val.length, ∀ w,
      Passes i (R i .Canonical a w) (R i .Candidate a w)) ∨
    ∃ a < i.anchors.val.length, Verd i a v := by
  unfold adapter.explore_anchors adapter.explore_anchors_loop at h
  refine loop_ok_induct
    (fun (verdict1, anchor1, stop1) => adapter.explore_anchors_loop.body i verdict1 anchor1 stop1)
    (fun st => st.2.1.val ≤ i.anchors.val.length ∧
      (st.2.2 = false → st.1 = .Exact ∧ ∀ a < st.2.1.val, ∀ w,
        Passes i (R i .Canonical a w) (R i .Candidate a w)) ∧
      (st.2.2 = true → st.2.1.val < i.anchors.val.length ∧ Verd i st.2.1.val st.1))
    (fun v => (v = .Exact ∧ ∀ a < i.anchors.val.length, ∀ w,
      Passes i (R i .Canonical a w) (R i .Candidate a w)) ∨
      ∃ a < i.anchors.val.length, Verd i a v) ?_ ?_ (.Exact, 0#usize, false) v ⟨by simp, fun _ => ⟨rfl, fun a ha => by simp at ha⟩,
      fun h => nomatch h⟩ h
  · rintro ⟨vd, an, stp⟩ y ⟨hle, hidle, hstop⟩ hb
    simp only at hle hidle hstop
    simp only [adapter.explore_anchors_loop.body] at hb
    by_cases hlt : an.val < i.anchors.val.length
    · rw [if_pos (by scalar_tac)] at hb
      cases stp with
      | true =>
        simp only [↓reduceIte] at hb
        injection hb with hb
        injection hb with hb
        subst hb
        exact Or.inr ⟨an.val, hstop rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨o, -, hb⟩ := bind_ok hb
        cases o with
        | none =>
          simp only at hb
          obtain ⟨_, _, hb⟩ := bind_ok hb
          cases hb
        | some _ => cases hb
    · rw [if_neg (by scalar_tac)] at hb
      injection hb with hb
      injection hb with hb
      subst hb
      cases stp with
      | true => exact absurd (hstop rfl).1 hlt
      | false =>
        obtain ⟨rfl, hall⟩ := hidle rfl
        exact Or.inl ⟨rfl, fun a ha => hall a (by omega)⟩
  · rintro ⟨vd, an, stp⟩ ⟨vd', an', stp'⟩ ⟨hle, hidle, hstop⟩ hb
    simp only at hle hidle hstop
    simp only [adapter.explore_anchors_loop.body] at hb
    by_cases hlt : an.val < i.anchors.val.length
    · rw [if_pos (by scalar_tac)] at hb
      cases stp with
      | true => simp only [↓reduceIte] at hb; cases hb
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨o, ho, hb⟩ := bind_ok hb
        have hpost := explore_spec hs an hlt o ho
        obtain ⟨rfl, hall⟩ := hidle rfl
        cases o with
        | none =>
          simp only at hb
          obtain ⟨an1, han1, hb⟩ := bind_ok hb
          obtain ⟨an1', han1', han1v⟩ := usize_succ an (by scalar_tac)
          rw [han1'] at han1
          injection han1 with han1
          subst han1
          injection hb with hb
          injection hb with hb
          simp only [Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl, rfl⟩ := hb
          dsimp only
          refine ⟨by omega, fun _ => ⟨rfl, fun a ha w => ?_⟩, fun h => nomatch h⟩
          rcases Nat.lt_or_ge a an.val with h' | h'
          · exact hall a h' w
          · have : a = an.val := by omega
            subst this
            exact hpost w
        | some found =>
          simp only at hb
          injection hb with hb
          injection hb with hb
          simp only [Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl, rfl⟩ := hb
          exact ⟨hle, (fun h => nomatch h), fun _ => ⟨hlt, hpost⟩⟩
    · rw [if_neg (by scalar_tac)] at hb
      cases hb

/-! ## A completed search visits exactly the reachable pairs -/

/-- Equal state sets are equal bitsets. -/
theorem bits_injective {x y : Std.U64} (h : bits x = bits y) : x = y := by
  rw [u64_eq_iff]
  intro p
  have hp : bits x p ↔ bits y p := by rw [h]
  simp only [bits] at hp
  cases hx : x.val.testBit p <;> cases hy : y.val.testBit p <;> simp_all

/-- A list whose entries hold the sets of their words, with a successor entry for each letter
that both sets of an entry enable: each word that both sides admit reaches an entry. -/
theorem common_covered {i : Inst} {a : ℕ} (pairs : List adapter.Pair) (hpos : 0 < pairs.length)
    (hsets : ∀ j (h : j < pairs.length),
      bits pairs[j].canonical = R i .Canonical a (wordAt pairs j) ∧
        bits pairs[j].candidate = R i .Candidate a (wordAt pairs j))
    (hsucc : ∀ j (h : j < pairs.length), ∀ l, Both i pairs[j] l →
      ∃ e ∈ pairs, IsSucc i pairs[j] l e) :
    ∀ w, Open i .Canonical a w → Open i .Candidate a w →
      ∃ j, ∃ h : j < pairs.length, bits pairs[j].canonical = R i .Canonical a w ∧
        bits pairs[j].candidate = R i .Candidate a w := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _ _
    refine ⟨0, hpos, ?_⟩
    have := hsets 0 hpos
    rw [wordAt_zero] at this
    exact this
  | append_singleton w l ih =>
    intro hc hd
    have hhc := (open_snoc_iff w l).mp hc
    have hhd := (open_snoc_iff w l).mp hd
    obtain ⟨pc, -, hpc, -⟩ := id hhc
    obtain ⟨pd, -, hpd, -⟩ := id hhd
    obtain ⟨j, hj, hjc, hjd⟩ := ih ⟨pc, hpc⟩ ⟨pd, hpd⟩
    have hb : Both i pairs[j] l := by
      rw [Both, hjc, hjd]
      exact ⟨hhc, hhd⟩
    obtain ⟨e, he, hes⟩ := hsucc j hj l hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨k, hk, succ_reach hjc hes.1, succ_reach hjd hes.2⟩

/-- Such a list holds the key of every reachable pair. -/
theorem reachable_mem_keys {i : Inst} {a : ℕ} (pairs : List adapter.Pair)
    (hpos : 0 < pairs.length)
    (hsets : ∀ j (h : j < pairs.length),
      bits pairs[j].canonical = R i .Canonical a (wordAt pairs j) ∧
        bits pairs[j].candidate = R i .Candidate a (wordAt pairs j))
    (hsucc : ∀ j (h : j < pairs.length), ∀ l, Both i pairs[j] l →
      ∃ e ∈ pairs, IsSucc i pairs[j] l e) :
    ∀ k ∈ reachablePairs i a, k ∈ pairs.map key := by
  rintro ⟨c, d⟩ ⟨w, hc, hd, hkc, hkd⟩
  obtain ⟨j, hj, hjc, hjd⟩ := common_covered pairs hpos hsets hsucc w hc hd
  refine List.mem_map.mpr ⟨pairs[j], List.getElem_mem hj, ?_⟩
  simp only [key, Prod.mk.injEq]
  exact ⟨bits_injective (hjc.trans hkc.symm), bits_injective (hjd.trans hkd.symm)⟩

/-- A set inside a list has a count of at most the length of the list. -/
theorem ncard_le_length {S : Set (Std.U64 × Std.U64)} {L : List (Std.U64 × Std.U64)}
    (hsub : ∀ k ∈ S, k ∈ L) : S.ncard ≤ L.length := by
  classical
  have h := Set.ncard_le_ncard (s := S) (t := ((L.toFinset : Finset _) : Set _))
    (fun k hk => List.mem_toFinset.mpr (hsub k hk)) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  exact h.trans (List.toFinset_card_le L)

/-- At a completed search, the keys of the queue are exactly the reachable pairs. -/
theorem explored_keys {i : Inst} {a : ℕ} {pairs : alloc.vec.Vec adapter.Pair}
    {found : Option adapter.Verdict} {cursor : Std.Usize} {stop : Bool}
    (hinv : SearchInv i a pairs found cursor stop) (hcur : pairs.val.length ≤ cursor.val) :
    ∀ k, k ∈ reachablePairs i a ↔ k ∈ pairs.val.map key :=
  fun k => ⟨reachable_mem_keys pairs.val hinv.pos
      (fun j hj => ⟨(hinv.sets j hj).1, (hinv.sets j hj).2.1⟩)
      (fun j hj => (hinv.visited j hj (by omega)).2) k,
    keys_reachable hinv.sets k⟩

/-- A completed search visits exactly the reachable pairs. Thus their count is the length of
the queue, and it is at most the budget. -/
theorem explored_count {i : Inst} {a : ℕ} {pairs : alloc.vec.Vec adapter.Pair}
    {found : Option adapter.Verdict} {cursor : Std.Usize} {stop : Bool}
    (hinv : SearchInv i a pairs found cursor stop) (hcur : pairs.val.length ≤ cursor.val) :
    (reachablePairs i a).ncard = pairs.val.length ∧
      (reachablePairs i a).ncard ≤ i.budget.val := by
  have hle := ncard_le_length (fun k hk => (explored_keys hinv hcur k).mp hk)
  have hge := visited_length_le hinv
  rw [List.length_map] at hle
  exact ⟨le_antisymm hle hge, hle.trans hinv.budget_le⟩

/-! ## The count post-condition of a search -/

/-- The count post-condition at anchor `a`: a search that ends without a verdict leaves at
most `budget` pairs reachable at `a`. A verdict states nothing about the count. -/
def SearchCount (i : Inst) (a : ℕ) : Option adapter.Verdict → Prop
  | none => (reachablePairs i a).ncard ≤ i.budget.val
  | some _ => True

/-- `search_loop` keeps `SearchInv`. At its end without a verdict the cursor is at the end of
the queue, so `explored_count` gives the count post-condition. -/
theorem search_loop_count {i : Inst} (hs : Static i) (a : Std.Usize)
    (ha : a.val < i.anchors.val.length) (qc qd : Std.U64) (hqc : QuietSet i .Canonical qc)
    (hqd : QuietSet i .Candidate qd) (pairs : alloc.vec.Vec adapter.Pair)
    (found : Option adapter.Verdict) (cursor : Std.Usize) (stop : Bool)
    (hinv : SearchInv i a.val pairs found cursor stop) (r : Option adapter.Verdict)
    (h : adapter.search_loop i a qc qd pairs found cursor stop = ok r) :
    SearchCount i a.val r := by
  unfold adapter.search_loop at h
  refine loop_ok_induct
    (fun (pairs1, found1, cursor1, stop1) => adapter.search_loop.body i a qc qd pairs1 found1
      cursor1 stop1)
    (fun st => SearchInv i a.val st.1 st.2.1 st.2.2.1 st.2.2.2) (SearchCount i a.val)
    ?_ ?_ (pairs, found, cursor, stop) r hinv h
  · rintro ⟨ps, fd, cur, stp⟩ y hinv' hb
    simp only at hinv'
    simp only [adapter.search_loop.body] at hb
    by_cases hlt : cur.val < ps.val.length
    · rw [if_pos (by scalar_tac)] at hb
      cases stp with
      | true =>
        simp only [↓reduceIte] at hb
        injection hb with hb
        injection hb with hb
        subst hb
        obtain ⟨-, v, rfl, -⟩ := hinv'.stopped rfl
        trivial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, vec_index _ _ hlt, bind_tc_ok] at hb
        obtain ⟨hrc, hrd⟩ := search_inRange hs ha hinv' cur.val hlt
        obtain ⟨o, ho, -, -⟩ := check_pair_spec hs qc qd hqc hqd _ hrc hrd
        rw [ho] at hb
        simp only [bind_tc_ok] at hb
        cases o with
        | none =>
          obtain ⟨⟨b, ps1⟩, -, hb⟩ := bind_ok hb
          simp only [uncurry_apply_pair] at hb
          cases b with
          | true => simp only [↓reduceIte] at hb; cases hb
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hb
            obtain ⟨_, _, hb⟩ := bind_ok hb
            cases hb
        | some f =>
          repeat (obtain ⟨_, _, hb⟩ := bind_ok hb; try beta_reduce at hb)
          cases hb
    · rw [if_neg (by scalar_tac)] at hb
      injection hb with hb
      injection hb with hb
      subst hb
      cases stp with
      | true => exact absurd (hinv'.stopped rfl).1 hlt
      | false =>
        rw [hinv'.idle rfl]
        exact (explored_count hinv' (by omega)).2
  · rintro ⟨ps, fd, cur, stp⟩ ⟨ps', fd', cur', stp'⟩ hinv' hb
    exact search_step hs ha hqc hqd hinv' hb

/-- `explore` at anchor `a`: a search that ends without a verdict leaves at most `budget`
pairs reachable at `a`. -/
theorem explore_count {i : Inst} (hs : Static i) (a : Std.Usize)
    (ha : a.val < i.anchors.val.length) (r : Option adapter.Verdict)
    (h : adapter.explore i a = ok r) : SearchCount i a.val r := by
  obtain ⟨q6, q7, c, d, hq6, hq7, hc, hd, he⟩ := explore_eq hs a ha
  rw [he] at h
  unfold adapter.search at h
  obtain ⟨ps, hps, h⟩ := bind_ok h
  have hpsv := push_eq hps
  simp only [List.nil_append] at hpsv
  exact search_loop_count hs a ha q6 q7 hq6 hq7 ps none 0#usize false
    (search_start_inv hs.budget _ rfl hc hd ps hpsv) r h

/-! ## The anchors before the verdict -/

/-- The anchor at which the anchor loop stops: the number of anchors for `Exact`, the anchor
of the verdict for `NonExact`, `Exhausted` and an `Enabling` defect, and zero for a table
defect. -/
def stopAnchor (i : Inst) : adapter.Verdict → ℕ
  | .Exact => i.anchors.val.length
  | .NonExact a _ _ => a.val
  | .Exhausted a _ => a.val
  | .Invalid (.Enabling a _ _ _ _ _) => a.val
  | .Invalid _ => 0

/-- A verdict of the search at anchor `a` stops the anchor loop at `a`. -/
theorem stopAnchor_of_verd {i : Inst} {a : ℕ} {v : adapter.Verdict} (h : Verd i a v) :
    stopAnchor i v = a := by
  cases v with
  | Exact => exact h.elim
  | NonExact a' w m => exact h.1
  | Exhausted a' n => exact h.1
  | Invalid d =>
    cases d with
    | Enabling a' s w x e r => exact h.1
    | _ => exact h.elim

/-- Each anchor before the stop anchor has a completed search, so at most `budget` pairs are
reachable there. -/
theorem explore_anchors_count {i : Inst} (hs : Static i) (v : adapter.Verdict)
    (h : adapter.explore_anchors i = ok v) :
    ∀ b < stopAnchor i v, (reachablePairs i b).ncard ≤ i.budget.val := by
  unfold adapter.explore_anchors adapter.explore_anchors_loop at h
  refine loop_ok_induct
    (fun (verdict1, anchor1, stop1) => adapter.explore_anchors_loop.body i verdict1 anchor1 stop1)
    (fun st => st.2.1.val ≤ i.anchors.val.length ∧
      (∀ b < st.2.1.val, (reachablePairs i b).ncard ≤ i.budget.val) ∧
      (st.2.2 = false → st.1 = .Exact) ∧
      (st.2.2 = true → st.2.1.val < i.anchors.val.length ∧ Verd i st.2.1.val st.1))
    (fun v => ∀ b < stopAnchor i v, (reachablePairs i b).ncard ≤ i.budget.val) ?_ ?_
    (.Exact, 0#usize, false) v
    ⟨by simp, fun b hb => by simp at hb, fun _ => rfl, fun h => nomatch h⟩ h
  · rintro ⟨vd, an, stp⟩ y ⟨hle, hcnt, hidle, hstop⟩ hb
    simp only at hle hcnt hidle hstop
    simp only [adapter.explore_anchors_loop.body] at hb
    by_cases hlt : an.val < i.anchors.val.length
    · rw [if_pos (by scalar_tac)] at hb
      cases stp with
      | true =>
        simp only [↓reduceIte] at hb
        injection hb with hb
        injection hb with hb
        subst hb
        rw [stopAnchor_of_verd (hstop rfl).2]
        exact hcnt
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨o, -, hb⟩ := bind_ok hb
        cases o with
        | none =>
          simp only at hb
          obtain ⟨_, _, hb⟩ := bind_ok hb
          cases hb
        | some _ => cases hb
    · rw [if_neg (by scalar_tac)] at hb
      injection hb with hb
      injection hb with hb
      subst hb
      cases stp with
      | true => exact absurd (hstop rfl).1 hlt
      | false =>
        rw [hidle rfl]
        intro b hb
        exact hcnt b (by simp only [stopAnchor] at hb; omega)
  · rintro ⟨vd, an, stp⟩ ⟨vd', an', stp'⟩ ⟨hle, hcnt, hidle, hstop⟩ hb
    simp only at hle hcnt hidle hstop
    simp only [adapter.explore_anchors_loop.body] at hb
    by_cases hlt : an.val < i.anchors.val.length
    · rw [if_pos (by scalar_tac)] at hb
      cases stp with
      | true => simp only [↓reduceIte] at hb; cases hb
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨o, ho, hb⟩ := bind_ok hb
        have hpost := explore_spec hs an hlt o ho
        have hcount := explore_count hs an hlt o ho
        have hvd := hidle rfl
        cases o with
        | none =>
          simp only at hb
          obtain ⟨an1, han1, hb⟩ := bind_ok hb
          obtain ⟨an1', han1', han1v⟩ := usize_succ an (by scalar_tac)
          rw [han1'] at han1
          injection han1 with han1
          subst han1
          injection hb with hb
          injection hb with hb
          simp only [Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl, rfl⟩ := hb
          dsimp only
          refine ⟨by omega, fun b hb => ?_, fun _ => hvd, fun h => nomatch h⟩
          rcases Nat.lt_or_ge b an.val with h' | h'
          · exact hcnt b h'
          · have : b = an.val := by omega
            subst this
            exact hcount
        | some found =>
          simp only at hb
          injection hb with hb
          injection hb with hb
          simp only [Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl, rfl⟩ := hb
          exact ⟨hle, hcnt, (fun h => nomatch h), fun _ => ⟨hlt, hpost⟩⟩
    · rw [if_neg (by scalar_tac)] at hb
      cases hb

/-! ## The product bound and the bit-width bound -/

/-- `Std.U64` is finite. No instance exists at this pin, so this theorem is a local instance
for the counts below. -/
theorem u64_finite : Finite Std.U64 :=
  Finite.of_injective (fun x : Std.U64 => (⟨x.val, u64_lt x⟩ : Fin (2 ^ 64)))
    (fun x y h => (UScalar.eq_equiv x y).mpr (Fin.mk.inj_iff.mp h))

attribute [local instance] u64_finite

/-- The sets that side `s` reaches on one word that it admits at anchor `a`: the reachable
states of the subset construction of side `s` alone. -/
def sideSets (i : Inst) (s : adapter.Side) (a : ℕ) : Set Std.U64 :=
  {S | ∃ w, Open i s a w ∧ bits S = R i s a w}

/-- A reachable pair is a pair of sets that each side reaches. -/
theorem reachable_subset_prod (i : Inst) (a : ℕ) :
    reachablePairs i a ⊆ sideSets i .Canonical a ×ˢ sideSets i .Candidate a := by
  rintro ⟨c, d⟩ ⟨w, hc, hd, hkc, hkd⟩
  exact ⟨⟨w, hc, hkc⟩, ⟨w, hd, hkd⟩⟩

/-- The number of reachable pairs is at most the product of the two one-sided counts. -/
theorem ncard_le_prod (i : Inst) (a : ℕ) :
    (reachablePairs i a).ncard ≤
      (sideSets i .Canonical a).ncard * (sideSets i .Candidate a).ncard := by
  rw [← Set.ncard_prod]
  exact Set.ncard_le_ncard (reachable_subset_prod i a) (Set.toFinite _)

/-- The bit width of side `s`: the number of its product ids. For H it is `N_H`, the number
of states of H; for C x T it is `N_C k`, the number of states of C times `memories`. -/
def width (i : Inst) (s : adapter.Side) : ℕ := (plant s i).states.val * mems s i

/-- The nonzero `u64` values below `2 ^ n`: the nonempty sets of ids below `n`. -/
def bitsets (n : ℕ) : Set Std.U64 := {S | S.val ≠ 0 ∧ S.val < 2 ^ n}

/-- There are at most `2 ^ n - 1` nonempty sets of ids below `n`. -/
theorem bitsets_ncard_le (n : ℕ) : (bitsets n).ncard ≤ 2 ^ n - 1 := by
  have h := Set.ncard_le_ncard_of_injOn (fun S : Std.U64 => S.val) (s := bitsets n)
    (t := ((Finset.Ioo 0 (2 ^ n) : Finset ℕ) : Set ℕ))
    (fun S hS => by
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      exact ⟨Nat.pos_of_ne_zero hS.1, hS.2⟩)
    (fun x _ y _ h => (UScalar.eq_equiv x y).mpr h) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.card_Ioo] at h
  omega

/-- Under `Static`, at an anchor in range, a reached set is a nonempty set of ids below the
width. -/
theorem sideSets_subset {i : Inst} (hs : Static i) {a : ℕ} (ha : a < i.anchors.val.length)
    (s : adapter.Side) : sideSets i s a ⊆ bitsets (width i s) := by
  rintro S ⟨w, ⟨p, hp⟩, hS⟩
  refine ⟨fun h0 => ?_, Nat.lt_pow_two_of_testBit _ fun q hq => ?_⟩
  · have hb : bits S p := by rw [hS]; exact hp
    simp [bits, h0] at hb
  · by_contra hne
    have hb : bits S q := by simpa [bits] using hne
    rw [hS] at hb
    have hr := reach_inRange hs ha s q hb
    have hk := hs.mems_pos s
    simp only [stateOf] at hr
    have := (Nat.div_lt_iff_lt_mul hk).mp hr
    unfold width at hq
    omega

/-- Under `Static`, at an anchor in range, side `s` reaches at most `2 ^ width - 1` sets. -/
theorem sideSets_ncard_le {i : Inst} (hs : Static i) {a : ℕ} (ha : a < i.anchors.val.length)
    (s : adapter.Side) : (sideSets i s a).ncard ≤ 2 ^ width i s - 1 :=
  (Set.ncard_le_ncard (sideSets_subset hs ha s) (Set.toFinite _)).trans (bitsets_ncard_le _)

/-- The product of the two one-sided counts at anchor `a`. It is a complete budget
(`validate_decides_pair`), but no Lean function computes it. -/
noncomputable def pairBound (i : Inst) (a : ℕ) : ℕ :=
  (sideSets i .Canonical a).ncard * (sideSets i .Candidate a).ncard

/-- The closed bound `(2 ^ N_H - 1) * (2 ^ (N_C k) - 1)`: the nonempty sets on each side. It is
a natural number that the table header gives, with no search. It can be above `Usize.max`. -/
def widthBound (i : Inst) : ℕ := (2 ^ width i .Canonical - 1) * (2 ^ width i .Candidate - 1)

/-- Under `Static`, at an anchor in range, the one-sided product is at most `widthBound`. -/
theorem pairBound_le_width {i : Inst} (hs : Static i) {a : ℕ} (ha : a < i.anchors.val.length) :
    pairBound i a ≤ widthBound i :=
  Nat.mul_le_mul (sideSets_ncard_le hs ha _) (sideSets_ncard_le hs ha _)

/-- Under `Static`, at an anchor in range, the number of reachable pairs is at most
`widthBound`. -/
theorem reachable_ncard_le_width {i : Inst} (hs : Static i) {a : ℕ}
    (ha : a < i.anchors.val.length) : (reachablePairs i a).ncard ≤ widthBound i :=
  (ncard_le_prod i a).trans (pairBound_le_width hs ha)

/-- `widthBound` is below `2 ^ (N_H + N_C k)`. Neither side reaches the empty set, so the
count never reaches that bound. -/
theorem widthBound_lt (i : Inst) :
    widthBound i < 2 ^ (width i .Canonical + width i .Candidate) := by
  unfold widthBound
  have ha := Nat.one_le_two_pow (n := width i .Canonical)
  have hb := Nat.one_le_two_pow (n := width i .Candidate)
  rw [pow_add]
  calc (2 ^ width i .Canonical - 1) * (2 ^ width i .Candidate - 1)
      ≤ (2 ^ width i .Canonical - 1) * 2 ^ width i .Candidate :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < 2 ^ width i .Canonical * 2 ^ width i .Candidate :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by omega) one_pos) (by omega)

/-! ## Where the bit-width bound is not attained -/

/-- A non-Letter step goes to a state of lower rank. -/
theorem silent_rank {i : Inst} {s : adapter.Side} (hs : Static i) {p q : ℕ}
    (h : SilentStep i s p q) :
    rankOf (plant s i) (stateOf (mems s i) q) < rankOf (plant s i) (stateOf (mems s i) p) := by
  have hk := hs.mems_pos s
  obtain ⟨r, hr, hsrc, ht⟩ := h
  obtain ⟨-, hok⟩ := hs.row_ok hr
  have hm := memOf_lt hk p
  rw [← hsrc]
  revert ht hok
  cases r.kind with
  | Letter _ _ => intro ht; simp [silentTarget] at ht
  | Silent t =>
    intro ht hok
    simp only [silentTarget, Option.some_inj] at ht
    subst ht
    rw [stateOf_pid hm]
    exact hok.2
  | Observe d t =>
    rintro ht ⟨rfl, -, hok⟩
    simp only [silentTarget, Option.some_inj] at ht
    subst ht
    have hn : (i.adapter.observe.val.getD (memOf (mems .Candidate i) p *
        i.alphabet.deliveries.val + d.val) 0#u16).val < mems .Candidate i := by
      rw [List.getD_eq_getElem?_getD]
      cases hg : i.adapter.observe.val[memOf (mems .Candidate i) p *
          i.alphabet.deliveries.val + d.val]? with
      | none => simpa using hk
      | some e => exact hs.observe_entries e (List.mem_of_getElem? hg)
    rw [stateOf_pid hn]
    exact hok.2
  | Choose v z ts =>
    rintro ht ⟨rfl, hv, hz, hlen, hts⟩
    simp only [silentTarget, Option.some_inj] at ht
    subst ht
    have hidx : (memOf (mems .Candidate i) p * i.alphabet.views.val + v.val) *
        i.alphabet.privates.val + z.val < i.adapter.choose.val.length := by
      rw [hs.choose_length, ← Nat.mul_assoc]
      exact index_lt2 (index_lt2 hm hv) hz
    have hpk := hs.choose_entries _ (List.getElem_mem hidx)
    rw [getD_eq _ hidx]
    rw [← hlen] at hpk
    rw [stateOf_pid (show _ < mems .Candidate i from hpk.2), getD_eq _ hpk.1]
    exact (hts _ (List.getElem_mem hpk.1)).2
  | Receipt d t =>
    rintro ht ⟨rfl, -, hok⟩
    simp only [silentTarget, Option.some_inj] at ht
    subst ht
    have hn : (i.adapter.receipt.val.getD (memOf (mems .Candidate i) p *
        i.alphabet.receipts.val + d.val) 0#u16).val < mems .Candidate i := by
      rw [List.getD_eq_getElem?_getD]
      cases hg : i.adapter.receipt.val[memOf (mems .Candidate i) p *
          i.alphabet.receipts.val + d.val]? with
      | none => simpa using hk
      | some e => exact hs.receipt_entries e (List.mem_of_getElem? hg)
    rw [stateOf_pid hn]
    exact hok.2

/-- Each reached set is closed under silent steps. -/
theorem sideSets_closed {i : Inst} {s : adapter.Side} {a : ℕ} {S : Std.U64}
    (hS : S ∈ sideSets i s a) {p q : ℕ} (hp : bits S p) (hpq : SilentStep i s p q) :
    bits S q := by
  obtain ⟨w, -, hSw⟩ := hS
  rw [hSw] at hp ⊢
  exact .silent hp hpq

/-- The one-element set `{n}` for an id below 64. -/
def oneSet (n : ℕ) (hn : n < 64) : Std.U64 :=
  UScalar.ofNatCore (ty := .U64) (2 ^ n) (by simpa using Nat.pow_lt_pow_right (by norm_num) hn)

/-- `oneSet n` holds exactly `n`. -/
theorem bits_oneSet {n : ℕ} (hn : n < 64) (p : ℕ) : bits (oneSet n hn) p ↔ p = n :=
  bits_pow (UScalar.ofNatCore_val_eq _) p

/-- `oneSet n` is a nonempty set of ids below `w` when `n < w`. -/
theorem oneSet_mem_bitsets {n w : ℕ} (hn : n < 64) (hw : n < w) : oneSet n hn ∈ bitsets w := by
  refine ⟨?_, ?_⟩ <;> simp only [oneSet, UScalar.ofNatCore_val_eq]
  · exact pow_ne_zero _ (by norm_num)
  · exact Nat.pow_lt_pow_right (by norm_num) hw

/-- Under `Static`, a non-Letter row at plant state `c` excludes the one-element set of each id
of `c`: its silent successor has a lower rank. -/
theorem oneSet_not_mem_of_silent {i : Inst} (hs : Static i) {s : adapter.Side} {a : ℕ}
    {r : adapter.Row} (hr : r ∈ (plant s i).rows.val) (hl : isLetter r.kind = false)
    {m : ℕ} (hm : m < mems s i) (hn : pid (mems s i) r.source.val m < 64) :
    oneSet _ hn ∉ sideSets i s a := by
  intro hS
  obtain ⟨q, hq⟩ : ∃ q, silentTarget i (mems s i) r.kind
      (memOf (mems s i) (pid (mems s i) r.source.val m)) = some q := by
    cases hk : r.kind with
    | Letter l t => rw [hk] at hl; simp [isLetter] at hl
    | Silent t => exact ⟨_, rfl⟩
    | Observe d t => exact ⟨_, rfl⟩
    | Choose v z ts => exact ⟨_, rfl⟩
    | Receipt d t => exact ⟨_, rfl⟩
  have hstep : SilentStep i s (pid (mems s i) r.source.val m) q :=
    ⟨r, hr, (stateOf_pid hm).symm, hq⟩
  have hbq := sideSets_closed hS ((bits_oneSet hn _).mpr rfl) hstep
  rw [bits_oneSet] at hbq
  have := silent_rank hs hstep
  rw [hbq] at this
  exact lt_irrefl _ this

/-- Without non-Letter rows, the memory of a run never changes. -/
theorem memOf_reach_of_letters {i : Inst} {s : adapter.Side} (hk : 0 < mems s i)
    (hno : ∀ r ∈ (plant s i).rows.val, isLetter r.kind = true) {st : ℕ} {w : List ℕ} {p : ℕ}
    (h : Reach i s st w p) : memOf (mems s i) p = memOf (mems s i) st := by
  induction h with
  | nil => rfl
  | silent _ hstep _ =>
    obtain ⟨r, hr, -, ht⟩ := hstep
    have hlr := hno r hr
    cases hk : r.kind with
    | Letter l t => rw [hk] at ht; simp [silentTarget] at ht
    | Silent t => rw [hk] at hlr; simp [isLetter] at hlr
    | Observe d t => rw [hk] at hlr; simp [isLetter] at hlr
    | Choose v z ts => rw [hk] at hlr; simp [isLetter] at hlr
    | Receipt d t => rw [hk] at hlr; simp [isLetter] at hlr
  | letter _ hstep ih =>
    obtain ⟨r, hr, -, t, -, rfl⟩ := hstep
    rw [memOf_pid (memOf_lt hk _)]
    exact ih

/-- A strict subset of `bitsets n` has a count below `2 ^ n - 1`. -/
theorem ncard_lt_of_missing {T : Set Std.U64} {n : ℕ} (hsub : T ⊆ bitsets n)
    (hmiss : ∃ S ∈ bitsets n, S ∉ T) : T.ncard < 2 ^ n - 1 := by
  obtain ⟨S, hS, hnot⟩ := hmiss
  have hss : T ⊂ bitsets n :=
    Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnot (heq ▸ hS)⟩
  exact (Set.ncard_lt_ncard hss (Set.toFinite _)).trans_le (bitsets_ncard_le _)

/-- Under `Static`, at an anchor in range, a side with a non-Letter row reaches fewer than
`2 ^ width - 1` sets. -/
theorem side_ncard_lt_of_silent {i : Inst} (hs : Static i) {a : ℕ}
    (ha : a < i.anchors.val.length) (s : adapter.Side)
    (hsil : ∃ r ∈ (plant s i).rows.val, isLetter r.kind = false) :
    (sideSets i s a).ncard < 2 ^ width i s - 1 := by
  obtain ⟨r, hr, hl⟩ := hsil
  have hn : pid (mems s i) r.source.val 0 < width i s :=
    pid_lt (hs.source_lt hr) (hs.mems_pos s)
  have h64 : pid (mems s i) r.source.val 0 < 64 := lt_of_lt_of_le hn (hs.envelope s)
  exact ncard_lt_of_missing (sideSets_subset hs ha s)
    ⟨_, oneSet_mem_bitsets h64 hn, oneSet_not_mem_of_silent hs hr hl (hs.mems_pos s) h64⟩

/-- Under `Static`, at an anchor in range, with two or more memories, C x T reaches fewer than
`2 ^ width - 1` sets. A non-Letter row excludes a one-element set; without one, every run
keeps the memory of the start. -/
theorem candidate_ncard_lt {i : Inst} (hs : Static i) {a : ℕ}
    (ha : a < i.anchors.val.length) (hk : 2 ≤ i.adapter.memories.val) :
    (sideSets i .Candidate a).ncard < 2 ^ width i .Candidate - 1 := by
  by_cases hsil : ∃ r ∈ (plant .Candidate i).rows.val, isLetter r.kind = false
  · exact side_ncard_lt_of_silent hs ha .Candidate hsil
  · have hno : ∀ r ∈ (plant .Candidate i).rows.val, isLetter r.kind = true := by
      intro r hr
      by_contra h
      exact hsil ⟨r, hr, by simpa using h⟩
    have hkm : mems .Candidate i = i.adapter.memories.val := rfl
    set m0 := memOf (mems .Candidate i) (start i .Candidate a) with hm0
    set m1 := if m0 = 0 then 1 else 0 with hm1
    have hm1k : m1 < mems .Candidate i := by rw [hm1, hkm]; split <;> omega
    have hm1ne : m1 ≠ m0 := by rw [hm1]; split <;> omega
    have hpos : 0 < (plant .Candidate i).states.val := by
      have := (hs.anchor_ranges _ (List.getElem_mem ha)).2.1
      simp only [plant]
      omega
    have hn : pid (mems .Candidate i) 0 m1 < width i .Candidate := pid_lt hpos hm1k
    have h64 : pid (mems .Candidate i) 0 m1 < 64 :=
      lt_of_lt_of_le hn (hs.envelope .Candidate)
    refine ncard_lt_of_missing (sideSets_subset hs ha .Candidate)
      ⟨_, oneSet_mem_bitsets h64 hn, fun hS => ?_⟩
    obtain ⟨w, -, hSw⟩ := hS
    have hb : R i .Candidate a w (pid (mems .Candidate i) 0 m1) := by
      rw [← hSw]; exact (bits_oneSet h64 _).mpr rfl
    have := memOf_reach_of_letters (hs.mems_pos _) hno hb
    rw [memOf_pid hm1k] at this
    exact hm1ne this

/-- Under `Static`, at an anchor in range, with two or more memories or a non-Letter row on
either side, the number of reachable pairs is below `widthBound`. Thus `widthBound` is
attained only with one memory and Letter rows only. -/
theorem reachable_ncard_lt_width {i : Inst} (hs : Static i) {a : ℕ}
    (ha : a < i.anchors.val.length)
    (h : 2 ≤ i.adapter.memories.val ∨
      (∃ r ∈ i.canonical.rows.val, isLetter r.kind = false) ∨
      (∃ r ∈ i.candidate.rows.val, isLetter r.kind = false)) :
    (reachablePairs i a).ncard < widthBound i := by
  have hH := sideSets_ncard_le hs ha .Canonical
  have hC := sideSets_ncard_le hs ha .Candidate
  have han := hs.anchor_ranges _ (List.getElem_mem ha)
  have hwH : 1 ≤ width i .Canonical := by
    simp only [width, plant, mems]; omega
  have hwC : 1 ≤ width i .Candidate := by
    simp only [width, plant, mems]
    have := hs.memories
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hAH : 1 ≤ 2 ^ width i .Canonical - 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hwH; omega
  have hAC : 1 ≤ 2 ^ width i .Candidate - 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hwC; omega
  refine (ncard_le_prod i a).trans_lt ?_
  unfold widthBound
  rcases h with hk | hsH | hsC
  · have := candidate_ncard_lt hs ha hk
    calc _ ≤ (2 ^ width i .Canonical - 1) * (sideSets i .Candidate a).ncard :=
          Nat.mul_le_mul_right _ hH
      _ < _ := Nat.mul_lt_mul_of_pos_left this (by omega)
  · have := side_ncard_lt_of_silent hs ha .Canonical hsH
    calc _ ≤ (sideSets i .Canonical a).ncard * (2 ^ width i .Candidate - 1) :=
          Nat.mul_le_mul_left _ hC
      _ < _ := Nat.mul_lt_mul_of_pos_right this (by omega)
  · have := side_ncard_lt_of_silent hs ha .Candidate hsC
    calc _ ≤ (2 ^ width i .Canonical - 1) * (sideSets i .Candidate a).ncard :=
          Nat.mul_le_mul_right _ hH
      _ < _ := Nat.mul_lt_mul_of_pos_left this (by omega)

end Minerva.Verification.Adapter

/-- info: 'Minerva.Verification.Adapter.loop_ok_induct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.loop_ok_induct

/-- info: 'Minerva.Verification.Adapter.push_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.push_eq

/-- info: 'Minerva.Verification.Adapter.reach_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reach_star

/-- info: 'Minerva.Verification.Adapter.reach_nil_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reach_nil_iff

/-- info: 'Minerva.Verification.Adapter.reach_snoc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reach_snoc_iff

/-- info: 'Minerva.Verification.Adapter.open_snoc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.open_snoc_iff

/-- info: 'Minerva.Verification.Adapter.reach_inRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reach_inRange

/-- info: 'Minerva.Verification.Adapter.bind_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.bind_ok

/-- info: 'Minerva.Verification.Adapter.IsSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.IsSucc

/-- info: 'Minerva.Verification.Adapter.Both' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Both

/-- info: 'Minerva.Verification.Adapter.key' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.key

/-- info: 'Minerva.Verification.Adapter.key_not_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.key_not_mem

/-- info: 'Minerva.Verification.Adapter.nodup_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.nodup_push

/-- info: 'Minerva.Verification.Adapter.stepLetter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.stepLetter

/-- info: 'Minerva.Verification.Adapter.Appended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Appended

/-- info: 'Minerva.Verification.Adapter.ExpandInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.ExpandInv

/-- info: 'Minerva.Verification.Adapter.succ_of_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.succ_of_closure

/-- info: 'Minerva.Verification.Adapter.appended_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.appended_snoc

/-- info: 'Minerva.Verification.Adapter.appended_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.appended_mono

/-- info: 'Minerva.Verification.Adapter.expand_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.expand_loop_spec

/-- info: 'Minerva.Verification.Adapter.expand_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.expand_spec

/-- info: 'Minerva.Verification.Adapter.wordAt_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.wordAt_zero

/-- info: 'Minerva.Verification.Adapter.wordAt_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.wordAt_append

/-- info: 'Minerva.Verification.Adapter.wordAt_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.wordAt_ge

/-- info: 'Minerva.Verification.Adapter.R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.R

/-- info: 'Minerva.Verification.Adapter.reachablePairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reachablePairs

/-- info: 'Minerva.Verification.Adapter.reachablePairs_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reachablePairs_finite

/-- info: 'Minerva.Verification.Adapter.length_le_ncard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.length_le_ncard

/-- info: 'Minerva.Verification.Adapter.length_lt_ncard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.length_lt_ncard

/-- info: 'Minerva.Verification.Adapter.key_mem_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.key_mem_reachable

/-- info: 'Minerva.Verification.Adapter.keys_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.keys_reachable

/-- info: 'Minerva.Verification.Adapter.budget_lt_ncard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.budget_lt_ncard

/-- info: 'Minerva.Verification.Adapter.Verd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Verd

/-- info: 'Minerva.Verification.Adapter.SearchInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.SearchInv

/-- info: 'Minerva.Verification.Adapter.visited_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.visited_length_le

/-- info: 'Minerva.Verification.Adapter.passes_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.passes_empty

/-- info: 'Minerva.Verification.Adapter.succ_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.succ_reach

/-- info: 'Minerva.Verification.Adapter.succ_mem_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.succ_mem_reachable

/-- info: 'Minerva.Verification.Adapter.explored_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.explored_passes

/-- info: 'Minerva.Verification.Adapter.markIn_iff_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.markIn_iff_marked

/-- info: 'Minerva.Verification.Adapter.Distinguishes.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Distinguishes.common

/-- info: 'Minerva.Verification.Adapter.not_passes_of_distinguishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.not_passes_of_distinguishes

/-- info: 'Minerva.Verification.Adapter.verd_of_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.verd_of_fails

/-- info: 'Minerva.Verification.Adapter.SearchPost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.SearchPost

/-- info: 'Minerva.Verification.Adapter.search_inRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.search_inRange

/-- info: 'Minerva.Verification.Adapter.search_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.search_step

/-- info: 'Minerva.Verification.Adapter.search_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.search_loop_spec

/-- info: 'Minerva.Verification.Adapter.search_start_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.search_start_inv

/-- info: 'Minerva.Verification.Adapter.search_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.search_spec

/-- info: 'Minerva.Verification.Adapter.bits_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.bits_pow

/-- info: 'Minerva.Verification.Adapter.closure_of_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.closure_of_bit

/-- info: 'Minerva.Verification.Adapter.explore_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.explore_eq

/-- info: 'Minerva.Verification.Adapter.explore_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.explore_spec

/-- info: 'Minerva.Verification.Adapter.explore_anchors_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.explore_anchors_spec

/-- info: 'Minerva.Verification.Adapter.bits_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.bits_injective

/-- info: 'Minerva.Verification.Adapter.common_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.common_covered

/-- info: 'Minerva.Verification.Adapter.reachable_mem_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reachable_mem_keys

/-- info: 'Minerva.Verification.Adapter.ncard_le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.ncard_le_length

/-- info: 'Minerva.Verification.Adapter.explored_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.explored_keys

/-- info: 'Minerva.Verification.Adapter.explored_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.explored_count

/-- info: 'Minerva.Verification.Adapter.SearchCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.SearchCount

/-- info: 'Minerva.Verification.Adapter.search_loop_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.search_loop_count

/-- info: 'Minerva.Verification.Adapter.explore_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.explore_count

/-- info: 'Minerva.Verification.Adapter.stopAnchor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.stopAnchor

/-- info: 'Minerva.Verification.Adapter.stopAnchor_of_verd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.stopAnchor_of_verd

/-- info: 'Minerva.Verification.Adapter.explore_anchors_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.explore_anchors_count

/-- info: 'Minerva.Verification.Adapter.u64_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.u64_finite

/-- info: 'Minerva.Verification.Adapter.sideSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.sideSets

/-- info: 'Minerva.Verification.Adapter.reachable_subset_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reachable_subset_prod

/-- info: 'Minerva.Verification.Adapter.ncard_le_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.ncard_le_prod

/-- info: 'Minerva.Verification.Adapter.width' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.width

/-- info: 'Minerva.Verification.Adapter.bitsets' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.bitsets

/-- info: 'Minerva.Verification.Adapter.bitsets_ncard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.bitsets_ncard_le

/-- info: 'Minerva.Verification.Adapter.sideSets_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.sideSets_subset

/-- info: 'Minerva.Verification.Adapter.sideSets_ncard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.sideSets_ncard_le

/-- info: 'Minerva.Verification.Adapter.pairBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.pairBound

/-- info: 'Minerva.Verification.Adapter.widthBound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.widthBound

/-- info: 'Minerva.Verification.Adapter.pairBound_le_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.pairBound_le_width

/-- info: 'Minerva.Verification.Adapter.reachable_ncard_le_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reachable_ncard_le_width

/-- info: 'Minerva.Verification.Adapter.widthBound_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.widthBound_lt

/-- info: 'Minerva.Verification.Adapter.silent_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.silent_rank

/-- info: 'Minerva.Verification.Adapter.sideSets_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.sideSets_closed

/-- info: 'Minerva.Verification.Adapter.oneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.oneSet

/-- info: 'Minerva.Verification.Adapter.bits_oneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.bits_oneSet

/-- info: 'Minerva.Verification.Adapter.oneSet_mem_bitsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.oneSet_mem_bitsets

/-- info: 'Minerva.Verification.Adapter.oneSet_not_mem_of_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.oneSet_not_mem_of_silent

/-- info: 'Minerva.Verification.Adapter.memOf_reach_of_letters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.memOf_reach_of_letters

/-- info: 'Minerva.Verification.Adapter.ncard_lt_of_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.ncard_lt_of_missing

/-- info: 'Minerva.Verification.Adapter.side_ncard_lt_of_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.side_ncard_lt_of_silent

/-- info: 'Minerva.Verification.Adapter.candidate_ncard_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.candidate_ncard_lt

/-- info: 'Minerva.Verification.Adapter.reachable_ncard_lt_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reachable_ncard_lt_width
