import Minerva.Order.ChipCappedClosure
import Mathlib.Data.Fintype.BigOperators

/-!
# The cap gadget: capped chip-firing closures from one uncapped stabilization

 slice O73 (Theorem A1, report `R:169-210`; intake, Audit 1).

Question. Does one uncapped stabilization of a static chip rule compute the capped closure
`close t out c b` of `ChipCappedClosure`?

Answer. Yes, under outgoing balance `∀ v, ∑ x, out v x ≤ t v` (`OutBalanced`).

* The gadget lives over `α ⊕ α`: `inl v` is the original vertex, `inr v` is its refund helper.
  The sink is implicit. With a buffer `K`:
  `capT t K (inl v) = t v + K`, `capT t K (inr v) = K + 1`;
  `capOut out K (inl v) (inl u) = out v u`, `K` edges between `inl v` and `inr v`, else `0`;
  `capStart c b K (inl v) = c v + K` when `b v ≠ 0`, else `c v`; `capStart c b K (inr v) =
  b v - 1`. A zero-cap vertex gets no buffer and an empty helper. No vertex is deleted.
  All three are computable. `capOut_balanced`: the gadget is outgoing-balanced again.
* `CapInv` is the invariant of `R:185-200`: the projected word `projWord w` (the `inl`
  letters) is a legal original word, `s v ≤ b v`, and either `r v = s v` (buffered, with
  `s v < b v` or `b v = 0`) or `r v + 1 = s v` (refund pending, or cap spent). Here `s`, `r`
  count `inl v`, `inr v`. `capInv_of_legal`: every legal gadget word satisfies it.
* `isClosure_of_terminal` (terminal case, `R:204`): a legal gadget word that no letter extends
  projects to a score with `IsClosure t out c b`. `close_eq_of_terminal`: that score is
  `close t out c b`.
* The uncapped stabilization is `stab`, the greatest attainable gadget score under the premises
  of `le_stab`. Every legal gadget
  score is below `capBound b` (`score_le_capBound`), so `stab` is `close` of the gadget under
  `capBound b`, and `le_stab` makes it the greatest attainable score with no cap at all.
  `score_eq_stab_of_terminal`: every terminal gadget word has score `stab`, so `stab` is the
  odometer of every maximal uncapped run (the report's "ordinary stabilization odometer").
* `proj_stab_eq_close` (Theorem A1): `proj (stab t out c b K) = close t out c b`, from
  `OutBalanced t out`, `∑ v, c v < K` and `∀ v, b v ≤ K + 1`. `gadgetK c b = 1 + ∑ c + ∑ b`
  meets both bounds (`proj_stab_gadgetK_eq_close`).
* `score_le_of_cappedTerminal` (capped least terminal comparator, fact K5
  prompt): if `endpoint t out c h v < t v` at every `v` with `h v < b v`, then every legal
  score below `b` is at most `h`. It needs no `h ≤ b`. `close_le_of_terminal`: so
  `close t out c b ≤ h`. `isLeast_cappedTerminal`: the closure is the least such `h`.
* `length_le_of_legal` (termination): every legal gadget word has at most `2 ∑ b` letters.

Why symmetry is not needed. `out` is nonnegative by its type. Beyond that, the proof uses `out`
only through `∑ v, endpoint t out c s v ≤ ∑ v, c v` (`sum_endpoint_le`). The second
fact is outgoing balance: one firing of `u` adds `∑ v, out u v - t u ≤ 0` chips. It bounds an
unbuffered original by `∑ c < K`, so it cannot reach `t v + K` (`R:196`). Incoming balance does
not give it (`R:222`): `nobal_pin` is an incoming-balanced rule with `∑ c < K` and `b ≤ K`
where a terminal gadget word projects to `(3, 2)`, but the closure is `(3, 1)`. An undirected
degree-threshold rule (`R:171`) has `∑ x, out v x ≤ t v` (equality on vertices without sink
edges), so the hypothesis is strictly more general than the model of the report.

Excluded shapes, pinned: `∑ c ≥ K` fails (`small_buffer_pin`); `b > K + 1` fails
(`large_cap_pin`), so the bound `b ≤ K + 1` is sharp.

Pins (`Fin 2`): the path of `path_close_pin` with cap `(1, 3)` (`path_gadget_pin`); a zero-cap
vertex (`zero_cap_pin`); a directed, outgoing-balanced, not symmetric rule (`directed_pin`); the
K11 pair under the cap `(2, 1)` (`par_gadget_pin`); the failure without outgoing balance
(`nobal_pin`). Pins (`Fin 1`): the K16 instance of `R:512` (`sinkification_pin`): the gadget word
`[inl 0]` is terminal while the uncapped word `[0, 0, 0]` is legal, so the cap gadget is not the
sinkification of K16; the two excluded shapes above.

The leaf comes after `ChipCappedClosure`. It imports it and
`Mathlib.Data.Fintype.BigOperators` (for `Fintype (α ⊕ α)` and `Fintype.sum_sum_type`).

Non-claims. No bit-polynomial claim: binary-size polynomiality of `K` and of the gadget is a
paper remark (`R:208`). No MEMBER algorithm, no separator, no transcript certificate, no Rust.
No claim for the treewidth or shape remarks of `R:214-220`. No claim for the converse
ODOMETER ≤ CLOSE with the cap `B` (`R:210`), for the terminal helper count `min(q, b - 1)`
(`R:206`), or for Q390 (HALTING to the sink odometer). P90 is unchanged: the gadget is a producer
step, never a verifier step. `stab` and `close` are
noncomputable; only the gadget data is computable.
-/

namespace Minerva.Order.ChipCappedClosureGadget

open MinervaOrder.CanonicalWordsRepetition Minerva.Order.ChipCappedClosure

section Gadget

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Outgoing balance: one firing of `v` emits at most `t v` chips. -/
def OutBalanced (t : α → ℕ) (out : α → α → ℕ) : Prop := ∀ v, ∑ x, out v x ≤ t v

/-- Gadget thresholds: `t v + K` at an original, `K + 1` at a helper. -/
def capT (t : α → ℕ) (K : ℕ) : α ⊕ α → ℕ
  | .inl v => t v + K
  | .inr _ => K + 1

/-- Gadget production: the original edges, and `K` edges between `inl v` and `inr v`. -/
def capOut (out : α → α → ℕ) (K : ℕ) : α ⊕ α → α ⊕ α → ℕ
  | .inl v, .inl u => out v u
  | .inl v, .inr u => if v = u then K else 0
  | .inr v, .inl u => if v = u then K else 0
  | .inr _, .inr _ => 0

/-- Gadget start: the buffer `K` at an original with a nonzero cap, `b v - 1` at its helper. -/
def capStart (c b : α → ℕ) (K : ℕ) : α ⊕ α → ℕ
  | .inl v => c v + if b v = 0 then 0 else K
  | .inr v => b v - 1

/-- A buffer that meets both bounds of `proj_stab_eq_close`. -/
def gadgetK (c b : α → ℕ) : ℕ := 1 + ∑ v, c v + ∑ v, b v

/-- The original letters of a gadget word. -/
def projWord : List (α ⊕ α) → List α
  | [] => []
  | .inl v :: w => v :: projWord w
  | .inr _ :: w => projWord w

/-- The original coordinates of a gadget score. -/
noncomputable def proj (σ : α ⊕ α →₀ ℕ) : α →₀ ℕ :=
  Finsupp.comapDomain Sum.inl σ Sum.inl_injective.injOn

/-- The gadget language. -/
abbrev gadgetLang (t : α → ℕ) (out : α → α → ℕ) (c b : α → ℕ) (K : ℕ) :=
  chipLang (capT t K) (capOut out K) (capStart c b K)

/-- The bound on gadget scores: `b v` at `inl v` and at `inr v`. -/
noncomputable def capBound (b : α → ℕ) : α ⊕ α →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim b b)

omit [DecidableEq α] in
theorem capBound_apply (b : α → ℕ) (x : α ⊕ α) : capBound b x = Sum.elim b b x := rfl

omit [Fintype α] [DecidableEq α] in
theorem projWord_append : ∀ u w : List (α ⊕ α), projWord (u ++ w) = projWord u ++ projWord w
  | [], _ => rfl
  | .inl _ :: u, w => by simp [projWord, projWord_append u w]
  | .inr _ :: u, w => by simp [projWord, projWord_append u w]

omit [Fintype α] in
theorem score_projWord (v : α) :
    ∀ w : List (α ⊕ α), score (projWord w) v = score w (.inl v)
  | [] => rfl
  | .inl u :: w => by
    have := score_projWord v w
    rw [score_apply, score_apply] at this ⊢
    simp only [projWord, List.count_cons, beq_iff_eq, Sum.inl.injEq, this]
  | .inr _ :: w => by
    have := score_projWord v w
    rw [score_apply, score_apply] at this ⊢
    simp only [projWord, List.count_cons, beq_iff_eq, reduceCtorEq, if_false, Nat.add_zero, this]

omit [Fintype α] in
theorem proj_score (w : List (α ⊕ α)) : proj (score w) = score (projWord w) := by
  ext v
  rw [proj, Finsupp.comapDomain_apply, score_projWord]

omit [Fintype α] [DecidableEq α] in
theorem score_concat {β : Type*} [DecidableEq β] (w : List β) (x y : β) :
    score (w ++ [x]) y = score w y + if x = y then 1 else 0 := by
  rw [score_apply, score_apply, List.count_append, List.count_singleton]
  simp only [beq_iff_eq]

variable (t : α → ℕ) (out : α → α → ℕ) (c b : α → ℕ) (K : ℕ)

/-- The gadget keeps outgoing balance. -/
theorem capOut_balanced (hbal : OutBalanced t out) : OutBalanced (capT t K) (capOut out K) := by
  rintro (v | v) <;> simp only [Fintype.sum_sum_type, capOut, capT, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_const_zero]
  · have := hbal v
    omega
  · omega

/-- The gadget endpoint at an original. -/
theorem endpoint_inl (σ : α ⊕ α → ℕ) (v : α) :
    endpoint (capT t K) (capOut out K) (capStart c b K) σ (.inl v) =
      endpoint t out c (fun u => σ (.inl u)) v +
        K * ((if b v = 0 then 0 else 1) - (σ (.inl v) : ℤ) + σ (.inr v)) := by
  have h1 : ∀ u, (σ (.inl u) : ℤ) * ((capOut out K (.inl u) (.inl v) : ℤ) -
      if (Sum.inl u : α ⊕ α) = .inl v then (capT t K (.inl v) : ℤ) else 0) =
      (σ (.inl u) : ℤ) * ((out u v : ℤ) - if u = v then (t v : ℤ) else 0) -
        if u = v then (σ (.inl v) : ℤ) * K else 0 := by
    intro u
    by_cases h : u = v
    · subst h; simp only [capOut, capT, if_true]; push_cast; ring
    · simp [capOut, h]
  have h2 : ∀ u, (σ (.inr u) : ℤ) * ((capOut out K (.inr u) (.inl v) : ℤ) -
      if (Sum.inr u : α ⊕ α) = .inl v then (capT t K (.inl v) : ℤ) else 0) =
      if u = v then (σ (.inr v) : ℤ) * K else 0 := by
    intro u
    by_cases h : u = v
    · subst h; simp [capOut]
    · simp [capOut, h]
  unfold endpoint comparator
  rw [Fintype.sum_sum_type]
  simp only [h1, h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    capStart]
  split_ifs <;> push_cast <;> ring

/-- The gadget endpoint at a helper. -/
theorem endpoint_inr (σ : α ⊕ α → ℕ) (v : α) :
    endpoint (capT t K) (capOut out K) (capStart c b K) σ (.inr v) =
      ((b v - 1 : ℕ) : ℤ) + (σ (.inl v) : ℤ) * K - (σ (.inr v) : ℤ) * (K + 1) := by
  have h1 : ∀ u, (σ (.inl u) : ℤ) * ((capOut out K (.inl u) (.inr v) : ℤ) -
      if (Sum.inl u : α ⊕ α) = .inr v then (capT t K (.inr v) : ℤ) else 0) =
      if u = v then (σ (.inl v) : ℤ) * K else 0 := by
    intro u
    by_cases h : u = v
    · subst h; simp [capOut]
    · simp [capOut, h]
  have h2 : ∀ u, (σ (.inr u) : ℤ) * ((capOut out K (.inr u) (.inr v) : ℤ) -
      if (Sum.inr u : α ⊕ α) = .inr v then (capT t K (.inr v) : ℤ) else 0) =
      -if u = v then (σ (.inr v) : ℤ) * (K + 1) else 0 := by
    intro u
    by_cases h : u = v
    · subst h; simp [capOut, capT]; ring
    · simp [capOut, h]
  unfold endpoint comparator
  rw [Fintype.sum_sum_type]
  simp only [h1, h2, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    capStart]
  ring

/-- **Outgoing balance bounds the chips.** The signed endpoint has total at most `∑ c`. -/
theorem sum_endpoint_le (hbal : OutBalanced t out) (s : α → ℕ) :
    ∑ v, endpoint t out c s v ≤ ∑ v, (c v : ℤ) := by
  have hc : ∑ v, comparator t out s v ≤ 0 := by
    unfold comparator
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun u _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    have : (∑ v, (out u v : ℤ)) ≤ t u := by exact_mod_cast hbal u
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by linarith)
  unfold endpoint
  rw [Finset.sum_add_distrib]
  linarith

/-- An original after a legal word holds fewer than `K` chips at each vertex. -/
theorem endpoint_lt_of_legal (hbal : OutBalanced t out) (hK : ∑ v, c v < K) {u : List α}
    (hu : (chipLang t out c).legal u) (v : α) : endpoint t out c (score u) v < K := by
  obtain ⟨d, hd⟩ := hu
  have hnn : ∀ x, 0 ≤ endpoint t out c (score u) x := fun x => by
    rw [← config_eq_comparator t out u c d hd x]
    exact Int.natCast_nonneg _
  have h1 := Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ v)
  have h2 := sum_endpoint_le t out c hbal (score u)
  have h3 : (∑ x, (c x : ℤ)) < K := by exact_mod_cast hK
  linarith

/-- **The invariant (`R:185-200`).** The projected word is legal, the cap holds, and each
original is buffered (`r = s`, below the cap or of cap zero) or waits for one refund
(`r + 1 = s`, or its cap is spent). -/
def CapInv (w : List (α ⊕ α)) : Prop :=
  (chipLang t out c).legal (projWord w) ∧ ∀ v, score w (.inl v) ≤ b v ∧
    ((score w (.inr v) = score w (.inl v) ∧ (score w (.inl v) < b v ∨ b v = 0)) ∨
      score w (.inr v) + 1 = score w (.inl v))

theorem endpoint_projWord (w : List (α ⊕ α)) (v : α) :
    endpoint t out c (score (projWord w)) v = endpoint t out c (fun u => score w (.inl u)) v := by
  congr 1
  funext u
  exact score_projWord u w

variable {t out c b K}

/-- **Preservation.** Every legal gadget word satisfies the invariant. -/
theorem capInv_of_legal (hbal : OutBalanced t out) (hK : ∑ v, c v < K)
    (hbK : ∀ v, b v ≤ K + 1) {w : List (α ⊕ α)} (hw : (gadgetLang t out c b K).legal w) :
    CapInv t out c b w := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨(chipLang t out c).root, fun v => ?_⟩
    have h0 : ∀ x : α ⊕ α, score [] x = 0 := fun _ => rfl
    simp only [h0, true_and]
    omega
  | append_singleton w x ih =>
    have hw0 := (gadgetLang t out c b K).hered w [x] hw
    obtain ⟨hpl, hI⟩ := ih hw0
    have hx := (legal_concat_iff _ _ hw0 x).mp hw
    rcases x with v | v
    · rw [endpoint_inl] at hx
      simp only [capT] at hx
      have hCv : endpoint t out c (fun u => score w (.inl u)) v < K := by
        rw [← endpoint_projWord]; exact endpoint_lt_of_legal t out c K hbal hK hpl v
      obtain ⟨hsb, hcase⟩ := hI v
      rcases hcase with ⟨hrs, hsb' | hb0⟩ | hrs
      · have hb : b v ≠ 0 := by omega
        rw [if_neg hb, hrs] at hx
        push_cast at hx
        have htv : (t v : ℤ) ≤ endpoint t out c (score (projWord w)) v := by
          rw [endpoint_projWord]; linarith
        refine ⟨?_, fun u => ?_⟩
        · rw [projWord_append]
          exact (legal_concat_iff t out hpl v).mpr htv
        · simp only [score_concat, Sum.inl.injEq, reduceCtorEq, if_false, Nat.add_zero]
          by_cases huv : v = u
          · subst huv; simp only [if_true]; omega
          · simp only [if_neg huv]; exact hI u
      · rw [if_pos hb0, hrs] at hx
        push_cast at hx
        exfalso
        linarith
      · have hb : b v ≠ 0 := by omega
        rw [if_neg hb, ← hrs] at hx
        push_cast at hx
        exfalso
        linarith
    · rw [endpoint_inr] at hx
      simp only [capT] at hx
      obtain ⟨hsb, hcase⟩ := hI v
      have hbK' : ((b v - 1 : ℕ) : ℤ) ≤ K := by have := hbK v; exact_mod_cast (by omega)
      rcases hcase with ⟨hrs, -⟩ | hrs
      · exfalso
        rw [hrs] at hx
        push_cast at hx
        nlinarith
      · have hb : 1 ≤ b v := by omega
        have hcast : ((b v - 1 : ℕ) : ℤ) = b v - 1 := by push_cast [Nat.cast_sub hb]; ring
        rw [hcast, ← hrs] at hx
        push_cast at hx
        have hlt : score w (.inl v) < b v := by
          have : (score w (.inr v) : ℤ) + 2 ≤ b v := by nlinarith
          omega
        refine ⟨?_, fun u => ?_⟩
        · rw [projWord_append]; simpa [projWord] using hpl
        · simp only [score_concat, Sum.inr.injEq, reduceCtorEq, if_false, Nat.add_zero]
          by_cases huv : v = u
          · subst huv; simp only [if_true]; omega
          · simp only [if_neg huv]; exact hI u

/-- **Terminal case (`R:204`).** A legal gadget word that no letter extends projects to a
capped closure of the original rule. -/
theorem isClosure_of_terminal (hbal : OutBalanced t out) (hK : ∑ v, c v < K)
    {b' : α →₀ ℕ} (hbK : ∀ v, b' v ≤ K + 1) {w : List (α ⊕ α)}
    (hw : (gadgetLang t out c b' K).legal w)
    (hterm : ∀ x, ¬(gadgetLang t out c b' K).legal (w ++ [x])) :
    IsClosure t out c b' (score (projWord w)) := by
  obtain ⟨hpl, hI⟩ := capInv_of_legal hbal hK hbK hw
  refine ⟨Finsupp.le_def.mpr fun v => ?_, ⟨_, hpl, rfl⟩, fun v hv => ?_⟩
  · rw [score_projWord]; exact (hI v).1
  · rw [score_projWord] at hv
    rw [endpoint_projWord]
    rcases (hI v).2 with ⟨hrs, -⟩ | hrs
    · have hn := hterm (.inl v)
      rw [legal_concat_iff _ _ hw, endpoint_inl] at hn
      simp only [capT, if_neg (show b' v ≠ 0 by omega), hrs] at hn
      push_cast at hn
      linarith
    · exfalso
      refine hterm (.inr v) ((legal_concat_iff _ _ hw _).mpr ?_)
      rw [endpoint_inr]
      simp only [capT]
      have hb : 1 ≤ b' v := by omega
      have hcast : ((b' v - 1 : ℕ) : ℤ) = b' v - 1 := by push_cast [Nat.cast_sub hb]; ring
      rw [hcast, ← hrs]
      have : (score w (.inr v) : ℤ) + 2 ≤ b' v := by exact_mod_cast (by omega)
      push_cast
      nlinarith

/-- **A terminal gadget word computes the closure.** -/
theorem close_eq_of_terminal (hbal : OutBalanced t out) (hK : ∑ v, c v < K)
    {b' : α →₀ ℕ} (hbK : ∀ v, b' v ≤ K + 1) {w : List (α ⊕ α)}
    (hw : (gadgetLang t out c b' K).legal w)
    (hterm : ∀ x, ¬(gadgetLang t out c b' K).legal (w ++ [x])) :
    proj (score w) = close t out c b' := by
  rw [proj_score]
  exact (isClosure_iff_eq_close t out c).mp (isClosure_of_terminal hbal hK hbK hw hterm)

/-- Every legal gadget score lies below `capBound b`. -/
theorem score_le_capBound (hbal : OutBalanced t out) (hK : ∑ v, c v < K)
    (hbK : ∀ v, b v ≤ K + 1) {w : List (α ⊕ α)} (hw : (gadgetLang t out c b K).legal w) :
    score w ≤ capBound b := by
  obtain ⟨-, hI⟩ := capInv_of_legal hbal hK hbK hw
  refine Finsupp.le_def.mpr ?_
  rintro (v | v) <;> simp only [capBound_apply, Sum.elim_inl, Sum.elim_inr] <;> have := hI v <;>
    omega

variable (t out c b K)

/-- **The uncapped stabilization score of the gadget:** the greatest attainable score under the
premises of `le_stab`. -/
noncomputable def stab : α ⊕ α →₀ ℕ :=
  close (capT t K) (capOut out K) (capStart c b K) (capBound b)

variable {t out c b K}

/-- `stab` is the greatest attainable gadget score, with no cap. -/
theorem le_stab (hbal : OutBalanced t out) (hK : ∑ v, c v < K) (hbK : ∀ v, b v ≤ K + 1)
    {p : α ⊕ α →₀ ℕ} (hp : Attainable (gadgetLang t out c b K) p) : p ≤ stab t out c b K := by
  obtain ⟨w, hw, rfl⟩ := hp
  exact le_close _ _ _ ⟨w, hw, rfl⟩ (score_le_capBound hbal hK hbK hw)

/-- **The stabilization is the odometer of every maximal run.** -/
theorem score_eq_stab_of_terminal (hbal : OutBalanced t out) (hK : ∑ v, c v < K)
    (hbK : ∀ v, b v ≤ K + 1) {w : List (α ⊕ α)} (hw : (gadgetLang t out c b K).legal w)
    (hterm : ∀ x, ¬(gadgetLang t out c b K).legal (w ++ [x])) :
    score w = stab t out c b K :=
  close_eq_of_maximal_run _ _ _ hw (score_le_capBound hbal hK hbK hw) fun x _ => hterm x

/-- Some maximal gadget run reaches `stab`. -/
theorem exists_terminal (hbal : OutBalanced t out) (hK : ∑ v, c v < K)
    (hbK : ∀ v, b v ≤ K + 1) : ∃ w, (gadgetLang t out c b K).legal w ∧
      (∀ x, ¬(gadgetLang t out c b K).legal (w ++ [x])) ∧ score w = stab t out c b K := by
  obtain ⟨w, hw, hs⟩ := close_attainable (capT t K) (capOut out K) (capStart c b K)
    (b := capBound b)
  refine ⟨w, hw, fun x hx => ?_, hs⟩
  have hle := Finsupp.le_def.mp (le_stab hbal hK hbK ⟨_, hx, rfl⟩) x
  rw [stab, ← hs, score_concat, if_pos rfl] at hle
  omega

/-- **Theorem A1 (cap reduction).** Under outgoing balance, `∑ c < K` and `b ≤ K + 1`, the
original coordinates of the uncapped gadget stabilization are the capped closure. -/
theorem proj_stab_eq_close (hbal : OutBalanced t out) {b : α →₀ ℕ} (hK : ∑ v, c v < K)
    (hbK : ∀ v, b v ≤ K + 1) : proj (stab t out c b K) = close t out c b := by
  obtain ⟨w, hw, hterm, hs⟩ := exists_terminal hbal hK hbK
  rw [← hs]
  exact close_eq_of_terminal hbal hK hbK hw hterm

/-- Theorem A1 with the explicit buffer `gadgetK c b`. -/
theorem proj_stab_gadgetK_eq_close (hbal : OutBalanced t out) (b : α →₀ ℕ) :
    proj (stab t out c b (gadgetK c b)) = close t out c b := by
  refine proj_stab_eq_close hbal (by unfold gadgetK; omega) fun v => ?_
  have := Finset.single_le_sum (f := fun u => b u) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)
  unfold gadgetK
  omega

/-- **Capped least terminal comparator (fact K5 prompt).** If `c + A h` disables
every `v` with `h v < b v`, every legal score below `b` is at most `h`. -/
theorem score_le_of_cappedTerminal {b : α →₀ ℕ} {h : α → ℕ}
    (hh : ∀ v, h v < b v → endpoint t out c h v < t v) {w : List α}
    (hw : (chipLang t out c).legal w) (hwb : score w ≤ b) : ∀ x, score w x ≤ h x :=
  score_le_of_firstExceedance t out hw fun u v hu e => hh v (by
    obtain ⟨r, rfl⟩ := hu
    have h1 : score u v + 1 ≤ score (u ++ [v] ++ r) v := by
      simp [score_apply, List.count_append]
    have h2 := Finsupp.le_def.mp hwb v
    omega)

/-- The closure is below every capped terminal comparator. -/
theorem close_le_of_terminal {b : α →₀ ℕ} {h : α → ℕ}
    (hh : ∀ v, h v < b v → endpoint t out c h v < t v) : ∀ x, close t out c b x ≤ h x := by
  obtain ⟨w, hw, hs⟩ := close_attainable t out c (b := b)
  rw [← hs]
  exact score_le_of_cappedTerminal hh hw (hs ▸ close_le t out c)

/-- The closure is the least capped terminal comparator. -/
theorem isLeast_cappedTerminal (b : α →₀ ℕ) :
    IsLeast {h : α → ℕ | ∀ v, h v < b v → endpoint t out c h v < t v} ⇑(close t out c b) :=
  ⟨fun v hv => (close_isClosure t out c).2.2 v hv, fun _ hh => close_le_of_terminal hh⟩

omit [Fintype α] [DecidableEq α] in
theorem length_eq_sum_score {β : Type*} [Fintype β] [DecidableEq β] (w : List β) :
    w.length = ∑ x, score w x := by
  induction w using List.reverseRecOn with
  | nil => simp [score_apply]
  | append_singleton w x ih =>
    simp only [score_concat, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, List.length_append, List.length_singleton, ih]

/-- **Termination.** Every legal gadget word has at most `2 ∑ b` letters. -/
theorem length_le_of_legal (hbal : OutBalanced t out) (hK : ∑ v, c v < K)
    (hbK : ∀ v, b v ≤ K + 1) {w : List (α ⊕ α)} (hw : (gadgetLang t out c b K).legal w) :
    w.length ≤ 2 * ∑ v, b v := by
  have h := Finsupp.le_def.mp (score_le_capBound hbal hK hbK hw)
  rw [length_eq_sum_score, Fintype.sum_sum_type]
  have h1 : ∑ v, score w (.inl v) ≤ ∑ v, b v := Finset.sum_le_sum fun v _ => h (.inl v)
  have h2 : ∑ v, score w (.inr v) ≤ ∑ v, b v := Finset.sum_le_sum fun v _ => h (.inr v)
  omega

end Gadget

/-! ## Pins -/

section Pins

theorem legal_of_isSome {α : Type*} [DecidableEq α] {t : α → ℕ} {out : α → α → ℕ}
    {c : α → ℕ} {w : List α} (h : (runFrom (chipStep t out) c w).isSome = true) :
    (chipLang t out c).legal w :=
  Option.isSome_iff_exists.mp h

theorem not_legal_of_isNone {α : Type*} [DecidableEq α] {t : α → ℕ} {out : α → α → ℕ}
    {c : α → ℕ} {w : List α} (h : (runFrom (chipStep t out) c w).isNone = true) :
    ¬(chipLang t out c).legal w := by
  rintro ⟨d, hd⟩
  rw [hd] at h
  cases h

/-- The gadget word of the path pin: `b`, `a`, helper of `b`, `b`, helper of `b`. -/
def pathWord : List (Fin 2 ⊕ Fin 2) := [.inl 1, .inl 0, .inr 1, .inl 1, .inr 1]

/-- **The path of `path_close_pin` through the gadget.** Thresholds `(1, 2)`, chips `(0, 4)`,
cap `(1, 3)`, `K = 9 = gadgetK`. A maximal gadget run projects to `(1, 2)`, the closure. -/
theorem path_gadget_pin :
    gadgetK (pathStart 4) (vec 1 3) = 9 ∧
      (gadgetLang pathT pathOut (pathStart 4) (vec 1 3) 9).legal pathWord ∧
      (∀ x, ¬(gadgetLang pathT pathOut (pathStart 4) (vec 1 3) 9).legal (pathWord ++ [x])) ∧
      proj (stab pathT pathOut (pathStart 4) (vec 1 3) 9) = vec 1 2 ∧
      close pathT pathOut (pathStart 4) (vec 1 3) = vec 1 2 := by
  have hbal : OutBalanced pathT pathOut := by unfold OutBalanced; decide +kernel
  have hK : ∑ v, pathStart 4 v < 9 := by decide +kernel
  have hbK : ∀ v, vec 1 3 v ≤ 9 + 1 := by decide +kernel
  have hw : (gadgetLang pathT pathOut (pathStart 4) (vec 1 3) 9).legal pathWord :=
    legal_of_isSome (by decide +kernel)
  have ht : ∀ x, ¬(gadgetLang pathT pathOut (pathStart 4) (vec 1 3) 9).legal (pathWord ++ [x]) :=
    fun x => not_legal_of_isNone (by revert x; decide +kernel)
  have hp : proj (score pathWord) = vec 1 2 := by
    rw [proj_score]; ext x; fin_cases x <;> rfl
  refine ⟨by decide +kernel, hw, ht, ?_, ?_⟩
  · rw [← score_eq_stab_of_terminal hbal hK hbK hw ht, hp]
  · rw [← close_eq_of_terminal hbal hK hbK hw ht, hp]

/-- The gadget word of the zero-cap pin. -/
def zeroWord : List (Fin 2 ⊕ Fin 2) := [.inl 1, .inr 1, .inl 1, .inr 1]

/-- **A zero cap needs no deletion.** Cap `(0, 3)` on the path: `a` gets no buffer and an empty
helper, and never fires; the closure is `(0, 2)`. -/
theorem zero_cap_pin :
    (gadgetLang pathT pathOut (pathStart 4) (vec 0 3) 8).legal zeroWord ∧
      (∀ x, ¬(gadgetLang pathT pathOut (pathStart 4) (vec 0 3) 8).legal (zeroWord ++ [x])) ∧
      close pathT pathOut (pathStart 4) (vec 0 3) = vec 0 2 := by
  have hw : (gadgetLang pathT pathOut (pathStart 4) (vec 0 3) 8).legal zeroWord :=
    legal_of_isSome (by decide +kernel)
  have ht : ∀ x, ¬(gadgetLang pathT pathOut (pathStart 4) (vec 0 3) 8).legal (zeroWord ++ [x]) :=
    fun x => not_legal_of_isNone (by revert x; decide +kernel)
  refine ⟨hw, ht, ?_⟩
  rw [← close_eq_of_terminal (by unfold OutBalanced; decide +kernel) (by decide +kernel)
    (by decide +kernel) hw ht, proj_score]
  ext x
  fin_cases x <;> rfl

/-- Directed thresholds: `2` at `a`, `1` at `b`. -/
def dirT : Fin 2 → ℕ := ![2, 1]

/-- Two edges `a → b`; `b` fires to the sink only. -/
def dirOut : Fin 2 → Fin 2 → ℕ := ![![0, 2], ![0, 0]]

/-- The start: four chips at `a`. -/
def dirStart : Fin 2 → ℕ := ![4, 0]

/-- The gadget word of the directed pin. -/
def dirWord : List (Fin 2 ⊕ Fin 2) := [.inl 0, .inl 1, .inr 1, .inl 1, .inr 1]

/-- **A directed rule.** `dirOut` is outgoing-balanced and not symmetric. Under the cap
`(1, 5)` the gadget gives the closure `(1, 2)`. -/
theorem directed_pin :
    OutBalanced dirT dirOut ∧ dirOut 0 1 ≠ dirOut 1 0 ∧
      (gadgetLang dirT dirOut dirStart (vec 1 5) 11).legal dirWord ∧
      (∀ x, ¬(gadgetLang dirT dirOut dirStart (vec 1 5) 11).legal (dirWord ++ [x])) ∧
      close dirT dirOut dirStart (vec 1 5) = vec 1 2 := by
  have hbal : OutBalanced dirT dirOut := by unfold OutBalanced; decide +kernel
  have hw : (gadgetLang dirT dirOut dirStart (vec 1 5) 11).legal dirWord :=
    legal_of_isSome (by decide +kernel)
  have ht : ∀ x, ¬(gadgetLang dirT dirOut dirStart (vec 1 5) 11).legal (dirWord ++ [x]) :=
    fun x => not_legal_of_isNone (by revert x; decide +kernel)
  refine ⟨hbal, by decide, hw, ht, ?_⟩
  rw [← close_eq_of_terminal hbal (by decide +kernel) (by decide +kernel) hw ht, proj_score]
  ext x
  fin_cases x <;> rfl

/-- Thresholds of the pin without outgoing balance: `1` at `a`, `3` at `b`. -/
def nobalT : Fin 2 → ℕ := ![1, 3]

/-- Three edges `a → b`, one edge `b → a`: incoming-balanced, not outgoing-balanced at `a`. -/
def nobalOut : Fin 2 → Fin 2 → ℕ := ![![0, 3], ![1, 0]]

/-- The start: two chips at `a`. -/
def nobalStart : Fin 2 → ℕ := ![2, 0]

/-- A maximal gadget word of the pin without outgoing balance. -/
def nobalWord : List (Fin 2 ⊕ Fin 2) :=
  [.inl 0, .inl 1, .inr 0, .inl 0, .inr 0, .inl 0, .inl 1, .inr 1]

/-- **The gadget fails without outgoing balance (`R:222`).** The rule is incoming-balanced,
`∑ c = 2 < K = 3` and `b = (3, 1) ≤ K`: a terminal gadget word projects to `(3, 2)` while the
closure is `(3, 1)`. An unbuffered `b` collects more than `K` chips and fires past its cap. -/
theorem nobal_pin :
    ¬OutBalanced nobalT nobalOut ∧ (∀ v, ∑ u, nobalOut u v = nobalT v) ∧
      ∑ v, nobalStart v < 3 ∧ (∀ v, vec 3 1 v ≤ 3) ∧
      (gadgetLang nobalT nobalOut nobalStart (vec 3 1) 3).legal nobalWord ∧
      (∀ x, ¬(gadgetLang nobalT nobalOut nobalStart (vec 3 1) 3).legal (nobalWord ++ [x])) ∧
      proj (score nobalWord) = vec 3 2 ∧ close nobalT nobalOut nobalStart (vec 3 1) = vec 3 1 := by
  have hcl : close nobalT nobalOut nobalStart (vec 3 1) = vec 3 1 :=
    ((isClosure_iff_eq_close _ _ _).mp ⟨le_rfl,
      ⟨[0, 0, 1, 0], legal_of_isSome (by decide +kernel), by ext x; fin_cases x <;> rfl⟩,
      fun v hv => absurd hv (lt_irrefl _)⟩).symm
  refine ⟨by unfold OutBalanced; decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    legal_of_isSome (by decide +kernel),
    fun x => not_legal_of_isNone (by revert x; decide +kernel), ?_, hcl⟩
  rw [proj_score]
  ext x
  fin_cases x <;> rfl

/-- The gadget word of the K11 pin. -/
def parWord : List (Fin 2 ⊕ Fin 2) := [.inl 0, .inr 0, .inl 1, .inl 0]

/-- **The K11 pair under the cap `(2, 1)`.** Four parallel edges, `K = 12`: the closure is
`(2, 1)`. -/
theorem par_gadget_pin :
    (gadgetLang (parT 4) (parOut 4) (parStart 4) (vec 2 1) 12).legal parWord ∧
      (∀ x, ¬(gadgetLang (parT 4) (parOut 4) (parStart 4) (vec 2 1) 12).legal (parWord ++ [x])) ∧
      close (parT 4) (parOut 4) (parStart 4) (vec 2 1) = vec 2 1 := by
  have hw : (gadgetLang (parT 4) (parOut 4) (parStart 4) (vec 2 1) 12).legal parWord :=
    legal_of_isSome (by decide +kernel)
  have ht : ∀ x, ¬(gadgetLang (parT 4) (parOut 4) (parStart 4) (vec 2 1) 12).legal
      (parWord ++ [x]) := fun x => not_legal_of_isNone (by revert x; decide +kernel)
  refine ⟨hw, ht, ?_⟩
  rw [← close_eq_of_terminal (by unfold OutBalanced; decide +kernel) (by decide +kernel)
    (by decide +kernel) hw ht, proj_score]
  ext x
  fin_cases x <;> rfl

/-- A cap on `Fin 1`. -/
noncomputable def cap1 (x : ℕ) : Fin 1 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![x]

/-- One vertex, threshold `1`, no edges: every firing goes to the sink. -/
def oneT : Fin 1 → ℕ := ![1]

/-- No edges between active vertices. -/
def oneOut : Fin 1 → Fin 1 → ℕ := ![![0]]

/-- **The K16 instance (`R:512`).** Three chips, cap `1`, `K = 5`: the gadget word `[inl 0]` is
terminal, while the uncapped word `[0, 0, 0]` is legal. The cap gadget is not the
sinkification of K16. -/
theorem sinkification_pin :
    (gadgetLang oneT oneOut ![3] (cap1 1) 5).legal [.inl 0] ∧
      (∀ x, ¬(gadgetLang oneT oneOut ![3] (cap1 1) 5).legal ([.inl 0] ++ [x])) ∧
      (chipLang oneT oneOut ![3]).legal [0, 0, 0] :=
  ⟨legal_of_isSome (by decide +kernel), fun x => not_legal_of_isNone (by revert x; decide +kernel),
    legal_of_isSome (by decide +kernel)⟩

/-- **A small buffer fails.** Two chips, cap `0`, `K = 1 ≤ ∑ c`: the terminal gadget word
`[inl 0]` fires the zero-cap vertex. The closure is `0`. -/
theorem small_buffer_pin :
    (gadgetLang oneT oneOut ![2] (cap1 0) 1).legal [.inl 0] ∧
      (∀ x, ¬(gadgetLang oneT oneOut ![2] (cap1 0) 1).legal ([.inl 0] ++ [x])) ∧
      proj (score [(.inl 0 : Fin 1 ⊕ Fin 1)]) ≠ close oneT oneOut ![2] (cap1 0) := by
  refine ⟨legal_of_isSome (by decide +kernel),
    fun x => not_legal_of_isNone (by revert x; decide +kernel), fun h => ?_⟩
  have h0 := (isClosure_iff_eq_close oneT oneOut ![2] (b := cap1 0)).mp
    ⟨Finsupp.le_def.mpr fun _ => Nat.zero_le _, attainable_zero _ _ _,
      fun v hv => absurd hv (by fin_cases v; decide)⟩
  have := DFunLike.congr_fun (h.trans h0.symm) 0
  rw [proj_score] at this
  exact absurd this (by decide +kernel)

/-- **A large cap fails, so `b ≤ K + 1` is sharp.** No chips, cap `3 = K + 2`: the helper starts
at its threshold and refunds a buffer it never received. The terminal gadget word
`[inr 0, inl 0]` fires the original once; the closure is `0`. -/
theorem large_cap_pin :
    (gadgetLang oneT oneOut ![0] (cap1 3) 1).legal [.inr 0, .inl 0] ∧
      (∀ x, ¬(gadgetLang oneT oneOut ![0] (cap1 3) 1).legal ([.inr 0, .inl 0] ++ [x])) ∧
      proj (score [(.inr 0 : Fin 1 ⊕ Fin 1), .inl 0]) ≠ close oneT oneOut ![0] (cap1 3) := by
  refine ⟨legal_of_isSome (by decide +kernel),
    fun x => not_legal_of_isNone (by revert x; decide +kernel), fun h => ?_⟩
  have h0 := (isClosure_iff_eq_close oneT oneOut ![0] (b := cap1 3)).mp
    ⟨Finsupp.le_def.mpr fun _ => Nat.zero_le _, attainable_zero _ _ _,
      fun v _ => by fin_cases v; decide⟩
  have := DFunLike.congr_fun (h.trans h0.symm) 0
  rw [proj_score] at this
  exact absurd this (by decide +kernel)

end Pins

end Minerva.Order.ChipCappedClosureGadget

/-! ## Axiom footprints -/

/-- info: 'Minerva.Order.ChipCappedClosureGadget.OutBalanced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.OutBalanced

/-- info: 'Minerva.Order.ChipCappedClosureGadget.capT' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.capT

/-- info: 'Minerva.Order.ChipCappedClosureGadget.capOut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.capOut

/-- info: 'Minerva.Order.ChipCappedClosureGadget.capStart' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.capStart

/-- info: 'Minerva.Order.ChipCappedClosureGadget.gadgetK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.gadgetK

/-- info: 'Minerva.Order.ChipCappedClosureGadget.projWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.projWord

/-- info: 'Minerva.Order.ChipCappedClosureGadget.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.proj

/-- info: 'Minerva.Order.ChipCappedClosureGadget.gadgetLang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.gadgetLang

/-- info: 'Minerva.Order.ChipCappedClosureGadget.capBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.capBound

/-- info: 'Minerva.Order.ChipCappedClosureGadget.capBound_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.capBound_apply

/-- info: 'Minerva.Order.ChipCappedClosureGadget.projWord_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.projWord_append

/-- info: 'Minerva.Order.ChipCappedClosureGadget.score_projWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.score_projWord

/-- info: 'Minerva.Order.ChipCappedClosureGadget.proj_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.proj_score

/-- info: 'Minerva.Order.ChipCappedClosureGadget.score_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.score_concat

/-- info: 'Minerva.Order.ChipCappedClosureGadget.capOut_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.capOut_balanced

/-- info: 'Minerva.Order.ChipCappedClosureGadget.endpoint_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.endpoint_inl

/-- info: 'Minerva.Order.ChipCappedClosureGadget.endpoint_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.endpoint_inr

/-- info: 'Minerva.Order.ChipCappedClosureGadget.sum_endpoint_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.sum_endpoint_le

/-- info: 'Minerva.Order.ChipCappedClosureGadget.endpoint_lt_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.endpoint_lt_of_legal

/-- info: 'Minerva.Order.ChipCappedClosureGadget.CapInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.CapInv

/-- info: 'Minerva.Order.ChipCappedClosureGadget.endpoint_projWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.endpoint_projWord

/-- info: 'Minerva.Order.ChipCappedClosureGadget.capInv_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.capInv_of_legal

/-- info: 'Minerva.Order.ChipCappedClosureGadget.isClosure_of_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.isClosure_of_terminal

/-- info: 'Minerva.Order.ChipCappedClosureGadget.close_eq_of_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.close_eq_of_terminal

/-- info: 'Minerva.Order.ChipCappedClosureGadget.score_le_capBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.score_le_capBound

/-- info: 'Minerva.Order.ChipCappedClosureGadget.stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.stab

/-- info: 'Minerva.Order.ChipCappedClosureGadget.le_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.le_stab

/-- info: 'Minerva.Order.ChipCappedClosureGadget.score_eq_stab_of_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.score_eq_stab_of_terminal

/-- info: 'Minerva.Order.ChipCappedClosureGadget.exists_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.exists_terminal

/-- info: 'Minerva.Order.ChipCappedClosureGadget.proj_stab_eq_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.proj_stab_eq_close

/-- info: 'Minerva.Order.ChipCappedClosureGadget.proj_stab_gadgetK_eq_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.proj_stab_gadgetK_eq_close

/-- info: 'Minerva.Order.ChipCappedClosureGadget.score_le_of_cappedTerminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.score_le_of_cappedTerminal

/-- info: 'Minerva.Order.ChipCappedClosureGadget.close_le_of_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.close_le_of_terminal

/-- info: 'Minerva.Order.ChipCappedClosureGadget.isLeast_cappedTerminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.isLeast_cappedTerminal

/-- info: 'Minerva.Order.ChipCappedClosureGadget.length_eq_sum_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.length_eq_sum_score

/-- info: 'Minerva.Order.ChipCappedClosureGadget.length_le_of_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.length_le_of_legal

/-- info: 'Minerva.Order.ChipCappedClosureGadget.legal_of_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.legal_of_isSome

/-- info: 'Minerva.Order.ChipCappedClosureGadget.not_legal_of_isNone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.not_legal_of_isNone

/-- info: 'Minerva.Order.ChipCappedClosureGadget.pathWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.pathWord

/-- info: 'Minerva.Order.ChipCappedClosureGadget.path_gadget_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.path_gadget_pin

/-- info: 'Minerva.Order.ChipCappedClosureGadget.zeroWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.zeroWord

/-- info: 'Minerva.Order.ChipCappedClosureGadget.zero_cap_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.zero_cap_pin

/-- info: 'Minerva.Order.ChipCappedClosureGadget.dirT' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.dirT

/-- info: 'Minerva.Order.ChipCappedClosureGadget.dirOut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.dirOut

/-- info: 'Minerva.Order.ChipCappedClosureGadget.dirStart' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.dirStart

/-- info: 'Minerva.Order.ChipCappedClosureGadget.dirWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.dirWord

/-- info: 'Minerva.Order.ChipCappedClosureGadget.directed_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.directed_pin

/-- info: 'Minerva.Order.ChipCappedClosureGadget.nobalT' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.nobalT

/-- info: 'Minerva.Order.ChipCappedClosureGadget.nobalOut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.nobalOut

/-- info: 'Minerva.Order.ChipCappedClosureGadget.nobalStart' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.nobalStart

/-- info: 'Minerva.Order.ChipCappedClosureGadget.nobalWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.nobalWord

/-- info: 'Minerva.Order.ChipCappedClosureGadget.nobal_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.nobal_pin

/-- info: 'Minerva.Order.ChipCappedClosureGadget.parWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.parWord

/-- info: 'Minerva.Order.ChipCappedClosureGadget.par_gadget_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.par_gadget_pin

/-- info: 'Minerva.Order.ChipCappedClosureGadget.cap1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.cap1

/-- info: 'Minerva.Order.ChipCappedClosureGadget.oneT' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.oneT

/-- info: 'Minerva.Order.ChipCappedClosureGadget.oneOut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.oneOut

/-- info: 'Minerva.Order.ChipCappedClosureGadget.sinkification_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.sinkification_pin

/-- info: 'Minerva.Order.ChipCappedClosureGadget.small_buffer_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.small_buffer_pin

/-- info: 'Minerva.Order.ChipCappedClosureGadget.large_cap_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosureGadget.large_cap_pin
