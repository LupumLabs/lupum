import Minerva.Experiments.FutureEvidence.VectorClip
import Minerva.Experiments.FutureEvidence.VectorIdealList

/-!
# The transfer loop and literal-list lower bounds

 Theorem L (report lines 116-120, 329); separator basis (report lines
454-498) and D-II (report lines 1128-1153); audit G8. The model is the source of
`VectorBoxInvariant` with two counters.

`loop t` has one control, seed `t` and one loop that consumes `(1,0)` and produces
`(0,1)`. From `x` the loop reaches exactly the markings `y` with `y 0 ≤ x 0` and the same
coordinate sum (`reach_iff`), so `x` wins exactly when `t 0 ≤ x 0` and
`t 0 + t 1 ≤ x 0 + x 1` (`transfer_win`). The proofs use `Step`, not `Deriv`: `Deriv`
joins `(1,0)` and `(0,1)` to `(1,1)`.

Theorem L is the seed `(k,k)`. `x` wins exactly when `k ≤ x 0` and `2k ≤ x 0 + x 1`
(`win_L`). For `1 ≤ k` the query `(2k-1, 0)` loses (`lose_L`). The set
`x 0 + x 1 ≤ 2k-1` avoids the seed and is forward closed, so `lose_of_forward_closed`
gives the loss a second way (`separator_L`). The minimal winners are exactly the `k+1`
points `(k+i, k-i)` (`minWin_L`). Every upward-generator list exact for `Win` holds each
of them, so it has at least `k+1` points (`generators_L`); this bound holds for every `k`.
For `1 ≤ k` the losing ideals `(k-1, ω)` and `(2k-1-j, j)` for `j < k` are exact for `Lose`
(`lose_L_ideals`), and every ideal list exact for `Lose` has at least `k+1` members
(`ideals_L`); at `k = 0` every marking wins and the empty list is exact. The bounds are
structural, not finite checks.

With seed `(0,K)` the minimal winners are exactly the `K+1` points `(i, K-i)`
(`minWin_sep`). From `(s,0)` the reachable markings are exactly the `s+1` points
`(s-j, j)` (`reach_DII`). They are pairwise incomparable (`antichain_DII`), their
downward closure is `x 0 + x 1 ≤ s` (`down_DII`), and every ideal list with this union,
ω endpoints included, has at least `s+1` members (`ideals_DII`). No complexity claim is
made.
-/

namespace Minerva.Experiments.FutureEvidence.VectorClipLiteral

open VectorBoxInvariant VectorWidthBound VectorClip VectorIdealList

/-! ## Two counters -/

theorem vec2_zero (a b : Nat) : vec2 a b 0 = a := rfl
theorem vec2_one (a b : Nat) : vec2 a b 1 = b := rfl

/-- Two markings with two counters are equal when both coordinates are equal. -/
theorem ext_two {x y : Vec 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext k
  obtain ⟨_ | _ | k, hk⟩ := k
  · exact h0
  · exact h1
  · omega

/-- The order on two counters, coordinate by coordinate. -/
theorem le_two {x y : Vec 2} : x ≤ y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 := by
  refine ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ k => ?_⟩
  obtain ⟨_ | _ | k, hk⟩ := k
  · exact h0
  · exact h1
  · omega

/-- Membership in an ideal with two coordinates. -/
theorem memI_ep2 {a b : Option Nat} {x : Vec 2} :
    memI (ep2 a b) x ↔ okI a (x 0) ∧ okI b (x 1) := by
  refine ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ k => ?_⟩
  obtain ⟨_ | _ | k, hk⟩ := k
  · exact h0
  · exact h1
  · omega

/-! ## Counting -/

private theorem count_le {α β : Type} (R : α → β → Prop) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.Nodup → (∀ a ∈ l₁, ∃ b ∈ l₂, R a b) →
      (∀ a ∈ l₁, ∀ a' ∈ l₁, ∀ b ∈ l₂, R a b → R a' b → a = a') → l₁.length ≤ l₂.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: t, l₂, nd, cover, excl => by
    classical
    obtain ⟨b, hb, rab⟩ := cover a List.mem_cons_self
    have nd' := List.nodup_cons.1 nd
    have ih := count_le R t (l₂.erase b) nd'.2 (fun a' m => by
      obtain ⟨b', hb', r'⟩ := cover a' (List.mem_cons_of_mem _ m)
      refine ⟨b', (List.mem_erase_of_ne fun eq => ?_).2 hb', r'⟩
      subst eq
      exact nd'.1 (excl a' (List.mem_cons_of_mem _ m) a List.mem_cons_self b' hb' r' rab ▸ m))
      (fun a' m a'' m' b' hb' => excl a' (List.mem_cons_of_mem _ m) a''
        (List.mem_cons_of_mem _ m') b' (List.mem_of_mem_erase hb'))
    rw [List.length_erase_of_mem hb] at ih
    have := List.length_pos_of_mem hb
    simp only [List.length_cons]
    omega

/-- An ideal list with union `D` has at least `n` members when `n` points of `D` have
pairwise joins outside `D`. -/
theorem ideal_count {d : Nat} {D : Set (Vec d)} {L : List (Endpoint d)}
    (hL : ∀ x, x ∈ D ↔ ∃ u ∈ L, memI u x) (n : Nat) (w : Nat → Vec d)
    (mem : ∀ i < n, w i ∈ D) (sep : ∀ i < n, ∀ i' < n, i ≠ i' → vjoin (w i) (w i') ∉ D) :
    n ≤ L.length := by
  have h := count_le (fun i u => memI u (w i)) (List.range n) L List.nodup_range
    (fun i m => (hL (w i)).1 (mem i (List.mem_range.1 m)))
    (fun i m i' m' u hu ru ru' => by
      by_contra ne
      exact sep i (List.mem_range.1 m) i' (List.mem_range.1 m') ne
        ((hL _).2 ⟨u, hu, memI_vjoin ru ru'⟩))
  simpa using h

/-! ## Minimal winners from an exact antichain list -/

/-- If a list is exact for `Win` and an antichain, its points are exactly the minimal
winners. -/
theorem minWin_iff_of_basis {d : Nat} {S : Source d} {v : Fin S.n} {B : List (Vec d)}
    (hw : ∀ x, Win S v x ↔ ∃ c ∈ B, c ≤ x) (hb : ∀ c ∈ B, ∀ c' ∈ B, c ≤ c' → c = c')
    (p : Vec d) : MinWin S v p ↔ p ∈ B := by
  constructor
  · rintro ⟨w, min⟩
    obtain ⟨c, hc, le⟩ := (hw p).1 w
    exact min c ((hw c).2 ⟨c, hc, le_rfl⟩) le ▸ hc
  · intro hp
    refine ⟨(hw p).2 ⟨p, hp, le_rfl⟩, fun y wy le => ?_⟩
    obtain ⟨c, hc, le'⟩ := (hw y).1 wy
    exact le_antisymm le (hb c hc p hp (le_trans le' le) ▸ le')

/-! ## The transfer loop -/

/-- One control, seed `t`, one loop that consumes `(1,0)` and produces `(0,1)`. -/
abbrev loop (t : Vec 2) : Source 2 := ⟨1, [⟨0, 0, vec2 1 0, vec2 0 1⟩], fun _ => [t]⟩

private theorem loop_inv {t x : Vec 2} {c : Fin 1 × Vec 2}
    (h : Relation.ReflTransGen (Step (loop t)) (0, x) c) :
    c.2 0 ≤ x 0 ∧ c.2 0 + c.2 1 = x 0 + x 1 := by
  induction h with
  | refl => exact ⟨le_rfl, rfl⟩
  | tail _ step ih =>
    obtain ⟨e, mem, _, guard, rfl⟩ := step
    rw [List.mem_singleton] at mem
    subst mem
    have g := guard 0
    simp only [Pi.add_apply, Pi.sub_apply, vec2_zero, vec2_one] at g ⊢
    omega

private theorem loop_path (t x : Vec 2) :
    ∀ k ≤ x 0, Relation.ReflTransGen (Step (loop t)) (0, x) (0, vec2 (x 0 - k) (x 1 + k))
  | 0, _ => by
    rw [show vec2 (x 0 - 0) (x 1 + 0) = x from ext_two rfl rfl]
  | k + 1, hk => (loop_path t x k (by omega)).tail
      ⟨_, List.mem_singleton_self _, rfl, le_two.2 ⟨by simp only [vec2_zero]; omega,
        by simp only [vec2_one]; omega⟩,
        Prod.ext rfl (ext_two (by simp only [Pi.add_apply, Pi.sub_apply, vec2_zero]; omega)
          (by simp only [Pi.add_apply, Pi.sub_apply, vec2_one]; omega))⟩

/-- The loop reaches exactly the markings with a smaller first coordinate and the same
coordinate sum. -/
theorem reach_iff (t x y : Vec 2) :
    Relation.ReflTransGen (Step (loop t)) (0, x) (0, y) ↔
      y 0 ≤ x 0 ∧ y 0 + y 1 = x 0 + x 1 := by
  refine ⟨loop_inv, fun ⟨h0, h1⟩ => ?_⟩
  have := loop_path t x (x 0 - y 0) (by omega)
  rwa [show vec2 (x 0 - (x 0 - y 0)) (x 1 + (x 0 - y 0)) = y from
    ext_two (by simp only [vec2_zero]; omega) (by simp only [vec2_one]; omega)] at this

/-- The transfer-loop law: `x` wins exactly when `t 0 ≤ x 0` and
`t 0 + t 1 ≤ x 0 + x 1`. -/
theorem transfer_win (t x : Vec 2) :
    Win (loop t) 0 x ↔ t 0 ≤ x 0 ∧ t 0 + t 1 ≤ x 0 + x 1 := by
  constructor
  · rintro ⟨⟨c, y⟩, path, s, mem, le⟩
    have hc : c = 0 := Fin.fin_one_eq_zero c
    subst hc
    rw [List.mem_singleton] at mem
    subst mem
    obtain ⟨h0, h1⟩ := (reach_iff s x y).1 path
    have := le_two.1 (show s ≤ y from le)
    omega
  · intro ⟨h0, h1⟩
    let y := vec2 (min (x 0) (x 0 + x 1 - t 1)) (x 0 + x 1 - min (x 0) (x 0 + x 1 - t 1))
    refine ⟨(0, y), (reach_iff t x y).2 ⟨?_, ?_⟩, t, List.mem_singleton_self _, le_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [y, vec2_zero, vec2_one] <;> omega

/-! ## Theorem L -/

theorem win_L (k : Nat) (x : Vec 2) :
    Win (loop (vec2 k k)) 0 x ↔ k ≤ x 0 ∧ 2 * k ≤ x 0 + x 1 := by
  rw [transfer_win]
  simp only [vec2_zero, vec2_one]
  omega

theorem lose_L {k : Nat} (hk : 1 ≤ k) : ¬ Win (loop (vec2 k k)) 0 (vec2 (2 * k - 1) 0) := by
  rw [win_L]
  simp only [vec2_zero, vec2_one]
  omega

/-- The one-inequality separator: `x 0 + x 1 ≤ 2k-1` avoids the seed and is forward
closed, so the query `(2k-1, 0)` loses by `lose_of_forward_closed`. -/
theorem separator_L {k : Nat} (hk : 1 ≤ k) :
    {x : Vec 2 | x 0 + x 1 ≤ 2 * k - 1} ⊆ Lose (loop (vec2 k k)) 0 ∧
      ¬ Win (loop (vec2 k k)) 0 (vec2 (2 * k - 1) 0) := by
  have sub := lose_of_forward_closed (S := loop (vec2 k k))
    (F := fun _ => {x : Vec 2 | x 0 + x 1 ≤ 2 * k - 1})
    (fun v s mem x hx le => by
      rw [List.mem_singleton] at mem
      subst mem
      have := le_two.1 le
      simp only [vec2_zero, vec2_one, Set.mem_setOf_eq] at this hx
      omega)
    (fun e mem x hx guard => by
      rw [List.mem_singleton] at mem
      subst mem
      have g := guard 0
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.sub_apply, vec2_zero, vec2_one] at g hx ⊢
      omega) 0
  exact ⟨sub, sub (by simp only [Set.mem_setOf_eq, vec2_zero, vec2_one]; omega)⟩

/-- The `k+1` points `(k+i, k-i)`. -/
def basisL (k : Nat) : List (Vec 2) := (List.range (k + 1)).map fun i => vec2 (k + i) (k - i)

private theorem mem_basisL {k : Nat} {p : Vec 2} :
    p ∈ basisL k ↔ ∃ i, i < k + 1 ∧ vec2 (k + i) (k - i) = p := by
  simp only [basisL, List.mem_map, List.mem_range]

theorem win_L_basis (k : Nat) (x : Vec 2) :
    Win (loop (vec2 k k)) 0 x ↔ ∃ c ∈ basisL k, c ≤ x := by
  rw [win_L]
  constructor
  · intro ⟨h0, h1⟩
    refine ⟨_, mem_basisL.2 ⟨min (x 0 - k) k, by omega, rfl⟩, le_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [vec2_zero, vec2_one] <;> omega
  · rintro ⟨c, hc, le⟩
    obtain ⟨i, hi, rfl⟩ := mem_basisL.1 hc
    have := le_two.1 le
    simp only [vec2_zero, vec2_one] at this
    omega

private theorem antichain_L {k : Nat} :
    ∀ c ∈ basisL k, ∀ c' ∈ basisL k, c ≤ c' → c = c' := by
  intro c hc c' hc' le
  obtain ⟨i, hi, rfl⟩ := mem_basisL.1 hc
  obtain ⟨j, hj, rfl⟩ := mem_basisL.1 hc'
  have := le_two.1 le
  simp only [vec2_zero, vec2_one] at this
  have : i = j := by omega
  subst this
  rfl

/-- The minimal winners of Theorem L are exactly the `k+1` points `(k+i, k-i)`. -/
theorem minWin_L (k : Nat) (p : Vec 2) : MinWin (loop (vec2 k k)) 0 p ↔ p ∈ basisL k :=
  minWin_iff_of_basis (win_L_basis k) antichain_L p

/-- Every upward-generator list exact for `Win` has at least `k+1` points. -/
theorem generators_L {k : Nat} {C : List (Vec 2)}
    (hC : ∀ x, Win (loop (vec2 k k)) 0 x ↔ ∃ c ∈ C, c ≤ x) : k + 1 ≤ C.length := by
  have sub : ∀ p ∈ basisL k, p ∈ C := by
    intro p hp
    obtain ⟨c, hc, le⟩ := (hC p).1 ((win_L_basis k p).2 ⟨p, hp, le_rfl⟩)
    obtain ⟨c', hc', le'⟩ := (win_L_basis k c).1 ((hC c).2 ⟨c, hc, le_rfl⟩)
    have eq := antichain_L c' hc' p hp (le_trans le' le)
    subst eq
    exact le_antisymm le le' ▸ hc
  have h := count_le (fun i c => c = vec2 (k + i) (k - i)) (List.range (k + 1)) C
    List.nodup_range (fun i m => ⟨_, sub _ (mem_basisL.2 ⟨i, List.mem_range.1 m, rfl⟩), rfl⟩)
    (fun i m i' m' c _ h h' => by
      have := congrFun (h.symm.trans h') 0
      simp only [vec2_zero] at this
      omega)
  simpa using h

/-- The losing ideals `(k-1, ω)` and `(2k-1-j, j)` for `j < k`. -/
def loseL (k : Nat) : List (Endpoint 2) :=
  ep2 (some (k - 1)) none :: (List.range k).map fun j => ep2 (some (2 * k - 1 - j)) (some j)

theorem lose_L_ideals {k : Nat} (hk : 1 ≤ k) (x : Vec 2) :
    ¬ Win (loop (vec2 k k)) 0 x ↔ ∃ u ∈ loseL k, memI u x := by
  rw [win_L]
  simp only [loseL, List.mem_cons, List.mem_map, List.mem_range, exists_eq_or_imp,
    exists_exists_and_eq_and, memI_ep2, okI]
  constructor
  · intro h
    by_cases h0 : x 0 < k
    · exact Or.inl ⟨by omega, trivial⟩
    · exact Or.inr ⟨x 1, by omega, by omega, le_rfl⟩
  · rintro (⟨h0, _⟩ | ⟨j, hj, h0, h1⟩) <;> omega

/-- Every ideal list exact for `Lose` has at least `k+1` members. -/
theorem ideals_L {k : Nat} (hk : 1 ≤ k) {L : List (Endpoint 2)}
    (hL : ∀ x, ¬ Win (loop (vec2 k k)) 0 x ↔ ∃ u ∈ L, memI u x) : k + 1 ≤ L.length := by
  refine ideal_count (D := Lose (loop (vec2 k k)) 0) hL (k + 1)
    (fun i => vec2 (if i < k then 2 * k - 1 - i else k - 1) (if i < k then i else 2 * k))
    (fun i hi => ?_) (fun i hi i' hi' ne => ?_)
  · show ¬ Win _ _ _
    rw [win_L]
    simp only [vec2_zero, vec2_one]
    by_cases h : i < k <;> simp only [h, if_true, if_false] <;> omega
  · show ¬ ¬ Win _ _ _
    rw [win_L]
    simp only [vjoin, vec2_zero, vec2_one]
    by_cases h : i < k <;> by_cases h' : i' < k <;>
      simp only [h, h', if_true, if_false] <;> omega

/-! ## The separator basis and D-II -/

/-- The `K+1` points `(i, K-i)`. -/
def sepBasis (K : Nat) : List (Vec 2) := (List.range (K + 1)).map fun i => vec2 i (K - i)

/-- With seed `(0,K)` the minimal winners are exactly the points `(i, K-i)`. -/
theorem minWin_sep (K : Nat) (p : Vec 2) : MinWin (loop (vec2 0 K)) 0 p ↔ p ∈ sepBasis K := by
  have mem : ∀ {c : Vec 2}, c ∈ sepBasis K ↔ ∃ i, i < K + 1 ∧ vec2 i (K - i) = c := by
    simp only [sepBasis, List.mem_map, List.mem_range, implies_true]
  refine minWin_iff_of_basis (fun x => ?_) (fun c hc c' hc' le => ?_) p
  · rw [transfer_win]
    simp only [vec2_zero, vec2_one]
    constructor
    · intro ⟨_, h⟩
      refine ⟨_, mem.2 ⟨min (x 0) K, by omega, rfl⟩, le_two.2 ⟨?_, ?_⟩⟩ <;>
        simp only [vec2_zero, vec2_one] <;> omega
    · rintro ⟨c, hc, le⟩
      obtain ⟨i, hi, rfl⟩ := mem.1 hc
      have := le_two.1 le
      simp only [vec2_zero, vec2_one] at this
      omega
  · obtain ⟨i, hi, rfl⟩ := mem.1 hc
    obtain ⟨j, hj, rfl⟩ := mem.1 hc'
    have := le_two.1 le
    simp only [vec2_zero, vec2_one] at this
    have : i = j := by omega
    subst this
    rfl

/-- D-II: from `(s,0)` the loop reaches exactly the `s+1` points `(s-j, j)`. -/
theorem reach_DII (t : Vec 2) (s : Nat) (y : Vec 2) :
    Relation.ReflTransGen (Step (loop t)) (0, vec2 s 0) (0, y) ↔
      ∃ j ≤ s, y = vec2 (s - j) j := by
  rw [reach_iff]
  simp only [vec2_zero, vec2_one]
  constructor
  · intro ⟨h0, h1⟩
    exact ⟨y 1, by omega, ext_two (by simp only [vec2_zero]; omega) rfl⟩
  · rintro ⟨j, hj, rfl⟩
    simp only [vec2_zero, vec2_one]
    omega

theorem antichain_DII {s i j : Nat} (hi : i ≤ s) (hj : j ≤ s)
    (le : vec2 (s - i) i ≤ vec2 (s - j) j) : i = j := by
  have := le_two.1 le
  simp only [vec2_zero, vec2_one] at this
  omega

/-- The downward closure of the reachable set is `x 0 + x 1 ≤ s`. -/
theorem down_DII (t : Vec 2) (s : Nat) (x : Vec 2) :
    (∃ y, Relation.ReflTransGen (Step (loop t)) (0, vec2 s 0) (0, y) ∧ x ≤ y) ↔
      x 0 + x 1 ≤ s := by
  constructor
  · rintro ⟨y, path, le⟩
    obtain ⟨j, hj, rfl⟩ := (reach_DII t s y).1 path
    have := le_two.1 le
    simp only [vec2_zero, vec2_one] at this
    omega
  · intro h
    refine ⟨vec2 (s - x 1) (x 1), (reach_DII t s _).2 ⟨x 1, by omega, rfl⟩, le_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [vec2_zero, vec2_one] <;> omega

/-- Every ideal list whose union is `x 0 + x 1 ≤ s` has at least `s+1` members, also
with ω endpoints. -/
theorem ideals_DII {s : Nat} {L : List (Endpoint 2)}
    (hL : ∀ x : Vec 2, x 0 + x 1 ≤ s ↔ ∃ u ∈ L, memI u x) : s + 1 ≤ L.length := by
  refine ideal_count (D := {x | x 0 + x 1 ≤ s}) hL (s + 1) (fun j => vec2 (s - j) j)
    (fun j hj => ?_) (fun i hi i' hi' ne => ?_)
  · show (vec2 (s - j) j) 0 + (vec2 (s - j) j) 1 ≤ s
    simp only [vec2_zero, vec2_one]
    omega
  · show ¬ (vjoin _ _ 0 + vjoin _ _ 1 ≤ s)
    simp only [vjoin, vec2_zero, vec2_one]
    omega

end Minerva.Experiments.FutureEvidence.VectorClipLiteral

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.vec2_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.vec2_zero

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.vec2_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.vec2_one

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.ext_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.ext_two

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.le_two

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.memI_ep2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.memI_ep2

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.ideal_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.ideal_count

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.minWin_iff_of_basis' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.minWin_iff_of_basis

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.loop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.loop

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.reach_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.reach_iff

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.transfer_win' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.transfer_win

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.win_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.win_L

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.lose_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.lose_L

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.separator_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.separator_L

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.basisL' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.basisL

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.win_L_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.win_L_basis

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.minWin_L' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.minWin_L

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.generators_L' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.generators_L

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.loseL' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.loseL

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.lose_L_ideals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.lose_L_ideals

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.ideals_L' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.ideals_L

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.sepBasis' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.sepBasis

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.minWin_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.minWin_sep

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.reach_DII' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.reach_DII

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.antichain_DII' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.antichain_DII

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.down_DII' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.down_DII

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipLiteral.ideals_DII' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipLiteral.ideals_DII
