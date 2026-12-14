import Minerva.Experiments.FutureEvidence.VectorBoxInvariant

/-!
# The gap bound in every dimension

 Theorem G (report lines 345-361; audit G1). The model is the source of
`VectorBoxInvariant` with `d` counters. `Up S C v` is the upward closure of the list
`C v`. `C` is exact when `WinSet S v = Up S C v` at every control, and an antichain when
no listed point is strictly below another listed point at the same control. `K C` is
the total number of listed points, `T = maxSeed S` the largest seed coordinate and
`A = maxConsume S` the largest consume coordinate.

`minWin_le_gap_dim`: every point of an exact antichain family is at most
`T + (K C - 1) A` in every coordinate. The proof is the proof of the two-counter
`le_gap_consume`, on one coordinate `i` at a time; no coordinate swap is necessary. Raise
coordinate `i` by one at every point at or above a threshold `θ` with `T < θ`, `A < θ`
and no point in `[θ - A, θ)`. The raised family is still upper-inclusive under `pred`
(`UpperIncl`), so it contains every winning marking (`win_mem_up`). A raised point then
lies above no point of the family, which is false for a winning point. So below the
highest point every window `[θ - A, θ)` holds a point, and a count of the points above
`T` gives the bound. No width promise is used.

`le_gap_widthK`: if each control lists at most `k` points, then `K C ≤ n k` and the
bound is `T + (n k - 1) A`. The pin `twoLoop` is the source of report line 419: one
control, seed `(1,1)`, one loop that consumes `(2,0)` and produces `(0,1)`. Its exact
basis is `{(1,1), (3,0)}`, so `K = 2`, `T = 1`, `A = 2`, and `(3,0)` attains
`T + (K - 1) A = 3` (`gap_pin`). The bound `T + (K - 2) A = 1` is false there.

This file makes no complexity claim.
-/

namespace Minerva.Experiments.FutureEvidence.VectorWidthBound

open VectorBoxInvariant

variable {d : Nat} {S : Source d}

/-! ## Families and sizes -/

variable (S) in
/-- The upward closure of the listed points at `v`. -/
def Up (C : Fin S.n → List (Vec d)) (v : Fin S.n) : Set (Vec d) :=
  {x | ∃ c ∈ C v, c ≤ x}

variable (S) in
/-- Seeds and edge predecessors of listed points lie above listed points. -/
def UpperIncl (C : Fin S.n → List (Vec d)) : Prop :=
  (∀ v, ∀ s ∈ S.seeds v, ∃ c ∈ C v, c ≤ s) ∧
    (∀ e ∈ S.edges, ∀ t ∈ C e.dst, ∃ c ∈ C e.src, c ≤ pred e t)

variable (S) in
/-- No listed point is strictly below a listed point at the same control. -/
def Antichain (C : Fin S.n → List (Vec d)) : Prop :=
  ∀ v, ∀ r ∈ C v, ∀ q ∈ C v, r ≤ q → r = q

variable (S) in
/-- `T`: the largest seed coordinate. -/
def maxSeed : Nat :=
  ((List.finRange S.n).flatMap fun v =>
    (S.seeds v).flatMap fun s => (List.finRange d).map s).foldr max 0

variable (S) in
/-- `A`: the largest consume coordinate. -/
def maxConsume : Nat :=
  (S.edges.flatMap fun e => (List.finRange d).map e.a).foldr max 0

/-- The total number of listed points over all controls. -/
def K (C : Fin S.n → List (Vec d)) : Nat :=
  ((List.finRange S.n).map fun u => (C u).length).sum

private theorem le_foldr {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact le_trans (ih h) (Nat.le_max_right _ _)

/-- Every seed coordinate is at most `maxSeed S`. -/
theorem seed_le {v : Fin S.n} {s : Vec d} (mem : s ∈ S.seeds v) (i : Fin d) :
    s i ≤ maxSeed S :=
  le_foldr (List.mem_flatMap.2 ⟨v, List.mem_finRange v,
    List.mem_flatMap.2 ⟨s, mem, List.mem_map_of_mem (List.mem_finRange i)⟩⟩)

/-- Every consume coordinate is at most `maxConsume S`. -/
theorem consume_le {e : Edge S.n d} (mem : e ∈ S.edges) (i : Fin d) :
    e.a i ≤ maxConsume S :=
  le_foldr (List.mem_flatMap.2 ⟨e, mem, List.mem_map_of_mem (List.mem_finRange i)⟩)

/-! ## Upper inclusion -/

/-- A step from `x` through `e` that arrives above `t` starts above `pred e t`. -/
theorem pred_le {n : Nat} {e : Edge n d} {x t : Vec d} (guard : e.a ≤ x)
    (h : t ≤ x - e.a + e.b) : pred e t ≤ x := fun k => by
  have g : e.a k ≤ x k := guard k
  have h' : t k ≤ (x - e.a + e.b) k := h k
  change e.a k + (t k - e.b k) ≤ x k
  simp only [Pi.add_apply, Pi.sub_apply] at h'
  omega

/-- Upper inclusion puts every winning marking above a listed point. -/
theorem win_mem_up {C : Fin S.n → List (Vec d)} (h : UpperIncl S C) {v : Fin S.n}
    {x : Vec d} (w : Win S v x) : x ∈ Up S C v := by
  obtain ⟨f, path, cover⟩ := w
  have key : ∀ {c : Fin S.n × Vec d}, Relation.ReflTransGen (Step S) c f →
      c.2 ∈ Up S C c.1 := by
    intro c p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨s, mem, le⟩ := cover
      obtain ⟨c, hc, le'⟩ := h.1 _ s mem
      exact ⟨c, hc, le_trans le' le⟩
    | head step _ ih =>
      obtain ⟨e, mem, src, guard, rfl⟩ := step
      obtain ⟨t, ht, le⟩ := ih
      obtain ⟨c, hc, le'⟩ := h.2 e mem t ht
      rw [← src]
      exact ⟨c, hc, le_trans le' (pred_le guard le)⟩
  exact key path

/-! ## The gap lemma -/

private theorem countP_lt {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
      (∃ x ∈ l, q x = true ∧ p x = false) → l.countP p < l.countP q
  | [], _, ⟨_, hx, _⟩ => by simp at hx
  | y :: l, h, ⟨x, hx, hq, hp⟩ => by
    have tail : ∀ x ∈ l, p x = true → q x = true :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have le : l.countP p ≤ l.countP q := List.countP_mono_left tail
    have hy := h y List.mem_cons_self
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · simp only [hq, hp, if_true, Bool.false_eq_true, if_false]
      omega
    · have ih := countP_lt tail ⟨x, hx', hq, hp⟩
      cases py : p y
      · cases qy : q y
        · simp only [Bool.false_eq_true, if_false]
          omega
        · simp only [if_true, Bool.false_eq_true, if_false]
          omega
      · have qy := hy py
        simp only [qy, if_true]
        omega

/-- Raise coordinate `i` of every point whose coordinate `i` is at or above `θ`. -/
private def raise (i : Fin d) (θ : Nat) (q : Vec d) : Vec d :=
  fun k => if θ ≤ q i ∧ k = i then q k + 1 else q k

private theorem le_raise (i : Fin d) (θ : Nat) (q : Vec d) : q ≤ raise i θ q := fun k => by
  simp only [raise]
  split <;> omega

/-- With no point in `[θ - A, θ)` on coordinate `i`, no point lies at or above `θ`. -/
private theorem no_high {C : Fin S.n → List (Vec d)} (hx : ∀ v, WinSet S v = Up S C v)
    (anti : Antichain S C) (i : Fin d) {T A θ : Nat}
    (hT : ∀ v, ∀ s ∈ S.seeds v, s i ≤ T) (hA : ∀ e ∈ S.edges, e.a i ≤ A)
    (hθT : T < θ) (hθA : A < θ) (gap : ∀ v, ∀ q ∈ C v, q i < θ → q i + A < θ) :
    ∀ v, ∀ q ∈ C v, q i < θ := by
  have win : ∀ {v x}, x ∈ Up S C v → Win S v x := fun {v x} h => by
    have : x ∈ WinSet S v := (hx v).symm ▸ h
    exact this
  have up : ∀ {v x}, Win S v x → x ∈ Up S C v := fun {v x} h => by
    have : x ∈ WinSet S v := h
    exact hx v ▸ this
  have incl : UpperIncl S (fun v => (C v).map (raise i θ)) := by
    refine ⟨fun v s mem => ?_, fun e mem t' ht' => ?_⟩
    · obtain ⟨c, hc, le⟩ := up (win_of_covers ⟨s, mem, le_rfl⟩)
      have lt : c i < θ := by
        have h1 := hT v s mem
        have h2 : c i ≤ s i := le i
        omega
      refine ⟨c, List.mem_map.2 ⟨c, hc, ?_⟩, le⟩
      funext k
      simp only [raise, Nat.not_le.2 lt, false_and, if_false]
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      obtain ⟨c, hc, le⟩ := up (win_pred mem (win ⟨t, ht, le_rfl⟩))
      refine ⟨raise i θ c, List.mem_map_of_mem hc, fun k => ?_⟩
      have gt := gap _ t ht
      have a := hA e mem
      have lk : c k ≤ e.a k + (t k - e.b k) := le k
      have li : c i ≤ e.a i + (t i - e.b i) := le i
      change raise i θ c k ≤ e.a k + (raise i θ t k - e.b k)
      by_cases hk : k = i
      · subst hk
        simp only [raise, and_true]
        split <;> split <;> omega
      · simp only [raise, hk, and_false, if_false]
        omega
  intro v q hq
  by_contra hi
  obtain ⟨r', hr', le⟩ := win_mem_up incl (win ⟨q, hq, le_rfl⟩)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  have eq := anti v r hr q hq (le_trans (le_raise i θ r) le)
  subst eq
  have h := le i
  simp only [raise, and_true, if_pos (Nat.le_of_not_lt hi)] at h
  omega

/-- The gap bound on coordinate `i` with abstract seed and consume bounds. -/
private theorem le_gap_coord {C : Fin S.n → List (Vec d)} (hx : ∀ v, WinSet S v = Up S C v)
    (anti : Antichain S C) (i : Fin d) {T A : Nat}
    (hT : ∀ v, ∀ s ∈ S.seeds v, s i ≤ T) (hA : ∀ e ∈ S.edges, e.a i ≤ A)
    {v : Fin S.n} {p : Vec d} (hp : p ∈ C v) : p i ≤ T + (K C - 1) * A := by
  have win : ∀ {v x}, x ∈ Up S C v → Win S v x := fun {v x} h => by
    have : x ∈ WinSet S v := (hx v).symm ▸ h
    exact this
  have up : ∀ {v x}, Win S v x → x ∈ Up S C v := fun {v x} h => by
    have : x ∈ WinSet S v := h
    exact hx v ▸ this
  let L := (List.finRange S.n).flatMap C
  have memL : ∀ {u q}, q ∈ C u → q ∈ L :=
    fun {u _} h => List.mem_flatMap.2 ⟨u, List.mem_finRange u, h⟩
  have len : L.length = K C := by simp only [L, K, List.length_flatMap]
  let cnt : Nat → Nat := fun θ => L.countP fun q => decide (θ ≤ q i)
  obtain ⟨c₀, hc₀, low⟩ : ∃ c ∈ L, c i ≤ T := by
    obtain ⟨f, _, s, mem, _⟩ := win ⟨p, hp, le_rfl⟩
    obtain ⟨c, hc, le⟩ := up (win_of_covers ⟨s, mem, le_rfl⟩)
    exact ⟨c, memL hc, le_trans (le i) (hT _ s mem)⟩
  have step : ∀ θ, T < θ → A < θ → (∃ q ∈ L, θ ≤ q i) →
      cnt θ < cnt (θ - A) := by
    rintro θ h1 h2 ⟨q, hq, hi⟩
    obtain ⟨u, q', hq', lt, ge⟩ : ∃ u, ∃ q ∈ C u, q i < θ ∧ θ ≤ q i + A := by
      by_contra hne
      simp only [not_exists, not_and, Nat.not_le] at hne
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.1 hq
      have := no_high hx anti i hT hA h1 h2 (fun u q hq lt => hne u q hq lt) u q hu
      omega
    refine countP_lt (fun x _ h => ?_) ⟨q', memL hq', ?_, ?_⟩
    · simp only [decide_eq_true_eq] at h ⊢
      omega
    · simp only [decide_eq_true_eq]
      omega
    · simp only [decide_eq_false_iff_not]
      omega
  have chain : ∀ j, (∃ q ∈ L, T + 1 + j * A ≤ q i) →
      cnt (T + 1 + j * A) + j ≤ cnt (T + 1) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      rintro ⟨q, hq, hi⟩
      rw [Nat.succ_mul] at hi ⊢
      have ih' := ih ⟨q, hq, by omega⟩
      have s := step (T + 1 + (j * A + A)) (by omega) (by omega) ⟨q, hq, hi⟩
      have e : T + 1 + (j * A + A) - A = T + 1 + j * A := by omega
      rw [e] at s
      omega
  by_contra big
  have c := chain (K C - 1) ⟨p, memL hp, by omega⟩
  have pos : 0 < cnt (T + 1 + (K C - 1) * A) :=
    List.countP_pos_iff.2 ⟨p, memL hp, by simp only [decide_eq_true_eq]; omega⟩
  have lt : cnt (T + 1) < K C := by
    have all : L.countP (fun _ => true) = L.length := congrFun List.countP_true L
    rw [← len, ← all]
    refine countP_lt (fun _ _ _ => rfl) ⟨c₀, hc₀, rfl, ?_⟩
    simp only [decide_eq_false_iff_not]
    omega
  omega

/-- Theorem G in `d` dimensions (audit G1). Every point of an exact antichain family is
at most `T + (K C - 1) A` in every coordinate, where `T = maxSeed S`,
`A = maxConsume S` and `K C` is the total number of points. No width promise is used. -/
theorem minWin_le_gap_dim {C : Fin S.n → List (Vec d)} (hx : ∀ v, WinSet S v = Up S C v)
    (hc : Antichain S C) {v : Fin S.n} {p : Vec d} (hp : p ∈ C v) (i : Fin d) :
    p i ≤ maxSeed S + (K C - 1) * maxConsume S :=
  le_gap_coord hx hc i (fun _ _ mem => seed_le mem i) (fun _ mem => consume_le mem i) hp

private theorem sum_le {l : List (Fin S.n)} {f : Fin S.n → Nat} {k : Nat}
    (h : ∀ u, f u ≤ k) : (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h u
    omega

/-- At most `k` listed points at every control give `K C ≤ n k`. -/
theorem K_le {C : Fin S.n → List (Vec d)} {k : Nat} (hk : ∀ v, (C v).length ≤ k) :
    K C ≤ S.n * k := by
  have := sum_le (l := List.finRange S.n) (f := fun u => (C u).length) hk
  rwa [List.length_finRange] at this

/-- The gap bound under the all-control promise of at most `k` points:
every point is at most `T + (n k - 1) A` in every coordinate. -/
theorem le_gap_widthK {C : Fin S.n → List (Vec d)} (hx : ∀ v, WinSet S v = Up S C v)
    (hc : Antichain S C) {k : Nat} (hk : ∀ v, (C v).length ≤ k) {v : Fin S.n} {p : Vec d}
    (hp : p ∈ C v) (i : Fin d) :
    p i ≤ maxSeed S + (S.n * k - 1) * maxConsume S := by
  have h := minWin_le_gap_dim hx hc hp i
  have m := Nat.mul_le_mul_right (maxConsume S) (show K C - 1 ≤ S.n * k - 1 by
    have := K_le hk
    omega)
  omega

/-! ## The pin: the bound is attained and `K C - 2` is false -/

/-- A marking with two counters. -/
def vec2 (a b : Nat) : Vec 2 := fun k => if k.val = 0 then a else b

private theorem le2 {x y : Vec 2} : x ≤ y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 := by
  refine ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ k => ?_⟩
  obtain ⟨_ | _ | k, hk⟩ := k
  · exact h0
  · exact h1
  · omega

/-- Report line 419: one control, seed `(1,1)`, one loop that consumes `(2,0)` and
produces `(0,1)`. -/
abbrev twoLoop : Source 2 :=
  ⟨1, [⟨0, 0, vec2 2 0, vec2 0 1⟩], fun _ => [vec2 1 1]⟩

/-- The exact basis `{(1,1), (3,0)}`. -/
abbrev twoLoopBasis : Fin twoLoop.n → List (Vec 2) := fun _ => [vec2 1 1, vec2 3 0]

theorem twoLoop_exact (v : Fin twoLoop.n) : WinSet twoLoop v = Up twoLoop twoLoopBasis v := by
  have e0 : v = 0 := Fin.fin_one_eq_zero v
  subst e0
  have w11 : Win twoLoop 0 (vec2 1 1) := win_of_covers ⟨_, List.mem_singleton_self _, le_rfl⟩
  have w30 : Win twoLoop 0 (vec2 3 0) :=
    (win_iff _ _).2 (Or.inr ⟨_, List.mem_singleton_self _, rfl, le2.2 ⟨by decide, by decide⟩,
      win_mono w11 (le2.2 ⟨by decide, by decide⟩)⟩)
  have incl : UpperIncl twoLoop twoLoopBasis := by
    refine ⟨fun v s mem => ?_, fun e mem t ht => ?_⟩
    · have : s = vec2 1 1 := List.mem_singleton.1 mem
      exact ⟨vec2 1 1, List.mem_cons_self, this ▸ le_rfl⟩
    · have he : e = ⟨0, 0, vec2 2 0, vec2 0 1⟩ := List.mem_singleton.1 mem
      subst he
      refine ⟨vec2 3 0, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact le2.2 ⟨by decide, by decide⟩
  refine Set.ext fun x => ⟨win_mem_up incl, fun ⟨c, hc, le⟩ => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact win_mono w11 le
  · exact win_mono w30 le

theorem twoLoop_antichain : Antichain twoLoop twoLoopBasis := by
  intro v r hr q hq le
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hq
  have h := le2.1 le
  rcases hr with rfl | rfl <;> rcases hq with rfl | rfl
  · rfl
  · exact absurd h.2 (by decide)
  · exact absurd h.1 (by decide)
  · rfl

/-- The pin of the gap bound. On `twoLoop` the point `(3,0)` meets `T + (K - 1) A = 3`,
and the weaker bound `T + (K - 2) A = 1` is false. -/
theorem gap_pin :
    vec2 3 0 ∈ twoLoopBasis 0 ∧
      vec2 3 0 0 = maxSeed twoLoop + (K twoLoopBasis - 1) * maxConsume twoLoop ∧
      ¬ vec2 3 0 0 ≤ maxSeed twoLoop + (K twoLoopBasis - 2) * maxConsume twoLoop :=
  ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _), by decide, by decide⟩

/-- The `K C - 2` form of `minWin_le_gap_dim` is false. -/
theorem not_le_gap_two :
    ¬ ∀ {C : Fin twoLoop.n → List (Vec 2)}, (∀ v, WinSet twoLoop v = Up twoLoop C v) →
      Antichain twoLoop C → ∀ {v : Fin twoLoop.n} {p : Vec 2}, p ∈ C v → ∀ i : Fin 2,
        p i ≤ maxSeed twoLoop + (K C - 2) * maxConsume twoLoop := fun h =>
  gap_pin.2.2 (h twoLoop_exact twoLoop_antichain gap_pin.1 0)

end Minerva.Experiments.FutureEvidence.VectorWidthBound

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.Up' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.Up

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.UpperIncl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.UpperIncl

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.Antichain' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.Antichain

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.maxSeed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.maxSeed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.maxConsume' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.maxConsume

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.K' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.K

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.seed_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.seed_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.consume_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.consume_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.pred_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.pred_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.win_mem_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.win_mem_up

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.minWin_le_gap_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.minWin_le_gap_dim

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.K_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.K_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.le_gap_widthK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.le_gap_widthK

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.vec2' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.vec2

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.twoLoop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.twoLoop

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.twoLoopBasis' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.twoLoopBasis

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.twoLoop_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.twoLoop_exact

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.twoLoop_antichain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.twoLoop_antichain

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.gap_pin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.gap_pin

/-- info: 'Minerva.Experiments.FutureEvidence.VectorWidthBound.not_le_gap_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorWidthBound.not_le_gap_two
