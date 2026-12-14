import Minerva.Experiments.FutureEvidence.TwoCounterPathBound
import Minerva.Experiments.FutureEvidence.TwoCounterChart

/-!
# A linear ceiling for width-two generators

 (report lines 121-202; audit E10). Two results on the source.

Additive replay. Adding `p` to the start and to every label of a finite `Deriv` gives a
`Deriv` (`deriv_add`). So `Hit` and `activatedHit` are monotone on every source
(`hit_mono`, `activatedHit_mono`), with no width promise. Thus `search_spec` applies to
an `activatedHit` axis probe off the promise too. Off the promise the search finds the
least hit, not the least win.

The gap lemma. Let `C` be an exact canonical family and `K C` its total number of
points. Every point of `C` is at most `T + (K C - 1) A` in each coordinate, where
`T = maxSeed S` and `A = maxConsume S` is the largest consume coordinate
(`le_gap_consume`). The proof raises by one the first coordinate of every point at or
above a threshold `θ` with `T < θ`, `A < θ` and no point in `[θ - A, θ)`. The raised
family is still upper-inclusive under `pred`, so it contains every winning marking
(`win_mem_up`). A raised point then lies above no point of the family, which is false
for a winning point. So below the highest point every window `[θ - A, θ)` holds a point,
and a count of the points above `T` gives the bound. The second coordinate follows by
the coordinate swap. `A ≤ M = maxStep S` gives `le_gap`.

Under the all-control W2 promise each control has at most two minimal points, so
`K ≤ 2 n` and every minimal winning marking is at most `T + (2 n - 1) M`
(`minWin_le_width`). The family comes from `W2At` directly, not from the producer, so
the producer can search below this ceiling. Under `T = M` and `R = n M` the ceiling is
`2 R`, which fits u64 up to `R = 2 ^ 63 - 1`. The one-control loop `loop M` with
seed `(M, M)` and a loop that consumes `(M, 0)` and produces `(0, M)` has the basis
`{(M, M), (2 M, 0)}` and attains the ceiling `2 M` at `n = 1` (`loop_attains`).
`cycle_attains` attains the ceiling for every `n`.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterWidthBound

open TwoCounterBackwardBasis TwoCounterActivation TwoCounterScalar TwoCounterChart
  TwoCounterPathBound

variable {S : Source}

/-! ## Additive replay -/

/-- Adding `p` to the start and to every label keeps a finite derivation. -/
theorem deriv_add {r : Fin S.n} {z : Nat × Nat} {v : Fin S.n} {u : Nat × Nat}
    (h : Deriv S r z v u) (p : Nat × Nat) : Deriv S r (z + p) v (u + p) := by
  induction h with
  | init => exact .init
  | @transfer v u e _ mem src guard ih =>
    have eq : u - e.a + e.b + p = u + p - e.a + e.b := by
      simp only [Prod.le_def] at guard
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      omega
    rw [eq]
    refine .transfer e ih mem src ?_
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at guard ⊢
    omega
  | @join v u u' _ _ ih ih' =>
    have eq : (u ⊔ u') + p = (u + p) ⊔ (u' + p) := by
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sup, Prod.snd_sup]
      omega
    rw [eq]
    exact .join ih ih'

/-- `Hit` is monotone in the start on every source. No width promise is used. -/
theorem hit_mono {r : Fin S.n} {z z' : Nat × Nat} (h : Hit S r z) (le : z ≤ z') :
    Hit S r z' := by
  obtain ⟨v, u, d, s, mem, cov⟩ := h
  have d' := deriv_add d (z' - z)
  have eq : z + (z' - z) = z' := by
    simp only [Prod.le_def] at le
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    omega
  rw [eq] at d'
  refine ⟨v, _, d', s, mem, le_trans cov ?_⟩
  simp only [Prod.le_def, Prod.fst_add, Prod.snd_add]
  omega

/-- `activatedHit` is monotone in the start on every source. So `search_spec` applies to
an axis probe with no promise; it then finds the least hit. -/
theorem activatedHit_mono {r : Fin S.n} {z z' : Nat × Nat} (h : activatedHit S r z = true)
    (le : z ≤ z') : activatedHit S r z' = true :=
  (activatedHit_iff S r z').2 (hit_mono ((activatedHit_iff S r z).1 h) le)

/-! ## Coefficients and sizes -/

variable (S) in
/-- The largest consume coordinate. -/
def maxConsume : Nat := (S.edges.map fun e => max e.a.1 e.a.2).foldr max 0

/-- The total number of listed points over all controls. -/
def K (C : Fin S.n → List (Nat × Nat)) : Nat :=
  ((List.finRange S.n).map fun u => (C u).length).sum

private theorem le_foldr {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact le_trans (ih h) (Nat.le_max_right _ _)

private theorem foldr_le {l : List Nat} {c : Nat} (h : ∀ x ∈ l, x ≤ c) :
    l.foldr max 0 ≤ c := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    exact Nat.max_le.2 ⟨h y List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- Every consume coordinate is at most `maxConsume S`. -/
theorem consume_le_maxConsume {e : Edge S.n} (mem : e ∈ S.edges) :
    e.a.1 ≤ maxConsume S ∧ e.a.2 ≤ maxConsume S := by
  have : max e.a.1 e.a.2 ≤ maxConsume S :=
    le_foldr (List.mem_map_of_mem (f := fun e : Edge S.n => max e.a.1 e.a.2) mem)
  omega

/-- The consume maximum is at most `M = maxStep S`. -/
theorem maxConsume_le_maxStep : maxConsume S ≤ maxStep S := by
  refine foldr_le fun x hx => ?_
  obtain ⟨e, mem, rfl⟩ := List.mem_map.1 hx
  have := consume_le mem
  omega

/-! ## The gap lemma -/

private theorem pairwise_or {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b →
      R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by simp at ha
  | _ :: _, .cons h t, _, _, ha, hb, ne => by
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl ne
    · exact Or.inl (h _ hb')
    · exact Or.inr (h _ ha')
    · exact pairwise_or t ha' hb' ne

private theorem anti_of_canonical {C : Fin S.n → List (Nat × Nat)} (hc : Canonical S C) :
    ∀ v, ∀ r ∈ C v, ∀ q ∈ C v, r ≤ q → r = q := by
  intro v r hr q hq le
  by_contra ne
  have := pairwise_or (hc v) hr hq ne
  simp only [Prod.le_def] at le
  omega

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

/-- Raise the first coordinate of every point at or above `θ`. -/
private def raise (θ : Nat) (q : Nat × Nat) : Nat × Nat :=
  if θ ≤ q.1 then (q.1 + 1, q.2) else q

private theorem le_raise (θ : Nat) (q : Nat × Nat) : q ≤ raise θ q := by
  unfold raise
  split
  · simp only [Prod.le_def]
    omega
  · exact le_rfl

/-- With no point in `[θ - A, θ)`, no point lies at or above `θ`. -/
private theorem no_high {C : Fin S.n → List (Nat × Nat)} (hx : ∀ v, WinSet S v = Up S C v)
    (anti : ∀ v, ∀ r ∈ C v, ∀ q ∈ C v, r ≤ q → r = q) {T A θ : Nat}
    (hT : ∀ v, ∀ s ∈ S.seeds v, s.1 ≤ T) (hA : ∀ e ∈ S.edges, e.a.1 ≤ A)
    (hθT : T < θ) (hθA : A < θ) (gap : ∀ v, ∀ q ∈ C v, q.1 < θ → q.1 + A < θ) :
    ∀ v, ∀ q ∈ C v, q.1 < θ := by
  have win : ∀ {v x}, x ∈ Up S C v → Win S v x := fun {v x} h => by
    have : x ∈ WinSet S v := (hx v).symm ▸ h
    exact this
  have up : ∀ {v x}, Win S v x → x ∈ Up S C v := fun {v x} h => by
    have : x ∈ WinSet S v := h
    exact hx v ▸ this
  have incl : UpperIncl S (fun v => (C v).map (raise θ)) := by
    refine ⟨fun v s mem => ?_, fun e mem t' ht' => ?_⟩
    · obtain ⟨c, hc, le⟩ := up (win_of_covers S ⟨s, mem, le_rfl⟩)
      have lt : c.1 < θ := by
        have := hT v s mem
        have := le.1
        omega
      refine ⟨c, List.mem_map.2 ⟨c, hc, ?_⟩, le⟩
      simp only [raise, if_neg (Nat.not_le.2 lt)]
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      have wp : Win S e.src (pred e t) := by
        refine win_of_step S (c := (e.src, pred e t)) (d := (e.dst, pred e t - e.a + e.b))
          ⟨e, mem, rfl, ?_, rfl⟩ (win_mono S (win ⟨t, ht, le_rfl⟩) ?_)
        · simp only [pred, Prod.le_def, Prod.fst_add, Prod.snd_add]
          omega
        · simp only [pred, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
            Prod.snd_sub]
          omega
      obtain ⟨c, hc, le⟩ := up wp
      refine ⟨raise θ c, List.mem_map_of_mem hc, ?_⟩
      have gt := gap _ t ht
      have a := hA e mem
      simp only [pred, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub] at le
      unfold raise
      split <;> split <;> simp only [pred, Prod.le_def, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] <;> omega
  intro v q hq
  by_contra hi
  obtain ⟨r', hr', le⟩ := win_mem_up incl (win ⟨q, hq, le_rfl⟩)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  have eq := anti v r hr q hq (le_trans (le_raise θ r) le)
  subst eq
  simp only [raise, if_pos (Nat.le_of_not_lt hi), Prod.le_def] at le
  omega

/-- The first-coordinate gap bound with abstract seed and consume bounds. -/
private theorem le_gap_fst {C : Fin S.n → List (Nat × Nat)} (hx : ∀ v, WinSet S v = Up S C v)
    (anti : ∀ v, ∀ r ∈ C v, ∀ q ∈ C v, r ≤ q → r = q) {T A : Nat}
    (hT : ∀ v, ∀ s ∈ S.seeds v, s.1 ≤ T) (hA : ∀ e ∈ S.edges, e.a.1 ≤ A)
    {v : Fin S.n} {p : Nat × Nat} (hp : p ∈ C v) : p.1 ≤ T + (K C - 1) * A := by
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
  let cnt : Nat → Nat := fun θ => L.countP fun q => decide (θ ≤ q.1)
  obtain ⟨c₀, hc₀, low⟩ : ∃ c ∈ L, c.1 ≤ T := by
    obtain ⟨d, _, s, mem, _⟩ := win ⟨p, hp, le_rfl⟩
    obtain ⟨c, hc, le⟩ := up (win_of_covers S ⟨s, mem, le_rfl⟩)
    exact ⟨c, memL hc, le_trans le.1 (hT _ s mem)⟩
  have step : ∀ θ, T < θ → A < θ → (∃ q ∈ L, θ ≤ q.1) →
      cnt θ < cnt (θ - A) := by
    rintro θ h1 h2 ⟨q, hq, hi⟩
    obtain ⟨u, q', hq', lt, ge⟩ : ∃ u, ∃ q ∈ C u, q.1 < θ ∧ θ ≤ q.1 + A := by
      by_contra hne
      simp only [not_exists, not_and, Nat.not_le] at hne
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.1 hq
      have := no_high hx anti hT hA h1 h2 (fun u q hq lt => hne u q hq lt) u q hu
      omega
    refine countP_lt (fun x _ h => ?_) ⟨q', memL hq', ?_, ?_⟩
    · simp only [decide_eq_true_eq] at h ⊢
      omega
    · simp only [decide_eq_true_eq]
      omega
    · simp only [decide_eq_false_iff_not]
      omega
  have chain : ∀ j, (∃ q ∈ L, T + 1 + j * A ≤ q.1) →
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

/-- The gap lemma with the largest consume coordinate (audit E10). Every point of an
exact canonical family is at most `T + (K C - 1) A`, where `A = maxConsume S`. No width
promise is used. -/
theorem le_gap_consume {C : Fin S.n → List (Nat × Nat)} (hx : ∀ v, WinSet S v = Up S C v)
    (hc : Canonical S C) {v : Fin S.n} {p : Nat × Nat} (hp : p ∈ C v) :
    p ≤ (maxSeed S + (K C - 1) * maxConsume S, maxSeed S + (K C - 1) * maxConsume S) := by
  have anti := anti_of_canonical hc
  refine ⟨le_gap_fst hx anti (fun v s mem => (seed_le mem).1)
    (fun e mem => (consume_le_maxConsume mem).1) hp, ?_⟩
  let C' : Fin (swap S).n → List (Nat × Nat) := fun u => (C u).map Prod.swap
  have hx' : ∀ u, WinSet (swap S) u = Up (swap S) C' u := by
    intro u
    ext x
    change Win (swap S) u x ↔ ∃ c ∈ (C u).map Prod.swap, c ≤ x
    have w := win_swap_iff (S := S) (v := u) (x := x.swap)
    rw [Prod.swap_swap] at w
    rw [w]
    change x.swap ∈ WinSet S u ↔ _
    rw [hx u]
    constructor
    · rintro ⟨c, hc, le⟩
      exact ⟨c.swap, List.mem_map_of_mem hc, by simpa using Prod.swap_le_swap.2 le⟩
    · rintro ⟨c', hc', le⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      exact ⟨c, hc, by simpa using Prod.swap_le_swap.2 le⟩
  have anti' : ∀ u, ∀ r ∈ C' u, ∀ q ∈ C' u, r ≤ q → r = q := by
    intro u r hr q hq le
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
    rw [anti u r₀ hr₀ q₀ hq₀ (Prod.swap_le_swap.1 le)]
  have hT : ∀ u, ∀ s ∈ (swap S).seeds u, s.1 ≤ maxSeed S := by
    intro u s mem
    obtain ⟨s₀, mem₀, rfl⟩ := List.mem_map.1 mem
    exact (seed_le mem₀).2
  have hA : ∀ e ∈ (swap S).edges, e.a.1 ≤ maxConsume S := by
    intro e mem
    obtain ⟨e₀, mem₀, rfl⟩ := List.mem_map.1 mem
    exact (consume_le_maxConsume mem₀).2
  have hK : K C' = K C := by simp only [K, C', List.length_map]; rfl
  have := le_gap_fst hx' anti' hT hA (v := v) (p := p.swap) (List.mem_map_of_mem hp)
  rw [hK] at this
  exact this

/-- The gap lemma: every point of an exact canonical family is at most
`T + (K C - 1) M` in each coordinate, with `K C` the total basis size. No width promise
is used. -/
theorem le_gap {C : Fin S.n → List (Nat × Nat)} (hx : ∀ v, WinSet S v = Up S C v)
    (hc : Canonical S C) {v : Fin S.n} {p : Nat × Nat} (hp : p ∈ C v) :
    p ≤ (maxSeed S + (K C - 1) * maxStep S, maxSeed S + (K C - 1) * maxStep S) := by
  have h := le_gap_consume hx hc hp
  have m := Nat.mul_le_mul_left (K C - 1) (maxConsume_le_maxStep (S := S))
  simp only [Prod.le_def] at h ⊢
  omega

/-! ## Width two -/

/-- A W2 control has an exact canonical list of at most two points. -/
private theorem exists_list {v : Fin S.n} (w : W2At S v) :
    ∃ l : List (Nat × Nat), WinSet S v = {x | ∃ c ∈ l, c ≤ x} ∧
      l.Pairwise (fun c d => c.1 < d.1 ∧ d.2 < c.2) ∧ l.length ≤ 2 := by
  rcases w with e | ⟨p, e⟩ | ⟨p, q, e⟩
  · exact ⟨[], by rw [e]; ext x; simp, .nil, by simp⟩
  · exact ⟨[p], by rw [e]; ext x; simp, List.pairwise_singleton _ _, by simp⟩
  · rw [e]
    by_cases pq : p ≤ q
    · refine ⟨[p], ?_, List.pairwise_singleton _ _, by simp⟩
      ext x
      simp only [Set.mem_union, Set.mem_Ici, Set.mem_setOf_eq, List.mem_singleton,
        exists_eq_left]
      exact ⟨fun h => h.elim id (le_trans pq), Or.inl⟩
    by_cases qp : q ≤ p
    · refine ⟨[q], ?_, List.pairwise_singleton _ _, by simp⟩
      ext x
      simp only [Set.mem_union, Set.mem_Ici, Set.mem_setOf_eq, List.mem_singleton,
        exists_eq_left]
      exact ⟨fun h => h.elim (le_trans qp) id, Or.inr⟩
    simp only [Prod.le_def, not_and_or, Nat.not_le] at pq qp
    by_cases lt : p.1 < q.1
    · refine ⟨[p, q], ?_, ?_, by simp⟩
      · ext x
        simp [or_comm]
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
        omega
    · refine ⟨[q, p], ?_, ?_, by simp⟩
      · ext x
        simp [or_comm]
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
        omega

private theorem sum_le {l : List (Fin S.n)} {f : Fin S.n → Nat} (h : ∀ u, f u ≤ 2) :
    (l.map f).sum ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h u
    omega

/-- Under the all-control W2 promise every minimal winning marking is at most
`T + (2 n - 1) M` in each coordinate. The proof uses the minimal points of `W2At`, not
the producer. -/
theorem minWin_le_width (w2 : ∀ v, W2At S v) {v : Fin S.n} {x : Nat × Nat}
    (h : MinWin S v x) :
    x ≤ (maxSeed S + (2 * S.n - 1) * maxStep S, maxSeed S + (2 * S.n - 1) * maxStep S) := by
  choose C hC using fun u => exists_list (w2 u)
  have hx : ∀ u, WinSet S u = Up S C u := fun u => (hC u).1
  have hc : Canonical S C := fun u => (hC u).2.1
  have mem : x ∈ WinSet S v := h.1
  rw [hx v] at mem
  obtain ⟨c, hc', le⟩ := mem
  have wc : Win S v c := by
    have : c ∈ Up S C v := ⟨c, hc', le_rfl⟩
    rw [← hx v] at this
    exact this
  have eq := h.2 c wc le
  subst eq
  have bound := le_gap hx hc hc'
  have size : K C ≤ 2 * S.n := by
    have := sum_le (l := List.finRange S.n) (f := fun u => (C u).length) fun u => (hC u).2.2
    rwa [List.length_finRange] at this
  have m := Nat.mul_le_mul_right (maxStep S) (show K C - 1 ≤ 2 * S.n - 1 by omega)
  simp only [Prod.le_def] at bound ⊢
  omega

/-! ## The attaining loop -/

/-- One control, seed `(M, M)`, and a loop that consumes `(M, 0)` and produces `(0, M)`
(report line 168). -/
abbrev loop (M : Nat) : Source :=
  ⟨1, [⟨0, 0, (M, 0), (0, M)⟩], fun _ => [(M, M)]⟩

/-- The loop is W2, its exact basis is `{(M, M), (2 M, 0)}`, and the minimal point
`(2 M, 0)` meets the ceiling `T + (2 n - 1) M = 2 M` of `minWin_le_width`. -/
theorem loop_attains (M : Nat) :
    (∀ v, W2At (loop M) v) ∧
      (∀ v, WinSet (loop M) v = Up (loop M) (fun _ => [(M, M), (2 * M, 0)]) v) ∧
      MinWin (loop M) 0 (2 * M, 0) ∧
      maxSeed (loop M) + (2 * (loop M).n - 1) * maxStep (loop M) = 2 * M := by
  have e0 : ∀ v : Fin (loop M).n, v = 0 := fun v => Fin.fin_one_eq_zero v
  have wM : Win (loop M) 0 (M, M) := win_of_covers _ ⟨(M, M), List.mem_singleton_self _, le_rfl⟩
  have w2M : Win (loop M) 0 (2 * M, 0) := by
    refine win_of_step _ (c := (0, (2 * M, 0))) (d := (0, (M, M))) ?_ wM
    refine ⟨⟨0, 0, (M, 0), (0, M)⟩, List.mem_singleton_self _, rfl, ?_, ?_⟩
    · simp only [Prod.le_def]
      omega
    · refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> omega
  have incl : UpperIncl (loop M) (fun _ => [(M, M), (2 * M, 0)]) := by
    refine ⟨fun v s mem => ?_, fun e mem t ht => ?_⟩
    · have : s = (M, M) := List.mem_singleton.1 mem
      exact ⟨(M, M), List.mem_cons_self, this ▸ le_rfl⟩
    · have he : e = ⟨0, 0, (M, 0), (0, M)⟩ := List.mem_singleton.1 mem
      subst he
      refine ⟨(2 * M, 0), List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        simp only [pred, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub] <;> omega
  have exact : ∀ v, WinSet (loop M) v = Up (loop M) (fun _ => [(M, M), (2 * M, 0)]) v := by
    intro v
    rw [e0 v]
    refine Set.ext fun x => ⟨win_mem_up incl, fun ⟨c, hc, le⟩ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact win_mono _ wM le
    · exact win_mono _ w2M le
  refine ⟨fun v => Or.inr (Or.inr ⟨(M, M), (2 * M, 0), ?_⟩), exact,
    ⟨w2M, fun y w le => ?_⟩, ?_⟩
  · rw [exact v]
    ext x
    simp [Up]
  · obtain ⟨c, hc, le'⟩ := win_mem_up incl w
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Prod.le_def] at le
    rcases hc with rfl | rfl <;> simp only [Prod.le_def] at le' <;>
      exact Prod.ext (by omega) (by omega)
  · simp [maxSeed, maxStep, loop, List.finRange_succ]
    omega

end Minerva.Experiments.FutureEvidence.TwoCounterWidthBound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.deriv_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.deriv_add

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.hit_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.hit_mono

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.activatedHit_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.activatedHit_mono

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.maxConsume' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.maxConsume

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.K' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.K

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.consume_le_maxConsume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.consume_le_maxConsume

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.maxConsume_le_maxStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.maxConsume_le_maxStep

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.le_gap_consume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.le_gap_consume

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.le_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.le_gap

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.minWin_le_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.minWin_le_width

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.loop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.loop

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.loop_attains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.loop_attains

/-!
# The width-two ceiling is attained for every number of controls

 N5 (report lines 413-447; audit O39 S1; Q76). The source `cycle n M T` has the
controls `0, ..., n - 1` on one directed cycle: the edge from `j` goes to `j - 1 mod n`
(`cyclePrev`), consumes `(M, 0)` and produces `(0, M)`. The sole seed is `(T, n M)` at
control `0`. At control `j` the exact basis is

`p j = (T + j M, (n - j) M)` and `q j = (T + (n + j) M, 0)`.

The proof is the `loop_attains` pattern. The family is upper-inclusive under `pred`
(`win_mem_up`), and every listed point wins by an explicit backward chain
(`win_back`): `p j` reaches the seed in `j` steps, and `q j` reaches `p (n - 1)` in
`j + 1` steps. So every control is W2, and the point `q (n - 1) = (T + (2 n - 1) M, 0)`
is a minimal winning marking at control `n - 1`. Under `n M ≤ T` the seed bound is
`maxSeed = T`, and `maxStep = M` for `1 ≤ n`, so this point meets the ceiling
`T + (2 n - 1) M` of `minWin_le_width`. At `n = 1` and `T = M` the source is `loop M`.

The `k`-point variant of the report (seed `(T, (k - 1) n M)`, ceiling `T + (n k - 1) M`)
is not part of this file: the lane has no Wk ceiling theorem to compare against, only
`le_gap` with the total basis size.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterWidthBound

open TwoCounterBackwardBasis TwoCounterActivation TwoCounterScalar TwoCounterChart
  TwoCounterPathBound

/-! ## The attaining cycle -/

/-- The next control toward the seed: `j - 1 mod n`. -/
def cyclePrev {n : Nat} (j : Fin n) : Fin n :=
  ⟨(j.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

/-- The `n`-control cycle (report lines 415-432): each edge `j → j - 1 mod n` consumes
`(M, 0)` and produces `(0, M)`; the sole seed is `(T, n M)` at control `0`. -/
abbrev cycle (n M T : Nat) : Source :=
  ⟨n, (List.finRange n).map fun j => ⟨j, cyclePrev j, (M, 0), (0, M)⟩,
    fun v => if v.val = 0 then [(T, n * M)] else []⟩

private theorem prev_val {n : Nat} (j : Fin n) :
    (cyclePrev j).val = if j.val = 0 then n - 1 else j.val - 1 := by
  have hj := j.isLt
  change (j.val + n - 1) % n = _
  split
  · rename_i h
    rw [h, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · have e : j.val + n - 1 = (j.val - 1) + n := by omega
    rw [e, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private theorem edge_mem {n M T : Nat} (j : Fin n) :
    (⟨j, cyclePrev j, (M, 0), (0, M)⟩ : Edge n) ∈ (cycle n M T).edges :=
  List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩

/-- One backward step: a win at `cyclePrev j` with `M` moved from the first to the
second coordinate gives a win at `j`. -/
private theorem win_back {n M T : Nat} (j : Fin n) {x : Nat × Nat} (hx : M ≤ x.1)
    (w : Win (cycle n M T) (cyclePrev j) (x.1 - M, x.2 + M)) : Win (cycle n M T) j x := by
  refine win_of_step _ (c := (j, x)) (d := (cyclePrev j, (x.1 - M, x.2 + M)))
    ⟨_, edge_mem j, rfl, ?_, ?_⟩ w
  · simp only [Prod.le_def]
    omega
  · refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> omega

/-- The first point `p j` wins: it reaches the seed in `j` steps. -/
private theorem win_p {n M T : Nat} :
    ∀ j (h : j < n), Win (cycle n M T) ⟨j, h⟩ (T + j * M, (n - j) * M)
  | 0, h => win_of_covers _ ⟨(T, n * M), by simp, by simp⟩
  | j + 1, h => by
    refine win_back ⟨j + 1, h⟩ (by simp only [Nat.add_mul]; omega) ?_
    have e : cyclePrev ⟨j + 1, h⟩ = ⟨j, by omega⟩ := Fin.ext (by rw [prev_val]; simp)
    rw [e]
    refine win_mono _ (win_p j (by omega)) ?_
    have m := Nat.mul_le_mul_right M (show j + 1 ≤ n by omega)
    simp only [Nat.add_mul, Nat.sub_mul, Nat.one_mul] at m ⊢
    simp only [Prod.le_def]
    omega

/-- The second point `q j` wins: it reaches `p (n - 1)` in `j + 1` steps. -/
private theorem win_q {n M T : Nat} :
    ∀ j (h : j < n), Win (cycle n M T) ⟨j, h⟩ (T + (n + j) * M, 0)
  | 0, h => by
    have m := Nat.mul_le_mul_right M (show 1 ≤ n by omega)
    rw [Nat.one_mul] at m
    refine win_back ⟨0, h⟩ (by simp only [Nat.add_mul]; omega) ?_
    have e : cyclePrev ⟨0, h⟩ = ⟨n - 1, by omega⟩ := Fin.ext (by rw [prev_val]; simp)
    rw [e]
    refine win_mono _ (win_p (n - 1) (by omega)) ?_
    have e1 : n - (n - 1) = 1 := by omega
    have e2 : (n - 1) * M + M = n * M := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [e1, Nat.one_mul]
    simp only [Prod.le_def, Nat.add_zero]
    omega
  | j + 1, h => by
    refine win_back ⟨j + 1, h⟩ (by simp only [Nat.add_mul]; omega) ?_
    have e : cyclePrev ⟨j + 1, h⟩ = ⟨j, by omega⟩ := Fin.ext (by rw [prev_val]; simp)
    rw [e]
    refine win_mono _ (win_q j (by omega)) ?_
    simp only [Prod.le_def, Nat.add_mul, Nat.one_mul]
    omega

/-- The two-point family of the cycle. -/
private def basis (n M T : Nat) (v : Fin n) : List (Nat × Nat) :=
  [(T + v.val * M, (n - v.val) * M), (T + (n + v.val) * M, 0)]

/-- Seeds and edge predecessors of the family lie above the family. -/
private theorem upperIncl_basis {n M T : Nat} : UpperIncl (cycle n M T) (basis n M T) := by
  refine ⟨fun v s mem => ?_, fun e mem t ht => ?_⟩
  · change s ∈ (if v.val = 0 then [(T, n * M)] else []) at mem
    split at mem
    · rename_i h0
      rw [List.mem_singleton.1 mem]
      refine ⟨_, List.mem_cons_self, ?_⟩
      simp only [h0, Nat.zero_mul, Nat.add_zero, Nat.sub_zero, le_refl]
    · cases mem
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 mem
    obtain ⟨k, hk⟩ := j
    have pv := prev_val (⟨k, hk⟩ : Fin n)
    change t ∈ [(T + (cyclePrev ⟨k, hk⟩).val * M, (n - (cyclePrev ⟨k, hk⟩).val) * M),
      (T + (n + (cyclePrev ⟨k, hk⟩).val) * M, 0)] at ht
    rw [pv] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    change ∃ c ∈ basis n M T ⟨k, hk⟩, c ≤ (M, 0) + (t - (0, M))
    simp only [basis, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left]
    split at ht
    · rename_i h0
      subst h0
      right
      have e1 : (n - 1) * M + M = n * M := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rcases ht with rfl | rfl <;>
        simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Nat.add_mul, Nat.zero_mul] <;> omega
    · rename_i h0
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have m := Nat.mul_le_mul_right M (show k' + 1 ≤ n by omega)
      simp only [Nat.add_sub_cancel] at ht
      rcases ht with rfl | rfl
      · left
        simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Nat.add_mul, Nat.sub_mul, Nat.one_mul] at m ⊢
        omega
      · right
        simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Nat.add_mul, Nat.one_mul]
        omega

/-- Every control of the cycle is W2; the winning set is the upward closure of
`{(T + j M, (n - j) M), (T + (n + j) M, 0)}` at control `j`; the point
`(T + (2 n - 1) M, 0)` is a minimal winning marking at control `n - 1`; and under
`n M ≤ T` it meets the ceiling `T + (2 n - 1) M` of `minWin_le_width`. -/
theorem cycle_attains {n M T : Nat} (hn : 1 ≤ n) (hT : n * M ≤ T) :
    (∀ v, W2At (cycle n M T) v) ∧
      (∀ v, WinSet (cycle n M T) v = Up (cycle n M T)
        (fun v => [(T + v.val * M, (n - v.val) * M), (T + (n + v.val) * M, 0)]) v) ∧
      MinWin (cycle n M T) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (T + (2 * n - 1) * M, 0) ∧
      maxSeed (cycle n M T) + (2 * (cycle n M T).n - 1) * maxStep (cycle n M T) =
        T + (2 * n - 1) * M := by
  have exact : ∀ v, WinSet (cycle n M T) v = Up (cycle n M T) (basis n M T) v := by
    intro v
    refine Set.ext fun x => ⟨win_mem_up upperIncl_basis, fun ⟨c, hc, le⟩ => ?_⟩
    simp only [basis, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact win_mono _ (win_p v.val v.isLt) le
    · exact win_mono _ (win_q v.val v.isLt) le
  have e2 : n + (n - 1) = 2 * n - 1 := by omega
  refine ⟨fun v => Or.inr (Or.inr ⟨(T + v.val * M, (n - v.val) * M),
    (T + (n + v.val) * M, 0), ?_⟩), exact, ⟨?_, fun y w le => ?_⟩, ?_⟩
  · rw [exact v]
    ext x
    simp [Up, basis]
  · have := win_q (n := n) (M := M) (T := T) (n - 1) (by omega)
    rwa [e2] at this
  · obtain ⟨c, hc, le'⟩ := win_mem_up upperIncl_basis w
    simp only [basis, List.mem_cons, List.not_mem_nil, or_false] at hc
    have e1 : n - (n - 1) = 1 := by omega
    rcases hc with rfl | rfl
    · simp only [e1, Nat.one_mul, Prod.le_def] at le le'
      have hM : M = 0 := by omega
      subst hM
      simp only [Nat.mul_zero, Nat.add_zero] at le le'
      exact Prod.ext (by omega) (by omega)
    · rw [e2] at le'
      simp only [Prod.le_def] at le le'
      exact Prod.ext (by omega) (by omega)
  · have seed : maxSeed (cycle n M T) = T := by
      refine Nat.le_antisymm (foldr_le fun x hx => ?_) ?_
      · obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
        change s ∈ (if v.val = 0 then [(T, n * M)] else []) at hs
        split at hs
        · rw [List.mem_singleton.1 hs]
          exact Nat.max_le.2 ⟨le_rfl, hT⟩
        · cases hs
      · exact (seed_le (S := cycle n M T) (v := ⟨0, show 0 < n by omega⟩) (s := (T, n * M))
          (by simp)).1
    have step : maxStep (cycle n M T) = M := by
      refine Nat.le_antisymm (foldr_le fun x hx => ?_) ?_
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
        simp
      · exact (consume_le (edge_mem (n := n) (M := M) (T := T) ⟨0, show 0 < n by omega⟩)).1
    rw [seed, step]

end Minerva.Experiments.FutureEvidence.TwoCounterWidthBound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.cyclePrev' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.cyclePrev

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.cycle' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.cycle

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.cycle_attains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterWidthBound.cycle_attains
