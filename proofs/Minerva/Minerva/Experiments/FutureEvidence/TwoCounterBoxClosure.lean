import Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis

/-!
# Box closure hits for two-counter sources

Coordinate minima exist, so Theorem D holds without a supplied `IsMinima` premise.
`Deriv` labels form the least closed family. A capped closure over finite labels
is computed by iteration with a proved fuel bound. A capped hit is always a real
box hit. The converse holds when every derivable label lies below the cap. A cap
that bounds only the consumes and the seeds is not sufficient: a clamped label
can lose value on a decreasing edge (see the examples). Exact infinity tags
(Theorem E) are not part of this file.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure

open TwoCounterBackwardBasis

variable (S : Source)

/-! ## Coordinate minima -/

theorem exists_minima_at (v : Fin S.n) : ∃ p : Nat × Nat, IsMinima S (fun _ => p) v := by
  classical
  by_cases c : Coreachable S v
  · have h1 : ∃ k, ∃ x ∈ WinSet S v, x.1 = k :=
      let ⟨x, hx⟩ := c; ⟨x.1, x, hx, rfl⟩
    have h2 : ∃ k, ∃ x ∈ WinSet S v, x.2 = k :=
      let ⟨x, hx⟩ := c; ⟨x.2, x, hx, rfl⟩
    exact ⟨(Nat.find h1, Nat.find h2),
      fun x hx => ⟨Nat.find_min' h1 ⟨x, hx, rfl⟩, Nat.find_min' h2 ⟨x, hx, rfl⟩⟩,
      fun _ => ⟨Nat.find_spec h1, Nat.find_spec h2⟩⟩
  · exact ⟨(0, 0), fun x hx => absurd ⟨x, hx⟩ c, fun h => absurd h c⟩

/-- Coordinate minima exist at every control. -/
theorem exists_minima : ∃ l : Fin S.n → Nat × Nat, ∀ v, IsMinima S l v :=
  ⟨fun v => Classical.choose (exists_minima_at S v),
    fun v => Classical.choose_spec (exists_minima_at S v)⟩

/-- Theorem D under the all-control promise, with the minima constructed. -/
theorem theoremD_of_w2 (w2 : ∀ v, W2At S v) :
    ∃ l : Fin S.n → Nat × Nat, (∀ v, IsMinima S l v) ∧
      ∀ r z, Win S r (l r + z) ↔ Hit (normalize S l) r z :=
  let ⟨l, m⟩ := exists_minima S
  ⟨l, m, fun r z => win_iff_hit_of_w2 m w2 r z⟩

/-- Theorem D for one root, with width two only on its graph-forward cone. -/
theorem theoremD_of_cone {r : Fin S.n} (cone : ∀ v, Reach S r v → W2At S v) :
    ∃ l : Fin S.n → Nat × Nat, (∀ v, IsMinima S l v) ∧
      ∀ z, Win S r (l r + z) ↔ Hit (normalize S l) r z :=
  let ⟨l, m⟩ := exists_minima S
  ⟨l, m, fun z => win_iff_hit m cone z⟩

/-! ## Least closed family -/

/-- A family of label sets that contains the start and is closed under transfer and join. -/
def Closed (r : Fin S.n) (z : Nat × Nat) (F : Fin S.n → Set (Nat × Nat)) : Prop :=
  z ∈ F r ∧ (∀ e ∈ S.edges, ∀ u ∈ F e.src, e.a ≤ u → u - e.a + e.b ∈ F e.dst) ∧
    (∀ v, ∀ u ∈ F v, ∀ u' ∈ F v, u ⊔ u' ∈ F v)

theorem deriv_closed (r : Fin S.n) (z : Nat × Nat) :
    Closed S r z (fun v => {u | Deriv S r z v u}) :=
  ⟨.init, fun e mem _ hu guard => .transfer e hu mem rfl guard,
    fun _ _ hu _ hu' => .join hu hu'⟩

theorem deriv_le_closed {r : Fin S.n} {z : Nat × Nat} {F : Fin S.n → Set (Nat × Nat)}
    (h : Closed S r z F) {v : Fin S.n} {u : Nat × Nat} (d : Deriv S r z v u) : u ∈ F v := by
  induction d with
  | init => exact h.1
  | transfer e _ mem src guard ih =>
    subst src
    exact h.2.1 e mem _ ih guard
  | join _ _ ih ih' => exact h.2.2 _ _ ih _ ih'

/-! ## Finite labels with bottom -/

/-- Label order: `none` is bottom. -/
def LLe : Option (Nat × Nat) → Option (Nat × Nat) → Prop
  | none, _ => True
  | some _, none => False
  | some u, some w => u ≤ w

/-- Label join. -/
def ljoin : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | none, y => y
  | some u, none => some u
  | some u, some w => some (u ⊔ w)

private theorem lle_refl (x : Option (Nat × Nat)) : LLe x x := by
  cases x <;> simp [LLe]

private theorem lle_trans {x y w : Option (Nat × Nat)} (h : LLe x y) (h' : LLe y w) :
    LLe x w := by
  cases x <;> cases y <;> cases w <;> simp_all [LLe]
  exact le_trans h h'

private theorem lle_join_left (x y : Option (Nat × Nat)) : LLe x (ljoin x y) := by
  cases x <;> cases y <;> simp [LLe, ljoin]

private theorem lle_join_right (x y : Option (Nat × Nat)) : LLe y (ljoin x y) := by
  cases x <;> cases y <;> simp [LLe, ljoin]

private theorem join_lle {x y w : Option (Nat × Nat)} (h : LLe x w) (h' : LLe y w) :
    LLe (ljoin x y) w := by
  cases x <;> cases y <;> cases w <;> simp_all [LLe, ljoin]

private theorem lle_foldr_init (l : List (Option (Nat × Nat))) (b : Option (Nat × Nat)) :
    LLe b (l.foldr ljoin b) := by
  induction l with
  | nil => exact lle_refl b
  | cons x l ih => exact lle_trans ih (lle_join_right _ _)

private theorem lle_foldr_mem {l : List (Option (Nat × Nat))} {x : Option (Nat × Nat)}
    (mem : x ∈ l) (b : Option (Nat × Nat)) : LLe x (l.foldr ljoin b) := by
  induction l with
  | nil => cases mem
  | cons y l ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact lle_join_left _ _
    · exact lle_trans (ih mem) (lle_join_right _ _)

private theorem foldr_lle {l : List (Option (Nat × Nat))} {b w : Option (Nat × Nat)}
    (hb : LLe b w) (hl : ∀ x ∈ l, LLe x w) : LLe (l.foldr ljoin b) w := by
  induction l with
  | nil => exact hb
  | cons y l ih =>
    exact join_lle (hl y List.mem_cons_self) (ih fun x mem => hl x (List.mem_cons_of_mem _ mem))

/-- Pointwise family order. -/
def FLe {n : Nat} (F G : Fin n → Option (Nat × Nat)) : Prop := ∀ v, LLe (F v) (G v)

/-! ## Capped closure -/

/-- Componentwise `min` with `(cap, cap)`. -/
def capv (cap : Nat) (x : Nat × Nat) : Nat × Nat := (min cap x.1, min cap x.2)

/-- The capped transfer of edge `e` into control `v`. -/
def contrib (cap : Nat) (F : Fin S.n → Option (Nat × Nat)) (v : Fin S.n) (e : Edge S.n) :
    Option (Nat × Nat) :=
  if e.dst = v then
    match F e.src with
    | some u => if e.a ≤ u then some (capv cap (u - e.a + e.b)) else none
    | none => none
  else none

/-- One synchronous round: join every enabled capped transfer into its destination. -/
def step (cap : Nat) (F : Fin S.n → Option (Nat × Nat)) : Fin S.n → Option (Nat × Nat) :=
  fun v => (S.edges.map (contrib S cap F v)).foldr ljoin (F v)

def init (cap : Nat) (r : Fin S.n) (z : Nat × Nat) : Fin S.n → Option (Nat × Nat) :=
  fun v => if v = r then some (capv cap z) else none

/-- Read a materialized round; absent entries are bottom. -/
def lookup {n : Nat} (labels : List (Option (Nat × Nat))) (v : Fin n) : Option (Nat × Nat) :=
  labels.getD v.val none

theorem lookup_ofFn {n : Nat} (F : Fin n → Option (Nat × Nat)) : lookup (List.ofFn F) = F :=
  funext fun v => by simp [lookup]

/-- Rounds are stored as label lists, so each round is evaluated once. -/
def rounds (cap : Nat) (r : Fin S.n) (z : Nat × Nat) : Nat → List (Option (Nat × Nat))
  | 0 => List.ofFn (init S cap r z)
  | k + 1 => List.ofFn (step S cap (lookup (rounds cap r z k)))

def iter (cap : Nat) (r : Fin S.n) (z : Nat × Nat) (k : Nat) : Fin S.n → Option (Nat × Nat) :=
  lookup (rounds S cap r z k)

theorem iter_zero (cap : Nat) (r : Fin S.n) (z : Nat × Nat) :
    iter S cap r z 0 = init S cap r z :=
  lookup_ofFn _

theorem iter_succ (cap : Nat) (r : Fin S.n) (z : Nat × Nat) (k : Nat) :
    iter S cap r z (k + 1) = step S cap (iter S cap r z k) :=
  lookup_ofFn _

/-- One more than the chain height `n * (2 * cap + 1)`. -/
def fuel (cap : Nat) : Nat := S.n * (2 * cap + 1) + 1

def closure (cap : Nat) (r : Fin S.n) (z : Nat × Nat) : Fin S.n → Option (Nat × Nat) :=
  iter S cap r z (fuel S cap)

def coversLabel (F : Fin S.n → Option (Nat × Nat)) (v : Fin S.n) : Bool :=
  match F v with
  | none => false
  | some u => (S.seeds v).any fun s => decide (s ≤ u)

/-- Some capped closure label covers an actual seed of its control. -/
def cappedHit (cap : Nat) (r : Fin S.n) (z : Nat × Nat) : Bool :=
  (List.finRange S.n).any fun v => coversLabel S (closure S cap r z) v

/-- Capped closedness: start, and every enabled capped transfer. Joins are implicit. -/
def CappedClosed (cap : Nat) (r : Fin S.n) (z : Nat × Nat) (G : Fin S.n → Option (Nat × Nat)) :
    Prop :=
  LLe (some (capv cap z)) (G r) ∧
    ∀ e ∈ S.edges, ∀ u, G e.src = some u → e.a ≤ u →
      LLe (some (capv cap (u - e.a + e.b))) (G e.dst)

variable {S}

private theorem contrib_mono {cap : Nat} {F G : Fin S.n → Option (Nat × Nat)} (h : FLe F G)
    (v : Fin S.n) (e : Edge S.n) : LLe (contrib S cap F v e) (contrib S cap G v e) := by
  unfold contrib
  split
  · have hs := h e.src
    cases hF : F e.src with
    | none => simp [LLe]
    | some u =>
      cases hG : G e.src with
      | none => rw [hF, hG] at hs; exact absurd hs id
      | some w =>
        rw [hF, hG] at hs
        change u ≤ w at hs
        simp only
        split
        · rename_i guard
          rw [if_pos (le_trans guard hs)]
          simp only [LLe, capv, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
            Prod.snd_sub] at hs guard ⊢
          omega
        · simp [LLe]
  · simp [LLe]

theorem step_mono {cap : Nat} {F G : Fin S.n → Option (Nat × Nat)} (h : FLe F G) :
    FLe (step S cap F) (step S cap G) := by
  intro v
  refine foldr_lle (lle_trans (h v) (lle_foldr_init _ _)) fun x mem => ?_
  obtain ⟨e, mem', rfl⟩ := List.mem_map.mp mem
  exact lle_trans (contrib_mono h v e) (lle_foldr_mem (List.mem_map_of_mem mem') _)

theorem step_inflationary (cap : Nat) (F : Fin S.n → Option (Nat × Nat)) :
    FLe F (step S cap F) :=
  fun _ => lle_foldr_init _ _

theorem step_le_of_cappedClosed {cap : Nat} {r : Fin S.n} {z : Nat × Nat}
    {G : Fin S.n → Option (Nat × Nat)} (h : CappedClosed S cap r z G) : FLe (step S cap G) G := by
  intro v
  refine foldr_lle (lle_refl _) fun x mem => ?_
  obtain ⟨e, mem', rfl⟩ := List.mem_map.mp mem
  unfold contrib
  split
  · rename_i dst
    cases hG : G e.src with
    | none => simp [LLe]
    | some u =>
      simp only
      split
      · rename_i guard
        have := h.2 e mem' u hG guard
        rwa [dst] at this
      · simp [LLe]
  · simp [LLe]

theorem iter_le {cap : Nat} {r : Fin S.n} {z : Nat × Nat} {G : Fin S.n → Option (Nat × Nat)}
    (hi : FLe (init S cap r z) G) (hs : FLe (step S cap G) G) (k : Nat) :
    FLe (iter S cap r z k) G := by
  induction k with
  | zero => rw [iter_zero]; exact hi
  | succ k ih =>
    rw [iter_succ]
    exact fun v => lle_trans (step_mono ih v) (hs v)

/-- The capped closure lies below every capped-closed family. -/
theorem closure_le {cap : Nat} {r : Fin S.n} {z : Nat × Nat} {G : Fin S.n → Option (Nat × Nat)}
    (h : CappedClosed S cap r z G) : FLe (closure S cap r z) G := by
  refine iter_le (fun v => ?_) (step_le_of_cappedClosed h) _
  unfold init
  split
  · rename_i same; subst same; exact h.1
  · simp [LLe]

/-! ### Chain height -/

private def weight : Option (Nat × Nat) → Nat
  | none => 0
  | some u => u.1 + u.2 + 1

private def pot {n : Nat} (F : Fin n → Option (Nat × Nat)) : Nat :=
  ((List.finRange n).map fun v => weight (F v)).sum

private theorem weight_le {x y : Option (Nat × Nat)} (h : LLe x y) : weight x ≤ weight y := by
  cases x <;> cases y <;> simp_all [LLe, weight, Prod.le_def]
  omega

private theorem weight_lt {x y : Option (Nat × Nat)} (h : LLe x y) (ne : x ≠ y) :
    weight x < weight y := by
  cases x with
  | none => cases y <;> simp_all [weight]
  | some u =>
    cases y with
    | none => exact absurd h id
    | some w =>
      simp only [LLe, weight, Prod.le_def] at h ⊢
      have : u ≠ w := fun e => ne (by rw [e])
      have : u.1 ≠ w.1 ∨ u.2 ≠ w.2 := by
        by_contra both
        exact this (Prod.ext (by omega) (by omega))
      omega

private theorem sum_le_sum {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun b mem => h b (List.mem_cons_of_mem _ mem))

private theorem sum_lt_sum {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a)
    {b : α} (mem : b ∈ l) (lt : f b < g b) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => cases mem
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have rest := sum_le_sum l f g fun c m => h c (List.mem_cons_of_mem _ m)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.add_lt_add_of_lt_of_le lt rest
    · exact Nat.add_lt_add_of_le_of_lt (h a List.mem_cons_self)
        (ih (fun c m => h c (List.mem_cons_of_mem _ m)) mem)

private theorem sum_le_length {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih fun b mem => h b (List.mem_cons_of_mem _ mem)
    have := h a List.mem_cons_self
    omega

private theorem pot_lt {n : Nat} {F G : Fin n → Option (Nat × Nat)} (h : FLe F G) (ne : F ≠ G) :
    pot F < pot G := by
  have : ∃ v, F v ≠ G v := by
    by_contra all
    exact ne (funext fun v => by
      by_contra d
      exact all ⟨v, d⟩)
  obtain ⟨v, d⟩ := this
  exact sum_lt_sum _ _ _ (fun w _ => weight_le (h w)) (List.mem_finRange v) (weight_lt (h v) d)

private def Bounded (cap : Nat) {n : Nat} (F : Fin n → Option (Nat × Nat)) : Prop :=
  ∀ v, LLe (F v) (some (cap, cap))

private theorem weight_bound {cap : Nat} {x : Option (Nat × Nat)} (h : LLe x (some (cap, cap))) :
    weight x ≤ 2 * cap + 1 := by
  cases x with
  | none => simp [weight]
  | some u =>
    simp only [LLe, weight, Prod.le_def] at h ⊢
    omega

private theorem pot_le {cap n : Nat} {F : Fin n → Option (Nat × Nat)} (h : Bounded cap F) :
    pot F ≤ n * (2 * cap + 1) := by
  have := sum_le_length (List.finRange n) (fun v => weight (F v)) (2 * cap + 1) fun v _ =>
    weight_bound (h v)
  rwa [List.length_finRange] at this

private theorem bounded_iter (cap : Nat) (r : Fin S.n) (z : Nat × Nat) (k : Nat) :
    Bounded cap (iter S cap r z k) := by
  induction k with
  | zero =>
    intro v
    rw [iter_zero]
    simp only [init]
    split
    · simp only [LLe, capv, Prod.le_def]; omega
    · simp [LLe]
  | succ k ih =>
    intro v
    rw [iter_succ]
    refine foldr_lle (ih v) fun x mem => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
    unfold contrib
    split
    · split
      · split
        · simp only [LLe, capv, Prod.le_def]; omega
        · simp [LLe]
      · simp [LLe]
    · simp [LLe]

private theorem pot_grows (cap : Nat) (r : Fin S.n) (z : Nat × Nat) :
    ∀ k, (∀ j < k, iter S cap r z j ≠ iter S cap r z (j + 1)) → k ≤ pot (iter S cap r z k) := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro h
    have a := ih fun j lt => h j (Nat.lt_succ_of_lt lt)
    have hk := h k (Nat.lt_succ_self k)
    rw [iter_succ] at hk
    have b := pot_lt (step_inflationary cap (iter S cap r z k)) hk
    rw [iter_succ]
    omega

private theorem iter_stays {cap : Nat} {r : Fin S.n} {z : Nat × Nat} {j : Nat}
    (h : iter S cap r z j = iter S cap r z (j + 1)) : ∀ m, iter S cap r z (j + m) = iter S cap r z j := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    show iter S cap r z ((j + m) + 1) = _
    rw [iter_succ, ih, ← iter_succ]
    exact h.symm

/-- The capped closure is a fixed point of `step` within the fuel bound. -/
theorem closure_stable (cap : Nat) (r : Fin S.n) (z : Nat × Nat) :
    step S cap (closure S cap r z) = closure S cap r z := by
  have : ∃ j < fuel S cap, iter S cap r z j = iter S cap r z (j + 1) := by
    by_contra none
    have all : ∀ j < fuel S cap, iter S cap r z j ≠ iter S cap r z (j + 1) :=
      fun j lt eq => none ⟨j, lt, eq⟩
    have := pot_grows cap r z _ all
    have := pot_le (bounded_iter cap r z (fuel S cap))
    simp only [fuel] at *
    omega
  obtain ⟨j, lt, eq⟩ := this
  have stay := iter_stays eq (fuel S cap - j)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt lt)] at stay
  unfold closure
  rw [stay, ← iter_succ]
  exact eq.symm

theorem init_le_closure (cap : Nat) (r : Fin S.n) (z : Nat × Nat) :
    FLe (init S cap r z) (closure S cap r z) := by
  have : ∀ k, FLe (init S cap r z) (iter S cap r z k) := by
    intro k
    induction k with
    | zero => rw [iter_zero]; exact fun v => lle_refl _
    | succ k ih =>
      rw [iter_succ]
      exact fun v => lle_trans (ih v) (step_inflationary cap _ v)
  exact this _

/-- The capped closure is capped-closed. -/
theorem closure_cappedClosed (cap : Nat) (r : Fin S.n) (z : Nat × Nat) :
    CappedClosed S cap r z (closure S cap r z) := by
  refine ⟨?_, fun e mem u hu guard => ?_⟩
  · have := init_le_closure cap r z r
    simpa [init] using this
  · have h := lle_foldr_mem (List.mem_map_of_mem (f := contrib S cap (closure S cap r z) e.dst)
      mem) (closure S cap r z e.dst)
    change LLe _ (step S cap (closure S cap r z) e.dst) at h
    rw [closure_stable] at h
    simpa [contrib, hu, guard] using h

/-! ### Soundness of capped hits -/

private def DomAt (r : Fin S.n) (z : Nat × Nat) (v : Fin S.n) (o : Option (Nat × Nat)) : Prop :=
  ∀ w, o = some w → ∃ u, Deriv S r z v u ∧ w ≤ u

private theorem domAt_join {r : Fin S.n} {z : Nat × Nat} {v : Fin S.n} {x y : Option (Nat × Nat)}
    (hx : DomAt r z v x) (hy : DomAt r z v y) : DomAt r z v (ljoin x y) := by
  intro w eq
  cases x with
  | none => exact hy w eq
  | some a =>
    cases y with
    | none => exact hx w eq
    | some b =>
      obtain ⟨u, du, le⟩ := hx a rfl
      obtain ⟨u', du', le'⟩ := hy b rfl
      simp only [ljoin, Option.some.injEq] at eq
      subst eq
      exact ⟨u ⊔ u', .join du du', sup_le_sup le le'⟩

private theorem domAt_foldr {r : Fin S.n} {z : Nat × Nat} {v : Fin S.n}
    {l : List (Option (Nat × Nat))} {b : Option (Nat × Nat)} (hb : DomAt r z v b)
    (hl : ∀ x ∈ l, DomAt r z v x) : DomAt r z v (l.foldr ljoin b) := by
  induction l with
  | nil => exact hb
  | cons y l ih =>
    exact domAt_join (hl y List.mem_cons_self) (ih fun x mem => hl x (List.mem_cons_of_mem _ mem))

private theorem domAt_iter (cap : Nat) (r : Fin S.n) (z : Nat × Nat) :
    ∀ k v, DomAt r z v (iter S cap r z k v) := by
  intro k
  induction k with
  | zero =>
    intro v w eq
    rw [iter_zero] at eq
    simp only [init] at eq
    split at eq
    · rename_i same
      subst same
      simp only [Option.some.injEq] at eq
      subst eq
      exact ⟨z, .init, by simp only [capv, Prod.le_def]; omega⟩
    · cases eq
  | succ k ih =>
    intro v
    rw [iter_succ]
    refine domAt_foldr (ih v) fun x mem => ?_
    obtain ⟨e, mem', rfl⟩ := List.mem_map.mp mem
    intro w eq
    unfold contrib at eq
    split at eq
    · rename_i dst
      subst dst
      cases hF : iter S cap r z k e.src with
      | none => rw [hF] at eq; cases eq
      | some a =>
        rw [hF] at eq
        simp only at eq
        split at eq
        · rename_i guard
          simp only [Option.some.injEq] at eq
          subst eq
          obtain ⟨u, du, le⟩ := ih e.src a hF
          refine ⟨u - e.a + e.b, .transfer e du mem' rfl (le_trans guard le), ?_⟩
          simp only [capv, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
            Prod.snd_sub] at le guard ⊢
          omega
        · cases eq
    · cases eq

private theorem cappedHit_spec {cap : Nat} {r : Fin S.n} {z : Nat × Nat} :
    cappedHit S cap r z = true ↔
      ∃ v w, closure S cap r z v = some w ∧ ∃ s ∈ S.seeds v, s ≤ w := by
  unfold cappedHit coversLabel
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, h⟩
    split at h
    · cases h
    · rename_i w eq
      simp only [List.any_eq_true, decide_eq_true_eq] at h
      exact ⟨v, w, eq, h⟩
  · rintro ⟨v, w, eq, h⟩
    refine ⟨v, ?_⟩
    rw [eq]
    simpa only [List.any_eq_true, decide_eq_true_eq] using h

/-- A capped hit is a real box hit, for every cap. -/
theorem hit_of_cappedHit {cap : Nat} {r : Fin S.n} {z : Nat × Nat}
    (h : cappedHit S cap r z = true) : Hit S r z := by
  obtain ⟨v, w, eq, s, mem, le⟩ := cappedHit_spec.mp h
  obtain ⟨u, du, le'⟩ := domAt_iter cap r z (fuel S cap) v w eq
  exact ⟨v, u, du, s, mem, le_trans le le'⟩

private theorem capv_of_le {cap : Nat} {x : Nat × Nat} (h : x ≤ (cap, cap)) : capv cap x = x := by
  simp only [capv, Prod.le_def] at h ⊢
  ext <;> simp <;> omega

/-- Exactness when every derivable label lies below the cap. -/
theorem cappedHit_iff_of_bounded {cap : Nat} {r : Fin S.n} {z : Nat × Nat}
    (hb : ∀ v u, Deriv S r z v u → u ≤ (cap, cap)) : cappedHit S cap r z = true ↔ Hit S r z := by
  refine ⟨hit_of_cappedHit, fun ⟨v, u, d, s, mem, le⟩ => ?_⟩
  have key : ∀ {v u}, Deriv S r z v u → LLe (some u) (closure S cap r z v) := by
    intro v u d
    induction d with
    | init =>
      have := (closure_cappedClosed cap r z).1
      rwa [capv_of_le (hb _ _ .init)] at this
    | transfer e d mem src guard ih =>
      subst src
      cases hC : closure S cap r z e.src with
      | none => rw [hC] at ih; exact absurd ih id
      | some w =>
        rw [hC] at ih
        change _ ≤ w at ih
        have := (closure_cappedClosed cap r z).2 e mem w hC (le_trans guard ih)
        refine lle_trans ?_ this
        have bound := hb _ _ (.transfer e d mem rfl guard)
        simp only [LLe, capv, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub] at ih guard bound ⊢
        omega
    | join _ _ ih ih' =>
      rename_i v' a b _ _
      cases hC : closure S cap r z v' with
      | none => rw [hC] at ih; exact absurd ih id
      | some w =>
        rw [hC] at ih ih'
        exact sup_le ih ih'
  have k := key d
  cases hC : closure S cap r z v with
  | none => rw [hC] at k; exact absurd k id
  | some w =>
    rw [hC] at k
    exact cappedHit_spec.mpr ⟨v, w, hC, s, mem, le_trans le k⟩

/-! ## Decision corollaries -/

/-- A positive capped answer on the normalized source wins, for every cap. -/
theorem win_of_cappedHit_normalize {l : Fin S.n → Nat × Nat} (m : ∀ v, IsMinima S l v)
    {r : Fin S.n} (cone : ∀ v, Reach S r v → W2At S v) {cap : Nat} {z : Nat × Nat}
    (h : cappedHit (normalize S l) cap r z = true) : Win S r (l r + z) :=
  (win_iff_hit m cone z).2 (hit_of_cappedHit h)

/-- Under the forward-cone promise and a cap above every derivable label, the capped
closure decides winning. -/
theorem win_iff_cappedHit_of_bounded {l : Fin S.n → Nat × Nat} (m : ∀ v, IsMinima S l v)
    {r : Fin S.n} (cone : ∀ v, Reach S r v → W2At S v) {cap : Nat} {z : Nat × Nat}
    (hb : ∀ v u, Deriv (normalize S l) r z v u → u ≤ (cap, cap)) :
    Win S r (l r + z) ↔ cappedHit (normalize S l) cap r z = true :=
  (win_iff_hit m cone z).trans (cappedHit_iff_of_bounded hb).symm

end Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.exists_minima_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.exists_minima_at

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.exists_minima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.exists_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.theoremD_of_w2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.theoremD_of_w2

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.theoremD_of_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.theoremD_of_cone

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.Closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.Closed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.deriv_closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.deriv_closed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.deriv_le_closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.deriv_le_closed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.LLe' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.LLe

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.ljoin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.ljoin

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.FLe' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.FLe

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.capv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.capv

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.contrib' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.contrib

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.step

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.init' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.init

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.lookup

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.lookup_ofFn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.lookup_ofFn

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.rounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.rounds

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.iter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.iter

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.iter_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.iter_zero

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.iter_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.iter_succ

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.fuel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.fuel

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.closure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.closure

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.coversLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.coversLabel

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.cappedHit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.cappedHit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.CappedClosed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.CappedClosed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.step_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.step_mono

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.step_inflationary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.step_inflationary

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.step_le_of_cappedClosed' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.step_le_of_cappedClosed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.iter_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.iter_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.closure_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.closure_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.closure_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.closure_stable

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.init_le_closure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.init_le_closure

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.closure_cappedClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.closure_cappedClosed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.hit_of_cappedHit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.hit_of_cappedHit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.cappedHit_iff_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.cappedHit_iff_of_bounded

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.win_of_cappedHit_normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.win_of_cappedHit_normalize

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.win_iff_cappedHit_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure.win_iff_cappedHit_of_bounded
