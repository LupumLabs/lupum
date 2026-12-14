import Lupum.Order.CheckpointCritical

/-!
# Capped checkpoint potential

, H1. Minimize over the site and all ordinary sites to its right.
On finite chains this gives the same cap as the first such ordinary site.
-/

namespace Lupum.Order.Checkpoint

open OrderDual

variable {α : Type} [LinearOrder α] {O : α → Prop} {G : α → α → Prop}
  {i j u v x y s t : α} {k b : ℕ}

theorem Path.reverse (path : Path G x y k) :
    Path (α := αᵒᵈ) (flip G) (toDual y) (toDual x) k := by
  induction path with
  | nil => exact .nil _
  | cons lt edge _ ih => exact ih.append (.cons lt edge (.nil _))

private theorem reverse_distance_le (G : α → α → Prop) (x y : α) (b : ℕ) :
    distance (α := αᵒᵈ) (flip G) (toDual y) b (toDual x) ≤ distance G x b y := by
  rcases distance_spec G x b y with eq | path
  · exact distance_le (.inl eq)
  · exact distance_le (.inr path.reverse)

theorem reverse_distance (G : α → α → Prop) (x y : α) (b : ℕ) :
    distance (α := αᵒᵈ) (flip G) (toDual y) b (toDual x) = distance G x b y :=
  le_antisymm (reverse_distance_le G x y b)
    (reverse_distance_le (α := αᵒᵈ) (flip G) (toDual y) (toDual x) b)

theorem Legal.reverse (legal : Legal O G) : Legal (α := αᵒᵈ) O (flip G) :=
  fun _ _ _ _ lt cov edge => legal lt ⟨cov.2, cov.1⟩ edge

/-- Shorten the crossing edge and discard the preceding prefix. -/
private theorem Path.shorten_start (path : Path G x y k) (legal : Legal O G)
    (ord : O u) (left : x ≤ u) (right : u ≤ y) : ∃ l ≤ k, Path G u y l := by
  induction path with
  | nil a =>
    obtain rfl := le_antisymm right left
    exact ⟨0, le_rfl, .nil _⟩
  | @cons a c z n lt edge tail ih =>
    rcases lt_or_ge u c with uc | cu
    · have cov : Covers O u c a c :=
        ⟨left.eq_or_lt.imp id (fun h => ⟨h, ord⟩), .inl rfl⟩
      exact ⟨_, le_rfl, .cons uc (legal uc cov edge) tail⟩
    · obtain ⟨l, le, rest⟩ := ih cu right
      exact ⟨l, Nat.le_succ_of_le le, rest⟩

theorem distance_pos (ne : x ≠ y) : 1 ≤ distance G x b y := by
  by_contra! small
  rcases distance_spec G x b y with sentinel | path
  · omega
  rw [show distance G x b y = 0 by omega] at path
  cases path
  exact ne rfl

theorem Refuses.distance_gap (h : Refuses G x y b) (v : α) :
    b + 1 ≤ distance G x b v + distance G v b y := by
  rcases distance_spec G x b v with sentinel | pre
  · omega
  rcases distance_spec G v b y with sentinel | post
  · omega
  exact Nat.le_of_not_gt (fun lt => h _ (Nat.le_of_lt_succ lt) (pre.append post))

variable [BoundedOrder α]

theorem Legal.suffix_mono (legal : Legal O G) (ou : O u) (vu : v ≤ u) :
    distance G u b ⊤ ≤ distance G v b ⊤ := by
  rcases distance_spec G v b ⊤ with eq | path
  · exact distance_le (.inl eq)
  obtain ⟨l, le, shortened⟩ := path.shorten_start legal ou vu le_top
  exact (distance_le (.inr shortened)).trans le

theorem Legal.prefix_mono (legal : Legal O G) (ou : O u) (uv : u ≤ v) :
    distance G ⊥ b u ≤ distance G ⊥ b v := by
  rw [← reverse_distance G ⊥ u, ← reverse_distance G ⊥ v]
  exact legal.reverse.suffix_mono ou uv

/-- Every ordinary site after a critical start has larger prefix distance. -/
theorem MinimalForbidden.later (root : MinimalForbidden O G s t)
    (legal : Legal O G) (refuse : Refuses G ⊥ ⊤ b) (crit : Critical G ⊥ ⊤ b s t)
    (ou : O u) (su : s < u) : distance G ⊥ b s < distance G ⊥ b u := by
  have := critical_iff_distance.mp crit
  rcases lt_or_ge u t with ut | tu
  · have edge : G u t := by
      by_contra fail
      exact su.ne' (root.minimal ut ⟨.inr ⟨su, ou⟩, .inl rfl⟩ fail).1
    have := distance_compatible G ⊥ b ut edge
    have := refuse.distance_gap t
    omega
  · have := legal.suffix_mono (b := b) ou tu
    have := refuse.distance_gap u
    omega

private def candidate (O : α → Prop) (G : α → α → Prop) (b : ℕ) (i : α) (k : ℕ) :=
  k = (if i = ⊤ then b + 1 else b) ∨ k = distance G ⊥ b i ∨
    ∃ u, i ≤ u ∧ O u ∧ k = distance G ⊥ b u

open scoped Classical in
/-- The target alone escapes clipping at the budget. -/
noncomputable def potential (O : α → Prop) (G : α → α → Prop) (b : ℕ) (i : α) : ℕ :=
  Nat.find (show ∃ k, candidate O G b i k from ⟨_, .inl rfl⟩)

private theorem potential_le (h : candidate O G b i k) : potential O G b i ≤ k := by
  classical
  exact Nat.find_min' (p := candidate O G b i) ⟨_, .inl rfl⟩ h

private theorem le_potential (cap : k ≤ if i = ⊤ then b + 1 else b)
    (self : k ≤ distance G ⊥ b i)
    (later : ∀ u, i ≤ u → O u → k ≤ distance G ⊥ b u) : k ≤ potential O G b i := by
  classical
  have spec : candidate O G b i (potential O G b i) :=
    Nat.find_spec (p := candidate O G b i) ⟨_, .inl rfl⟩
  rcases spec with eq | eq | ⟨u, iu, ou, eq⟩
  · exact cap.trans_eq eq.symm
  · exact self.trans_eq eq.symm
  · exact (later u iu ou).trans_eq eq.symm

theorem potential_le_distance : potential O G b i ≤ distance G ⊥ b i :=
  potential_le (.inr (.inl rfl))

theorem potential_bot : potential O G b ⊥ = 0 :=
  Nat.eq_zero_of_le_zero (potential_le_distance.trans (distance_le (.inr (.nil _))))

theorem Refuses.potential_top (h : Refuses G ⊥ ⊤ b) : potential O G b ⊤ = b + 1 := by
  have eq := refuses_iff_distance.mp h
  refine le_antisymm (potential_le_distance.trans_eq eq) (le_potential (by simp) eq.ge ?_)
  intro u hu _
  rw [top_le_iff.mp hu, eq]

theorem potential_pos (pos : 0 < b) (lo : ⊥ < i) : 0 < potential O G b i :=
  le_potential (by split <;> omega) (distance_pos lo.ne)
    (fun _ iu _ => distance_pos (lo.trans_le iu).ne)

theorem potential_le_budget (hi : i < ⊤) : potential O G b i ≤ b :=
  potential_le (.inl (by simp [hi.ne]))

theorem potential_interior (pos : 0 < b) (lo : ⊥ < i) (hi : i < ⊤) :
    1 ≤ potential O G b i ∧ potential O G b i ≤ b :=
  ⟨potential_pos pos lo, potential_le_budget hi⟩

/-- The first ordinary site weakly to the right attains the ordinary minimum. -/
theorem potential_eq_next [Finite α] (legal : Legal O G) (top : O ⊤) (hi : i < ⊤) :
    ∃ r, i ≤ r ∧ O r ∧ (∀ u, i ≤ u → O u → r ≤ u) ∧
      potential O G b i = min b (min (distance G ⊥ b i) (distance G ⊥ b r)) := by
  obtain ⟨r, ⟨ir, ord⟩, first⟩ :=
    (Set.toFinite {u | i ≤ u ∧ O u}).exists_minimal ⟨⊤, le_top, top⟩
  have least : ∀ u, i ≤ u → O u → r ≤ u :=
    fun u iu ou => le_total r u |>.elim id (first ⟨iu, ou⟩)
  refine ⟨r, ir, ord, least, le_antisymm ?_ ?_⟩
  · exact le_min (potential_le_budget hi)
      (le_min potential_le_distance (potential_le (.inr (.inr ⟨r, ir, ord, rfl⟩))))
  · refine le_potential (by simp [hi.ne]) (min_le_of_right_le (min_le_left ..)) ?_
    exact fun u iu ou => min_le_of_right_le (min_le_of_right_le
      (legal.prefix_mono ord (least u iu ou)))

theorem potential_mono (legal : Legal O G) (ij : i ≤ j) (ord : O i ∨ O j) :
    potential O G b i ≤ potential O G b j := by
  have self : potential O G b i ≤ distance G ⊥ b j := by
    rcases ord with oi | oj
    · exact potential_le_distance.trans (legal.prefix_mono oi ij)
    · exact potential_le (.inr (.inr ⟨j, ij, oj, rfl⟩))
  refine le_potential ((potential_le (.inl rfl)).trans ?_) self
    (fun u ju ou => potential_le (.inr (.inr ⟨u, ij.trans ju, ou, rfl⟩)))
  split
  · next h => simp [top_le_iff.mp (h ▸ ij : ⊤ ≤ j)]
  · split <;> omega

/-- An ordinary cap before the end shortens the edge. A later cap
also bounds the potential at the end, including when the end is the target. -/
theorem potential_compatible (legal : Legal O G) (b : ℕ) :
    Compatible G (potential O G b) := by
  intro i j ij edge
  apply Nat.sub_le_iff_le_add.mp
  refine le_potential ?_ ?_ ?_
  · have cap : potential O G b j ≤ b + 1 :=
      potential_le_distance.trans (distance_le (.inl rfl))
    split <;> omega
  · exact Nat.sub_le_iff_le_add.mpr
      (potential_le_distance.trans (distance_compatible G ⊥ b ij edge))
  intro u iu ou
  rcases lt_or_ge u j with uj | ju
  · have cov : Covers O u j i j :=
      ⟨iu.eq_or_lt.imp id (fun h => ⟨h, ou⟩), .inl rfl⟩
    exact Nat.sub_le_iff_le_add.mpr
      (potential_le_distance.trans (distance_compatible G ⊥ b uj (legal uj cov edge)))
  · exact (Nat.sub_le ..).trans (potential_le (.inr (.inr ⟨u, ju, ou, rfl⟩)))

omit [BoundedOrder α] in
/-- Any unit-gain potential with the terminal values must jump on a critical pair. -/
theorem Critical.jump {d : α → ℕ} (crit : Critical G x y b s t)
    (compat : Compatible G d) (start : d x = 0) (finish : d y = b + 1) :
    d s + 2 ≤ d t := by
  obtain ⟨p, q, pre, post, len⟩ := crit
  have := pre.bound compat
  have := post.bound compat
  omega

theorem Critical.potential_jump (crit : Critical G ⊥ ⊤ b s t) (legal : Legal O G)
    (refuse : Refuses G ⊥ ⊤ b) : potential O G b s + 2 ≤ potential O G b t :=
  crit.jump (potential_compatible legal b) potential_bot refuse.potential_top

theorem MinimalForbidden.potential_start (root : MinimalForbidden O G s t)
    (legal : Legal O G) (refuse : Refuses G ⊥ ⊤ b) (crit : Critical G ⊥ ⊤ b s t) :
    potential O G b s = distance G ⊥ b s := by
  refine le_antisymm potential_le_distance (le_potential ?_ le_rfl ?_)
  · have := critical_iff_distance.mp crit
    split <;> omega
  intro u su ou
  rcases su.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (root.later legal refuse crit ou lt).le

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.Path.reverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Path.reverse

/-- info: 'Lupum.Order.Checkpoint.reverse_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.reverse_distance

/-- info: 'Lupum.Order.Checkpoint.Legal.reverse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Legal.reverse

/-- info: 'Lupum.Order.Checkpoint.distance_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.distance_pos

/-- info: 'Lupum.Order.Checkpoint.Refuses.distance_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Refuses.distance_gap

/-- info: 'Lupum.Order.Checkpoint.Legal.suffix_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Legal.suffix_mono

/-- info: 'Lupum.Order.Checkpoint.Legal.prefix_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Legal.prefix_mono

/-- info: 'Lupum.Order.Checkpoint.MinimalForbidden.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MinimalForbidden.later

/-- info: 'Lupum.Order.Checkpoint.potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.potential

/-- info: 'Lupum.Order.Checkpoint.potential_le_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.potential_le_distance

/-- info: 'Lupum.Order.Checkpoint.potential_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.potential_bot

/-- info: 'Lupum.Order.Checkpoint.Refuses.potential_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Refuses.potential_top

/-- info: 'Lupum.Order.Checkpoint.potential_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.potential_pos

/-- info: 'Lupum.Order.Checkpoint.potential_le_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.potential_le_budget

/-- info: 'Lupum.Order.Checkpoint.potential_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.potential_interior

/-- info: 'Lupum.Order.Checkpoint.potential_eq_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.potential_eq_next

/-- info: 'Lupum.Order.Checkpoint.potential_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.potential_mono

/-- info: 'Lupum.Order.Checkpoint.potential_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.potential_compatible

/-- info: 'Lupum.Order.Checkpoint.Critical.jump' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Critical.jump

/-- info: 'Lupum.Order.Checkpoint.Critical.potential_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Critical.potential_jump

/-- info: 'Lupum.Order.Checkpoint.MinimalForbidden.potential_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MinimalForbidden.potential_start
