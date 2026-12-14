import Lupum.Order.LegalMerge
import Mathlib.Order.Extension.Linear

/-!
# One bit per tag reduces to binary clauses

, Theorem 5. Use one Boolean variable per test to select an endpoint.
A singleton repeats its sole endpoint. Two choices at one tag conflict when
a varying column cannot fit there or another column splits one of its fibers.
This uses the raw vote tables directly, without computing equivalence classes.
The two implication paths below certify failure even when every test has a
locally affordable endpoint.
-/

namespace Lupum.Order.LegalMerge

variable {V E : Type} {X : V → Type}

namespace Table

variable (T : Table V E X)

/-- A varying first column requires two labels and must determine the second.
Testing both orders admits constants for free, including constant-only tags. -/
def Compatible (v : V) (n : ℕ) (e f : E) : Prop :=
  (∃ x y, T.vote v x e ≠ T.vote v y e) →
    2 ≤ n ∧ ∀ x y, T.vote v x e = T.vote v y e → T.vote v x f = T.vote v y f

/-- Local one-bit affordability is exactly pairwise, including self-pairs.
A varying coordinate maps the attained patterns onto both bits. At most two
patterns makes this map injective, even on arbitrarily correlated tables. -/
theorem projection_iff_compatible (v : V) [Finite (X v)] (s : Finset E)
    {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 2) :
    T.projectionSize v s ≤ n ↔ ∀ e ∈ s, ∀ f ∈ s, T.Compatible v n e f := by
  have two : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  constructor
  · rintro fits e he f hf ⟨x, y, ne⟩
    let read : Set.range (T.projection v s) → Bool := fun p => p.val ⟨e, he⟩
    let row := Set.rangeFactorization (T.projection v s)
    have onto : Function.Surjective read := by
      intro b
      by_cases h : T.vote v x e = b
      · exact ⟨row x, h⟩
      · exact ⟨row y, (Bool.eq_not_of_ne ne.symm).trans (Bool.eq_not_of_ne (Ne.symm h)).symm⟩
    have lb := Nat.card_le_card_of_surjective read onto
    have bij := (Nat.bijective_iff_surjective_and_card read).mpr
      ⟨onto, le_antisymm (fits.trans (hi.trans two.ge)) lb⟩
    refine ⟨two.ge.trans (lb.trans fits), fun a b h => ?_⟩
    exact congrArg (fun p : Set.range (T.projection v s) => p.val ⟨f, hf⟩)
      (bij.1 (show read (row a) = read (row b) from h))
  · intro pairs
    by_cases h : ∃ e ∈ s, ∃ x y, T.vote v x e ≠ T.vote v y e
    · obtain ⟨e, he, varies⟩ := h
      let bit := fun x => T.vote v x e
      have bound : Nat.card (Set.range bit) ≤ n :=
        (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
          (two.le.trans (pairs e he e he varies).1)
      apply le_trans _ bound
      exact card_range_le_of_refines fun x y eq => funext fun f =>
        (pairs e he f.val f.property varies).2 x y eq
    · have bound : Nat.card (Set.range (fun _ : X v => ())) ≤ n :=
        (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
          (Nat.card_unique.le.trans lo)
      apply le_trans _ bound
      exact card_range_le_of_refines fun x y _ => funext fun e =>
        by_contra fun ne => h ⟨e.val, e.property, x, y, ne⟩

end Table

/-- A binary clause forbids choosing the two specified literals together.
Repeating a literal imposes a unit clause. -/
def Satisfies (C : E × Bool → E × Bool → Prop) (a : E → Bool) : Prop :=
  ∀ p q, C p q → a p.1 ≠ p.2 ∨ a q.1 ≠ q.2

/-- Both implications of every forbidden pair. -/
def Implies (C : E × Bool → E × Bool → Prop) (p q : E × Bool) : Prop :=
  C p (q.1, !q.2) ∨ C (q.1, !q.2) p

/-- The implication graph criterion. A linear extension of inclusion orders
reachable sets. Selecting the smaller of the complementary sets satisfies
every clause, since each implication shrinks the set of reachable literals. -/
theorem satisfiable_iff_no_paths (C : E × Bool → E × Bool → Prop) :
    (∃ a, Satisfies C a) ↔ ∀ e,
      ¬ (Relation.ReflTransGen (Implies C) (e, false) (e, true) ∧
         Relation.ReflTransGen (Implies C) (e, true) (e, false)) := by
  constructor
  · rintro ⟨a, sat⟩ e ⟨ft, tf⟩
    have propagate {p q} (h : Relation.ReflTransGen (Implies C) p q)
        (hp : a p.1 = p.2) : a q.1 = q.2 := by
      induction h with
      | refl => exact hp
      | @tail p q _ step ih =>
        have ne : a q.1 ≠ !q.2 := by
          rcases step with c | c
          · exact (sat _ _ c).resolve_left (not_not.mpr ih)
          · exact (sat _ _ c).resolve_right (not_not.mpr ih)
        simpa using Bool.eq_not_of_ne ne
    cases h : a e with
    | false => exact Bool.false_ne_true (h.symm.trans (propagate ft h))
    | true => exact Bool.false_ne_true ((propagate tf h).symm.trans h)
  · intro consistent
    let reach (p : E × Bool) : Set (E × Bool) := Relation.ReflTransGen (Implies C) p
    let rank (p : E × Bool) := toLinearExtension (reach p)
    have decrease {p q} (edge : Implies C p q) : rank q ≤ rank p :=
      toLinearExtension.monotone fun _ h => (Relation.ReflTransGen.single edge).trans h
    have distinct (e : E) : rank (e, false) ≠ rank (e, true) := by
      intro eq
      change reach (e, false) = reach (e, true) at eq
      apply consistent e
      constructor
      · change (e, true) ∈ reach (e, false)
        rw [eq]
        exact Relation.ReflTransGen.refl
      · change (e, false) ∈ reach (e, true)
        rw [← eq]
        exact Relation.ReflTransGen.refl
    have best (e : E) : ∃ b : Bool, rank (e, b) < rank (e, !b) := by
      rcases lt_or_gt_of_ne (distinct e) with lt | gt
      · exact ⟨false, lt⟩
      · exact ⟨true, gt⟩
    choose a ha using best
    refine ⟨a, ?_⟩
    rintro ⟨e,b⟩ ⟨f,c⟩ conflict
    change a e ≠ b ∨ a f ≠ c
    by_cases hb : a e = b
    · right
      intro hc
      subst b c
      have ef : Implies C (e, a e) (f, !(a f)) := Or.inl (by simpa using conflict)
      have fe : Implies C (f, a f) (e, !(a e)) := Or.inr (by simpa using conflict)
      exact (ha e).not_ge ((decrease fe).trans ((ha f).le.trans (decrease ef)))
    · exact Or.inl hb

namespace Table

variable (T : Table V E X) (m : V → ℕ) (pick : E → Bool → V)

/-- The two Boolean choices enumerate the roster, allowing a repeated tag. -/
def Endpoints : Prop := ∀ e v, v ∈ T.roster e ↔ ∃ b, pick e b = v

theorem exists_endpoints (binary : ∀ e, (T.roster e).card ≤ 2) :
    ∃ pick, T.Endpoints pick := by
  classical
  have each (e : E) : ∃ p : Bool → V, ∀ v, v ∈ T.roster e ↔ ∃ b, p b = v := by
    have lo := Finset.card_pos.mpr (T.nonempty e)
    have hi := binary e
    by_cases h : (T.roster e).card = 1
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
      exact ⟨fun _ => v, by simp [hv, eq_comm]⟩
    · obtain ⟨v, w, _, hw⟩ := Finset.card_eq_two.mp (show (T.roster e).card = 2 by omega)
      exact ⟨fun b => if b then w else v, by simp [hw, Bool.exists_bool, eq_comm]⟩
  choose p hp using each
  exact ⟨p, hp⟩

/-- The ordered pair need only be checked at its common endpoint. There are
at most four choices for each ordered pair of tests, including self-pairs. -/
def Conflict (p q : E × Bool) : Prop :=
  pick p.1 p.2 = pick q.1 q.2 ∧
    ¬ T.Compatible (pick p.1 p.2) (m (pick p.1 p.2)) p.1 q.1

variable [Fintype E] [DecidableEq V] [∀ v, Finite (X v)]

/-- A truth assignment certifies the exact projection costs of its choices. -/
theorem satisfies_iff_fits (lo : ∀ v, 1 ≤ m v) (hi : ∀ v, m v ≤ 2) (a : E → Bool) :
    Satisfies (T.Conflict m pick) a ↔
    ∀ v, T.projectionSize v (Finset.univ.filter fun e => pick e (a e) = v) ≤ m v := by
  simp only [T.projection_iff_compatible _ _ (lo _) (hi _), Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro sat v e he f hf
    by_contra bad
    have conflict : T.Conflict m pick (e, a e) (f, a f) :=
      ⟨he.trans hf.symm, by simpa only [he] using bad⟩
    exact (sat _ _ conflict).elim (fun h => h rfl) (fun h => h rfl)
  · rintro fit ⟨e, b⟩ ⟨f, c⟩ ⟨eq, bad⟩
    change a e ≠ b ∨ a f ≠ c
    by_cases hb : a e = b
    · right
      intro hc
      subst b c
      exact bad (fit _ e rfl f eq.symm)
    · exact Or.inl hb

variable [∀ v, Nonempty (X v)]

/-- Exact 2-CNF reduction for arbitrary correlated Boolean tables. -/
theorem feasible_iff_satisfiable (ends : T.Endpoints pick)
    (lo : ∀ v, 1 ≤ m v) (hi : ∀ v, m v ≤ 2) :
    T.Feasible m ↔ ∃ a, Satisfies (T.Conflict m pick) a := by
  rw [T.feasible_iff_assignment m]
  constructor
  · rintro ⟨owner, mem, fit⟩
    choose a ha using fun e => (ends e (owner e)).mp (mem e)
    exact ⟨a, (T.satisfies_iff_fits m pick lo hi a).mpr (by simpa only [ha] using fit)⟩
  · rintro ⟨a, sat⟩
    exact ⟨fun e => pick e (a e), fun e => (ends e _).mpr ⟨a e, rfl⟩,
      (T.satisfies_iff_fits m pick lo hi a).mp sat⟩

/-- Infeasibility is witnessed by one test and two opposing implication paths. -/
theorem infeasible_iff_paths (ends : T.Endpoints pick)
    (lo : ∀ v, 1 ≤ m v) (hi : ∀ v, m v ≤ 2) :
    ¬ T.Feasible m ↔ ∃ e,
      Relation.ReflTransGen (Implies (T.Conflict m pick)) (e, false) (e, true) ∧
      Relation.ReflTransGen (Implies (T.Conflict m pick)) (e, true) (e, false) := by
  rw [T.feasible_iff_satisfiable m pick ends lo hi, satisfiable_iff_no_paths]
  simp only [not_forall, not_not]

end Table

end Lupum.Order.LegalMerge

/-- info: 'Lupum.Order.LegalMerge.Table.projection_iff_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.projection_iff_compatible

/-- info: 'Lupum.Order.LegalMerge.satisfiable_iff_no_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.satisfiable_iff_no_paths

/-- info: 'Lupum.Order.LegalMerge.Table.exists_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.exists_endpoints

/-- info: 'Lupum.Order.LegalMerge.Table.satisfies_iff_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.satisfies_iff_fits

/-- info: 'Lupum.Order.LegalMerge.Table.feasible_iff_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.feasible_iff_satisfiable

/-- info: 'Lupum.Order.LegalMerge.Table.infeasible_iff_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.infeasible_iff_paths
