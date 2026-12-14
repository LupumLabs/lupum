import Minerva.Verification.DotMapObservationFixed

/-! Two initial live dots. Squaring the number of possible dot names
costs just two more fixed sweeps. Together with the comparison-pattern
obstruction this places the fixed copy cost within a factor of two. -/

noncomputable section

namespace Minerva.Verification.DotMapRekey.Display

open scoped Classical

variable {D I : Type}

/-- Allow repeated arguments so one construction covers zero, one and
two blockers. The two designated rows suffice for any one comparison. -/
private def Beats (r : D → Nat) (d e : D) : Prop := e ≠ d → r e < r d

private structure Rows (D I : Type) where
  rank : I → D → Nat
  side : Bool → I
  pair : ∀ d e, ∃ b, Beats (rank (side b)) d e
  triple : ∀ d e f, ∃ i, Beats (rank i) d e ∧ Beats (rank i) d f

private def base : Rows Bool Bool where
  rank i d := if d = i then 1 else 0
  side := id
  pair d e := ⟨d, fun ne => by simp [ne]⟩
  triple d e f := ⟨d, fun ne => by simp [ne], fun ne => by simp [ne]⟩

private def lex [Fintype D] (p q : D → Nat) (x : D × D) : Nat :=
  p x.1 * (Finset.univ.sup q + 1) + q x.2

private theorem first [Fintype D] {p : D → Nat} (q : D → Nat) {a b c d : D}
    (prior : p c < p a) : Beats (lex p q) (a, b) (c, d) := by
  intro _
  have bound : q d ≤ Finset.univ.sup q := Finset.le_sup (Finset.mem_univ _)
  have step := Nat.mul_le_mul_right (Finset.univ.sup q + 1)
    (show p c + 1 ≤ p a from prior)
  rw [Nat.add_mul, Nat.one_mul] at step
  simp only [lex]
  omega

private theorem second [Fintype D] (p : D → Nat) {q : D → Nat} {a b d : D}
    (prior : Beats q b d) : Beats (lex p q) (a, b) (a, d) := by
  intro ne
  exact Nat.add_lt_add_left (prior (fun h => ne (by rw [h]))) _

/-- Reuse the old row in both coordinates, then add just the two
crossed choices of designated rows. -/
private def lift [Fintype D] (p : Rows D I) : I ⊕ Bool → D × D → Nat
  | .inl i => lex (p.rank i) (p.rank i)
  | .inr b => lex (p.rank (p.side b)) (p.rank (p.side (!b)))

private theorem crossed [Fintype D] (p : Rows D I) (s t : Bool) :
    ∃ i, lift p i = lex (p.rank (p.side s)) (p.rank (p.side t)) := by
  by_cases eq : s = t
  · subst t
    exact ⟨.inl (p.side s), rfl⟩
  · exact ⟨.inr s, by cases s <;> cases t <;> first | rfl | contradiction⟩

private def square [Fintype D] (p : Rows D I) : Rows (D × D) (I ⊕ Bool) where
  rank := lift p
  side b := .inl (p.side b)
  pair := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    by_cases eq : c = a
    · subst c
      obtain ⟨s, win⟩ := p.pair b d
      exact ⟨s, second _ win⟩
    · obtain ⟨s, win⟩ := p.pair a c
      exact ⟨s, first _ (win eq)⟩
  triple := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    by_cases left : c = a <;> by_cases right : e = a
    · subst c e
      obtain ⟨i, x, y⟩ := p.triple b d f
      exact ⟨.inl i, second _ x, second _ y⟩
    · subst c
      obtain ⟨s, x⟩ := p.pair a e
      obtain ⟨t, y⟩ := p.pair b d
      obtain ⟨i, eq⟩ := crossed p s t
      exact ⟨i, by rw [eq]; exact second _ y, by rw [eq]; exact first _ (x right)⟩
    · subst e
      obtain ⟨s, x⟩ := p.pair a c
      obtain ⟨t, y⟩ := p.pair b f
      obtain ⟨i, eq⟩ := crossed p s t
      exact ⟨i, by rw [eq]; exact first _ (x left), by rw [eq]; exact second _ y⟩
    · obtain ⟨i, x, y⟩ := p.triple a c e
      exact ⟨.inl i, first _ (x left), first _ (y right)⟩

private theorem capacity (r : Nat) :
    ∃ D I : Type, ∃ (_ : Fintype D) (_ : Fintype I),
      Fintype.card D = 2 ^ 2 ^ r ∧ Fintype.card I = 2 * r + 2 ∧ Nonempty (Rows D I) := by
  induction r with
  | zero => exact ⟨Bool, Bool, inferInstance, inferInstance, by decide, by decide, ⟨base⟩⟩
  | succ r ih =>
    obtain ⟨D, I, fd, fi, dots, copies, ⟨rows⟩⟩ := ih
    refine ⟨D × D, I ⊕ Bool, inferInstance, inferInstance, ?_, ?_, ⟨square rows⟩⟩
    · rw [Fintype.card_prod, dots, Nat.pow_succ 2 r, Nat.pow_mul, Nat.pow_two]
    · rw [Fintype.card_sum, Fintype.card_bool, copies]
      omega

private theorem cover_pair (d : D) (s : Finset D) (small : s.card ≤ 2) :
    ∃ x y, ∀ e ∈ s, e = x ∨ e = y := by
  by_cases two : s.card = 2
  · obtain ⟨x, y, _, eq⟩ := Finset.card_eq_two.mp two
    exact ⟨x, y, by simp [eq]⟩
  · have one := Finset.card_le_one.mp (show s.card ≤ 1 by omega)
    rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨d, d, by simp [h]⟩
    · exact ⟨x, x, fun e he => Or.inl (one e he x hx)⟩

/-- The constructed rows implement actual fixed merge lists via `fixed_iff`.
No side channel supplies the live subset to the observer. -/
theorem fixed_capacity (D : Type) [Fintype D] (r : Nat) (limit : Fintype.card D ≤ 2 ^ 2 ^ r) :
    Fixed D (Fin (2 * r + 2)) 2 := by
  obtain ⟨E, I, fe, fi, dots, copies, ⟨p⟩⟩ := capacity r
  obtain ⟨code⟩ := Function.Embedding.nonempty_iff_card_le.mpr (limit.trans_eq dots.symm)
  let index : I ≃ Fin (2 * r + 2) := Fintype.equivOfCardEq (by rwa [Fintype.card_fin])
  refine (fixed_iff ..).mpr ⟨fun i d => p.rank (index.symm i) (code d), ?_⟩
  intro d block free small
  obtain ⟨x, y, cover⟩ := cover_pair d block small
  obtain ⟨i, one, two⟩ := p.triple (code d) (code x) (code y)
  refine ⟨index i, fun e mem => ?_⟩
  have ne : code e ≠ code d := fun h => free (code.injective h ▸ mem)
  simp only [index.symm_apply_apply]
  rcases cover e mem with rfl | rfl
  · exact one ne
  · exact two ne

/-- A family with bounded adaptive cost and unbounded fixed cost. The
number of fixed copies required on these instances lies between r+1
and 2(r+1). -/
theorem gap (r : Nat) :
    Adaptive (Fin (2 ^ 2 ^ r)) (Fin 3) 2 ∧
    Fixed (Fin (2 ^ 2 ^ r)) (Fin (2 * r + 2)) 2 ∧
    ∀ m, Fixed (Fin (2 ^ 2 ^ r)) (Fin m) 2 → r + 1 ≤ m := by
  refine ⟨(adaptive_iff ..).mpr (by rw [Fintype.card_fin, Fintype.card_fin]; omega),
    fixed_capacity _ _ (by rw [Fintype.card_fin]), ?_⟩
  intro m works
  obtain ⟨rank, ok⟩ := (fixed_iff ..).mp works
  obtain ⟨i, _⟩ := ok ⟨0, Nat.pow_pos (by decide)⟩ ∅ (by simp) (by simp)
  have bound := fixed_bound i le_rfl works
  rw [Fintype.card_fin, Fintype.card_fin, Nat.pow_le_pow_iff_right (by decide),
    Nat.pow_le_pow_iff_right (by decide)] at bound
  have nonzero := i.isLt
  omega

end Minerva.Verification.DotMapRekey.Display

/-- info: 'Minerva.Verification.DotMapRekey.Display.fixed_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.fixed_capacity

/-- info: 'Minerva.Verification.DotMapRekey.Display.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.gap
