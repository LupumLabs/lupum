import Minerva.Process.Cubes.Forward

/-!
# Adjacent square normal forms

A square orientation independently chooses one side of each legal square.
The repeated and missing configurations force implications between
two such choices. A violated implication gives two irreducible representatives
of one length-three flip class.
-/

namespace Minerva.Process.Cubes.SquareOrders

variable {Θ : Type*} [LinearOrder Θ]

/-- A square reads the bit for its pair of directions in increasing order. -/
abbrev Orientation (Θ : Type*) := (Θ → ℕ) → Θ → Θ → Bool

/-- The first step of the chosen side of a square. -/
def Prefers (order : Orientation Θ) (x : Θ → ℕ) (a b : Θ) : Prop :=
  if a < b then order x a b = true else order x b a = false

private theorem prefers_reverse (order : Orientation Θ) (x : Θ → ℕ)
    {a b : Θ} (hab : a ≠ b) :
    Prefers order x b a ↔ ¬ Prefers order x a b := by
  rcases lt_or_gt_of_ne hab with h | h
  · cases e : order x a b <;> simp [Prefers, h, not_lt_of_ge h.le, e]
  · cases e : order x b a <;> simp [Prefers, h, not_lt_of_ge h.le, e]

/-- The vector after one step from an arbitrary base. -/
def step (x : Θ → ℕ) (a : Θ) : Θ → ℕ := x + vec [a]

private theorem step_comm (x : Θ → ℕ) (a b : Θ) :
    step (step x a) b = step (step x b) a := by
  simp only [step, add_right_comm]

/-- Both sides of a square consist of legal steps at the specified base. -/
structure LegalSquare (S : VSys Θ) (x : Θ → ℕ) (a b : Θ) : Prop where
  distinct : a ≠ b
  base : S.legal x
  first : S.legal (step x a)
  second : S.legal (step x b)
  top : S.legal (step (step x a) b)

instance (S : VSys Θ) [DecidablePred S.legal] (x : Θ → ℕ) (a b : Θ) :
    Decidable (LegalSquare S x a b) :=
  decidable_of_iff
    (a ≠ b ∧ S.legal x ∧ S.legal (step x a) ∧ S.legal (step x b) ∧
      S.legal (step (step x a) b))
    ⟨fun ⟨ne, base, first, second, top⟩ => ⟨ne, base, first, second, top⟩,
      fun ⟨ne, base, first, second, top⟩ => ⟨ne, base, first, second, top⟩⟩

/-- Every adjacent pair admitting a flip is already on its chosen side. -/
def Irreducible (S : VSys Θ) (order : Orientation Θ) (x : Θ → ℕ) (w : List Θ) : Prop :=
  ∀ pre tail a b, w = pre ++ a :: b :: tail →
    LegalSquare S (x + vec pre) a b → Prefers order (x + vec pre) a b

/-- Any two irreducible representatives of a length-three class agree, at every base. -/
def UniqueLengthThree (S : VSys Θ) (order : Orientation Θ) : Prop :=
  ∀ x u v, u.length = 3 → v.length = 3 →
    IsRun (S.shift x) u → IsRun (S.shift x) v → Flips (S.shift x) u v →
    Irreducible S order x u → Irreducible S order x v → u = v

/-- The forward cube implication at a base, independently of reachability from zero. -/
def ForwardAt (S : VSys Θ) (x : Θ → ℕ) : Prop :=
  ∀ a b c : Θ, a ≠ b → b ≠ c → a ≠ c →
    (∀ A ⊆ ({a, b, c} : Finset Θ), A ≠ {a, c} → S.legal (up x A)) →
    S.legal (up x {a, c})

/-- The forward cube axiom holds from every legal base. -/
def AllLegalForward (S : VSys Θ) : Prop :=
  ∀ x, S.legal x → ForwardCube (S.shift x)

theorem allLegalForward_of_at {S : VSys Θ} (localAt : ∀ x, S.legal x → ForwardAt S x) :
    AllLegalForward S := by
  rintro x _ _ ⟨r, hr, rfl⟩ a b c hab hbc hac corners
  have hx : S.legal (x + vec r) := hr r (by simp)
  have fill := localAt (x + vec r) hx a b c hab hbc hac
    (fun A hA hne => by
      rw [up_add]
      exact corners A hA hne)
  rw [up_add] at fill
  exact fill

theorem isRun_three_iff (S : VSys Θ) (x : Θ → ℕ) (a b z : Θ) :
    IsRun (S.shift x) [a, b, z] ↔
      S.legal x ∧ S.legal (step x a) ∧ S.legal (step (step x a) b) ∧
        S.legal (step (step (step x a) b) z) := by
  simp [IsRun, List.inits, VSys.shift, step, vec_nil, ← vec_append, add_assoc]

theorem irreducible_three_iff (S : VSys Θ) (order : Orientation Θ)
    (x : Θ → ℕ) (a b z : Θ) :
    Irreducible S order x [a, b, z] ↔
      (LegalSquare S x a b → Prefers order x a b) ∧
        (LegalSquare S (step x a) b z → Prefers order (step x a) b z) := by
  constructor
  · intro h
    exact ⟨fun hab => h [] [z] a b rfl (by simpa [vec_nil] using hab),
      fun hbz => h [a] [] b z rfl (by simpa [step] using hbz)⟩
  · rintro ⟨hab, hbz⟩ pre tail i j eq hij
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl, _⟩ := eq
      simpa [vec_nil] using hab (by simpa [vec_nil] using hij)
    | cons k pre =>
      cases pre with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl, rfl, _⟩ := eq
        exact hbz hij
      | cons l pre =>
        have len := congrArg List.length eq
        simp at len
        omega

/-- A repeated or missing overlap forces the successor comparison.
The first square is at `x`, the second at `x + e_b`. The unavailable
square at `x` is automatic when `b = z` or `x + e_z` is illegal. -/
theorem overlap_implication {S : VSys Θ} {order : Orientation Θ}
    (unique : UniqueLengthThree S order) {x : Θ → ℕ} {a b z : Θ}
    (first : LegalSquare S x a b) (second : LegalSquare S (step x b) a z)
    (unavailable : ¬ LegalSquare S x b z) (hab : Prefers order x a b) :
    Prefers order (step x b) a z := by
  by_contra h
  have hza := (prefers_reverse order (step x b) second.distinct).mpr h
  have abz : IsRun (S.shift x) [a, b, z] :=
    (isRun_three_iff S x a b z).mpr
      ⟨first.base, first.first, first.top, by rw [step_comm x a b]; exact second.top⟩
  have baz : IsRun (S.shift x) [b, a, z] :=
    (isRun_three_iff S x b a z).mpr ⟨first.base, first.second, second.first, second.top⟩
  have bza : IsRun (S.shift x) [b, z, a] :=
    (isRun_three_iff S x b z a).mpr
      ⟨first.base, first.second, second.second,
        by rw [step_comm (step x b) z a]; exact second.top⟩
  have exch : Flips (S.shift x) [a, b, z] [b, z, a] :=
    (Relation.ReflTransGen.single (Flip.mk [] [z] a b first.distinct abz baz)).trans
      (Relation.ReflTransGen.single (Flip.mk [b] [] a z second.distinct baz bza))
  have bzaNormal : Irreducible S order x [b, z, a] :=
    (irreducible_three_iff S order x b z a).mpr
      ⟨fun square => (unavailable square).elim, fun _ => hza⟩
  by_cases swap : LegalSquare S (step x a) b z ∧ ¬ Prefers order (step x a) b z
  · have azb : IsRun (S.shift x) [a, z, b] :=
      (isRun_three_iff S x a z b).mpr
        ⟨first.base, first.first, swap.1.second,
          by rw [step_comm (step x a) z b]; exact swap.1.top⟩
    have azbNormal : Irreducible S order x [a, z, b] :=
      (irreducible_three_iff S order x a z b).mpr ⟨fun square =>
        (unavailable ⟨swap.1.distinct, first.base, first.second, square.second,
          second.second⟩).elim,
        fun _ => (prefers_reverse order (step x a) swap.1.distinct).mpr swap.2⟩
    have preceding : Flips (S.shift x) [a, z, b] [a, b, z] :=
      Relation.ReflTransGen.single (Flip.mk [a] [] z b swap.1.distinct.symm azb abz)
    exact first.distinct (List.cons.inj (unique x _ _ rfl rfl azb bza
      (preceding.trans exch) azbNormal bzaNormal)).1
  · have abzNormal : Irreducible S order x [a, b, z] :=
      (irreducible_three_iff S order x a b z).mpr
        ⟨fun _ => hab, fun square => by
          by_contra bad
          exact swap ⟨square, bad⟩⟩
    exact first.distinct (List.cons.inj (unique x _ _ rfl rfl abz bza exch abzNormal bzaNormal)).1

end Minerva.Process.Cubes.SquareOrders

/-- info: 'Minerva.Process.Cubes.SquareOrders.allLegalForward_of_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.allLegalForward_of_at

/-- info: 'Minerva.Process.Cubes.SquareOrders.isRun_three_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.isRun_three_iff

/-- info: 'Minerva.Process.Cubes.SquareOrders.irreducible_three_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.irreducible_three_iff

/-- info: 'Minerva.Process.Cubes.SquareOrders.overlap_implication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SquareOrders.overlap_implication
