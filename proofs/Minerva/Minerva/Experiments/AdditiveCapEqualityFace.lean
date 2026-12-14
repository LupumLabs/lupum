import Minerva.Experiments.AdditiveCapCertificates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod

/-!
# Integer trade counts on a complete equality face

A column is any tied admission or tied assigned refusal. A unit generator
coordinate turns a rational proportionality identity on all columns into an
integer multiple. A compressed witness has count zero at each unwritten
column. A minimum additionally requires that the generator is a valid trade
and that the identity holds for every competing trade.
-/

namespace Minerva.Experiments.AdditiveCapCertificates.EqualityFace

variable {nx ny nz : Nat}

/-- Every tied admission and every tied refusal in the specified assignment. -/
abbrev Column (table : Table nx ny nz) (assigned : Cell nx ny nz → Prop) (cap : Cap nx ny nz) :=
  {p : Cell nx ny nz // cap.load p = cap.threshold ∧
    (table p = true ∨ (table p = false ∧ assigned p))}

variable {table : Table nx ny nz} {assigned : Cell nx ny nz → Prop} {cap : Cap nx ny nz}

/-- Total multiplicity on the admitted columns of the complete face. -/
noncomputable def admittedTotal (v : Column table assigned cap → Nat) : Nat := by
  classical
  exact ∑ p, if table p.val then v p else 0

/-- A nonzero count vector rationally proportional to a generator with a unit
coordinate is a positive integer multiple on the complete face. Its admitted
total scales by the same integer, and the positive columns agree. -/
theorem integral_ray_of_unit (counts generator : Column table assigned cap → Nat)
    (anchor : Column table assigned cap) (unitCount : generator anchor = 1)
    (nonzero : ∃ p, 0 < counts p) {num den : Nat} (denPositive : 0 < den)
    (ray : ∀ p, den * counts p = num * generator p) :
    ∃ k : Nat, 0 < k ∧ num = den * k ∧
      (∀ p, counts p = k * generator p) ∧
      admittedTotal counts = k * admittedTotal generator ∧
      (∀ p, 0 < counts p ↔ 0 < generator p) := by
  have numerator : num = den * counts anchor := by simpa [unitCount] using (ray anchor).symm
  have multiple (p) : counts p = counts anchor * generator p :=
    Nat.eq_of_mul_eq_mul_left denPositive (by simpa only [numerator, Nat.mul_assoc] using ray p)
  obtain ⟨p, hp⟩ := nonzero
  have positive : 0 < counts anchor := Nat.pos_of_mul_pos_right ((multiple p) ▸ hp)
  refine ⟨counts anchor, positive, numerator, multiple, ?_, ?_⟩
  · classical
    unfold admittedTotal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases table i.val <;> simp [multiple i]
  · intro i
    rw [multiple i]
    exact ⟨Nat.pos_of_mul_pos_left, Nat.mul_pos positive⟩

namespace Examples

private def level (p : Cell 5 5 7) : Nat := p.1.val + p.2.1.val + p.2.2.val

private def fiveAdmitted : Fin 5 → Cell 5 5 7 :=
  ![(0, 1, 6), (1, 2, 4), (2, 3, 2), (3, 4, 0), (4, 0, 3)]

private def fiveRefused : Fin 5 → Cell 5 5 7 :=
  ![(0, 4, 3), (1, 0, 6), (2, 1, 4), (3, 2, 2), (4, 3, 0)]

/-- Admit every cell below level seven and six specified cells at that level. -/
def twoCyclesTable (p : Cell 5 5 7) : Bool :=
  decide (level p < 7 ∨
    (level p = 7 ∧ ((2, 0, 5) :: List.ofFn fiveAdmitted).contains p = true))

/-- The coordinate sum cuts out the entire tied plane at level seven. -/
def planeCap : Cap 5 5 7 := ⟨(fun i => i.val), (fun j => j.val), (fun k => k.val), 7⟩

theorem twoCycles_weak_signs :
    (∀ p, twoCyclesTable p = true → planeCap.load p ≤ planeCap.threshold) ∧
      (∀ p, twoCyclesTable p = false → planeCap.threshold ≤ planeCap.load p) := by
  constructor
  · intro p hp
    have below : level p ≤ 7 :=
      (of_decide_eq_true hp).elim Nat.le_of_lt (fun h => h.1.le)
    change (p.1.val : Int) + p.2.1.val + p.2.2.val ≤ 7
    unfold level at below
    omega
  · intro p hp
    have above : ¬ level p < 7 := by
      intro h
      have admitted : twoCyclesTable p = true := decide_eq_true (Or.inl h)
      exact Bool.noConfusion (hp.symm.trans admitted)
    change 7 ≤ (p.1.val : Int) + p.2.1.val + p.2.2.val
    unfold level at above
    omega

/-- The five clockwise xy edges and the five counterclockwise edges, with their counts. -/
def fiveCycle (a b : Fin 5 → Nat) : Trade 5 5 7 :=
  ⟨List.ofFn fun i => ⟨fiveAdmitted i, a i⟩, List.ofFn fun i => ⟨fiveRefused i, b i⟩⟩

/-- A three-cycle using the same plane and two additional tied cells. -/
def threeCycle : Trade 5 5 7 where
  admitted := [⟨(0, 1, 6), 1⟩, ⟨(1, 2, 4), 1⟩, ⟨(2, 0, 5), 1⟩]
  refused := [⟨(0, 2, 5), 1⟩, ⟨(1, 0, 6), 1⟩, ⟨(2, 1, 4), 1⟩]

theorem twoCycles_downwardClosed {p q : Cell 5 5 7} (below : p ≤ q)
    (admitted : twoCyclesTable q = true) : twoCyclesTable p = true := by
  by_cases same : p = q
  · rwa [same]
  apply of_decide_eq_true at admitted
  apply decide_eq_true
  left
  have x : p.1.val ≤ q.1.val := below.1
  have y : p.2.1.val ≤ q.2.1.val := below.2.1
  have z : p.2.2.val ≤ q.2.2.val := below.2.2
  have lt : level p < level q := by
    unfold level
    by_contra h
    exact same (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  rcases admitted with h | ⟨h, _⟩ <;> omega

/-- Both all-unit vectors pass the compressed checker on one complete downset. -/
theorem twoCycles_checked :
    let five := fiveCycle (fun _ => 1) (fun _ => 1)
    five.check twoCyclesTable = true ∧ Trade.total five.admitted = 5 ∧
      threeCycle.check twoCyclesTable = true ∧ Trade.total threeCycle.admitted = 3 := by decide

/-- On only the ten written cells, the x and y buckets force a single ray.
Counts may be zero, so the conclusion also covers every subset of that support. -/
theorem fiveCycle_sample_unique (a b : Fin 5 → Nat)
    (x : ∀ i, Trade.marginal Prod.fst (fiveCycle a b).admitted i =
      Trade.marginal Prod.fst (fiveCycle a b).refused i)
    (y : ∀ j, Trade.marginal (·.2.1) (fiveCycle a b).admitted j =
      Trade.marginal (·.2.1) (fiveCycle a b).refused j) :
    (∀ i, a i = a 0) ∧ (∀ j, b j = a 0) := by
  simp [Fin.forall_fin_succ, fiveCycle, fiveAdmitted, fiveRefused, Trade.marginal,
    List.ofFn_succ] at x y ⊢
  omega

end Examples

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.EqualityFace.integral_ray_of_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ray_of_unit

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.EqualityFace.Examples.twoCycles_weak_signs' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Examples.twoCycles_weak_signs

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.EqualityFace.Examples.twoCycles_downwardClosed' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Examples.twoCycles_downwardClosed

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.EqualityFace.Examples.twoCycles_checked' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Examples.twoCycles_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.EqualityFace.Examples.fiveCycle_sample_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Examples.fiveCycle_sample_unique

end Minerva.Experiments.AdditiveCapCertificates.EqualityFace
