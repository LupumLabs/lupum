import MinervaOrder.FutureEvidenceSeedRestriction

/-!
# Polynomial membership on native evidence

Finite membership patterns characterize an endpoint calculation. Native
empty/singleton probes realize those patterns without enumerating a fibre or
restricting inputs to represented values. Constants and native inputs retain
their entire future behavior under restriction.
-/

namespace MinervaOrder.FutureEvidence.Polynomial

open CategoryTheory Seeds
open scoped Classical

universe u v w

inductive Expr (arity : Nat) (Constant : Type u) where
  | var : Fin arity → Expr arity Constant
  | empty : Expr arity Constant
  | const : Constant → Expr arity Constant
  | union : Expr arity Constant → Expr arity Constant → Expr arity Constant
  | inter : Expr arity Constant → Expr arity Constant → Expr arity Constant

variable {arity next : Nat} {Constant : Type u} {Other : Type v}

def Expr.map (f : Constant → Other) : Expr arity Constant → Expr arity Other
  | .var i => .var i
  | .empty => .empty
  | .const c => .const (f c)
  | .union p q => .union (p.map f) (q.map f)
  | .inter p q => .inter (p.map f) (q.map f)

def Expr.substitute (input : Fin arity → Expr next Constant) :
    Expr arity Constant → Expr next Constant
  | .var i => input i
  | .empty => .empty
  | .const c => .const c
  | .union p q => .union (p.substitute input) (q.substitute input)
  | .inter p q => .inter (p.substitute input) (q.substitute input)

def Expr.AllConstants (valid : Constant → Prop) : Expr arity Constant → Prop
  | .var _ | .empty => True
  | .const c => valid c
  | .union p q | .inter p q => p.AllConstants valid ∧ q.AllConstants valid

theorem Expr.allConstants_map (p : Expr arity Constant) (f : Constant → Other)
    (valid : Other → Prop) :
    (p.map f).AllConstants valid ↔ p.AllConstants (valid ∘ f) := by
  induction p <;> simp_all [map, AllConstants, Function.comp_def]

theorem Expr.allConstants_substitute (p : Expr arity Constant)
    (input : Fin arity → Expr next Constant) (valid : Constant → Prop)
    (hp : p.AllConstants valid) (hi : ∀ i, (input i).AllConstants valid) :
    (p.substitute input).AllConstants valid := by
  induction p <;> simp_all [substitute, AllConstants]

def Expr.truth (constant : Constant → Bool) (input : Fin arity → Bool) :
    Expr arity Constant → Bool
  | .var i => input i
  | .empty => false
  | .const c => constant c
  | .union p q => p.truth constant input || q.truth constant input
  | .inter p q => p.truth constant input && q.truth constant input

def patterns : (arity : Nat) → List (Fin arity → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (patterns n).flatMap fun bits =>
      [Fin.cases false bits, Fin.cases true bits]

theorem patterns_complete (input : Fin arity → Bool) : input ∈ patterns arity := by
  induction arity with
  | zero =>
    have same : input = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [patterns, same]
  | succ n ih =>
    have same : input = Fin.cases (input 0) (fun i => input i.succ) := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    rw [patterns, List.mem_flatMap]
    refine ⟨fun i => input i.succ, ih _, ?_⟩
    rw [same]
    cases input 0 <;> simp

theorem patterns_length (arity : Nat) : (patterns arity).length = 2 ^ arity := by
  induction arity with
  | zero => rfl
  | succ n ih => simp [patterns, List.length_flatMap, ih, pow_succ, Nat.mul_comm]

variable {W : Type w} [Preorder W] {B : W ⥤ Type w} {root : W}

noncomputable def Expr.eval (constant : Constant → Behavior B root)
    (input : Fin arity → Behavior B root) : Expr arity Constant → Behavior B root
  | .var i => input i
  | .empty => Behavior.empty
  | .const c => constant c
  | .union p q => (p.eval constant input).union (q.eval constant input)
  | .inter p q => nativeMeet (p.eval constant input) (q.eval constant input)

theorem Expr.eval_map (p : Expr arity Constant) (f : Constant → Other)
    (constant : Other → Behavior B root) (input : Fin arity → Behavior B root) :
    (p.map f).eval constant input = p.eval (constant ∘ f) input := by
  induction p <;> simp_all [map, eval, Function.comp_def]

theorem Expr.eval_substitute (p : Expr arity Constant)
    (terms : Fin arity → Expr next Constant) (constant : Constant → Behavior B root)
    (input : Fin next → Behavior B root) :
    (p.substitute terms).eval constant input =
      p.eval constant (fun i => (terms i).eval constant input) := by
  induction p <;> simp_all [substitute, eval]

theorem Expr.eval_restrict (p : Expr arity Constant)
    (constant : Constant → Behavior B root) (input : Fin arity → Behavior B root)
    {target : W} (f : root ⟶ target) :
    (p.eval constant input).restrict f =
      p.eval (fun c => (constant c).restrict f) (fun i => (input i).restrict f) := by
  induction p with
  | var _ | empty | const _ => rfl
  | union p q hp hq =>
    change ((p.eval constant input).restrict f).union
      ((q.eval constant input).restrict f) = _
    rw [hp, hq]
    rfl
  | inter p q hp hq =>
    change nativeMeet ((p.eval constant input).restrict f)
      ((q.eval constant input).restrict f) = _
    rw [hp, hq]
    rfl

theorem Expr.mem_eval (p : Expr arity Constant)
    (constant : Constant → Behavior B root) (input : Fin arity → Behavior B root)
    {w : W} (f : root ⟶ w) (b : B.obj w) :
    b ∈ (p.eval constant input).app f ↔
      p.truth (fun c => decide (b ∈ (constant c).app f))
        (fun i => decide (b ∈ (input i).app f)) = true := by
  classical
  induction p <;>
    simp_all [eval, truth, Behavior.empty, Behavior.union, nativeMeet]

def Below (R M : Behavior B root) : Prop :=
  ∀ w (f : root ⟶ w), R.app f ⊆ M.app f

theorem Below.refl (M : Behavior B root) : Below M M := fun _ _ => Finset.Subset.refl _

theorem Below.trans {P Q R : Behavior B root} (pq : Below P Q) (qr : Below Q R) :
    Below P R := fun w f => (pq w f).trans (qr w f)

theorem Below.restrict {R M : Behavior B root} (included : Below R M)
    {target : W} (f : root ⟶ target) : Below (R.restrict f) (M.restrict f) :=
  fun w g => included w (f ≫ g)

theorem Expr.eval_below (p : Expr arity Constant) (constant : Constant → Behavior B root)
    (input : Fin arity → Behavior B root) (M : Behavior B root)
    (hc : p.AllConstants fun c => Below (constant c) M)
    (hi : ∀ i, Below (input i) M) : Below (p.eval constant input) M := by
  classical
  induction p with
  | var i => exact hi i
  | empty => exact fun _ _ => Finset.empty_subset _
  | const c => exact hc
  | union p q hp hq =>
    intro w f b member
    rcases Finset.mem_union.mp member with member | member
    · exact hp hc.1 w f member
    · exact hq hc.2 w f member
  | inter p q hp _ =>
    intro w f b member
    exact hp hc.1 w f (Finset.mem_inter.mp member).1

noncomputable def probe (b : B.obj root) (bits : Fin arity → Bool) :
    Fin arity → Behavior B root :=
  fun i => if bits i then (Seed.mk root (le_refl root) b).trajectory else Behavior.empty

theorem probe_current (b : B.obj root) (bits : Fin arity → Bool) (i : Fin arity) :
    decide (b ∈ (probe b bits i).app (𝟙 root)) = bits i := by
  classical
  cases same : bits i <;> simp [probe, same, Seed.Reaches, Behavior.empty]

theorem probe_below (M : Behavior B root) (b : B.obj root)
    (member : b ∈ M.app (𝟙 root)) (bits : Fin arity → Bool) (i : Fin arity) :
    Below (probe b bits i) M := by
  classical
  intro w f x hx
  cases same : bits i with
  | false => simp [probe, same, Behavior.empty] at hx
  | true =>
    obtain ⟨later, rfl⟩ := (Seed.mem_trajectory _ f x).mp
      (show x ∈ (Seed.mk root (le_refl root) b).trajectory.app f from by
        simpa [probe, same] using hx)
    have arrow : homOfLE later = f := Subsingleton.elim _ _
    simpa [move, arrow] using M.transport (𝟙 root) (homOfLE later) member

theorem current_inclusion_iff_truth (p q : Expr arity Constant)
    (constant : Constant → Behavior B root) :
    (∀ input : Fin arity → Behavior B root,
      (p.eval constant input).app (𝟙 root) ⊆ (q.eval constant input).app (𝟙 root)) ↔
    (∀ (b : B.obj root) (bits : Fin arity → Bool),
      p.truth (fun c => decide (b ∈ (constant c).app (𝟙 root))) bits = true →
      q.truth (fun c => decide (b ∈ (constant c).app (𝟙 root))) bits = true) := by
  classical
  constructor
  · intro included b bits positive
    have observed : (fun i => decide (b ∈ (probe b bits i).app (𝟙 root))) = bits :=
      funext (probe_current b bits)
    have source := (p.mem_eval constant (probe b bits) (𝟙 root) b).mpr
      (by simpa only [observed] using positive)
    have target := (q.mem_eval constant (probe b bits) (𝟙 root) b).mp
      (included (probe b bits) source)
    simpa only [observed] using target
  · intro included input b member
    exact (q.mem_eval constant input (𝟙 root) b).mpr
      (included b _ ((p.mem_eval constant input (𝟙 root) b).mp member))

theorem current_bounded_inclusion_iff_truth (p q : Expr arity Constant)
    (constant : Constant → Behavior B root) (M : Behavior B root)
    (hp : p.AllConstants fun c => Below (constant c) M) :
    (∀ input : Fin arity → Behavior B root, (∀ i, Below (input i) M) →
      (p.eval constant input).app (𝟙 root) ⊆ (q.eval constant input).app (𝟙 root)) ↔
    (∀ (b : B.obj root), b ∈ M.app (𝟙 root) → ∀ bits : Fin arity → Bool,
      p.truth (fun c => decide (b ∈ (constant c).app (𝟙 root))) bits = true →
      q.truth (fun c => decide (b ∈ (constant c).app (𝟙 root))) bits = true) := by
  constructor
  · intro included b member bits positive
    have observed : (fun i => decide (b ∈ (probe b bits i).app (𝟙 root))) = bits :=
      funext (probe_current b bits)
    have source := (p.mem_eval constant (probe b bits) (𝟙 root) b).mpr
      (by simpa only [observed] using positive)
    have target := (q.mem_eval constant (probe b bits) (𝟙 root) b).mp
      (included (probe b bits) (probe_below M b member bits) source)
    simpa only [observed] using target
  · intro included input bounded b member
    exact (q.mem_eval constant input (𝟙 root) b).mpr
      (included b (p.eval_below constant input M hp bounded root (𝟙 root) member) _
        ((p.mem_eval constant input (𝟙 root) b).mp member))

noncomputable def vertexInput (M : Behavior B root) (bits : Fin arity → Bool) :
    Fin arity → Behavior B root := fun i => if bits i then M else Behavior.empty

theorem vertexInput_below (M : Behavior B root) (bits : Fin arity → Bool)
    (i : Fin arity) : Below (vertexInput M bits i) M := by
  cases same : bits i
  · exact fun _ _ => by simp [vertexInput, same, Behavior.empty]
  · simpa only [vertexInput, same, Bool.true_eq, ↓reduceIte] using Below.refl M

theorem vertexInput_current (M : Behavior B root) (b : B.obj root)
    (member : b ∈ M.app (𝟙 root)) (bits : Fin arity → Bool) (i : Fin arity) :
    decide (b ∈ (vertexInput M bits i).app (𝟙 root)) = bits i := by
  cases same : bits i <;> simp [vertexInput, same, Behavior.empty, member]

noncomputable def Expr.vertex (p : Expr arity Constant)
    (constant : Constant → Behavior B root) (M : Behavior B root)
    (bits : Fin arity → Bool) : Behavior B root := p.eval constant (vertexInput M bits)

theorem Expr.vertex_restrict (p : Expr arity Constant)
    (constant : Constant → Behavior B root) (M : Behavior B root)
    (bits : Fin arity → Bool) {target : W} (f : root ⟶ target) :
    (p.vertex constant M bits).restrict f =
      p.vertex (fun c => (constant c).restrict f) (M.restrict f) bits := by
  have inputs : (fun i => (vertexInput M bits i).restrict f) =
      vertexInput (M.restrict f) bits := by
    funext i
    cases same : bits i <;> simp [vertexInput, same, Behavior.restrict, Behavior.empty]
  simp only [vertex, eval_restrict, inputs]

theorem current_bounded_inclusion_iff_vertices (p q : Expr arity Constant)
    (constant : Constant → Behavior B root) (M : Behavior B root)
    (hp : p.AllConstants fun c => Below (constant c) M) :
    (∀ input : Fin arity → Behavior B root, (∀ i, Below (input i) M) →
      (p.eval constant input).app (𝟙 root) ⊆ (q.eval constant input).app (𝟙 root)) ↔
    (∀ bits : Fin arity → Bool,
      (p.vertex constant M bits).app (𝟙 root) ⊆
        (q.vertex constant M bits).app (𝟙 root)) := by
  constructor
  · intro included bits
    exact included (vertexInput M bits) (vertexInput_below M bits)
  · intro included
    apply (current_bounded_inclusion_iff_truth p q constant M hp).mpr
    intro b member bits positive
    have observed : (fun i => decide (b ∈ (vertexInput M bits i).app (𝟙 root))) = bits :=
      funext (vertexInput_current M b member bits)
    have source := (p.mem_eval constant (vertexInput M bits) (𝟙 root) b).mpr
      (by simpa only [observed] using positive)
    have target := (q.mem_eval constant (vertexInput M bits) (𝟙 root) b).mp
      (included bits source)
    simpa only [observed] using target

theorem Expr.allConstants_mono (p : Expr arity Constant) {valid stronger : Constant → Prop}
    (implication : ∀ c, valid c → stronger c) (hp : p.AllConstants valid) :
    p.AllConstants stronger := by
  induction p <;> simp_all [AllConstants]

/-- Input quantification includes unrepresented native subbehaviors at every future root. -/
def BoundedInclusion (p q : Expr arity Constant)
    (constant : Constant → Behavior B root) (M : Behavior B root) : Prop :=
  ∀ target (f : root ⟶ target) (input : Fin arity → Behavior B target),
    (∀ i, Below (input i) (M.restrict f)) →
    (p.eval (fun c => (constant c).restrict f) input).app (𝟙 target) ⊆
      (q.eval (fun c => (constant c).restrict f) input).app (𝟙 target)

theorem bounded_inclusion_iff_vertices (p q : Expr arity Constant)
    (constant : Constant → Behavior B root) (M : Behavior B root)
    (hp : p.AllConstants fun c => Below (constant c) M) :
    BoundedInclusion p q constant M ↔
      ∀ bits : Fin arity → Bool, Below (p.vertex constant M bits) (q.vertex constant M bits) := by
  constructor
  · intro included bits target f
    have h := included target f (vertexInput (M.restrict f) bits)
      (vertexInput_below (M.restrict f) bits)
    change (p.vertex (fun c => (constant c).restrict f) (M.restrict f) bits).app
      (𝟙 target) ⊆ (q.vertex (fun c => (constant c).restrict f)
        (M.restrict f) bits).app (𝟙 target) at h
    rw [← p.vertex_restrict constant M bits f, ← q.vertex_restrict constant M bits f] at h
    simpa only [Behavior.restrict, Category.comp_id] using h
  · intro coefficients target f
    apply (current_bounded_inclusion_iff_vertices p q _ _
      (p.allConstants_mono (fun _ h => h.restrict f) hp)).mpr
    intro bits
    rw [← p.vertex_restrict constant M bits f, ← q.vertex_restrict constant M bits f]
    simpa only [Behavior.restrict, Category.comp_id] using coefficients bits target f

theorem BoundedInclusion.apply {p q : Expr arity Constant}
    {constant : Constant → Behavior B root} {M : Behavior B root}
    (included : BoundedInclusion p q constant M)
    (input : Fin arity → Behavior B root) (bounded : ∀ i, Below (input i) M) :
    Below (p.eval constant input) (q.eval constant input) := by
  intro target f
  have h := included target f (fun i => (input i).restrict f)
    (fun i => (bounded i).restrict f)
  rw [← p.eval_restrict constant input f, ← q.eval_restrict constant input f] at h
  simpa only [Behavior.restrict, Category.comp_id] using h

end MinervaOrder.FutureEvidence.Polynomial

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.allConstants_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.allConstants_map

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.allConstants_substitute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.allConstants_substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.patterns_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.patterns_complete

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.patterns_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.patterns_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.eval_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.eval_map

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.eval_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.eval_substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.eval_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.eval_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.mem_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.mem_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Below.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Below.refl

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Below.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Below.trans

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Below.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Below.restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.eval_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.eval_below

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.probe_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.probe_current

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.probe_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.probe_below

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.current_inclusion_iff_truth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.current_inclusion_iff_truth

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.current_bounded_inclusion_iff_truth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.current_bounded_inclusion_iff_truth

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.vertexInput_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.vertexInput_below

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.vertexInput_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.vertexInput_current

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.vertex_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.vertex_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.current_bounded_inclusion_iff_vertices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.current_bounded_inclusion_iff_vertices

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.allConstants_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.allConstants_mono

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.bounded_inclusion_iff_vertices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.bounded_inclusion_iff_vertices

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.BoundedInclusion.apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.BoundedInclusion.apply
