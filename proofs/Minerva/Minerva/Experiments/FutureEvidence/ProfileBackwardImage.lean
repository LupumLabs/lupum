import Minerva.Experiments.FutureEvidence.ProfileExtension

/-! Idempotent propagation needs increasing joins only in its actual fixed image. -/

namespace Minerva.Experiments.FutureEvidence.ProfileBackwardImage

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension

variable {D : Type} [SemilatticeSup D] [OrderBot D]

/-- Finite algebraic laws; no profile evaluator or ambient countable join is assumed. -/
structure Propagation (D : Type) [SemilatticeSup D] [OrderBot D] where
  map : D → D
  bottom : map ⊥ = ⊥
  join : ∀ x y, map (x ⊔ y) = map x ⊔ map y
  idempotent : ∀ x, map (map x) = map x

variable (φ : Propagation D)

abbrev Fixed := { x : D // φ.map x = x }

def image (x : D) : Fixed φ := ⟨φ.map x, φ.idempotent x⟩

def fixedBottom : Fixed φ := ⟨⊥, φ.bottom⟩

def fixedJoin (x y : Fixed φ) : Fixed φ :=
  ⟨x.1 ⊔ y.1, by rw [φ.join, x.2, y.2]⟩

theorem map_mono : Monotone φ.map := by
  intro x y below
  have same := congrArg φ.map (sup_eq_right.mpr below)
  rw [φ.join] at same
  exact sup_eq_right.mp same

/-- An ordinary order property of a specified subtype, independent of tail solutions. -/
def HasIncreasingSups : Prop :=
  ∀ u : ℕ → Fixed φ, Monotone u → ∃ s, IsLUB (Set.range u) s

private def imagePrefix (u : ℕ → Fixed φ) : ℕ → Fixed φ
  | 0 => fixedBottom φ
  | n + 1 => fixedJoin φ (imagePrefix u n) (u n)

private theorem prefix_mono (u : ℕ → Fixed φ) : Monotone (imagePrefix φ u) :=
  monotone_nat_of_le_succ (fun _ => le_sup_left (α := D))

private theorem prefix_le (u : ℕ → Fixed φ) (b : Fixed φ) (bound : ∀ n, u n ≤ b) :
    ∀ n, imagePrefix φ u n ≤ b := by
  intro n
  induction n with
  | zero => exact bot_le (α := D)
  | succ n ih => exact sup_le ih (bound n)

/-- Arbitrary countable image joins are derived from increasing finite prefixes. -/
noncomputable def imageSup (complete : HasIncreasingSups φ) (u : ℕ → Fixed φ) : Fixed φ :=
  Classical.choose (complete (imagePrefix φ u) (prefix_mono φ u))

private theorem imageSup_isLUB (complete : HasIncreasingSups φ) (u : ℕ → Fixed φ) :
    IsLUB (Set.range (imagePrefix φ u)) (imageSup φ complete u) :=
  Classical.choose_spec (complete (imagePrefix φ u) (prefix_mono φ u))

theorem le_imageSup (complete : HasIncreasingSups φ) (u : ℕ → Fixed φ) (n : ℕ) :
    u n ≤ imageSup φ complete u :=
  (le_sup_right (α := D)).trans ((imageSup_isLUB φ complete u).1 (Set.mem_range_self (n + 1)))

theorem imageSup_le (complete : HasIncreasingSups φ) (u : ℕ → Fixed φ) (b : Fixed φ)
    (bound : ∀ n, u n ≤ b) : imageSup φ complete u ≤ b :=
  (imageSup_isLUB φ complete u).2 (by rintro _ ⟨n, rfl⟩; exact prefix_le φ u b bound n)

abbrev Tail (D : Type) (m : ℕ) := { k : ℕ // m ≤ k } → D

def after {m : ℕ} (k : { k : ℕ // m ≤ k }) (n : ℕ) : { k : ℕ // m ≤ k } :=
  ⟨k.1 + 1 + n, by omega⟩

def Satisfies {m : ℕ} (x : Tail D m) : Prop :=
  ∀ k, φ.map (x (after k 0)) ≤ x k

/-- Exactly the original pointwise-ordered admissible tails. -/
abbrev Value (m : ℕ) := { x : Tail D m // Satisfies φ x }

def zero (m : ℕ) : Value φ m :=
  ⟨fun _ => ⊥, fun _ => by rw [φ.bottom]⟩

def sup {m : ℕ} (x y : Value φ m) : Value φ m :=
  ⟨fun k => x.1 k ⊔ y.1 k, fun k => by rw [φ.join]; exact sup_le_sup (x.2 k) (y.2 k)⟩

def restrict {m n : ℕ} (h : m ≤ n) (x : Value φ m) : Value φ n :=
  ⟨fun k => x.1 ⟨k.1, h.trans k.2⟩, fun k => x.2 ⟨k.1, h.trans k.2⟩⟩

def values : ℕ ⥤ Type where
  obj := Value φ
  map f := ↾restrict φ (leOfHom f)
  map_id _ := by ext x k; rfl
  map_comp _ _ := by ext x k; rfl

def joins : Joins (values φ) where
  order _ := {
    le x y := ∀ k, x.1 k ≤ y.1 k
    le_refl _ _ := le_rfl
    le_trans _ _ _ first last k := (first k).trans (last k)
    le_antisymm _ _ first last := Subtype.ext (funext (fun k => le_antisymm (first k) (last k)))
    sup := sup φ
    le_sup_left _ _ _ := le_sup_left
    le_sup_right _ _ _ := le_sup_right
    sup_le _ _ _ first last k := sup_le (first k) (last k) }
  bottom := zero φ
  bottom_le _ _ _ := bot_le
  map_bottom _ := rfl
  map_sup _ _ _ := rfl

theorem image_antitone {m : ℕ} (x : Value φ m) {i j : { k : ℕ // m ≤ k }}
    (later : i.1 ≤ j.1) : φ.map (x.1 j) ≤ φ.map (x.1 i) := by
  obtain ⟨n, equal⟩ := Nat.exists_eq_add_of_le later
  obtain ⟨j, hj⟩ := j
  dsimp only at equal
  subst j
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have step := map_mono φ (x.2 ⟨i.1 + n, by omega⟩)
    rw [φ.idempotent] at step
    exact step.trans (ih (by omega) (by change i.1 ≤ i.1 + n; omega))

noncomputable def futureSup (complete : HasIncreasingSups φ) {m : ℕ} (d : Tail D m)
    (k : { k : ℕ // m ≤ k }) : Fixed φ :=
  imageSup φ complete (fun n => image φ (d (after k n)))

theorem image_le_futureSup (complete : HasIncreasingSups φ) {m : ℕ} (d : Tail D m)
    (k : { k : ℕ // m ≤ k }) (n : ℕ) : φ.map (d (after k n)) ≤ (futureSup φ complete d k).1 :=
  le_imageSup φ complete (fun j => image φ (d (after k j))) n

/-- The admissible majorant supplies a bound inside the fixed image, below its current value. -/
theorem futureSup_le_image (complete : HasIncreasingSups φ) {m : ℕ} (d : Tail D m)
    (x : Value φ m) (bound : ∀ k, d k ≤ x.1 k) (k : { k : ℕ // m ≤ k }) :
    (futureSup φ complete d k).1 ≤ φ.map (x.1 (after k 0)) := by
  apply imageSup_le φ complete _ (image φ (x.1 (after k 0)))
  intro n
  exact (map_mono φ (bound _)).trans (image_antitone φ x (by dsimp [after]; omega))

theorem futureSup_step (complete : HasIncreasingSups φ) {m : ℕ} (d : Tail D m)
    (k : { k : ℕ // m ≤ k }) :
    futureSup φ complete d k = fixedJoin φ (image φ (d (after k 0)))
      (futureSup φ complete d (after k 0)) := by
  apply Subtype.ext
  apply le_antisymm
  · apply imageSup_le φ complete _ (fixedJoin φ _ _)
    intro n
    cases n with
    | zero => exact le_sup_left (α := D)
    | succ n =>
      have key : after (after k 0) n = after k (n + 1) := by
        apply Subtype.ext
        dsimp [after]
        omega
      change φ.map (d (after k (n + 1))) ≤ φ.map (d (after k 0)) ⊔ _
      rw [← key]
      exact (image_le_futureSup φ complete d (after k 0) n).trans le_sup_right
  · apply sup_le (image_le_futureSup φ complete d k 0)
    apply imageSup_le φ complete _ (futureSup φ complete d k)
    intro n
    have key : after (after k 0) n = after k (n + 1) := by
      apply Subtype.ext
      dsimp [after]
      omega
    change φ.map (d (after (after k 0) n)) ≤ _
    rw [key]
    exact image_le_futureSup φ complete d k (n + 1)

noncomputable def realize (complete : HasIncreasingSups φ) {m : ℕ} (d : Tail D m) : Value φ m := by
  refine ⟨fun k => d k ⊔ (futureSup φ complete d k).1, ?_⟩
  intro k
  rw [φ.join, (futureSup φ complete d (after k 0)).2]
  have step := congrArg Subtype.val (futureSup_step φ complete d k)
  exact (le_of_eq step.symm).trans le_sup_right

theorem realize_upper (complete : HasIncreasingSups φ) {m : ℕ} (d : Tail D m)
    (k : { k : ℕ // m ≤ k }) : d k ≤ (realize φ complete d).1 k := le_sup_left

theorem realize_least (complete : HasIncreasingSups φ) {m : ℕ} (d : Tail D m)
    (x : Value φ m) (bound : ∀ k, d k ≤ x.1 k) : (joins φ).le (realize φ complete d) x := by
  intro k
  exact sup_le (bound k) ((futureSup_le_image φ complete d x bound k).trans (x.2 k))

theorem realize_restrict (complete : HasIncreasingSups φ) {m n : ℕ} (h : m ≤ n) (d : Tail D m) :
    restrict φ h (realize φ complete d) =
      realize φ complete (fun k => d ⟨k.1, h.trans k.2⟩) := by
  apply Subtype.ext
  funext k
  rfl

noncomputable def coordinate {m : ℕ} (R : Behavior (values φ) m)
    (k : { k : ℕ // m ≤ k }) : D :=
  (R.app (homOfLE k.2)).sup (fun a => a.1 ⟨k.1, le_rfl⟩)

/-- Persistence turns finite current scalar constraints into whole-tail upper bounds. -/
theorem upperBound_iff_coordinate {m : ℕ} (R : Behavior (values φ) m) (x : Value φ m) :
    (joins φ).ordered.UpperBound R x ↔ ∀ k, coordinate φ R k ≤ x.1 k := by
  constructor
  · intro bound k
    apply Finset.sup_le
    intro a member
    exact bound k.1 (homOfLE k.2) a member ⟨k.1, le_rfl⟩
  · intro bound n f a member k
    have moved := R.transport f (homOfLE k.2) member
    exact (Finset.le_sup (f := fun b => b.1 ⟨k.1, le_rfl⟩) moved).trans
      (bound ⟨k.1, (leOfHom f).trans k.2⟩)

noncomputable def evaluate (complete : HasIncreasingSups φ) {m : ℕ}
    (R : Behavior (values φ) m) : Value φ m := realize φ complete (coordinate φ R)

theorem evaluate_upper (complete : HasIncreasingSups φ) {m : ℕ} (R : Behavior (values φ) m) :
    (joins φ).ordered.UpperBound R (evaluate φ complete R) :=
  (upperBound_iff_coordinate φ R _).mpr (realize_upper φ complete _)

theorem evaluate_least (complete : HasIncreasingSups φ) {m : ℕ} (R : Behavior (values φ) m)
    (x : Value φ m) (bound : (joins φ).ordered.UpperBound R x) :
    (joins φ).le (evaluate φ complete R) x :=
  realize_least φ complete _ x ((upperBound_iff_coordinate φ R x).mp bound)

theorem evaluate_stable (complete : HasIncreasingSups φ) {m n : ℕ} (f : m ⟶ n)
    (R : Behavior (values φ) m) :
    (values φ).map f (evaluate φ complete R) = evaluate φ complete (R.restrict f) := by
  apply Subtype.ext
  funext k
  rfl

noncomputable def suprema (complete : HasIncreasingSups φ) :
    OrderedDiagram.StableSuprema (joins φ).ordered where
  sup := evaluate φ complete
  upper := evaluate_upper φ complete
  least := evaluate_least φ complete
  stable := evaluate_stable φ complete

noncomputable def algebra (complete : HasIncreasingSups φ) : Algebra ℕ := (suprema φ complete).algebra

def constant (m : ℕ) (b : Fixed φ) : Value φ m :=
  ⟨fun _ => b.1, fun _ => by rw [b.2]⟩

private noncomputable def cumulative {X : ℕ ⥤ Type} (c : ∀ m, ℕ → X.obj m)
    (natural : ∀ {m n} (f : m ⟶ n) j, X.map f (c m j) = c n j) (m : ℕ) : Behavior X m where
  app {n} _ := by classical exact (Finset.range (n + 1)).image (c n)
  transport := by
    classical
    intro n k f g a member
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr ⟨j, ?_, (natural g j).symm⟩
    have earlier := Finset.mem_range.mp hj
    have later := leOfHom g
    exact Finset.mem_range.mpr (by omega)

private theorem mem_cumulative_iff {X : ℕ ⥤ Type} (c : ∀ m, ℕ → X.obj m)
    (natural : ∀ {m n} (f : m ⟶ n) j, X.map f (c m j) = c n j)
    {m n : ℕ} (f : m ⟶ n) (a : X.obj n) :
    a ∈ (cumulative c natural m).app f ↔ ∃ j, j ≤ n ∧ c n j = a := by
  classical
  simp only [cumulative, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- Finite persistent prefixes of actual fixed values, with arbitrarily late births. -/
noncomputable def imageBirths (u : ℕ → Fixed φ) (m : ℕ) : Behavior (values φ) m :=
  cumulative (fun n j => constant φ n (u j)) (fun _ _ => rfl) m

theorem imageBirths_member (u : ℕ → Fixed φ) {m n : ℕ} (f : m ⟶ n) :
    constant φ n (u n) ∈ (imageBirths φ u m).app f :=
  (mem_cumulative_iff (X := values φ) (fun n j => constant φ n (u j))
    (fun _ _ => rfl) f _).mpr ⟨n, le_rfl, rfl⟩

/-- The image requirement is necessary for full stable profile suprema in the given order. -/
theorem hasIncreasingSups_of_suprema (S : OrderedDiagram.StableSuprema (joins φ).ordered) :
    HasIncreasingSups φ := by
  classical
  intro u _
  let R := imageBirths φ u 0
  let x := S.sup R
  refine ⟨image φ (x.1 ⟨0, le_rfl⟩), ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    have bound := S.upper R n (homOfLE (Nat.zero_le n)) (constant φ n (u n))
      (imageBirths_member φ u (homOfLE (Nat.zero_le n))) ⟨n, le_rfl⟩
    have moved := map_mono φ bound
    change φ.map (u n).1 ≤ φ.map (x.1 ⟨n, Nat.zero_le n⟩) at moved
    rw [(u n).2] at moved
    exact moved.trans (image_antitone φ x (Nat.zero_le n))
  · intro b bound
    have majorant : (joins φ).ordered.UpperBound R (constant φ 0 b) := by
      intro n f a member k
      obtain ⟨j, _, rfl⟩ := (mem_cumulative_iff (X := values φ)
        (fun n j => constant φ n (u j)) (fun _ _ => rfl) f a).mp member
      exact bound (Set.mem_range_self j)
    have least := S.least R (constant φ 0 b) majorant ⟨0, le_rfl⟩
    have moved := map_mono φ least
    change φ.map (x.1 ⟨0, le_rfl⟩) ≤ φ.map b.1 at moved
    rwa [b.2] at moved

theorem nonempty_suprema_iff :
    Nonempty (OrderedDiagram.StableSuprema (joins φ).ordered) ↔ HasIncreasingSups φ :=
  ⟨fun ⟨S⟩ => hasIncreasingSups_of_suprema φ S, fun complete => ⟨suprema φ complete⟩⟩

variable {X : ℕ ⥤ Type}

private theorem hom_inv_apply (e : X ≅ values φ) (m : ℕ) (x : Value φ m) :
    e.hom.app m (e.inv.app m x) = x :=
  congrArg (fun θ => θ.app m x) e.inv_hom_id

/-- The inverse represents every satisfying tail in the unchanged abstract carrier. -/
noncomputable def representedEvaluate (complete : HasIncreasingSups φ) (e : X ≅ values φ)
    {m : ℕ} (R : Behavior X m) : X.obj m :=
  e.inv.app m (evaluate φ complete (R.map e.hom))

noncomputable def representedSuprema (complete : HasIncreasingSups φ) (J : Joins X)
    (e : X ≅ values φ)
    (order : ∀ m (x y : X.obj m), J.le x y ↔ (joins φ).le (e.hom.app m x) (e.hom.app m y)) :
    OrderedDiagram.StableSuprema J.ordered where
  sup := representedEvaluate φ complete e
  upper R n f a member := by
    apply (order n _ _).mpr
    change (joins φ).le (e.hom.app n a)
      (e.hom.app n (X.map f (e.inv.app _ (evaluate φ complete (R.map e.hom)))))
    rw [e.hom.naturality_apply, hom_inv_apply]
    exact evaluate_upper φ complete (R.map e.hom) n f _
      ((CurrentGenerated.mem_map_iff e.hom R f _).mpr ⟨a, member, rfl⟩)
  least R x bound := by
    apply (order _ _ _).mpr
    change (joins φ).le (e.hom.app _ (e.inv.app _ (evaluate φ complete (R.map e.hom)))) (e.hom.app _ x)
    rw [hom_inv_apply]
    apply evaluate_least
    intro n f b member
    obtain ⟨a, ha, rfl⟩ := (CurrentGenerated.mem_map_iff e.hom R f b).mp member
    have moved := (order n _ _).mp (bound n f a ha)
    change (joins φ).le (e.hom.app n a) (e.hom.app n (X.map f x)) at moved
    rwa [e.hom.naturality_apply] at moved
  stable f R := by
    change X.map f (e.inv.app _ (evaluate φ complete (R.map e.hom))) = _
    rw [← e.inv.naturality_apply, evaluate_stable]
    rfl

/-- Preserve the entire independently supplied delayed thin action and its chosen joins. -/
noncomputable def fixedExtension (complete : HasIncreasingSups φ) (τ : ThinAlgebra ℕ)
    (J : Joins τ.A) (compatible : CutCompatible τ J) (e : τ.A ≅ values φ)
    (order : ∀ m (x y : τ.A.obj m), J.le x y ↔ (joins φ).le (e.hom.app m x) (e.hom.app m y)) :
    FixedExtension τ J := by
  let S := representedSuprema φ complete J e order
  let E : Extension τ := {
    action := S.action
    unit := S.algebra.unit
    assoc := S.algebra.assoc
    thin := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro R
      change S.sup R.1 = τ.a.app m R
      apply S.sup_unique
      · exact (thin_le_iff τ J compatible R _).mp (J.refl _)
      · intro x bound
        exact (thin_le_iff τ J compatible R x).mpr bound }
  refine ⟨E, (E.preservesJoins_iff_order J).mpr ?_⟩
  intro m x y
  exact S.le_iff x y

theorem fixedExtension_action (complete : HasIncreasingSups φ) (τ : ThinAlgebra ℕ)
    (J : Joins τ.A) (compatible : CutCompatible τ J) (e : τ.A ≅ values φ)
    (order : ∀ m (x y : τ.A.obj m), J.le x y ↔ (joins φ).le (e.hom.app m x) (e.hom.app m y))
    {m : ℕ} (R : Behavior τ.A m) :
    (fixedExtension φ complete τ J compatible e order).1.action.app m R =
      representedEvaluate φ complete e R := rfl

end Minerva.Experiments.FutureEvidence.ProfileBackwardImage

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.Propagation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.Propagation

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.Fixed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.Fixed

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.image' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.image

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.fixedBottom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.fixedBottom

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.fixedJoin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.fixedJoin

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.map_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.map_mono

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.HasIncreasingSups' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.HasIncreasingSups

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.imageSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.imageSup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.le_imageSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.le_imageSup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.imageSup_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.imageSup_le

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.Tail' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.Tail

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.after

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.Satisfies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.Satisfies

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.Value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.Value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.zero

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.sup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.sup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.values

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.joins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.joins

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.image_antitone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.image_antitone

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.futureSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.futureSup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.image_le_futureSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.image_le_futureSup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.futureSup_le_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.futureSup_le_image

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.futureSup_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.futureSup_step

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.realize

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.realize_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.realize_upper

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.realize_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.realize_least

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.realize_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.realize_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.coordinate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.coordinate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.upperBound_iff_coordinate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.upperBound_iff_coordinate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.evaluate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.evaluate_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.evaluate_upper

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.evaluate_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.evaluate_least

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.evaluate_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.evaluate_stable

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.suprema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.suprema

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.algebra

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.constant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.constant

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.imageBirths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.imageBirths

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.imageBirths_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.imageBirths_member

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.hasIncreasingSups_of_suprema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.hasIncreasingSups_of_suprema

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.nonempty_suprema_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.nonempty_suprema_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.representedEvaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.representedEvaluate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.representedSuprema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.representedSuprema

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.fixedExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.fixedExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImage.fixedExtension_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImage.fixedExtension_action
