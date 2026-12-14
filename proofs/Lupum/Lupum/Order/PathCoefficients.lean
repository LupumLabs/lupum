import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

/-! Exact typed words and covariant coefficients. No source interpretation,
runtime admission, budget, owner correspondence, or metric is assumed here. -/

namespace Lupum.Order.PathCoefficients

open Quiver

/-- A generator image is a complete typed word, including the empty word. -/
structure WordAssignment (V W : Type*) [Quiver V] [Quiver W] where
  obj : V → W
  generator : ∀ {x y : V}, (x ⟶ y) → Path (obj x) (obj y)

namespace WordAssignment

variable {V W U : Type*} [Quiver V] [Quiver W] [Quiver U]

def mapWord (F : WordAssignment V W) {x : V} :
    ∀ {y : V}, Path x y → Path (F.obj x) (F.obj y)
  | _, .nil => .nil
  | _, .cons p e => (mapWord F p).comp (F.generator e)

@[simp] theorem mapWord_nil (F : WordAssignment V W) (x : V) :
    F.mapWord (.nil : Path x x) = .nil := rfl

@[simp] theorem mapWord_cons (F : WordAssignment V W) {x y z : V}
    (p : Path x y) (e : y ⟶ z) :
    F.mapWord (p.cons e) = (F.mapWord p).comp (F.generator e) := rfl

@[simp] theorem mapWord_generator (F : WordAssignment V W) {x y : V} (e : x ⟶ y) :
    F.mapWord e.toPath = F.generator e := by
  simp [Hom.toPath]

@[simp] theorem mapWord_comp (F : WordAssignment V W) {x y z : V}
    (p : Path x y) (q : Path y z) :
    F.mapWord (p.comp q) = (F.mapWord p).comp (F.mapWord q) := by
  induction q with
  | nil => rfl
  | cons q e ih => simp only [Path.comp_cons, mapWord_cons, ih, Path.comp_assoc]

def identity (V : Type*) [Quiver V] : WordAssignment V V where
  obj := id
  generator := fun e => e.toPath

@[simp] theorem mapWord_identity {x y : V} (p : Path x y) :
    (identity V).mapWord p = p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
      change ((identity V).mapWord p).comp e.toPath = p.cons e
      rw [ih]
      rfl

def compose (F : WordAssignment V W) (G : WordAssignment W U) : WordAssignment V U where
  obj := G.obj ∘ F.obj
  generator := fun e => G.mapWord (F.generator e)

@[simp] theorem mapWord_compose (F : WordAssignment V W) (G : WordAssignment W U)
    {x y : V} (p : Path x y) :
    (F.compose G).mapWord p = G.mapWord (F.mapWord p) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
      change ((F.compose G).mapWord p).comp (G.mapWord (F.generator e)) =
        G.mapWord ((F.mapWord p).comp (F.generator e))
      rw [ih, mapWord_comp]
      rfl

end WordAssignment

variable {R : Type*} [Semiring R] {V : Type*} [Quiver V]
variable {E : V → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]

abbrev ZeroCochain (E : V → Type*) := ∀ x, E x

abbrev EdgeCochain (E : V → Type*) := ∀ (x y : V), (x ⟶ y) → E y

/-- Generator maps determine transport without path-law callbacks. -/
def transport (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y) {x : V} :
    ∀ {y : V}, Path x y → E x →ₗ[R] E y
  | _, .nil => LinearMap.id
  | _, .cons p e => (τ e).comp (transport τ p)

@[simp] theorem transport_nil (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y) (x : V) :
    transport τ (.nil : Path x x) = LinearMap.id := rfl

@[simp] theorem transport_cons (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    {x y z : V} (p : Path x y) (e : y ⟶ z) :
    transport τ (p.cons e) = (τ e).comp (transport τ p) := rfl

@[simp] theorem transport_generator (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    {x y : V} (e : x ⟶ y) : transport τ e.toPath = τ e := by
  simp [Hom.toPath]

@[simp] theorem transport_comp (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    {x y z : V} (p : Path x y) (q : Path y z) :
    transport τ (p.comp q) = (transport τ q).comp (transport τ p) := by
  induction q with
  | nil => simp only [Path.comp_nil, transport_nil, LinearMap.id_comp]
  | cons q e ih =>
      simp only [Path.comp_cons, transport_cons, ih, LinearMap.comp_assoc]

/-- The fold is the unique identity- and composition-preserving extension. -/
theorem transport_unique (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (L : ∀ {x y : V}, Path x y → E x →ₗ[R] E y)
    (nil : ∀ x, L (.nil : Path x x) = LinearMap.id)
    (comp : ∀ {x y z : V} (p : Path x y) (q : Path y z),
      L (p.comp q) = (L q).comp (L p))
    (generator : ∀ {x y : V} (e : x ⟶ y), L e.toPath = τ e)
    {x y : V} (p : Path x y) : L p = transport τ p := by
  induction p with
  | nil => exact nil _
  | cons p e ih =>
      rw [← Path.comp_toPath_eq_cons, comp, generator, ih]
      rfl

def differential (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y) :
    ZeroCochain E →ₗ[R] EdgeCochain E where
  toFun s x y e := s y - τ e (s x)
  map_add' s t := by
    funext x y e
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r s := by
    funext x y e
    simp only [Pi.smul_apply, map_smul, smul_sub, RingHom.id_apply]

/-- Every edge discrepancy is transported to the final fiber. -/
def wordSum (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (b : EdgeCochain E) {x : V} : ∀ {y : V}, Path x y → E y
  | _, .nil => 0
  | _, .cons p e => b _ _ e + τ e (wordSum τ b p)

@[simp] theorem wordSum_nil (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (b : EdgeCochain E) (x : V) : wordSum τ b (.nil : Path x x) = 0 := rfl

@[simp] theorem wordSum_cons (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (b : EdgeCochain E) {x y z : V} (p : Path x y) (e : y ⟶ z) :
    wordSum τ b (p.cons e) = b y z e + τ e (wordSum τ b p) := rfl

@[simp] theorem wordSum_generator (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (b : EdgeCochain E) {x y : V} (e : x ⟶ y) : wordSum τ b e.toPath = b x y e := by
  simp [Hom.toPath]

theorem wordSum_length_zero (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (b : EdgeCochain E) {x y : V} (p : Path x y) (empty : p.length = 0) :
    wordSum τ b p = 0 := by
  cases p with
  | nil => rfl
  | cons p e => exact False.elim ((Nat.succ_ne_zero _) empty)

theorem wordSum_comp (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (b : EdgeCochain E) {x y z : V} (p : Path x y) (q : Path y z) :
    wordSum τ b (p.comp q) = wordSum τ b q + transport τ q (wordSum τ b p) := by
  induction q with
  | nil => simp only [Path.comp_nil, wordSum_nil, transport_nil, LinearMap.id_apply, zero_add]
  | cons q e ih =>
      simp only [Path.comp_cons, wordSum_cons, ih, map_add,
        transport_cons, LinearMap.comp_apply]
      exact (add_assoc _ _ _).symm

theorem wordSum_add (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (b c : EdgeCochain E) {x y : V} (p : Path x y) :
    wordSum τ (b + c) p = wordSum τ b p + wordSum τ c p := by
  induction p with
  | nil => simp only [wordSum_nil, add_zero]
  | cons p e ih =>
      simp only [wordSum_cons, Pi.add_apply, ih, map_add]
      abel

theorem wordSum_smul (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (r : R) (b : EdgeCochain E) {x y : V} (p : Path x y) :
    wordSum τ (r • b) p = r • wordSum τ b p := by
  induction p with
  | nil => simp only [wordSum_nil, smul_zero]
  | cons p e ih => simp only [wordSum_cons, Pi.smul_apply, ih, map_smul, smul_add]

def wordSumMap (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    {x y : V} (p : Path x y) : EdgeCochain E →ₗ[R] E y where
  toFun b := wordSum τ b p
  map_add' b c := wordSum_add τ b c p
  map_smul' r b := wordSum_smul τ r b p

theorem wordSum_telescope (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (s : ZeroCochain E) {x y : V} (p : Path x y) :
    wordSum τ (differential τ s) p = s y - transport τ p (s x) := by
  induction p with
  | nil => simp only [wordSum_nil, transport_nil, LinearMap.id_apply, sub_self]
  | cons p e ih =>
      rw [wordSum_cons, ih]
      change (s _ - τ e (s _)) + τ e (s _ - transport τ p (s x)) =
        s _ - τ e (transport τ p (s x))
      rw [map_sub]
      abel

section Comparison

variable {W : Type*} [Quiver W]
variable {H : W → Type*} [∀ w, AddCommGroup (H w)] [∀ w, Module R (H w)]

def pullZero (F : WordAssignment V W) (α : ∀ x, H (F.obj x) →ₗ[R] E x) :
    ZeroCochain H →ₗ[R] ZeroCochain E where
  toFun s x := α x (s (F.obj x))
  map_add' s t := by funext x; exact (α x).map_add _ _
  map_smul' r s := by funext x; exact (α x).map_smul r _

def pullOne (F : WordAssignment V W)
    (τH : ∀ {x y : W}, (x ⟶ y) → H x →ₗ[R] H y)
    (α : ∀ x, H (F.obj x) →ₗ[R] E x) : EdgeCochain H →ₗ[R] EdgeCochain E where
  toFun b x y e := α y (wordSum τH b (F.generator e))
  map_add' b c := by
    funext x y e
    exact ((α y).comp (wordSumMap τH (F.generator e))).map_add b c
  map_smul' r b := by
    funext x y e
    exact ((α y).comp (wordSumMap τH (F.generator e))).map_smul r b

/-- Generator squares are premises, not a certificate of source admission. -/
theorem word_naturality (F : WordAssignment V W)
    (τE : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (τH : ∀ {x y : W}, (x ⟶ y) → H x →ₗ[R] H y)
    (α : ∀ x, H (F.obj x) →ₗ[R] E x)
    (square : ∀ {x y : V} (e : x ⟶ y),
      (τE e).comp (α x) = (α y).comp (transport τH (F.generator e)))
    {x y : V} (p : Path x y) :
    (transport τE p).comp (α x) = (α y).comp (transport τH (F.mapWord p)) := by
  induction p with
  | nil => simp only [transport_nil, WordAssignment.mapWord_nil,
      LinearMap.id_comp, LinearMap.comp_id]
  | cons p e ih =>
      simp only [transport_cons, WordAssignment.mapWord_cons, transport_comp]
      rw [LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, square,
        LinearMap.comp_assoc]

theorem wordSum_pullOne (F : WordAssignment V W)
    (τE : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (τH : ∀ {x y : W}, (x ⟶ y) → H x →ₗ[R] H y)
    (α : ∀ x, H (F.obj x) →ₗ[R] E x)
    (square : ∀ {x y : V} (e : x ⟶ y),
      (τE e).comp (α x) = (α y).comp (transport τH (F.generator e)))
    (b : EdgeCochain H) {x y : V} (p : Path x y) :
    wordSum τE (pullOne F τH α b) p = α y (wordSum τH b (F.mapWord p)) := by
  induction p with
  | nil => simp only [wordSum_nil, WordAssignment.mapWord_nil, map_zero]
  | cons p e ih =>
      rw [wordSum_cons, ih, WordAssignment.mapWord_cons, wordSum_comp, map_add]
      exact congrArg (_ + ·) (LinearMap.congr_fun (square e) _)

/-- The degree-zero and degree-one pullbacks are a two-term cochain map. -/
theorem pull_cochain (F : WordAssignment V W)
    (τE : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (τH : ∀ {x y : W}, (x ⟶ y) → H x →ₗ[R] H y)
    (α : ∀ x, H (F.obj x) →ₗ[R] E x)
    (square : ∀ {x y : V} (e : x ⟶ y),
      (τE e).comp (α x) = (α y).comp (transport τH (F.generator e))) :
    (differential τE).comp (pullZero F α) =
      (pullOne F τH α).comp (differential τH) := by
  apply LinearMap.ext
  intro s
  funext x y e
  change α y (s (F.obj y)) - τE e (α x (s (F.obj x))) =
    α y (wordSum τH (differential τH s) (F.generator e))
  rw [wordSum_telescope, map_sub]
  exact congrArg (_ - ·) (LinearMap.congr_fun (square e) _)

theorem pullOne_erased (F : WordAssignment V W)
    (τH : ∀ {x y : W}, (x ⟶ y) → H x →ₗ[R] H y)
    (α : ∀ x, H (F.obj x) →ₗ[R] E x) {x y : V} (e : x ⟶ y)
    (erased : (F.generator e).length = 0) (b : EdgeCochain H) :
    pullOne F τH α b x y e = 0 := by
  change α y (wordSum τH b (F.generator e)) = 0
  rw [wordSum_length_zero τH b (F.generator e) erased, map_zero]

@[simp] theorem pullZero_identity :
    pullZero (WordAssignment.identity V) (fun x => (LinearMap.id : E x →ₗ[R] E x)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro s
  funext x
  rfl

@[simp] theorem pullOne_identity
    (τ : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y) :
    pullOne (WordAssignment.identity V) τ (fun x => (LinearMap.id : E x →ₗ[R] E x)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro b
  funext x y e
  change wordSum τ b e.toPath = b x y e
  exact wordSum_generator τ b e

section Composite

variable {U : Type*} [Quiver U]
variable {K : U → Type*} [∀ u, AddCommGroup (K u)] [∀ u, Module R (K u)]

theorem pullZero_compose (F : WordAssignment V W) (G : WordAssignment W U)
    (α : ∀ x, H (F.obj x) →ₗ[R] E x) (β : ∀ w, K (G.obj w) →ₗ[R] H w) :
    pullZero (F.compose G) (fun x => (α x).comp (β (F.obj x))) =
      (pullZero F α).comp (pullZero G β) := by
  apply LinearMap.ext
  intro s
  funext x
  rfl

theorem pullOne_compose (F : WordAssignment V W) (G : WordAssignment W U)
    (τH : ∀ {x y : W}, (x ⟶ y) → H x →ₗ[R] H y)
    (τK : ∀ {x y : U}, (x ⟶ y) → K x →ₗ[R] K y)
    (α : ∀ x, H (F.obj x) →ₗ[R] E x) (β : ∀ w, K (G.obj w) →ₗ[R] H w)
    (square : ∀ {x y : W} (e : x ⟶ y),
      (τH e).comp (β x) = (β y).comp (transport τK (G.generator e))) :
    pullOne (F.compose G) τK (fun x => (α x).comp (β (F.obj x))) =
      (pullOne F τH α).comp (pullOne G τK β) := by
  apply LinearMap.ext
  intro b
  funext x y e
  change α y (β (F.obj y) (wordSum τK b (G.mapWord (F.generator e)))) =
    α y (wordSum τH (pullOne G τK β b) (F.generator e))
  rw [wordSum_pullOne G τH τK β square]

theorem composite_square (F : WordAssignment V W) (G : WordAssignment W U)
    (τE : ∀ {x y : V}, (x ⟶ y) → E x →ₗ[R] E y)
    (τH : ∀ {x y : W}, (x ⟶ y) → H x →ₗ[R] H y)
    (τK : ∀ {x y : U}, (x ⟶ y) → K x →ₗ[R] K y)
    (α : ∀ x, H (F.obj x) →ₗ[R] E x) (β : ∀ w, K (G.obj w) →ₗ[R] H w)
    (squareF : ∀ {x y : V} (e : x ⟶ y),
      (τE e).comp (α x) = (α y).comp (transport τH (F.generator e)))
    (squareG : ∀ {x y : W} (e : x ⟶ y),
      (τH e).comp (β x) = (β y).comp (transport τK (G.generator e)))
    {x y : V} (e : x ⟶ y) :
    (τE e).comp ((α x).comp (β (F.obj x))) =
      ((α y).comp (β (F.obj y))).comp (transport τK ((F.compose G).generator e)) := by
  rw [← LinearMap.comp_assoc, squareF, LinearMap.comp_assoc,
    word_naturality G τH τK β squareG, ← LinearMap.comp_assoc]
  rfl

end Composite

end Comparison

end Lupum.Order.PathCoefficients

/-- info: 'Lupum.Order.PathCoefficients.WordAssignment' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.WordAssignment

/-- info: 'Lupum.Order.PathCoefficients.WordAssignment.mapWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.WordAssignment.mapWord

/-- info: 'Lupum.Order.PathCoefficients.WordAssignment.mapWord_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.WordAssignment.mapWord_nil

/-- info: 'Lupum.Order.PathCoefficients.WordAssignment.mapWord_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.WordAssignment.mapWord_cons

/-- info: 'Lupum.Order.PathCoefficients.WordAssignment.mapWord_generator' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.WordAssignment.mapWord_generator

/-- info: 'Lupum.Order.PathCoefficients.WordAssignment.mapWord_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.WordAssignment.mapWord_comp

/-- info: 'Lupum.Order.PathCoefficients.WordAssignment.identity' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.WordAssignment.identity

/-- info: 'Lupum.Order.PathCoefficients.WordAssignment.mapWord_identity' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.WordAssignment.mapWord_identity

/-- info: 'Lupum.Order.PathCoefficients.WordAssignment.compose' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.WordAssignment.compose

/-- info: 'Lupum.Order.PathCoefficients.WordAssignment.mapWord_compose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.WordAssignment.mapWord_compose

/-- info: 'Lupum.Order.PathCoefficients.ZeroCochain' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.ZeroCochain

/-- info: 'Lupum.Order.PathCoefficients.EdgeCochain' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.EdgeCochain

/-- info: 'Lupum.Order.PathCoefficients.transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.transport

/-- info: 'Lupum.Order.PathCoefficients.transport_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.transport_nil

/-- info: 'Lupum.Order.PathCoefficients.transport_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.transport_cons

/-- info: 'Lupum.Order.PathCoefficients.transport_generator' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.transport_generator

/-- info: 'Lupum.Order.PathCoefficients.transport_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.transport_comp

/-- info: 'Lupum.Order.PathCoefficients.transport_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.transport_unique

/-- info: 'Lupum.Order.PathCoefficients.differential' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.differential

/-- info: 'Lupum.Order.PathCoefficients.wordSum' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSum

/-- info: 'Lupum.Order.PathCoefficients.wordSum_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSum_nil

/-- info: 'Lupum.Order.PathCoefficients.wordSum_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSum_cons

/-- info: 'Lupum.Order.PathCoefficients.wordSum_generator' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSum_generator

/-- info: 'Lupum.Order.PathCoefficients.wordSum_length_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSum_length_zero

/-- info: 'Lupum.Order.PathCoefficients.wordSum_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSum_comp

/-- info: 'Lupum.Order.PathCoefficients.wordSum_add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSum_add

/-- info: 'Lupum.Order.PathCoefficients.wordSum_smul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSum_smul

/-- info: 'Lupum.Order.PathCoefficients.wordSumMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSumMap

/-- info: 'Lupum.Order.PathCoefficients.wordSum_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSum_telescope

/-- info: 'Lupum.Order.PathCoefficients.pullZero' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.pullZero

/-- info: 'Lupum.Order.PathCoefficients.pullOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.pullOne

/-- info: 'Lupum.Order.PathCoefficients.word_naturality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.word_naturality

/-- info: 'Lupum.Order.PathCoefficients.wordSum_pullOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.wordSum_pullOne

/-- info: 'Lupum.Order.PathCoefficients.pull_cochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.pull_cochain

/-- info: 'Lupum.Order.PathCoefficients.pullOne_erased' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.pullOne_erased

/-- info: 'Lupum.Order.PathCoefficients.pullZero_identity' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.pullZero_identity

/-- info: 'Lupum.Order.PathCoefficients.pullOne_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.pullOne_identity

/-- info: 'Lupum.Order.PathCoefficients.pullZero_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.pullZero_compose

/-- info: 'Lupum.Order.PathCoefficients.pullOne_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.pullOne_compose

/-- info: 'Lupum.Order.PathCoefficients.composite_square' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.PathCoefficients.composite_square
