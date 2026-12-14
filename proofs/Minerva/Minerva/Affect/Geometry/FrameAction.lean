import Minerva.Affect.Geometry.VertexDescent
import Minerva.Affect.Geometry.RootedChartGraph

/-! A frame represents the full dependent value at a chart by one semantic
token. A checked step must also implement the proposed action on that token. -/

namespace Minerva.Affect.Geometry.Cube.VertexDescent

/-- Each active crossing preserves the same token in its two chart frames. -/
structure Frames {n : ℕ} (C : System n) (Token : Type*) where
  encode : (p : Chamber n) → Token ≃ C.Value p
  crossing : ∀ {p q} (e : C.Edge p q) x, C.cross e (encode p x) = encode q x

namespace Frames

variable {n k l : ℕ} {C : System n} {Token : Type*}

def root (F : Frames C Token) (p : Chamber n) (x : Token) : Root C := ⟨p, F.encode p x⟩

/-- Coverage and a single token construct every incidence of the family. -/
def selected (F : Frames C Token) {s : Simplex n k} {p : Chamber n}
    (cover : ∀ i, Contains p (s i)) (x : Token) : Selected C s (F.root p x) where
  rootContains := cover
  value _ q _ := F.encode q x
  overlap _ _ _ _ _ := rfl
  edge _ _ _ e _ _ := F.crossing e x
  anchored _ := rfl

/-- A supplied section uses this token at every exposed incidence. -/
def Represents {s : Simplex n k} {r : Root C} (F : Frames C Token)
    (Z : Selected C s r) (x : Token) : Prop :=
  ∀ i p hp, Z.value i p hp = F.encode p x

theorem selected_represents (F : Frames C Token) {s : Simplex n k} {p : Chamber n}
    (cover : ∀ i, Contains p (s i)) (x : Token) : F.Represents (F.selected cover x) x :=
  fun _ _ _ => rfl

private theorem path_preserves (F : Frames C Token) {s : Simplex n k} {p q : Chamber n}
    (path : RootedChartGraph.Path C s p q) (x : Token) :
    path.apply (F.encode p x) = F.encode q x := by
  induction path with
  | nil => rfl
  | snoc rest step ih =>
    rw [RootedChartGraph.Path.apply, ih, F.crossing]

/-- Root-reaching paths identify the single token of an existing selection
when all crossings are frame changes. -/
theorem represents_of_root_paths (F : Frames C Token) {s : Simplex n k} {r : Root C}
    (paths : RootedChartGraph.RootPaths C s r) (Z : Selected C s r) :
    F.Represents Z ((F.encode r.chart).symm r.value) := by
  intro i p hp
  let x := (F.encode r.chart).symm r.value
  let path := paths.path p ⟨i, hp⟩
  have rootValue : F.encode r.chart x = r.value := (F.encode r.chart).apply_symm_apply r.value
  calc
    Z.value i p hp = path.apply r.value := (paths.candidate_eq Z i p hp).symm
    _ = path.apply (F.encode r.chart x) := congrArg path.apply rootValue.symm
    _ = F.encode p x := F.path_preserves path x

variable {F : Frames C Token} {s : Simplex n k} {r r' : Root C} {x : Token}

theorem Represents.root_value {Z : Selected C s r} (represented : F.Represents Z x) :
    r.value = F.encode r.chart x :=
  (Z.anchored 0).symm.trans (represented 0 _ (Z.rootContains 0))

theorem Represents.reindex {Z : Selected C s r} (represented : F.Represents Z x)
    (α : Fin (l + 1) →o Fin (k + 1)) : F.Represents (Z.reindex α) x :=
  fun i p hp => represented (α i) p hp

theorem Represents.eq_at_same_root {Z Y : Selected C s r}
    (left : F.Represents Z x) (right : F.Represents Y x) : Z = Y :=
  Selected.ext fun i p hp => (left i p hp).trans (right i p hp).symm

/-- Rebase an encoded value through the token. The original chart remains
part of the comparison. -/
def rebase (F : Frames C Token) (p q : Chamber n) : C.Value p ≃ C.Value q :=
  (F.encode p).symm.trans (F.encode q)

theorem Represents.rebase_roots {Z : Selected C s r} {t : Simplex n l} {Y : Selected C t r'}
    (left : F.Represents Z x) (right : F.Represents Y x) :
    F.rebase r.chart r'.chart r.value = r'.value := by
  rw [left.root_value, right.root_value]
  change F.encode r'.chart ((F.encode r.chart).symm (F.encode r.chart x)) = _
  rw [Equiv.symm_apply_apply]

end Frames

/-- Compare the whole pair at the actual selected source chart. The step
already supplies a typed base map and its dependent action. -/
theorem Step.represents {n m k : ℕ} {C : System n} {D : System m}
    {Source Target : Type*} {σ : Map n m} {s : Simplex n k} {t : Simplex m k}
    {r : Root C} {q : Root D} {Z : Selected C s r} (H : Step σ t q Z)
    (F : Frames C Source) (G : Frames D Target) {x : Source} {y : Target}
    (present : F.Represents Z x)
    (transfer : ∀ p, H.witness.transfer p (F.encode (H.witness.chart p) x) = G.encode p y) :
    G.Represents H.target y := by
  intro i p hp
  change H.witness.transfer p
    (Z.value i (H.witness.chart p) (H.witness.cover i p hp)) = G.encode p y
  rw [present i _ (H.witness.cover i p hp), transfer p]

/-- For a retained payload and a tuple of Boolean coordinates, the semantic
action composes while each step still consumes the actual preceding family. -/
theorem TwoStep.represents_comp {n m a k : ℕ} {Payload : Type*}
    {C : System n} {D : System m} {E : System a}
    {σ : Map n m} {τ : Map m a} {s : Simplex n k} {t : Simplex m k} {u : Simplex a k}
    {r : Root C} {q : Root D} {v : Root E} {Z : Selected C s r}
    (H : TwoStep σ τ t u q v Z)
    (F : Frames C (Payload × Vertex n)) (G : Frames D (Payload × Vertex m))
    (I : Frames E (Payload × Vertex a)) {x : Payload × Vertex n}
    (present : F.Represents Z x)
    (first : ∀ p, H.first.witness.transfer p (F.encode (H.first.witness.chart p) x) =
      G.encode p (x.1, σ.eval x.2))
    (second : ∀ p, H.second.witness.transfer p
      (G.encode (H.second.witness.chart p) (x.1, σ.eval x.2)) =
      I.encode p (x.1, τ.eval (σ.eval x.2))) :
    I.Represents H.second.target (x.1, (σ.comp τ).eval x.2) := by
  rw [Map.eval_comp]
  exact H.second.represents G I (H.first.represents F G present first) second

/-- Relabelling an order fixes it only when every axis label is fixed. -/
theorem relabel_root_fixed_iff {m : ℕ} (p ρ : Chamber m) :
    p.trans ρ = p ↔ ρ = Equiv.refl (Fin m) := by
  constructor
  · intro same
    apply Equiv.ext
    intro i
    obtain ⟨j, rfl⟩ := p.surjective i
    exact congrArg (fun q : Chamber m => q j) same
  · rintro rfl
    apply Equiv.ext
    intro i
    rfl

/-- Table equality and equivariant relabelling conflict on a table with a
nontrivial output stabilizer when the chosen root is observable. -/
theorem no_literal_root_at_stabilized_table {n m : ℕ} (σ : Map n m)
    (ρ : Chamber m) (nontrivial : ρ ≠ Equiv.refl (Fin m))
    (stable : σ.comp (fun i => .axis (ρ.symm i)) = σ) :
    ¬ ∃ chooseRoot : Map n m → Chamber m,
      chooseRoot (σ.comp (fun i => .axis (ρ.symm i))) = (chooseRoot σ).trans ρ := by
  rintro ⟨chooseRoot, equivariant⟩
  rw [stable] at equivariant
  exact nontrivial ((relabel_root_fixed_iff (chooseRoot σ) ρ).mp equivariant.symm)

end Minerva.Affect.Geometry.Cube.VertexDescent

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Frames.selected_represents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Frames.selected_represents

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Frames.represents_of_root_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Frames.represents_of_root_paths

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Frames.Represents.root_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Frames.Represents.root_value

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Frames.Represents.reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Frames.Represents.reindex

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Frames.Represents.eq_at_same_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Frames.Represents.eq_at_same_root

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Frames.Represents.rebase_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Frames.Represents.rebase_roots

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Step.represents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Step.represents

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep.represents_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep.represents_comp

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.relabel_root_fixed_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.relabel_root_fixed_iff

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.no_literal_root_at_stabilized_table' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.no_literal_root_at_stabilized_table
