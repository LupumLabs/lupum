import Minerva.Affect.Geometry.Staircase

/-!
Chosen dependent pairs on the labelled vertex domains of a cube simplex. Values
on overlapping domains agree, and a directed edge is required exactly when its
two ends occur at the same vertex. A transport names a source chamber for every
target incidence and a separate map from the retained source root. Its edge and
root equations can be certified on a particular selection.
-/

namespace Minerva.Affect.Geometry.Cube.VertexDescent

universe u v w u' v'
variable {n m k l h : ℕ}

abbrev Chamber (n : ℕ) := Equiv.Perm (Fin n)

/-- A vertex belongs to this particular labelled staircase. -/
def Contains (p : Chamber n) (x : Vertex n) : Prop := ∃ j, staircase p j = x

instance instDecidableContains (p : Chamber n) (x : Vertex n) : Decidable (Contains p x) :=
  inferInstanceAs (Decidable (∃ j, staircase p j = x))

/-- A whole-chain chart is the intersection of the individual vertex domains. -/
theorem contains_iff_factors (s : Simplex n k) (p : Chamber n) :
    (∀ i, Contains p (s i)) ↔ s.Factors (staircase p) :=
  (Simplex.factors_iff_vertices s (staircase p) (staircase_strictMono p)).symm

/-- A witness first transfers the base. Its dependent action lands over that
very image and cannot use the payload to choose a different base. -/
structure DependentMap {A : Type u} {A' : Type u'} (B : A → Type v) (B' : A' → Type v') where
  base : A → A'
  fiber : (a : A) → B a → B' (base a)

def DependentMap.apply {A : Type u} {A' : Type u'} {B : A → Type v} {B' : A' → Type v'}
    (f : DependentMap B B') (x : Sigma B) : Sigma B' := ⟨f.base x.1, f.fiber x.1 x.2⟩

instance instCoeFunDependentMap {A : Type u} {A' : Type u'} {B : A → Type v} {B' : A' → Type v'} :
    CoeFun (DependentMap B B') (fun _ => Sigma B → Sigma B') := ⟨DependentMap.apply⟩

theorem DependentMap.apply_base {A : Type u} {A' : Type u'} {B : A → Type v} {B' : A' → Type v'}
    (f : DependentMap B B') (x : Sigma B) : (f x).1 = f.base x.1 := rfl

structure System (n : ℕ) where
  Base : Chamber n → Type u
  Fiber : (p : Chamber n) → Base p → Type v
  Edge : Chamber n → Chamber n → Type w
  cross : {p q : Chamber n} → Edge p q → DependentMap (Fiber p) (Fiber q)

abbrev System.Value (C : System n) (p : Chamber n) := (b : C.Base p) × C.Fiber p b

structure Root (C : System n) where
  chart : Chamber n
  value : C.Value chart

/-- The root value and the pair at each named chamber are data. The proofs of
incidence, overlap, and edge equations are propositions. -/
structure Selected (C : System n) (s : Simplex n k) (r : Root C) where
  rootContains : ∀ i, Contains r.chart (s i)
  value : (i : Fin (k + 1)) → (p : Chamber n) → Contains p (s i) → C.Value p
  overlap : ∀ i j p hi hj, value i p hi = value j p hj
  edge : ∀ i p q (e : C.Edge p q) hp hq, C.cross e (value i p hp) = value i q hq
  anchored : ∀ i, value i r.chart (rootContains i) = r.value

namespace Selected

variable {C : System n} {s : Simplex n k} {r : Root C}

@[ext] theorem ext {Z Y : Selected C s r}
    (same : ∀ i p hp, Z.value i p hp = Y.value i p hp) : Z = Y := by
  cases Z
  cases Y
  congr
  funext i p hp
  exact same i p hp

def reindex (Z : Selected C s r) (α : Fin (l + 1) →o Fin (k + 1)) :
    Selected C (s.reindex α) r where
  rootContains i := Z.rootContains (α i)
  value i := Z.value (α i)
  overlap i j := Z.overlap (α i) (α j)
  edge i := Z.edge (α i)
  anchored i := Z.anchored (α i)

theorem cast_value (Z : Selected C s r) (i : Fin (k + 1)) {p q : Chamber n}
    (eq : p = q) (hp : Contains p (s i)) (hq : Contains q (s i)) :
    (eq ▸ Z.value i p hp) = Z.value i q hq := by
  cases eq
  rfl

end Selected

/-- A rooted section on the intersection of the vertex domains. -/
structure Section (C : System n) (s : Simplex n k) (r : Root C) where
  rootContains : ∀ i, Contains r.chart (s i)
  value : (p : Chamber n) → (∀ i, Contains p (s i)) → C.Value p
  edge : ∀ p q (e : C.Edge p q) hp hq, C.cross e (value p hp) = value q hq
  anchored : value r.chart rootContains = r.value

/-- A chosen section for every nonempty reindexing, compatible with further
restriction on each common labelled chamber. -/
structure Coherent (C : System n) (s : Simplex n k) (r : Root C) where
  sectionAt : {l : ℕ} → (α : Fin (l + 1) →o Fin (k + 1)) → Section C (s.reindex α) r
  agreement : ∀ {l h} (α : Fin (l + 1) →o Fin (k + 1)) (β : Fin (h + 1) →o Fin (l + 1)) p hp,
    (sectionAt α).value p hp = (sectionAt (α.comp β)).value p (fun i => hp (β i))

variable {C : System n} {D : System m} {s : Simplex n k} {t : Simplex m k}
  {r : Root C} {r' : Root D} {σ : Map n m}

/-- Reconstruction uses the first vertex of the restricted chain. Its first
vertex may differ after a further restriction; agreement uses overlap. -/
def Selected.extend (Z : Selected C s r) : Coherent C s r where
  sectionAt α := {
    rootContains := fun i => Z.rootContains (α i)
    value := fun p hp => Z.value (α 0) p (hp 0)
    edge := fun p q e hp hq => Z.edge (α 0) p q e (hp 0) (hq 0)
    anchored := Z.anchored (α 0) }
  agreement α β p hp := Z.overlap (α 0) (α (β 0)) p (hp 0) (hp (β 0))

def Coherent.reindex (Y : Coherent C s r) (α : Fin (l + 1) →o Fin (k + 1)) :
    Coherent C (s.reindex α) r where
  sectionAt β := Y.sectionAt (α.comp β)
  agreement β γ := Y.agreement (α.comp β) γ

theorem Selected.extend_reindex (Z : Selected C s r) (α : Fin (l + 1) →o Fin (k + 1)) :
    (Z.reindex α).extend = Z.extend.reindex α := rfl

private def oneVertex (i : Fin (k + 1)) : Fin 1 →o Fin (k + 1) := OrderHom.const _ i

private def twoVertices (i j : Fin (k + 1)) (hij : i ≤ j) : Fin 2 →o Fin (k + 1) where
  toFun a := if a = 0 then i else j
  monotone' := by
    intro a b hab
    change (if a = 0 then i else j) ≤ (if b = 0 then i else j)
    if ha : a = 0 then
      if hb : b = 0 then
        simpa only [if_pos ha, if_pos hb] using (le_refl i)
      else
        simpa only [if_pos ha, if_neg hb] using hij
    else
      have hb : b ≠ 0 := fun eq => ha (Fin.le_zero_iff.mp (eq ▸ hab))
      simpa only [if_neg ha, if_neg hb] using (le_refl j)

private theorem compareVertices (Y : Coherent C s r) {i j : Fin (k + 1)} (hij : i ≤ j)
    (p : Chamber n) (hi : Contains p (s i)) (hj : Contains p (s j)) :
    (Y.sectionAt (oneVertex i)).value p (fun _ => hi) =
      (Y.sectionAt (oneVertex j)).value p (fun _ => hj) := by
  let a := twoVertices i j hij
  have hp : ∀ k, Contains p ((s.reindex a) k) := by
    intro k
    change Contains p (s (if k = 0 then i else j))
    split <;> assumption
  exact (Y.agreement a (oneVertex 0) p hp).symm.trans (Y.agreement a (oneVertex 1) p hp)

/-- Recover the vertex sections. The comparison uses the two-vertex chain and
its two point faces, including equal vertices. -/
def Coherent.vertices (Y : Coherent C s r) : Selected C s r where
  rootContains i := (Y.sectionAt (oneVertex i)).rootContains 0
  value i p hi := (Y.sectionAt (oneVertex i)).value p (fun _ => hi)
  overlap i j p hi hj := (le_total i j).elim
    (fun le => compareVertices Y le p hi hj) (fun le => (compareVertices Y le p hj hi).symm)
  edge i p q e hp hq := (Y.sectionAt (oneVertex i)).edge p q e (fun _ => hp) (fun _ => hq)
  anchored i := (Y.sectionAt (oneVertex i)).anchored

private theorem sectionExt {X Y : Section C s r}
    (eq : ∀ p hp, X.value p hp = Y.value p hp) : X = Y := by
  cases X
  cases Y
  congr
  funext p hp
  exact eq p hp

private theorem coherentExt {X Y : Coherent C s r}
    (eq : ∀ {l} (α : Fin (l + 1) →o Fin (k + 1)) p hp,
      (X.sectionAt α).value p hp = (Y.sectionAt α).value p hp) : X = Y := by
  cases X
  cases Y
  congr
  funext l α
  exact sectionExt (eq α)

/-- The finite vertex description recovers all chosen sections on reindexings
of arbitrary degree, with their values in the actual dependent fibres. -/
def vertexEquiv : Selected C s r ≃ Coherent C s r where
  toFun := Selected.extend
  invFun := Coherent.vertices
  left_inv _ := Selected.ext fun _ _ _ => rfl
  right_inv Y := coherentExt fun α p hp => (Y.agreement α (oneVertex 0) p hp).symm

/-- A single-witness scheme. Coverage is local to the actual simplex; this
also permits projections on the image of a duplication. The root map always
starts at the supplied source root, even when the local lookup uses another
source chart. -/
structure Scheme (C : System n) (D : System m) (σ : Map n m)
    (s : Simplex n k) (t : Simplex m k) (r : Root C) (r' : Root D) where
  geometry : s.map σ = t
  chart : Chamber m → Chamber n
  cover : ∀ i q, Contains q (t i) → Contains (chart q) (s i)
  transfer : (q : Chamber m) → DependentMap (C.Fiber (chart q)) (D.Fiber q)
  rootContains : ∀ i, Contains r'.chart (t i)
  rootMap : DependentMap (C.Fiber r.chart) (D.Fiber r'.chart)
  rootImage : rootMap r.value = r'.value

/-- A structured generator either stays at a chamber or crosses one declared
directed edge. Its action is determined before a selection is supplied. -/
inductive Crossing (C : System.{u,v,w} n) : Chamber n → Chamber n → Type w where
  | stay (p) : Crossing C p p
  | edge {p q} (e : C.Edge p q) : Crossing C p q

def Crossing.apply {p q : Chamber n} : Crossing C p q → C.Value p → C.Value q
  | .stay _ => id
  | .edge e => C.cross e

theorem Crossing.selected {p q : Chamber n} (a : Crossing C p q) (Z : Selected C s r)
    (i : Fin (k + 1)) (hp : Contains p (s i)) (hq : Contains q (s i)) :
    a.apply (Z.value i p hp) = Z.value i q hq := by
  cases a with
  | stay => rfl
  | edge e => exact Z.edge i _ _ e hp hq

namespace Scheme

variable (H : Scheme C D σ s t r r')

def candidate (Z : Selected C s r) (i : Fin (k + 1)) (p : Chamber m) (hp : Contains p (t i)) :
    D.Value p := H.transfer p (Z.value i (H.chart p) (H.cover i p hp))

/-- Only edges whose endpoints occur at this vertex are checked. The anchor
must agree with the independently named root map on the selected input. -/
structure Admits (Z : Selected C s r) : Prop where
  edge : ∀ i p q (e : D.Edge p q) hp hq,
    D.cross e (H.candidate Z i p hp) = H.candidate Z i q hq
  anchored : ∀ i, H.candidate Z i r'.chart (H.rootContains i) = H.rootMap r.value

def run (Z : Selected C s r) (ok : H.Admits Z) : Selected D t r' where
  rootContains := H.rootContains
  value := H.candidate Z
  overlap i j p hi hj := congrArg (H.transfer p)
    (Z.overlap i j (H.chart p) (H.cover i p hi) (H.cover j p hj))
  edge := ok.edge
  anchored i := (ok.anchored i).trans H.rootImage

/-- At fixed coverage, maps and anchored root, edge and anchor checks are
necessary and sufficient for a selected target honouring every candidate.
Coverage is supplied by the scheme; existence alone does not provide it. -/
theorem admits_iff_unique (Z : Selected C s r) :
    H.Admits Z ↔ ∃! Y : Selected D t r', ∀ i p hp, Y.value i p hp = H.candidate Z i p hp := by
  constructor
  · intro ok
    exact ⟨H.run Z ok, fun _ _ _ => rfl, fun _ same => Selected.ext same⟩
  · rintro ⟨Y, agrees, _⟩
    exact {
      edge := fun i p q e hp hq => (congrArg (D.cross e) (agrees i p hp).symm).trans
        ((Y.edge i p q e hp hq).trans (agrees i q hq))
      anchored := fun i => (agrees i r'.chart (H.rootContains i)).symm.trans
        ((Y.anchored i).trans H.rootImage.symm) }

/-- A uniform generator square, with the stationary case interpreted by the
identity, supplies all selected edge checks. The distinct root equation
identifies the named source of the local lookup with the retained root. -/
theorem admits_of_squares
    (lift : ∀ {p q}, D.Edge p q → Crossing C (H.chart p) (H.chart q))
    (square : ∀ p q (e : D.Edge p q) x,
      D.cross e (H.transfer p x) = H.transfer q ((lift e).apply x))
    (rootChart : H.chart r'.chart = r.chart)
    (anchor : ∀ x, H.transfer r'.chart x = H.rootMap (rootChart ▸ x))
    (Z : Selected C s r) : H.Admits Z where
  edge i p q e hp hq := (square p q e _).trans (congrArg (H.transfer q)
    ((lift e).selected Z i (H.cover i p hp) (H.cover i q hq)))
  anchored i := (anchor _).trans (congrArg H.rootMap
    ((Z.cast_value i rootChart _ (Z.rootContains i)).trans (Z.anchored i)))

def reindex (α : Fin (l + 1) →o Fin (k + 1)) :
    Scheme C D σ (s.reindex α) (t.reindex α) r r' where
  geometry := (Simplex.map_reindex s σ α).trans (congrArg (·.reindex α) H.geometry)
  chart := H.chart
  cover i := H.cover (α i)
  transfer := H.transfer
  rootContains i := H.rootContains (α i)
  rootMap := H.rootMap
  rootImage := H.rootImage

def Admits.reindex {Z : Selected C s r} (ok : H.Admits Z)
    (α : Fin (l + 1) →o Fin (k + 1)) : (H.reindex α).Admits (Z.reindex α) where
  edge i := ok.edge (α i)
  anchored i := ok.anchored (α i)

/-- Restricting a certificate reuses its chart, dependent maps and global
root map, including when the restricted chain omits the first occurrence. -/
theorem run_reindex (Z : Selected C s r) (ok : H.Admits Z) (α : Fin (l + 1) →o Fin (k + 1)) :
    (H.run Z ok).reindex α = (H.reindex α).run (Z.reindex α) (ok.reindex H α) := rfl

end Scheme

/-- A retained step is indexed by the exact source selection. Both its source
and its certificate can be inspected independently of the target observer. -/
structure Step (σ : Map n m) (t : Simplex m k) (r' : Root D) (Z : Selected C s r) where
  witness : Scheme C D σ s t r r'
  checked : witness.Admits Z

namespace Step

variable {Z : Selected C s r}

def source (_ : Step σ t r' Z) : Selected C s r := Z

def target (H : Step σ t r' Z) : Selected D t r' := H.witness.run Z H.checked

def reindex (H : Step σ t r' Z) (α : Fin (l + 1) →o Fin (k + 1)) :
    Step σ (t.reindex α) r' (Z.reindex α) :=
  ⟨H.witness.reindex α, H.checked.reindex H.witness α⟩

theorem target_reindex (H : Step σ t r' Z) (α : Fin (l + 1) →o Fin (k + 1)) :
    (H.reindex α).target = H.target.reindex α := rfl

variable {τ : Map m n} (H : Step σ t r' Z) (K : Step τ s r H.target)

/-- Exact criterion for equality of the original *chosen* family and the
output of a second checked step on its actual middle. Only active inputs of
this selection occur in the criterion. -/
theorem roundTrip_iff : K.target = Z ↔ ∀ i p hp,
    K.witness.transfer p (H.witness.transfer (K.witness.chart p)
      (Z.value i (H.witness.chart (K.witness.chart p))
        (H.witness.cover i _ (K.witness.cover i p hp)))) = Z.value i p hp :=
  ⟨fun eq i p hp => congrArg (fun Y : Selected C s r => Y.value i p hp) eq,
   fun split => Selected.ext split⟩

/-- A sufficient split independent of the input values. It specifies the
source chart identification and the actual left inverse in its dependent
fibre. Each returning step needs its own split. -/
theorem roundTrip_of_split
    (charts : ∀ p, H.witness.chart (K.witness.chart p) = p)
    (split : ∀ p (x : C.Value (H.witness.chart (K.witness.chart p))),
      K.witness.transfer p (H.witness.transfer (K.witness.chart p) x) = (charts p) ▸ x) :
    K.target = Z := by
  apply (roundTrip_iff H K).2
  intro i p hp
  rw [split]
  exact Z.cast_value i (charts p) _ _

end Step

/-- Store both certified steps. The second consumes the actual dependent
family produced by the first. Observing its target leaves the path available. -/
structure TwoStep {a : ℕ} {E : System a} (σ : Map n m) (τ : Map m a)
    (t : Simplex m k) (u : Simplex a k) (r' : Root D) (r'' : Root E)
    (Z : Selected C s r) where
  first : Step σ t r' Z
  second : Step τ u r'' first.target

namespace TwoStep

variable {a : ℕ} {E : System a} {τ : Map m a} {u : Simplex a k}
  {r'' : Root E} {Z : Selected C s r}

def reindex (P : TwoStep σ τ t u r' r'' Z) (α : Fin (l + 1) →o Fin (k + 1)) :
    TwoStep σ τ (t.reindex α) (u.reindex α) r' r'' (Z.reindex α) :=
  ⟨P.first.reindex α, P.second.reindex α⟩

/-- A restriction view keeps the full trace as data, even where the face
drops a vertex. Its local trace alone observes the restricted source. -/
structure Restriction (σ : Map n m) (τ : Map m a) (t : Simplex m k) (u : Simplex a k)
    (r' : Root D) (r'' : Root E) (Z : Selected C s r) (l : ℕ) where
  original : TwoStep σ τ t u r' r'' Z
  index : Fin (l + 1) →o Fin (k + 1)

def Restriction.localTrace (R : Restriction σ τ t u r' r'' Z l) :=
  R.original.reindex R.index

theorem Restriction.observations (R : Restriction σ τ t u r' r'' Z l) :
    R.original.first.source = Z ∧ R.localTrace.first.source = Z.reindex R.index ∧
    R.localTrace.second.target = R.original.second.target.reindex R.index := ⟨rfl, rfl, rfl⟩

end TwoStep
end Minerva.Affect.Geometry.Cube.VertexDescent

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Chamber' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Chamber

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Contains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Contains

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.instDecidableContains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.instDecidableContains

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.contains_iff_factors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.contains_iff_factors

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.DependentMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.DependentMap

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.DependentMap.apply' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.DependentMap.apply

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.instCoeFunDependentMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.instCoeFunDependentMap

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.DependentMap.apply_base' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.DependentMap.apply_base

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.System' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.System

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.System.Value' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.System.Value

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Root' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Root

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Selected

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Selected.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Selected.ext

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Selected.reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Selected.reindex

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Selected.cast_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Selected.cast_value

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Section' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Section

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Coherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Coherent

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Selected.extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Selected.extend

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Coherent.reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Coherent.reindex

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Selected.extend_reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Selected.extend_reindex

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Coherent.vertices' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Coherent.vertices

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.vertexEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.vertexEquiv

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Scheme' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Scheme

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Crossing' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Crossing

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Crossing.apply' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Crossing.apply

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Crossing.selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Crossing.selected

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.candidate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.candidate

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.Admits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.Admits

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.run

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.admits_iff_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.admits_iff_unique

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.admits_of_squares' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.admits_of_squares

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.reindex

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.Admits.reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.Admits.reindex

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.run_reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Scheme.run_reindex

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Step

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Step.source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Step.source

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Step.target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Step.target

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Step.reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Step.reindex

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Step.target_reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Step.target_reindex

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Step.roundTrip_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Step.roundTrip_iff

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.Step.roundTrip_of_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.Step.roundTrip_of_split

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep.reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep.reindex

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep.Restriction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep.Restriction

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep.Restriction.localTrace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep.Restriction.localTrace

/-- info: 'Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep.Restriction.observations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.VertexDescent.TwoStep.Restriction.observations
