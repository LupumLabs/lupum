import Minerva.Affect.Geometry.VertexDescent

/-!
Paths in the graph of occurring charts carry an occurrence on each edge.
A checked selection identifies values of a common chart across occurrences.
This lets a path use a different occurrence at its next edge.

With one supplied path per occurring chart, evaluating each candidate once
applies a crossing for each step of each path. With the resulting values stored
by chart, there is one equation to check per tagged edge. A finite checker also
needs complete edge enumerations and decidable equality of the dependent values.
The criterion here is propositional and applies to arbitrary edge types.
-/

namespace Minerva.Affect.Geometry.Cube.RootedChartGraph

open VertexDescent

universe u v w

variable {n k l : ℕ}

/-- A chart belongs to the folded graph when it contains some vertex of the simplex. -/
def Occurs (s : Simplex n k) (p : Chamber n) : Prop :=
  ∃ i, Contains p (s i)

/-- Every declared crossing is active at each occurrence containing both ends. -/
structure TaggedEdge (C : System.{u,v,w} n) (s : Simplex n k) (p q : Chamber n) where
  occurrence : Fin (k + 1)
  source : Contains p (s occurrence)
  target : Contains q (s occurrence)
  crossing : C.Edge p q

inductive Path (C : System.{u,v,w} n) (s : Simplex n k) (p : Chamber n) :
    Chamber n → Type w where
  | nil : Path C s p p
  | snoc {q t : Chamber n} : Path C s p q → TaggedEdge C s q t → Path C s p t

variable {C : System.{u,v,w} n} {s : Simplex n k} {r : Root C} {p q : Chamber n}

namespace Path

def apply {q : Chamber n} (path : Path C s p q) (value : C.Value p) : C.Value q :=
  match path with
  | .nil => value
  | .snoc rest step => C.cross step.crossing (apply rest value)

theorem selected (path : Path C s p q) (Z : Selected C s r) (i j : Fin (k + 1))
    (hp : Contains p (s i)) (hq : Contains q (s j)) :
    path.apply (Z.value i p hp) = Z.value j q hq := by
  induction path generalizing j with
  | nil => exact Z.overlap i j p hp hq
  | snoc rest step agrees =>
    exact (congrArg (C.cross step.crossing) (agrees step.occurrence step.source)).trans
      ((Z.edge step.occurrence _ _ step.crossing step.source step.target).trans
        (Z.overlap step.occurrence j _ step.target hq))

theorem selected_from_root (path : Path C s r.chart p) (Z : Selected C s r)
    (i : Fin (k + 1)) (hp : Contains p (s i)) :
    path.apply r.value = Z.value i p hp :=
  (congrArg path.apply (Z.anchored 0).symm).trans (path.selected Z 0 i (Z.rootContains 0) hp)

/-- A path carries over whenever every old occurrence can be retagged by an
occurrence of the same vertex. -/
def mapOccurrences {t : Simplex n l} (f : Fin (k + 1) → Fin (l + 1))
    (same : ∀ i, s i = t (f i)) {q : Chamber n} (path : Path C s p q) : Path C t p q :=
  match path with
  | .nil => .nil
  | .snoc rest step => .snoc (mapOccurrences f same rest)
      ⟨f step.occurrence, same step.occurrence ▸ step.source,
        same step.occurrence ▸ step.target, step.crossing⟩

end Path

/-- The root is contained at every occurrence as required by `Selected`.
There is one chosen path per occurring chart, with the empty path at the root. -/
structure RootPaths (C : System.{u,v,w} n) (s : Simplex n k) (r : Root C) where
  rootContains : ∀ i, Contains r.chart (s i)
  path : ∀ p, Occurs s p → Path C s r.chart p
  rootPath : path r.chart ⟨0, rootContains 0⟩ = .nil

namespace RootPaths

variable (R : RootPaths C s r)

def candidate (p : Chamber n) (hp : Occurs s p) : C.Value p :=
  (R.path p hp).apply r.value

theorem candidate_eq (Z : Selected C s r) (i : Fin (k + 1)) (p : Chamber n)
    (hp : Contains p (s i)) : R.candidate p ⟨i, hp⟩ = Z.value i p hp :=
  (R.path p ⟨i, hp⟩).selected_from_root Z i hp

/-- The test includes all active edges, including the chosen path steps. -/
def Checks : Prop :=
  ∀ {p q} (step : TaggedEdge C s p q),
    C.cross step.crossing (R.candidate p ⟨step.occurrence, step.source⟩) =
      R.candidate q ⟨step.occurrence, step.target⟩

def selection (checked : R.Checks) : Selected C s r where
  rootContains := R.rootContains
  value i p hp := R.candidate p ⟨i, hp⟩
  overlap _ _ _ _ _ := rfl
  edge i _ _ e hp hq := checked ⟨i, hp, hq, e⟩
  anchored _ := congrArg (fun path : Path C s r.chart r.chart => path.apply r.value) R.rootPath

/-- Reachability alone forces agreement between any checked selections at the fixed root. -/
theorem subsingleton (R : RootPaths C s r) : Subsingleton (Selected C s r) where
  allEq Z Y := Selected.ext fun i p hp =>
    (R.candidate_eq Z i p hp).symm.trans (R.candidate_eq Y i p hp)

/-- The propagated values satisfy every tagged edge exactly when there is a
unique checked selection at the supplied root. -/
theorem checks_iff_existsUnique : R.Checks ↔ ∃! _Z : Selected C s r, True := by
  constructor
  · intro checked
    exact ⟨R.selection checked, trivial, fun Y _ => R.subsingleton.allEq Y _⟩
  · rintro ⟨Z, _, _⟩ p q step
    exact (congrArg (C.cross step.crossing) (R.candidate_eq Z step.occurrence p step.source)).trans
      ((Z.edge step.occurrence p q step.crossing step.source step.target).trans
        (R.candidate_eq Z step.occurrence q step.target).symm)

end RootPaths

/-- Uniqueness survives reindexing provided the root reaches every chart
containing each retained vertex by a path in that vertex's own graph. The
point simplex in the hypothesis forces every edge to use that same vertex.
Reindexing an existing selection supplies existence. -/
theorem subsingleton_reindex_of_vertex_paths (α : Fin (l + 1) →o Fin (k + 1))
    (reachable : ∀ j (p : Chamber n), Contains p (s (α j)) →
      Nonempty (Path C (s.reindex (OrderHom.const (Fin 1) (α j))) r.chart p)) :
    Subsingleton (Selected C (s.reindex α) r) where
  allEq Z Y := Selected.ext fun j p hp => by
    obtain ⟨vertexPath⟩ := reachable j p hp
    have path : Path C (s.reindex α) r.chart p :=
      vertexPath.mapOccurrences (fun _ => j) (fun _ => rfl)
    exact (path.selected_from_root Z j hp).symm.trans (path.selected_from_root Y j hp)

end Minerva.Affect.Geometry.Cube.RootedChartGraph

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Occurs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Occurs

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.TaggedEdge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.TaggedEdge

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Path

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Path.apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Path.apply

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Path.selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Path.selected

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Path.selected_from_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Path.selected_from_root

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Path.mapOccurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Path.mapOccurrences

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.candidate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.candidate

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.candidate_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.candidate_eq

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.Checks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.Checks

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.selection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.selection

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.subsingleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.subsingleton

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.checks_iff_existsUnique' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.RootPaths.checks_iff_existsUnique

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.subsingleton_reindex_of_vertex_paths' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.subsingleton_reindex_of_vertex_paths
