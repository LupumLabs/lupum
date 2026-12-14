import Minerva.Affect.Geometry.RootedChartGraph

/-!
The three-cube edge from 000 to 100 has an original root-reaching detour

  012 → 102 → 120 → 210 → 201 → 021.

Every step is active at 000. The charts 012 and 021 survive at 100, and
each declared edge has an endpoint outside that vertex's chart domain.
The restricted selections agree on every base and differ in the
dependent payload at 021.
-/

namespace Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples

open VertexDescent

private abbrev order012 : Chamber 3 := Equiv.refl _
private abbrev order102 : Chamber 3 := Equiv.swap 0 1
private abbrev order120 : Chamber 3 := (Equiv.swap 1 2).trans order102
private abbrev order210 : Chamber 3 := (Equiv.swap 0 1).trans order120
private abbrev order201 : Chamber 3 := (Equiv.swap 1 2).trans order210

abbrev survivingChart : Chamber 3 := Equiv.swap 1 2

private def firstTwo : Fin 2 →o Fin 4 where
  toFun i := ⟨i.val, by omega⟩
  monotone' := fun _ _ h => h

def detourSimplex : Simplex 3 1 := (staircase order012).reindex firstTwo

theorem detour_vertices :
    detourSimplex 0 = ![false, false, false] ∧ detourSimplex 1 = ![true, false, false] := by
  decide +kernel

def retainLast : Fin 1 →o Fin 2 := OrderHom.const _ 1

private inductive Detour : Chamber 3 → Chamber 3 → Type where
  | to102 : Detour order012 order102
  | to120 : Detour order102 order120
  | to210 : Detour order120 order210
  | to201 : Detour order210 order201
  | to021 : Detour order201 survivingChart

def detourSystem : System 3 where
  Base _ := Bool
  Fiber _ b := Fin (if b then 2 else 1)
  Edge := Detour
  cross _ := ⟨id, fun _ => id⟩

private def lowValue (p : Chamber 3) : detourSystem.Value p := ⟨true, (0 : Fin 2)⟩

def detourRoot : Root detourSystem := ⟨order012, lowValue order012⟩

private theorem start_contains : ∀ p : Chamber 3, Contains p (detourSimplex 0) := by
  decide +kernel

private def startEdge {p q : Chamber 3} (e : detourSystem.Edge p q) :
    TaggedEdge detourSystem detourSimplex p q :=
  ⟨0, start_contains p, start_contains q, e⟩

private theorem chart_cases : ∀ p : Chamber 3,
    p = order012 ∨ p = order102 ∨ p = order120 ∨ p = order210 ∨ p = order201 ∨
      p = survivingChart := by
  decide +kernel

private def pathTo (p : Chamber 3) : Path detourSystem detourSimplex detourRoot.chart p :=
  let to102 := Path.nil.snoc (startEdge Detour.to102)
  let to120 := to102.snoc (startEdge Detour.to120)
  let to210 := to120.snoc (startEdge Detour.to210)
  let to201 := to210.snoc (startEdge Detour.to201)
  let to021 := to201.snoc (startEdge Detour.to021)
  if h012 : p = order012 then h012.symm ▸ Path.nil
  else if h102 : p = order102 then h102.symm ▸ to102
  else if h120 : p = order120 then h120.symm ▸ to120
  else if h210 : p = order210 then h210.symm ▸ to210
  else if h201 : p = order201 then h201.symm ▸ to201
  else
    have h021 : p = survivingChart := by
      rcases chart_cases p with h | h | h | h | h | h
      · exact (h012 h).elim
      · exact (h102 h).elim
      · exact (h120 h).elim
      · exact (h210 h).elim
      · exact (h201 h).elim
      · exact h
    h021.symm ▸ to021

private def paths : RootPaths detourSystem detourSimplex detourRoot where
  rootContains i := ⟨firstTwo i, rfl⟩
  path p _ := pathTo p
  rootPath := by simp [pathTo, detourRoot]

def original : Selected detourSystem detourSimplex detourRoot where
  rootContains := paths.rootContains
  value _ p _ := lowValue p
  overlap _ _ _ _ _ := rfl
  edge _ _ _ _ _ _ := rfl
  anchored _ := rfl

private theorem no_retained_edge {p q : Chamber 3} (e : detourSystem.Edge p q)
    (hp : Contains p (detourSimplex 1)) (hq : Contains q (detourSimplex 1)) : False := by
  change Detour p q at e
  have inactive : ¬ (Contains p (detourSimplex 1) ∧ Contains q (detourSimplex 1)) := by
    cases e <;> decide +kernel
  exact inactive ⟨hp, hq⟩

private theorem path_endpoints_equal {p q : Chamber 3}
    (path : Path detourSystem (detourSimplex.reindex retainLast) p q) : p = q := by
  cases path with
  | nil => rfl
  | snoc _ step => exact (no_retained_edge step.crossing step.source step.target).elim

theorem reachability_lost :
    Nonempty (Path detourSystem detourSimplex detourRoot.chart survivingChart) ∧
    IsEmpty (Path detourSystem (detourSimplex.reindex retainLast) detourRoot.chart survivingChart) :=
  ⟨⟨pathTo survivingChart⟩,
    ⟨fun path => (by decide +kernel : order012 ≠ survivingChart) (path_endpoints_equal path)⟩⟩

private def raisedValue (p : Chamber 3) : detourSystem.Value p :=
  ⟨true, (if p = survivingChart then 1 else 0 : Fin 2)⟩

def alternative : Selected detourSystem (detourSimplex.reindex retainLast) detourRoot where
  rootContains i := original.rootContains (retainLast i)
  value _ p _ := raisedValue p
  overlap _ _ _ _ _ := rfl
  edge _ _ _ e hp hq := (no_retained_edge e hp hq).elim
  anchored _ := by
    have distinct : order012 ≠ survivingChart := by decide +kernel
    simp [raisedValue, detourRoot, lowValue, distinct]

theorem last_contains :
    Contains survivingChart ((detourSimplex.reindex retainLast) 0) := by
  decide +kernel

theorem restricted_agreement (i : Fin 1) (p : Chamber 3)
    (hp : Contains p ((detourSimplex.reindex retainLast) i)) :
    ((original.reindex retainLast).value i p hp).1 = (alternative.value i p hp).1 ∧
    (p ≠ survivingChart → (original.reindex retainLast).value i p hp = alternative.value i p hp) := by
  refine ⟨rfl, ?_⟩
  intro different
  simp [Selected.reindex, original, alternative, lowValue, raisedValue, different]

theorem restricted_values :
    (original.reindex retainLast).value 0 survivingChart last_contains = ⟨true, (0 : Fin 2)⟩ ∧
    alternative.value 0 survivingChart last_contains = ⟨true, (1 : Fin 2)⟩ := by
  exact ⟨rfl, rfl⟩

theorem dropping_occurrence_loses_uniqueness :
    (∃! _Z : Selected detourSystem detourSimplex detourRoot, True) ∧
    (original.reindex retainLast).value 0 survivingChart last_contains ≠
      alternative.value 0 survivingChart last_contains := by
  refine ⟨⟨original, trivial, fun Z _ => paths.subsingleton.allEq Z original⟩, ?_⟩
  intro same
  rw [restricted_values.1, restricted_values.2] at same
  exact Nat.zero_ne_one
    (congrArg (fun value : detourSystem.Value survivingChart => value.2.val) same)

end Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.survivingChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.survivingChart

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.detourSimplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.detourSimplex

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.detour_vertices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.detour_vertices

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.retainLast' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.retainLast

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.detourSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.detourSystem

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.detourRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.detourRoot

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.original

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.reachability_lost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.reachability_lost

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.alternative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.alternative

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.last_contains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.last_contains

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.restricted_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.restricted_agreement

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.restricted_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.restricted_values

/-- info: 'Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.dropping_occurrence_loses_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RootedChartGraph.Examples.dropping_occurrence_loses_uniqueness
