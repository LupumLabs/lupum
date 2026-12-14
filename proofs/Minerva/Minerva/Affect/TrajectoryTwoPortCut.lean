import Minerva.Affect.TrajectoryTwoPortRelationComplete

/-!
# The stopping cut at the two-entry corner

This module states the probe order, the normal completions and the stopping cut
(report sections 5.2 and 5.3, lines 317-353) on families `Interp → Exit` of the two-entry corner
of `Minerva.Affect.TrajectoryTwoPort`, and proves the cut lemma (report Lemmas 2 and 3, lines
426-448; smallest next proof, lines 1161-1167).

* `probeOrder c a`: the refusal dependencies `deps c a` of an all-normal row `a`, in the order
  that the mixed probe `a[e := R][f := V]` gives. `R` keeps the bookkeeping order, `V` reverses
  it.
* `completions Φ`: the all-normal rows that agree with `Φ` at each coordinate where `Φ` is
  normal. `completions_ne`: each row has a completion. `completions_count`: 1,024 pairs, so the
  cut lemma makes 25,600 checks over the 25 trees (report line 974).
* `cut o Φ`: the members `e` of `o` such that each member before `e` in `o` has a normal answer
  at `Φ` (the formula of report lines 341-349). This is the prefix up to and including the first
  abnormal answer.
* `requested t Φ`: the coordinates that the tree `t` enters at `Φ`, in order.
* `probeOrder_requested` (Lemma 2): at an all-normal row, the probe order of a tree family is the
  request list of the tree. `cut_completion` (Lemma 3): the cut of the request list at any
  completion is the request list at `Φ`. `cut_requested`: the two together.
  `cut_indep`: the cut does not depend on the completion.
* `cut_of_relTest`: for each family that passes C1 to C6, the cut is the request list of the tree
  that `relTest_complete` gives.
* `probeOrder_pin`: the two entry orders give two probe orders on the same all-true row.
  `cut_pin`: two completions of one row give different request lists and the same cut.

Non-claims. Empty captures and empty residual packets only. There is no path, residual, bundle
or packet equation (report Probe Relay), no capture valuation and no lifting theorem. The test
stays an extensional predicate on families; it is not a judgment on `Cmd`.
-/

namespace Minerva.Affect.TrajectoryTwoPortCut

open Minerva.Affect.TrajectoryTwoPort
open Minerva.Affect.TrajectoryTwoPortRelation
open Minerva.Affect.TrajectoryTwoPortRelationComplete

/-! ## Probe order, completions and the cut -/

/-- The coordinate of an identity and an operation. -/
def coordOf : Ident → Op → Coord
  | .i, .F => .iF
  | .i, .D => .iD
  | .j, .F => .jF
  | .j, .D => .jD

/-- The answer of `Φ` at `e` is normal. -/
def normalAt (Φ : Interp) (e : Coord) : Bool :=
  match ansAt Φ e with
  | .normal _ => true
  | _ => false

/-- The probe order at an all-normal row `a` (report lines 317-335). The refusal dependencies are
`deps c a`, in bookkeeping order. With two dependencies `e < f`, the mixed probe
`a[e := R][f := V]` gives the order: `V` puts `f` first, else `e` stays first. -/
def probeOrder (c : Interp → Exit) (a : Interp) : List Coord :=
  match deps c a with
  | [e, f] => match c ((a.put e .R).put f .V) with
    | .diverge => [f, e]
    | _ => [e, f]
  | d => d

/-- The normal completions of `Φ` (report line 339): the all-normal rows that agree with `Φ`
at each coordinate where `Φ` is normal. -/
def completions (Φ : Interp) : List Interp :=
  normalRows.filter fun a => coords.all fun e => !normalAt Φ e || decide (ansAt a e = ansAt Φ e)

/-- The stopping cut (report lines 341-349): the members `e` of `o` such that each member before `e`
in `o` has a normal answer at `Φ`. -/
def cut (o : List Coord) (Φ : Interp) : List Coord :=
  o.filter fun e => (o.takeWhile fun f => f != e).all (normalAt Φ)

/-- The coordinates that `t` enters at `Φ`, in order. -/
def requested (t : Tree) (Φ : Interp) : List Coord :=
  (eval t Φ).steps.map fun s => coordOf s.who s.op

/-! ## Completions -/

/-- Each row has a normal completion (report line 339). -/
theorem completions_ne : ∀ Φ ∈ allInterps, completions Φ ≠ [] := by
  decide +kernel

/-- The rows and their completions make 1,024 pairs: two completions for each abnormal force
answer, one for each other answer. -/
theorem completions_count : (allInterps.flatMap completions).length = 1024 := by
  decide +kernel

/-! ## The cut lemma -/

/-- Lemma 2 at the corner: at an all-normal row the probe order of a tree family is the
request list of the tree. -/
theorem probeOrder_requested : ∀ t ∈ allTrees, ∀ a ∈ normalRows,
    probeOrder (fun Ψ => forget (eval t Ψ)) a = requested t a := by
  decide +kernel

/-- Lemma 3 at the corner, for trees: the cut of the request list at any completion of `Φ`
is the request list at `Φ`. -/
theorem cut_completion : ∀ t ∈ allTrees, ∀ Φ ∈ allInterps, ∀ a ∈ completions Φ,
    cut (requested t a) Φ = requested t Φ := by
  decide +kernel

/-- A completion is an all-normal row. -/
theorem completions_sub {Φ a : Interp} (ha : a ∈ completions Φ) : a ∈ normalRows :=
  (List.mem_filter.mp ha).1

/-- The cut lemma: for every tree, row and completion, the cut of the
probe order is the request list of the tree at the row. -/
theorem cut_requested : ∀ t ∈ allTrees, ∀ Φ ∈ allInterps, ∀ a ∈ completions Φ,
    cut (probeOrder (fun Ψ => forget (eval t Ψ)) a) Φ = requested t Φ := by
  intro t ht Φ hΦ a ha
  rw [probeOrder_requested t ht a (completions_sub ha)]
  exact cut_completion t ht Φ hΦ a ha

/-- The cut lemma for every tree and row. -/
theorem cut_requested_tree (t : Tree) (Φ : Interp) {a : Interp} (ha : a ∈ completions Φ) :
    cut (probeOrder (fun Ψ => forget (eval t Ψ)) a) Φ = requested t Φ :=
  cut_requested t (mem_allTrees t) Φ (mem_allInterps Φ) a ha

/-- The cut does not depend on the completion. -/
theorem cut_indep (t : Tree) (Φ : Interp) {a a' : Interp} (ha : a ∈ completions Φ)
    (ha' : a' ∈ completions Φ) :
    cut (probeOrder (fun Ψ => forget (eval t Ψ)) a) Φ =
      cut (probeOrder (fun Ψ => forget (eval t Ψ)) a') Φ := by
  rw [cut_requested_tree t Φ ha, cut_requested_tree t Φ ha']

/-- The cut lemma under the test (report Lemma 3, under K): a family that passes C1 to C6 is the
family of a tree `t`, and at each row and completion the cut of its probe order is the request
list of `t`. -/
theorem cut_of_relTest {c : Interp → Exit} (h : RelTest c = true) :
    ∃ t : Tree, (∀ Ψ, c Ψ = forget (eval t Ψ)) ∧
      ∀ Φ, ∀ a ∈ completions Φ, cut (probeOrder c a) Φ = requested t Φ := by
  obtain ⟨t, ht⟩ := relTest_complete c h
  have hc : c = fun Ψ => forget (eval t Ψ) := funext ht
  refine ⟨t, ht, fun Φ a ha => ?_⟩
  rw [hc]
  exact cut_requested_tree t Φ ha

/-! ## Pins -/

/-- The two entry orders give two probe orders on the all-true row. -/
theorem probeOrder_pin :
    probeOrder (fun Ψ => forget (eval ijTree Ψ)) allTrue = [.iF, .jF] ∧
      probeOrder (fun Ψ => forget (eval jiTree Ψ)) allTrue = [.jF, .iF] := by
  decide +kernel

/-- `i.F` refuses; the other answers are normal. -/
def ΦCut : Interp := ⟨.refuse, .normal, .normal true, .normal⟩

/-- The completion of `ΦCut` with `i.F = true`. -/
def ΦCutT : Interp := ⟨.normal true, .normal, .normal true, .normal⟩

/-- The completion of `ΦCut` with `i.F = false`. -/
def ΦCutF : Interp := ⟨.normal false, .normal, .normal true, .normal⟩

/-- The two completions of `ΦCut` give different request lists for the report's term and the same
cut `[iF]`, which is the request list at `ΦCut`. -/
theorem cut_pin :
    completions ΦCut = [ΦCutT, ΦCutF] ∧
      requested exTree ΦCutT = [.iF, .jF] ∧ requested exTree ΦCutF = [.iF, .jD] ∧
      cut (requested exTree ΦCutT) ΦCut = [.iF] ∧ cut (requested exTree ΦCutF) ΦCut = [.iF] ∧
      requested exTree ΦCut = [.iF] := by
  decide +kernel

end Minerva.Affect.TrajectoryTwoPortCut

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.coordOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.coordOf

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.normalAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.normalAt

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.probeOrder' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.probeOrder

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.completions' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.completions

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.cut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.cut

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.requested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.requested

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.completions_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.completions_ne

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.completions_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.completions_count

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.probeOrder_requested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.probeOrder_requested

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.cut_completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.cut_completion

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.completions_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.completions_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.cut_requested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.cut_requested

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.cut_requested_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.cut_requested_tree

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.cut_indep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.cut_indep

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.cut_of_relTest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.cut_of_relTest

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.probeOrder_pin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.probeOrder_pin

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.ΦCut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.ΦCut

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.ΦCutT' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.ΦCutT

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.ΦCutF' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.ΦCutF

/-- info: 'Minerva.Affect.TrajectoryTwoPortCut.cut_pin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCut.cut_pin
