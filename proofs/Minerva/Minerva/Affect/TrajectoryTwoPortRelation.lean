import Minerva.Affect.TrajectoryTwoPort

/-!
# A table test for public families at the two-entry corner

This module states the test C1 to C6 (report lines 123-187) on families
`Interp → Exit` of the two-entry corner of `Minerva.Affect.TrajectoryTwoPort`, and proves that
the test is sound for the 25 view trees and rejects the two negative controls.

Auxiliary structure. On each coordinate and on `Exit`, divergence `V` is the least element and
refusal `R` the greatest; normal answers and fault `Q` are incomparable middle atoms (`AnsF.le`,
`AnsD.le`, `Exit.le`). Coherence puts `V` and `R` in one class and each middle atom alone
(`coh`); a coherent pair has a meet and a join (`meet`, `join`). An abnormal permutation
`Perm3` acts on every coordinate and on the output with the same tag map (`act`). The output
set of the corner has 16 elements (`outputs`, `outputs_length`, `tree_outputs`).

The test. `RelTest c` is the conjunction of six Boolean conditions on the table `c`, over the
400 interpretations. It does not mention `Tree`, `eval` or a play.
* `C1`: monotone (over each comparable pair, `Interp.ups`).
* `C2`: bistable (coherent pairs give coherent outputs; meet and join are kept).
* `C3`: one common permutation of the abnormal tags commutes with `c`.
* `C4`: the four all-normal rows (`normalRows`) give normal outputs.
* `C5`: the refusal dependency set `deps` meets each identity at most once: the two
  coordinates of one identity are not both dependencies (`dep`).
* `C6`: exact ordered relay; the order of two dependencies is read from one mixed probe.

Results.
* `relTest_sound`: every tree family passes. `ups_count`, `cls_count`: 11,664 comparable and
  1,764 coherent ordered pairs, as in the report's validator.
* `bad_fails`, `bad_profile`: the W family `forget ∘ bad` fails C1, C2, C3 and C6 and passes
  C4 and C5.
* `collapsed` (report lines 256-272): an abnormal `i.D` answer, else an abnormal `j.D` answer,
  else `[unit]`. `collapsed_C1toC5`, `collapsed_not_C6`, `collapsed_not_tree`.
  `collapsed_cover`: at each row, two of `pTree`, `qTree`, `rTree` agree with `collapsed`, so
  `collapsed_pairwise`: every two rows have a common realizing tree.
  `collapsed_three_rows`: the report's three rows have no common realizer. So no test whose
  instances read at most two rows is complete.

Non-claims. Empty captures and empty residual packets only. The test is an extensional
predicate on families above `Tree`; it is not a judgment on `Cmd`.
There is no lifting to captures, bundles or controller actions. Completeness of the test
 is in `Minerva.Affect.TrajectoryTwoPortRelationComplete`.
-/

namespace Minerva.Affect.TrajectoryTwoPortRelation

open Minerva.Affect.TrajectoryTwoPort

/-! ## Coordinates and abnormal tags -/

/-- The four named coordinates, in the bookkeeping order `iF < iD < jF < jD`. -/
inductive Coord
  | iF
  | iD
  | jF
  | jD
  deriving DecidableEq

/-- The identity that owns a coordinate. -/
def Coord.ident : Coord → Ident
  | .iF => .i
  | .iD => .i
  | .jF => .j
  | .jD => .j

/-- The four coordinates in bookkeeping order. -/
def coords : List Coord := [.iF, .iD, .jF, .jD]

/-- The abnormal tags: divergence `V`, fault `Q`, refusal `R`. -/
inductive Tag
  | V
  | Q
  | R
  deriving DecidableEq

/-- The six permutations of the abnormal tags. `vr` exchanges `V` and `R`; `vq` exchanges `V`
and `Q`; `qr` exchanges `Q` and `R`; `up` and `dn` are the two cycles. -/
inductive Perm3
  | id
  | vr
  | vq
  | qr
  | up
  | dn
  deriving DecidableEq

/-- The tag map of a permutation. -/
def Perm3.app : Perm3 → Tag → Tag
  | .id, t => t
  | .vr, .V => .R
  | .vr, .Q => .Q
  | .vr, .R => .V
  | .vq, .V => .Q
  | .vq, .Q => .V
  | .vq, .R => .R
  | .qr, .V => .V
  | .qr, .Q => .R
  | .qr, .R => .Q
  | .up, .V => .Q
  | .up, .Q => .R
  | .up, .R => .V
  | .dn, .V => .R
  | .dn, .Q => .V
  | .dn, .R => .Q

/-- The six permutations. -/
def perms : List Perm3 := [.id, .vr, .vq, .qr, .up, .dn]

end Minerva.Affect.TrajectoryTwoPortRelation

/-! The order structure extends the landed answer types, so it lives in their namespace. -/

namespace Minerva.Affect.TrajectoryTwoPort

open Minerva.Affect.TrajectoryTwoPortRelation

/-! ## Order, coherence, meet and join on one coordinate -/

/-- A force answer with an abnormal tag. -/
def AnsF.ofTag : Tag → AnsF
  | .V => .diverge
  | .Q => .fault
  | .R => .refuse

/-- A discard answer with an abnormal tag. -/
def AnsD.ofTag : Tag → AnsD
  | .V => .diverge
  | .Q => .fault
  | .R => .refuse

/-- An exit with an abnormal tag. -/
def Exit.ofTag : Tag → Exit
  | .V => .diverge
  | .Q => .fault
  | .R => .refuse

/-- The auxiliary order on force answers: `V ≤ x ≤ R`. -/
def AnsF.le : AnsF → AnsF → Bool
  | .diverge, _ => true
  | _, .refuse => true
  | a, b => decide (a = b)

/-- The auxiliary order on discard answers: `V ≤ x ≤ R`. -/
def AnsD.le : AnsD → AnsD → Bool
  | .diverge, _ => true
  | _, .refuse => true
  | a, b => decide (a = b)

/-- The auxiliary order on exits: `V ≤ x ≤ R`; normal lists and fault are middle atoms. -/
def Exit.le : Exit → Exit → Bool
  | .diverge, _ => true
  | _, .refuse => true
  | a, b => decide (a = b)

/-- The force answers above a force answer. -/
def AnsF.ups : AnsF → List AnsF
  | .diverge => ansFs
  | .refuse => [.refuse]
  | a => [a, .refuse]

/-- The discard answers above a discard answer. -/
def AnsD.ups : AnsD → List AnsD
  | .diverge => ansDs
  | .refuse => [.refuse]
  | a => [a, .refuse]

/-- A pole: refusal or divergence. -/
def AnsF.pole : AnsF → Bool
  | .refuse => true
  | .diverge => true
  | _ => false

/-- A pole: refusal or divergence. -/
def AnsD.pole : AnsD → Bool
  | .refuse => true
  | .diverge => true
  | _ => false

/-- A pole: refusal or divergence. -/
def Exit.pole : Exit → Bool
  | .refuse => true
  | .diverge => true
  | _ => false

/-- Coherence: equal, or both poles. -/
def AnsF.coh (a b : AnsF) : Bool := decide (a = b) || (a.pole && b.pole)

/-- Coherence: equal, or both poles. -/
def AnsD.coh (a b : AnsD) : Bool := decide (a = b) || (a.pole && b.pole)

/-- Coherence: equal, or both poles. -/
def Exit.coh (a b : Exit) : Bool := decide (a = b) || (a.pole && b.pole)

/-- The coherence class of a force answer. -/
def AnsF.cls : AnsF → List AnsF
  | .refuse => [.diverge, .refuse]
  | .diverge => [.diverge, .refuse]
  | a => [a]

/-- The coherence class of a discard answer. -/
def AnsD.cls : AnsD → List AnsD
  | .refuse => [.diverge, .refuse]
  | .diverge => [.diverge, .refuse]
  | a => [a]

/-- The meet of a coherent pair: the common atom, else divergence. -/
def AnsF.meet (a b : AnsF) : AnsF := if a = b then a else .diverge

/-- The join of a coherent pair: the common atom, else refusal. -/
def AnsF.join (a b : AnsF) : AnsF := if a = b then a else .refuse

/-- The meet of a coherent pair: the common atom, else divergence. -/
def AnsD.meet (a b : AnsD) : AnsD := if a = b then a else .diverge

/-- The join of a coherent pair: the common atom, else refusal. -/
def AnsD.join (a b : AnsD) : AnsD := if a = b then a else .refuse

/-- The meet of a coherent pair: the common atom, else divergence. -/
def Exit.meet (a b : Exit) : Exit := if a = b then a else .diverge

/-- The join of a coherent pair: the common atom, else refusal. -/
def Exit.join (a b : Exit) : Exit := if a = b then a else .refuse

/-- A permutation acts on the abnormal tags and fixes normal replies. -/
def AnsF.act (π : Perm3) : AnsF → AnsF
  | .normal b => .normal b
  | .refuse => AnsF.ofTag (π.app .R)
  | .fault => AnsF.ofTag (π.app .Q)
  | .diverge => AnsF.ofTag (π.app .V)

/-- A permutation acts on the abnormal tags and fixes normal replies. -/
def AnsD.act (π : Perm3) : AnsD → AnsD
  | .normal => .normal
  | .refuse => AnsD.ofTag (π.app .R)
  | .fault => AnsD.ofTag (π.app .Q)
  | .diverge => AnsD.ofTag (π.app .V)

/-- A permutation acts on the abnormal tags and fixes normal data. -/
def Exit.act (π : Perm3) : Exit → Exit
  | .normal ys => .normal ys
  | .refuse => Exit.ofTag (π.app .R)
  | .fault => Exit.ofTag (π.app .Q)
  | .diverge => Exit.ofTag (π.app .V)

/-- A normal exit. -/
def Exit.isNormal : Exit → Bool
  | .normal _ => true
  | _ => false

/-! ## The product structure on interpretations -/

/-- Componentwise order. -/
def Interp.le (a b : Interp) : Bool :=
  a.iF.le b.iF && a.iD.le b.iD && a.jF.le b.jF && a.jD.le b.jD

/-- The interpretations above `a`, as a componentwise product. -/
def Interp.ups (a : Interp) : List Interp :=
  a.iF.ups.flatMap fun x => a.iD.ups.flatMap fun y => a.jF.ups.flatMap fun z =>
    a.jD.ups.map fun w => ⟨x, y, z, w⟩

/-- Componentwise coherence. -/
def Interp.coh (a b : Interp) : Bool :=
  a.iF.coh b.iF && a.iD.coh b.iD && a.jF.coh b.jF && a.jD.coh b.jD

/-- The coherence class of `a`, as a componentwise product. -/
def Interp.cls (a : Interp) : List Interp :=
  a.iF.cls.flatMap fun x => a.iD.cls.flatMap fun y => a.jF.cls.flatMap fun z =>
    a.jD.cls.map fun w => ⟨x, y, z, w⟩

/-- Componentwise meet. -/
def Interp.meet (a b : Interp) : Interp :=
  ⟨a.iF.meet b.iF, a.iD.meet b.iD, a.jF.meet b.jF, a.jD.meet b.jD⟩

/-- Componentwise join. -/
def Interp.join (a b : Interp) : Interp :=
  ⟨a.iF.join b.iF, a.iD.join b.iD, a.jF.join b.jF, a.jD.join b.jD⟩

/-- One permutation on every coordinate. -/
def Interp.act (π : Perm3) (a : Interp) : Interp :=
  ⟨a.iF.act π, a.iD.act π, a.jF.act π, a.jD.act π⟩

/-- Every coordinate is normal. -/
def Interp.allNormal (a : Interp) : Bool :=
  !a.iF.pole && a.iF != .fault && !a.iD.pole && a.iD != .fault &&
    !a.jF.pole && a.jF != .fault && !a.jD.pole && a.jD != .fault

/-- Substitute an abnormal tag at one coordinate. -/
def Interp.put (a : Interp) : Coord → Tag → Interp
  | .iF, t => { a with iF := AnsF.ofTag t }
  | .iD, t => { a with iD := AnsD.ofTag t }
  | .jF, t => { a with jF := AnsF.ofTag t }
  | .jD, t => { a with jD := AnsD.ofTag t }

/-- The normal reply payload at a coordinate; unit at an abnormal coordinate (not used). -/
def Interp.rep (a : Interp) : Coord → Rep
  | .iF => match a.iF with
    | .normal b => .bool b
    | _ => .unit
  | .iD => .unit
  | .jF => match a.jF with
    | .normal b => .bool b
    | _ => .unit
  | .jD => .unit

end Minerva.Affect.TrajectoryTwoPort

namespace Minerva.Affect.TrajectoryTwoPortRelation

open Minerva.Affect.TrajectoryTwoPort

/-- The four all-normal interpretations. -/
def normalRows : List Interp := allInterps.filter Interp.allNormal

/-! ## The output set -/

/-- The normal replies. -/
def reps : List Rep := [.bool true, .bool false, .unit]

/-- The 16 outputs of the corner: 13 normal lists of length at most 2, and `R`, `Q`, `V`. -/
def outputs : List Exit :=
  [Exit.normal []] ++ reps.map (fun y => Exit.normal [y]) ++
    (reps.flatMap fun y => reps.map fun z => Exit.normal [y, z]) ++
    [Exit.refuse, Exit.fault, Exit.diverge]

/-! ## The six conditions -/

section Test

variable (c : Interp → Exit)

/-- C1, monotonicity: `a ≤ b` gives `c a ≤ c b`. -/
def C1 : Bool := allInterps.all fun a => a.ups.all fun b => (c a).le (c b)

/-- C2, bistability: a coherent pair gives coherent outputs, and `c` keeps meet and join. -/
def C2 : Bool := allInterps.all fun a => a.cls.all fun b =>
  (c a).coh (c b) && decide (c (a.meet b) = (c a).meet (c b)) &&
    decide (c (a.join b) = (c a).join (c b))

/-- C3, common abnormal recoloring: `c (π · a) = π · c a` for each permutation `π`. -/
def C3 : Bool := perms.all fun π => allInterps.all fun a => decide (c (a.act π) = (c a).act π)

/-- C4, normal totality: an all-normal row gives a normal output. -/
def C4 : Bool := normalRows.all fun a => (c a).isNormal

/-- `e` is a refusal dependency at `a`: refusal at `e` makes `c` refuse. -/
def dep (a : Interp) (e : Coord) : Bool := decide (c (a.put e .R) = .refuse)

/-- The refusal dependency set at `a`, in bookkeeping order. -/
def deps (a : Interp) : List Coord := coords.filter (dep c a)

/-- C5, affine dependency: the dependency set meets each identity at most once, so the two
coordinates of one identity are not both dependencies. -/
def C5 : Bool := normalRows.all fun a =>
  !(dep c a .iF && dep c a .iD) && !(dep c a .jF && dep c a .jD)

/-- The relay condition at one all-normal row. With two dependencies `e < f` the mixed probe
`a[e := R, f := V]` gives their order. -/
def relay (a : Interp) : Bool :=
  match deps c a with
  | [] => decide (c a = .normal [])
  | [e] => decide (c a = .normal [a.rep e])
  | [e, f] => match c ((a.put e .R).put f .V) with
    | .refuse => decide (c a = .normal [a.rep e, a.rep f])
    | .diverge => decide (c a = .normal [a.rep f, a.rep e])
    | _ => false
  | _ => false

/-- C6, exact ordered relay at each all-normal row. -/
def C6 : Bool := normalRows.all fun a => relay c a

/-- The test: C1 to C6. -/
def RelTest : Bool := C1 c && C2 c && C3 c && C4 c && C5 c && C6 c

end Test

/-! ## Calibration -/

/-- The output set has 16 elements. -/
theorem outputs_length : outputs.length = 16 := by decide

/-- The 16 outputs are distinct. -/
theorem outputs_nodup : outputs.Nodup := by decide

/-- Four interpretations are all-normal. -/
theorem normalRows_length : normalRows.length = 4 := by decide +kernel

/-- 11,664 comparable ordered pairs, with the 400 reflexive pairs. -/
theorem ups_count : (allInterps.flatMap Interp.ups).length = 11664 := by decide +kernel

/-- 1,764 coherent ordered pairs, with the 400 reflexive pairs. -/
theorem cls_count : (allInterps.flatMap Interp.cls).length = 1764 := by decide +kernel

/-- A normal list of length at most 2, or an abnormal exit. -/
def shortExit : Exit → Bool
  | .normal ys => decide (ys.length ≤ 2)
  | _ => true

/-- Each normal reply is listed. -/
theorem mem_reps (y : Rep) : y ∈ reps := by
  rcases y with (_ | _) | _ <;> decide

/-- A short exit is one of the 16 outputs. -/
theorem mem_outputs_of_short (e : Exit) (h : shortExit e = true) : e ∈ outputs := by
  rcases e with ys | _ | _ | _
  · rcases ys with _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩
    · simp [outputs]
    · simp [outputs, mem_reps]
    · simp [outputs, mem_reps]
    · simp [shortExit] at h
  all_goals simp [outputs]

/-- Each tree output is in the 16-element output set. -/
theorem tree_outputs (t : Tree) (Φ : Interp) : forget (eval t Φ) ∈ outputs := by
  have h : ∀ t ∈ allTrees, ∀ Φ ∈ allInterps, shortExit (forget (eval t Φ)) = true := by
    decide +kernel
  exact mem_outputs_of_short _ (h t (mem_allTrees t) Φ (mem_allInterps Φ))

/-! ## Soundness -/

/-- D1, soundness at the corner: every tree family passes C1 to C6. -/
theorem relTest_sound : ∀ t ∈ allTrees, RelTest (fun Φ => forget (eval t Φ)) = true := by
  decide +kernel

/-- Soundness for every tree. -/
theorem relTest_sound_tree (t : Tree) : RelTest (fun Φ => forget (eval t Φ)) = true :=
  relTest_sound t (mem_allTrees t)

/-! ## The W family -/

/-- The public W family. -/
def wFam (Φ : Interp) : Exit := forget (bad Φ)

/-- The W family fails C1, C2, C3 and C6, and passes C4 and C5. -/
theorem bad_profile : C1 wFam = false ∧ C2 wFam = false ∧ C3 wFam = false ∧ C4 wFam = true ∧
    C5 wFam = true ∧ C6 wFam = false := by
  decide +kernel

/-- The test rejects the W family. -/
theorem bad_fails : RelTest (fun Φ => forget (bad Φ)) = false := by
  show RelTest wFam = false
  simp only [RelTest, bad_profile.1, Bool.false_and]

/-! ## The collapsed-unit family -/

/-- The collapsed-unit family: an abnormal `i.D` answer, else an abnormal
`j.D` answer, else `[unit]`. The force answers do not matter. -/
def collapsed (Φ : Interp) : Exit :=
  match Φ.iD, Φ.jD with
  | .refuse, _ => .refuse
  | .fault, _ => .fault
  | .diverge, _ => .diverge
  | .normal, .refuse => .refuse
  | .normal, .fault => .fault
  | .normal, .diverge => .diverge
  | .normal, .normal => .normal [.unit]

/-- `p`: enter `i.D` and return. -/
def pTree : Tree := .enterD .i none

/-- `q`: enter `i.D`, then `j.D`, and return. -/
def qTree : Tree := .enterD .i (some .D)

/-- `r`: enter `j.D` and return. -/
def rTree : Tree := .enterD .j none

/-- The collapsed-unit family passes C1 to C5. -/
theorem collapsed_C1toC5 : C1 collapsed = true ∧ C2 collapsed = true ∧ C3 collapsed = true ∧
    C4 collapsed = true ∧ C5 collapsed = true := by
  decide +kernel

/-- The collapsed-unit family fails C6: both `D` coordinates are dependencies, and the list has
one reply. -/
theorem collapsed_not_C6 : C6 collapsed = false := by
  decide +kernel

/-- The test rejects the collapsed-unit family. -/
theorem collapsed_fails : RelTest collapsed = false := by
  simp only [RelTest, collapsed_not_C6, Bool.and_false]

/-- The three diagnostic rows: both force answers `true`, and the `D`
pairs `(normal, normal)`, `(normal, refuse)`, `(refuse, normal)`. -/
def row₁ : Interp := ⟨.normal true, .normal, .normal true, .normal⟩

/-- The second diagnostic row: `j.D` refuses. -/
def row₂ : Interp := ⟨.normal true, .normal, .normal true, .refuse⟩

/-- The third diagnostic row: `i.D` refuses. -/
def row₃ : Interp := ⟨.normal true, .refuse, .normal true, .normal⟩

/-- No tree agrees with the collapsed-unit family on the three diagnostic rows. -/
theorem collapsed_three_rows (t : Tree) :
    ¬ (forget (eval t row₁) = collapsed row₁ ∧ forget (eval t row₂) = collapsed row₂ ∧
      forget (eval t row₃) = collapsed row₃) := by
  have h : ∀ t ∈ allTrees, ¬ (forget (eval t row₁) = collapsed row₁ ∧
      forget (eval t row₂) = collapsed row₂ ∧ forget (eval t row₃) = collapsed row₃) := by
    decide
  exact h t (mem_allTrees t)

/-- No tree realizes the collapsed-unit family. -/
theorem collapsed_not_tree : ¬ ∃ t : Tree, ∀ Φ, forget (eval t Φ) = collapsed Φ :=
  fun ⟨t, ht⟩ => collapsed_three_rows t ⟨ht _, ht _, ht _⟩

/-- At each row, at least two of `pTree`, `qTree`, `rTree` agree with the collapsed-unit
family. -/
theorem collapsed_cover : ∀ Φ ∈ allInterps,
    (forget (eval pTree Φ) = collapsed Φ ∧ forget (eval qTree Φ) = collapsed Φ) ∨
      (forget (eval qTree Φ) = collapsed Φ ∧ forget (eval rTree Φ) = collapsed Φ) ∨
      (forget (eval pTree Φ) = collapsed Φ ∧ forget (eval rTree Φ) = collapsed Φ) := by
  decide +kernel

/-- Every two rows have a common realizing tree. So every conjunction of sound conditions on at
most two rows accepts the collapsed-unit family. -/
theorem collapsed_pairwise (Φ Ψ : Interp) :
    ∃ t : Tree, forget (eval t Φ) = collapsed Φ ∧ forget (eval t Ψ) = collapsed Ψ := by
  rcases collapsed_cover Φ (mem_allInterps Φ) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases collapsed_cover Ψ (mem_allInterps Ψ) with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
  first
  | exact ⟨pTree, by assumption, by assumption⟩
  | exact ⟨qTree, by assumption, by assumption⟩
  | exact ⟨rTree, by assumption, by assumption⟩

end Minerva.Affect.TrajectoryTwoPortRelation

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.Coord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.Coord

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.Coord.ident' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.Coord.ident

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.coords' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.coords

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.Tag' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.Tag

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.Perm3' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.Perm3

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.Perm3.app' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.Perm3.app

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.perms' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.perms

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF.ofTag' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF.ofTag

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD.ofTag' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD.ofTag

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Exit.ofTag' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Exit.ofTag

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF.le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF.le

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD.le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD.le

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Exit.le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Exit.le

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF.ups' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF.ups

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD.ups' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD.ups

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF.pole' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF.pole

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD.pole' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD.pole

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Exit.pole' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Exit.pole

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF.coh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF.coh

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD.coh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD.coh

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Exit.coh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Exit.coh

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF.cls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF.cls

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD.cls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD.cls

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF.meet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF.meet

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF.join' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF.join

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD.meet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD.meet

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD.join' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD.join

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Exit.meet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Exit.meet

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Exit.join' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Exit.join

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF.act' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF.act

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD.act' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD.act

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Exit.act' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Exit.act

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Exit.isNormal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Exit.isNormal

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.le

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.ups' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.ups

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.coh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.coh

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.cls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.cls

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.meet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.meet

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.join' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.join

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.act' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.act

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.allNormal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.allNormal

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.put' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.put

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.rep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.rep

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.normalRows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.normalRows

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.reps' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.reps

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.outputs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.outputs

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.C1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.C1

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.C2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.C2

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.C3' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.C3

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.C4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.C4

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.dep' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.dep

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.deps' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.deps

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.C5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.C5

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.relay' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.relay

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.C6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.C6

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.RelTest' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.RelTest

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.outputs_length' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.outputs_length

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.outputs_nodup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.outputs_nodup

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.normalRows_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.normalRows_length

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.ups_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.ups_count

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.cls_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.cls_count

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.shortExit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.shortExit

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.mem_reps' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.mem_reps

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.mem_outputs_of_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.mem_outputs_of_short

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.tree_outputs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.tree_outputs

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.relTest_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.relTest_sound

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.relTest_sound_tree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.relTest_sound_tree

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.wFam' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.wFam

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.bad_profile' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.bad_profile

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.bad_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.bad_fails

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.collapsed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.collapsed

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.pTree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.pTree

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.qTree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.qTree

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.rTree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.rTree

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.collapsed_C1toC5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.collapsed_C1toC5

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.collapsed_not_C6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.collapsed_not_C6

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.collapsed_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.collapsed_fails

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.row₁' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.row₁

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.row₂' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.row₂

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.row₃' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.row₃

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.collapsed_three_rows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.collapsed_three_rows

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.collapsed_not_tree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.collapsed_not_tree

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.collapsed_cover' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.collapsed_cover

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.collapsed_pairwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.collapsed_pairwise
