import Minerva.Affect.TrajectoryTwoPortCut

/-!
# Owner-coded legal probes at the two-entry corner

This module states the owner-code experiments and the predicate LP1 to LP5 (report
lines 160-268) on families `Interp → Exit` of the two-entry corner of
`Minerva.Affect.TrajectoryTwoPort`, and proves Theorem 1 of the report (lines 288-372) at the
corner for every family, with no finiteness hypothesis on the family.

* `mark x s`: the owner-code marker. Owner `x` has the requests `x.F` and `x.D` and one code
  column, `F ↦ R` and `D ↦ V` (report line 169). The marker replaces both coordinates of `x` in
  the all-normal row `s` by refusal at `x.F` and divergence at `x.D`, and keeps the other owner.
  `orderRow`: both `i` coordinates refuse and both `j` coordinates diverge (report line 186).
* `schedule c s` (report lines 220-224): the decoded request list at the all-normal row `s`. A
  normal tag at `mark x s` means that `x` is unused, refusal means `x.F`, divergence means
  `x.D`, a fault fails. If both owners are used, refusal at `orderRow` puts the `i` request
  first and divergence puts the `j` request first; another tag fails.
* `cutExit L Φ`: the literal cut at the `forget` level. It walks `L`, appends the reply of each
  normal coordinate, and stops with the tag of the first abnormal coordinate.
* `LegalProbe c`: LP1 to LP5 over `normalRows` and `allInterps`. The root view is constant at
  the corner, so LP4 compares the heads of all schedules, and the tails of two schedules with the
  same head `e` and the same answer at `e`.
* `legalProbe_sound`, `schedule_requested` (report Lemmas 1 and 2), `forget_eval_eq_cutExit`
  (Lemma 3): the 25 tree families pass, and their schedules are their request lists.
* `treeOf c`: the tree that the schedules at the four all-normal rows give.
  `schedule_eq_requested_of_laws`, `legalProbe_complete`, `legalProbe_corner_iff`: a family
  passes LP1 to LP5 if and only if one tree realizes it. `legalProbe_iff_relTest`: LP1 to LP5
  and the conditions C1 to C6 select the same families (the Q148 motive).
* `bad_profile`, `oneOff_profile`: the W family `bad` and a tree family changed at one
  abnormal row pass LP1 to LP4 and fail LP5. `lp5_needed`: without LP5 the predicate is not
  complete.
* `lp4_of_lp2_lp5`, `legalProbe_weak_iff`: at the corner LP4 follows from LP2 and LP5, so LP1,
  LP2, LP3 and LP5 alone select the 25 tree families. The domain is a product, so two
  all-normal rows are completions of one row that is abnormal where they differ.

Non-claims. Empty captures and empty residual packets only: there is no capture model over `T`,
no arbitrary `n`, no renewed owner generation and no composition. The test is an extensional
predicate on families; it is not a judgment on `Cmd`.
-/

namespace Minerva.Affect.TrajectoryTwoPortCode

open Minerva.Affect.TrajectoryTwoPort
open Minerva.Affect.TrajectoryTwoPortRelation
open Minerva.Affect.TrajectoryTwoPortRelationComplete
open Minerva.Affect.TrajectoryTwoPortCut

/-! ## Owner codes, the order row and the decoder -/

/-- The owner-code marker (report lines 169-180): owner `x` refuses at `x.F` and diverges at
`x.D`; the other owner keeps its answers in `s`. -/
def mark : Ident → Interp → Interp
  | .i, s => { s with iF := .refuse, iD := .diverge }
  | .j, s => { s with jF := .refuse, jD := .diverge }

/-- The order row (report lines 184-193): each `i` coordinate refuses and each `j` coordinate
diverges. -/
def orderRow : Interp := ⟨.refuse, .refuse, .diverge, .diverge⟩

/-- The tag of an exit; `none` is a normal exit. -/
def exitTag : Exit → Option Tag
  | .normal _ => none
  | .refuse => some .R
  | .fault => some .Q
  | .diverge => some .V

/-- One code column of owner `x`: normal is unused, refusal is `x.F`, divergence is `x.D`, a
fault fails. -/
def decodeOwner (x : Ident) : Option Tag → Option (Option Coord)
  | none => some none
  | some .R => some (some (coordOf x .F))
  | some .V => some (some (coordOf x .D))
  | some .Q => none

/-- The decoder (report lines 220-224) from the tags at `mark i s`, `mark j s` and the order
row. -/
def decode (ti tj tk : Option Tag) : Option (List Coord) :=
  match decodeOwner .i ti, decodeOwner .j tj with
  | some none, some none => some []
  | some (some e), some none => some [e]
  | some none, some (some f) => some [f]
  | some (some e), some (some f) =>
    match tk with
    | some .R => some [e, f]
    | some .V => some [f, e]
    | _ => none
  | _, _ => none

/-- The decoded request list of `c` at the all-normal row `s`. -/
def schedule (c : Interp → Exit) (s : Interp) : Option (List Coord) :=
  decode (exitTag (c (mark .i s))) (exitTag (c (mark .j s))) (exitTag (c orderRow))

/-- The literal cut at the `forget` level: walk `L`, append the reply of each normal coordinate,
and stop with the tag of the first abnormal coordinate. -/
def cutExit : List Coord → Interp → Exit
  | [], _ => .normal []
  | e :: L, Φ =>
    match ansAt Φ e with
    | .normal y =>
      match cutExit L Φ with
      | .normal ys => .normal (y :: ys)
      | x => x
    | .refuse => .refuse
    | .fault => .fault
    | .diverge => .diverge

/-! ## The five conditions -/

/-- The view equation of LP4 on two lists: equal heads, and equal tails if the delivered datum
at the common head agrees (`same e`). -/
def sameView (same : Coord → Bool) : List Coord → List Coord → Bool
  | [], [] => true
  | e :: L, f :: M => decide (e = f) && (!same e || decide (L = M))
  | _, _ => false

/-- The view equation on two decoded lists; a failed decoding fails. -/
def viewPair (same : Coord → Bool) : Option (List Coord) → Option (List Coord) → Bool
  | some L, some M => sameView same L M
  | _, _ => false

/-- The delivered datum at `e` agrees in `s` and `t`. -/
def sameAt (s t : Interp) (e : Coord) : Bool := decide (ansAt s e = ansAt t e)

/-- LP4 for a schedule table `σ` over the all-normal rows. The root view is constant. -/
def views (σ : Interp → Option (List Coord)) : Bool :=
  normalRows.all fun s => normalRows.all fun t => viewPair (sameAt s t) (σ s) (σ t)

section Laws

variable (c : Interp → Exit)

/-- The cut equation at `Φ` for a decoded list; a failed decoding fails. -/
def cutCheck (Φ : Interp) : Option (List Coord) → Bool
  | some L => decide (c Φ = cutExit L Φ)
  | none => false

/-- LP1: every all-normal row gives a normal exit. -/
def LP1 : Bool := normalRows.all fun s => (c s).isNormal

/-- LP2: the decoder succeeds at every all-normal row. -/
def LP2 : Bool := normalRows.all fun s => (schedule c s).isSome

/-- LP3: normal literal relay, `c s = cutExit (schedule c s) s`. -/
def LP3 : Bool := normalRows.all fun s => cutCheck c s (schedule c s)

/-- LP4: the view equations over every two all-normal rows. -/
def LP4 : Bool := views (schedule c)

/-- LP5: the literal cut at every row and every normal completion. -/
def LP5 : Bool := allInterps.all fun Φ => (completions Φ).all fun a => cutCheck c Φ (schedule c a)

/-- The predicate: LP1 to LP5. It does not mention `Tree`, `eval` or a play. -/
def LegalProbe : Bool := LP1 c && LP2 c && LP3 c && LP4 c && LP5 c

end Laws

/-! ## Soundness and the lemmas for trees -/

/-- Every tree family passes LP1 to LP5. -/
theorem legalProbe_sound : ∀ t ∈ allTrees, LegalProbe (fun Φ => forget (eval t Φ)) = true := by
  decide +kernel

/-- Report Lemmas 1 and 2 at the corner: the schedule of a tree family is the request list of the
tree. -/
theorem schedule_requested : ∀ t ∈ allTrees, ∀ s ∈ normalRows,
    schedule (fun Φ => forget (eval t Φ)) s = some (requested t s) := by
  decide +kernel

/-- Report Lemma 3 at the corner: the public answer of a tree is the literal cut of its request
list at any completion. -/
theorem forget_eval_eq_cutExit : ∀ t ∈ allTrees, ∀ Φ ∈ allInterps, ∀ a ∈ completions Φ,
    forget (eval t Φ) = cutExit (requested t a) Φ := by
  decide +kernel

/-! ## Completeness for every family -/

/-- The decoded lists of length at most two with distinct owners. -/
def schedVals : List (List Coord) :=
  [[]] ++ coords.map (fun e => [e]) ++
    ([Coord.iF, .iD].flatMap fun e => [Coord.jF, .jD].flatMap fun f => [[e, f], [f, e]])

/-- The tags, with `none` for a normal exit. -/
def tagVals : List (Option Tag) := [none, some .V, some .Q, some .R]

theorem mem_tagVals (t : Option Tag) : t ∈ tagVals := by
  rcases t with _ | _ | _ | _ <;> decide

/-- A decoded list is in `schedVals`. -/
def inSchedVals : Option (List Coord) → Bool
  | some L => decide (L ∈ schedVals)
  | none => true

theorem decode_mem : ∀ ti ∈ tagVals, ∀ tj ∈ tagVals, ∀ tk ∈ tagVals,
    inSchedVals (decode ti tj tk) = true := by
  decide

/-- Each decoded list is in `schedVals`. -/
theorem schedule_mem {c : Interp → Exit} {s : Interp} {L : List Coord}
    (h : schedule c s = some L) : L ∈ schedVals := by
  have hm := decode_mem _ (mem_tagVals (exitTag (c (mark .i s)))) _
    (mem_tagVals (exitTag (c (mark .j s)))) _ (mem_tagVals (exitTag (c orderRow)))
  rw [show decode _ _ _ = schedule c s from rfl, h] at hm
  simpa [inSchedVals] using hm

/-- The all-normal row with force replies `b₁` at `i` and `b₂` at `j`. -/
def nrow (b₁ b₂ : Bool) : Interp := ⟨.normal b₁, .normal, .normal b₂, .normal⟩

theorem normalRows_eq :
    normalRows = [nrow true true, nrow true false, nrow false true, nrow false false] := by
  decide +kernel

/-- The follow-up of a decoded list: none after one request, the second operation after two. -/
def tailOp : List Coord → Option Op
  | [_, f] => some f.op
  | _ => none

/-- The tree of four decoded lists at `nrow true true`, `nrow true false`, `nrow false true` and
`nrow false false`. The head comes from the first list. At a head `x.F` the follow-up after
`true` comes from the first list, the follow-up after `false` from the row where `x.F` is
`false` and the other force reply is `true`. At a head `x.D` the follow-up comes from the first
list. -/
def treeOf4 (a b d _e : List Coord) : Tree :=
  match a with
  | [] => .ret
  | .iF :: _ => .enterF .i (tailOp a) (tailOp d)
  | .jF :: _ => .enterF .j (tailOp a) (tailOp b)
  | .iD :: _ => .enterD .i (tailOp a)
  | .jD :: _ => .enterD .j (tailOp a)

/-- The schedule table of four lists at the four all-normal rows. -/
def tup (a b d e : List Coord) : Interp → Option (List Coord)
  | ⟨.normal true, _, .normal true, _⟩ => some a
  | ⟨.normal true, _, .normal false, _⟩ => some b
  | ⟨.normal false, _, .normal true, _⟩ => some d
  | _ => some e

/-- The finite core of the construction: four decoded lists that meet the view equations are the
request lists of `treeOf4`. -/
theorem tree_of_views : ∀ a ∈ schedVals, ∀ b ∈ schedVals, ∀ d ∈ schedVals, ∀ e ∈ schedVals,
    views (tup a b d e) = true →
      ∀ s ∈ normalRows, tup a b d e s = some (requested (treeOf4 a b d e) s) := by
  decide +kernel

/-- LP4 reads a schedule table only at the all-normal rows. -/
theorem views_congr {σ σ' : Interp → Option (List Coord)} (h : ∀ s ∈ normalRows, σ s = σ' s) :
    views σ = views σ' := by
  rw [Bool.eq_iff_iff]
  simp only [views, List.all_eq_true]
  constructor
  · intro H s hs t ht
    rw [← h s hs, ← h t ht]
    exact H s hs t ht
  · intro H s hs t ht
    rw [h s hs, h t ht]
    exact H s hs t ht

/-- The tree that the schedules of `c` at the four all-normal rows give. -/
def treeOf (c : Interp → Exit) : Tree :=
  treeOf4 ((schedule c (nrow true true)).getD []) ((schedule c (nrow true false)).getD [])
    ((schedule c (nrow false true)).getD []) ((schedule c (nrow false false)).getD [])

theorem nrow_mem : ∀ b₁ b₂ : Bool, nrow b₁ b₂ ∈ normalRows := by
  decide +kernel

theorem lp2_some {c : Interp → Exit} (h : LP2 c = true) (b₁ b₂ : Bool) :
    ∃ L, schedule c (nrow b₁ b₂) = some L :=
  Option.isSome_iff_exists.mp (List.all_eq_true.mp h _ (nrow_mem b₁ b₂))

theorem parts_of_legalProbe {c : Interp → Exit} (h : LegalProbe c = true) :
    LP1 c = true ∧ LP2 c = true ∧ LP3 c = true ∧ LP4 c = true ∧ LP5 c = true := by
  simp only [LegalProbe, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Report Lemmas 1 and 2 under the test: if LP2 and LP4 hold, the schedules of `c` are the
request lists of `treeOf c`. -/
theorem schedule_eq_requested_of_laws {c : Interp → Exit} (h2 : LP2 c = true)
    (h4 : LP4 c = true) : ∀ s ∈ normalRows, schedule c s = some (requested (treeOf c) s) := by
  obtain ⟨a, ha⟩ := lp2_some h2 true true
  obtain ⟨b, hb⟩ := lp2_some h2 true false
  obtain ⟨d, hd⟩ := lp2_some h2 false true
  obtain ⟨e, he⟩ := lp2_some h2 false false
  have hagree : ∀ s ∈ normalRows, schedule c s = tup a b d e s := by
    rw [normalRows_eq]
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hd
    · exact he
  have hv : views (tup a b d e) = true := by
    rw [← views_congr hagree]
    exact h4
  have ht : treeOf c = treeOf4 a b d e := by
    simp only [treeOf, ha, hb, hd, he, Option.getD_some]
  intro s hs
  rw [hagree s hs, ht]
  exact tree_of_views a (schedule_mem ha) b (schedule_mem hb) d (schedule_mem hd) e
    (schedule_mem he) hv s hs

/-- The cut equation of LP5 at one row and one completion. -/
theorem cut_of_lp5 {c : Interp → Exit} (h5 : LP5 c = true) (Φ : Interp) {a : Interp}
    (ha : a ∈ completions Φ) : cutCheck c Φ (schedule c a) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h5 Φ (mem_allInterps Φ)) a ha

/-- Theorem 1 at the corner, completeness: a family that passes LP2, LP4 and LP5 is the public
family of `treeOf c`. -/
theorem forget_treeOf_of_laws {c : Interp → Exit} (h2 : LP2 c = true) (h4 : LP4 c = true)
    (h5 : LP5 c = true) (Φ : Interp) : c Φ = forget (eval (treeOf c) Φ) := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (completions_ne Φ (mem_allInterps Φ))
  have hc := cut_of_lp5 h5 Φ ha
  rw [schedule_eq_requested_of_laws h2 h4 a (completions_sub ha)] at hc
  simp only [cutCheck, decide_eq_true_eq] at hc
  rw [hc, forget_eval_eq_cutExit (treeOf c) (mem_allTrees _) Φ (mem_allInterps Φ) a ha]

/-- Theorem 1 at the corner, completeness. -/
theorem legalProbe_complete (c : Interp → Exit) (h : LegalProbe c = true) :
    ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  obtain ⟨_, h2, _, h4, h5⟩ := parts_of_legalProbe h
  exact ⟨treeOf c, forget_treeOf_of_laws h2 h4 h5⟩

/-- Theorem 1 at the corner (report lines 288-372): a family passes LP1 to LP5 if and only if one
view tree realizes it. There is no finiteness hypothesis on `c`. -/
theorem legalProbe_corner_iff (c : Interp → Exit) :
    LegalProbe c = true ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  constructor
  · exact legalProbe_complete c
  · rintro ⟨t, ht⟩
    have hc : c = fun Φ => forget (eval t Φ) := funext ht
    rw [hc]
    exact legalProbe_sound t (mem_allTrees t)

/-- The Q148 motive at the corner: the lattice-free predicate LP1 to LP5 and the conditions
C1 to C6 select the same families. -/
theorem legalProbe_iff_relTest (c : Interp → Exit) : LegalProbe c = true ↔ RelTest c = true :=
  (legalProbe_corner_iff c).trans (relTest_iff c).symm

/-! ## LP4 at the corner -/

/-- The probe values at one coordinate: the common value and the two code tags, or only the two
code tags where the rows differ. -/
def optsF (x y : AnsF) : List AnsF := if x = y then [x, .refuse, .diverge] else [.refuse, .diverge]

/-- The probe values at one discard coordinate. -/
def optsD (x y : AnsD) : List AnsD := if x = y then [x, .refuse, .diverge] else [.refuse, .diverge]

/-- Rows that have both `s` and `t` as completions. -/
def probes (s t : Interp) : List Interp :=
  (optsF s.iF t.iF).flatMap fun a => (optsD s.iD t.iD).flatMap fun b =>
    (optsF s.jF t.jF).flatMap fun c => (optsD s.jD t.jD).map fun d => ⟨a, b, c, d⟩

/-- Each probe row of `s` and `t` has both as completions. -/
theorem probes_sub : ∀ s ∈ normalRows, ∀ t ∈ normalRows, ∀ Φ ∈ probes s t,
    s ∈ completions Φ ∧ t ∈ completions Φ := by
  decide +kernel

/-- Two decoded lists with equal cuts on the probe rows of `s` and `t` meet the view equation. -/
theorem view_of_cuts : ∀ s ∈ normalRows, ∀ t ∈ normalRows, ∀ L ∈ schedVals, ∀ M ∈ schedVals,
    (probes s t).all (fun Φ => decide (cutExit L Φ = cutExit M Φ)) = true →
      sameView (sameAt s t) L M = true := by
  decide +kernel

/-- At the corner LP4 follows from LP2 and LP5. -/
theorem lp4_of_lp2_lp5 {c : Interp → Exit} (h2 : LP2 c = true) (h5 : LP5 c = true) :
    LP4 c = true := by
  simp only [LP4, views, List.all_eq_true]
  intro s hs t ht
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h2 s hs)
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h2 t ht)
  rw [hL, hM]
  refine view_of_cuts s hs t ht L (schedule_mem hL) M (schedule_mem hM) ?_
  rw [List.all_eq_true]
  intro Φ hΦ
  obtain ⟨hsΦ, htΦ⟩ := probes_sub s hs t ht Φ hΦ
  have e₁ := cut_of_lp5 h5 Φ hsΦ
  have e₂ := cut_of_lp5 h5 Φ htΦ
  rw [hL] at e₁
  rw [hM] at e₂
  simp only [cutCheck, decide_eq_true_eq] at e₁ e₂ ⊢
  rw [← e₁, ← e₂]

/-- At the corner LP1, LP2, LP3 and LP5 alone select the tree families. -/
theorem legalProbe_weak_iff (c : Interp → Exit) :
    (LP1 c && LP2 c && LP3 c && LP5 c) = true ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, h2⟩, _⟩, h5⟩ := h
    exact ⟨treeOf c, forget_treeOf_of_laws h2 (lp4_of_lp2_lp5 h2 h5) h5⟩
  · intro h
    obtain ⟨h1, h2, h3, _, h5⟩ := parts_of_legalProbe ((legalProbe_corner_iff c).mpr h)
    simp [h1, h2, h3, h5]

/-! ## Pins -/

/-- The public W family. -/
def badExit (Φ : Interp) : Exit := forget (bad Φ)

/-- The W family passes LP1 to LP4 and fails LP5: the unseen `j.D` changes the second request at
an abnormal row. -/
theorem bad_profile : (LP1 badExit && LP2 badExit && LP3 badExit && LP4 badExit) = true ∧
    LP5 badExit = false := by
  decide +kernel

/-- The W family fails the test. -/
theorem bad_not_legalProbe : LegalProbe badExit = false := by
  decide +kernel

/-- Every force answer is abnormal. -/
def ΦOff : Interp := ⟨.fault, .fault, .fault, .fault⟩

/-- The family of `exTree`, changed to refusal at `ΦOff` only. -/
def oneOff (Φ : Interp) : Exit := if Φ = ΦOff then .refuse else forget (eval exTree Φ)

/-- `oneOff` agrees with `exTree` at each all-normal row, marker and order row; it passes LP1 to
LP4 and fails LP5. So LP5 is not redundant. -/
theorem oneOff_profile : (LP1 oneOff && LP2 oneOff && LP3 oneOff && LP4 oneOff) = true ∧
    LP5 oneOff = false ∧ oneOff ΦOff ≠ forget (eval exTree ΦOff) := by
  decide +kernel

/-- The weakened statement without LP5 is false: LP1 to LP4 do not select the tree families. -/
theorem lp5_needed : ¬ ∀ c : Interp → Exit,
    (LP1 c && LP2 c && LP3 c && LP4 c) = true → ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  intro H
  have h := (legalProbe_corner_iff badExit).mpr (H badExit bad_profile.1)
  rw [bad_not_legalProbe] at h
  exact Bool.false_ne_true h

end Minerva.Affect.TrajectoryTwoPortCode

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.schedule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.schedule

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.cutExit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.cutExit

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.LegalProbe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.LegalProbe

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.treeOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.treeOf

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.legalProbe_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.legalProbe_sound

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.schedule_requested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.schedule_requested

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.forget_eval_eq_cutExit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.forget_eval_eq_cutExit

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.mem_tagVals' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.mem_tagVals

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.decode_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.decode_mem

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.schedule_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.schedule_mem

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.normalRows_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.normalRows_eq

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.tree_of_views' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.tree_of_views

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.views_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.views_congr

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.nrow_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.nrow_mem

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.lp2_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.lp2_some

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.parts_of_legalProbe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.parts_of_legalProbe

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.schedule_eq_requested_of_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.schedule_eq_requested_of_laws

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.cut_of_lp5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.cut_of_lp5

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.forget_treeOf_of_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.forget_treeOf_of_laws

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.legalProbe_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.legalProbe_complete

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.legalProbe_corner_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.legalProbe_corner_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.legalProbe_iff_relTest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.legalProbe_iff_relTest

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.probes_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.probes_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.view_of_cuts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.view_of_cuts

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.lp4_of_lp2_lp5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.lp4_of_lp2_lp5

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.legalProbe_weak_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.legalProbe_weak_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.bad_profile' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.bad_profile

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.bad_not_legalProbe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.bad_not_legalProbe

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.oneOff_profile' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.oneOff_profile

/-- info: 'Minerva.Affect.TrajectoryTwoPortCode.lp5_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCode.lp5_needed
