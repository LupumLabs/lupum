import Minerva.Affect.TrajectoryTwoPortRelation

/-!
# Completeness of the table test at the two-entry corner

This module proves the converse of `relTest_sound`: a family `Interp → Exit` that passes the
 test C1 to C6 is the public family `forget ∘ eval t` of one view tree (report lines
189-231). The family is arbitrary: its outputs range over all of `Exit`, so the proof is an
argument, not an enumeration of tables.

* `laws_of_relTest`: the Boolean test gives the six conditions as laws (`Laws`).
  `coreLaws_of_tests`: C1 to C4 alone give the core laws (`CoreLaws`, `Laws.core`).
* `slice_split_core` (the sequential core, report lines 199-217) needs only `CoreLaws`;
  `slice_split` is its instance for `Laws`. Fix an all-normal row `b` and a
  coordinate set `S`. On the slice of `b` at `S` a lawful family is constant, or strict at one
  coordinate `e` of `S`: an abnormal answer at `e` is the output. The proof is the pole
  argument (`c v = V`, `c r = R`), the cube restriction as a lattice map to `{V, R}` (one
  singleton refuses, and the meet excludes a second), and the recoloring `V ↔ Q` for faults.
  The facts about cubes that do not mention the family are finite checks (`cube_bounds`,
  `cube_swap`, `cube_lattice`, `cube_out`, `cube_strict`).
* `branch_shape` (report lines 219-231). After the first strict coordinate and one normal reply,
  the family returns that reply, or it is strict at one coordinate of the other identity (C5
  excludes the sibling) and returns both replies in route order (C6 and the mixed probe). A
  third strict coordinate violates C5.
* `relTest_complete`, `relTest_iff`: the test is exact for the 25 trees.

Non-claims. Empty captures and empty residual packets only, as in
`Minerva.Affect.TrajectoryTwoPort`. The proof uses the two identities and the four named
coordinates of this corner; it is not the general `n`-coordinate sequentiality theorem of the
report and gives no lifting to captures, bundles or controller actions. The test stays an
extensional predicate on families; it is not a judgment on `Cmd`.
-/

namespace Minerva.Affect.TrajectoryTwoPortRelationComplete

open Minerva.Affect.TrajectoryTwoPort
open Minerva.Affect.TrajectoryTwoPortRelation

/-! ## Coordinates as answers -/

/-- The operation of a coordinate. -/
def _root_.Minerva.Affect.TrajectoryTwoPortRelation.Coord.op : Coord → Op
  | .iF => .F
  | .iD => .D
  | .jF => .F
  | .jD => .D

/-- The answer of an interpretation at a coordinate. -/
def ansAt (a : Interp) (e : Coord) : Ans := a.get e.ident e.op

/-- A body answer with an abnormal tag. -/
def ansOfTag : Tag → Ans
  | .V => .diverge
  | .Q => .fault
  | .R => .refuse

/-! ## Sets of coordinates and cubes -/

/-- A set of coordinates. -/
structure Sub where
  iF : Bool
  iD : Bool
  jF : Bool
  jD : Bool
  deriving DecidableEq

/-- Membership of a coordinate. -/
def Sub.mem (S : Sub) : Coord → Bool
  | .iF => S.iF
  | .iD => S.iD
  | .jF => S.jF
  | .jD => S.jD

/-- The empty set. -/
def Sub.none : Sub := ⟨false, false, false, false⟩

/-- The four coordinates. -/
def Sub.all : Sub := ⟨true, true, true, true⟩

/-- One coordinate. -/
def Sub.single : Coord → Sub
  | .iF => ⟨true, false, false, false⟩
  | .iD => ⟨false, true, false, false⟩
  | .jF => ⟨false, false, true, false⟩
  | .jD => ⟨false, false, false, true⟩

/-- Union. -/
def Sub.union (S T : Sub) : Sub := ⟨S.iF || T.iF, S.iD || T.iD, S.jF || T.jF, S.jD || T.jD⟩

/-- Intersection. -/
def Sub.inter (S T : Sub) : Sub := ⟨S.iF && T.iF, S.iD && T.iD, S.jF && T.jF, S.jD && T.jD⟩

/-- Remove one coordinate. -/
def Sub.erase (S : Sub) (e : Coord) : Sub := S.inter
  ⟨e != .iF, e != .iD, e != .jF, e != .jD⟩

/-- The two Booleans. -/
def bools : List Bool := [false, true]

/-- The 16 coordinate sets. -/
def allSubs : List Sub :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c => bools.map fun d =>
    ⟨a, b, c, d⟩

theorem mem_allSubs (S : Sub) : S ∈ allSubs := by
  obtain ⟨a, b, c, d⟩ := S
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem mem_coords (e : Coord) : e ∈ coords := by
  cases e <;> decide

/-- The cube vector of `T` in the slice of `b` at `S`: refusal on `S ∩ T`, divergence on
`S \ T`, and `b` off `S`. -/
def cube (b : Interp) (S T : Sub) : Interp :=
  ⟨if S.iF then (if T.iF then .refuse else .diverge) else b.iF,
   if S.iD then (if T.iD then .refuse else .diverge) else b.iD,
   if S.jF then (if T.jF then .refuse else .diverge) else b.jF,
   if S.jD then (if T.jD then .refuse else .diverge) else b.jD⟩

/-- `a` is in the slice of `b` at `S`: it agrees with `b` off `S`. -/
def inSlice (b : Interp) (S : Sub) (a : Interp) : Bool :=
  (S.iF || decide (a.iF = b.iF)) && (S.iD || decide (a.iD = b.iD)) &&
    (S.jF || decide (a.jF = b.jF)) && (S.jD || decide (a.jD = b.jD))

/-! ## Finite facts about cubes (no family) -/

theorem cube_bounds : ∀ b ∈ normalRows, ∀ S ∈ allSubs, ∀ a ∈ allInterps,
    inSlice b S a = true →
      (cube b S Sub.none).le a = true ∧ a.le (cube b S Sub.all) = true := by
  decide +kernel

theorem cube_swap : ∀ b ∈ normalRows, ∀ S ∈ allSubs,
    (cube b S Sub.none).act .vr = cube b S Sub.all := by
  decide +kernel

theorem cube_lattice :
    ∀ b ∈ normalRows, ∀ S ∈ allSubs, ∀ T ∈ allSubs, ∀ U ∈ allSubs,
    (cube b S T).coh (cube b S U) = true ∧
      (cube b S T).join (cube b S U) = cube b S (T.union U) ∧
      (cube b S T).meet (cube b S U) = cube b S (T.inter U) := by
  decide +kernel

theorem cube_out : ∀ b ∈ normalRows, ∀ S ∈ allSubs, ∀ e ∈ coords, S.mem e = false →
    cube b S (Sub.single e) = cube b S Sub.none := by
  decide +kernel

theorem cube_strict : ∀ b ∈ normalRows, ∀ S ∈ allSubs, ∀ e ∈ coords, S.mem e = true →
    ∀ a ∈ allInterps, inSlice b S a = true →
      (ansAt a e = .diverge → a.le (cube b S (Sub.all.erase e)) = true) ∧
      (ansAt a e = .refuse → (cube b S (Sub.single e)).le a = true) ∧
      (ansAt a e = .fault →
        inSlice b S (a.act .vq) = true ∧ ansAt (a.act .vq) e = .diverge) := by
  decide +kernel

/-! ## The conditions as laws -/

theorem AnsF.mem_ups {x y : AnsF} (h : x.le y = true) : y ∈ x.ups := by
  rcases x with (_ | _) | _ | _ | _ <;> rcases y with (_ | _) | _ | _ | _ <;>
    simp_all [AnsF.le, AnsF.ups, ansFs]

theorem AnsD.mem_ups {x y : AnsD} (h : x.le y = true) : y ∈ x.ups := by
  rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ <;>
    simp_all [AnsD.le, AnsD.ups, ansDs]

theorem AnsF.mem_cls {x y : AnsF} (h : x.coh y = true) : y ∈ x.cls := by
  rcases x with (_ | _) | _ | _ | _ <;> rcases y with (_ | _) | _ | _ | _ <;>
    simp_all [AnsF.coh, AnsF.cls, AnsF.pole]

theorem AnsD.mem_cls {x y : AnsD} (h : x.coh y = true) : y ∈ x.cls := by
  rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ <;>
    simp_all [AnsD.coh, AnsD.cls, AnsD.pole]

theorem mem_ups {a b : Interp} (h : a.le b = true) : b ∈ a.ups := by
  obtain ⟨x1, x2, x3, x4⟩ := b
  simp only [Interp.le, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp only [Interp.ups, List.mem_flatMap, List.mem_map]
  exact ⟨_, AnsF.mem_ups h1, _, AnsD.mem_ups h2, _, AnsF.mem_ups h3, _, AnsD.mem_ups h4, rfl⟩

theorem mem_cls {a b : Interp} (h : a.coh b = true) : b ∈ a.cls := by
  obtain ⟨x1, x2, x3, x4⟩ := b
  simp only [Interp.coh, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp only [Interp.cls, List.mem_flatMap, List.mem_map]
  exact ⟨_, AnsF.mem_cls h1, _, AnsD.mem_cls h2, _, AnsF.mem_cls h3, _, AnsD.mem_cls h4, rfl⟩

theorem mem_perms (π : Perm3) : π ∈ perms := by
  cases π <;> decide

/-- The core laws C1 to C4: the part of the test that the slice lemma uses. -/
structure CoreLaws (c : Interp → Exit) : Prop where
  mono : ∀ a b, a.le b = true → (c a).le (c b) = true
  coh : ∀ a b, a.coh b = true → (c a).coh (c b) = true
  meet : ∀ a b, a.coh b = true → c (a.meet b) = (c a).meet (c b)
  join : ∀ a b, a.coh b = true → c (a.join b) = (c a).join (c b)
  perm : ∀ π a, c (a.act π) = (c a).act π
  total : ∀ a ∈ normalRows, (c a).isNormal = true

/-- The Boolean conditions C1 to C4 give the core laws. -/
theorem coreLaws_of_tests {c : Interp → Exit} (h1 : C1 c = true) (h2 : C2 c = true)
    (h3 : C3 c = true) (h4 : C4 c = true) : CoreLaws c := by
  simp only [C1, C2, C3, C4] at h1 h2 h3 h4
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3 h4
  exact ⟨fun a b hab => h1 a (mem_allInterps a) b (mem_ups hab),
    fun a b hab => (h2 a (mem_allInterps a) b (mem_cls hab)).1.1,
    fun a b hab => (h2 a (mem_allInterps a) b (mem_cls hab)).1.2,
    fun a b hab => (h2 a (mem_allInterps a) b (mem_cls hab)).2,
    fun π a => h3 π (mem_perms π) a (mem_allInterps a), h4⟩

/-- The six conditions, read as laws on the family. -/
structure Laws (c : Interp → Exit) : Prop where
  mono : ∀ a b, a.le b = true → (c a).le (c b) = true
  coh : ∀ a b, a.coh b = true → (c a).coh (c b) = true
  meet : ∀ a b, a.coh b = true → c (a.meet b) = (c a).meet (c b)
  join : ∀ a b, a.coh b = true → c (a.join b) = (c a).join (c b)
  perm : ∀ π a, c (a.act π) = (c a).act π
  total : ∀ a ∈ normalRows, (c a).isNormal = true
  affine : ∀ a ∈ normalRows,
    (!(dep c a .iF && dep c a .iD) && !(dep c a .jF && dep c a .jD)) = true
  relay : ∀ a ∈ normalRows, relay c a = true

theorem laws_of_relTest {c : Interp → Exit} (h : RelTest c = true) : Laws c := by
  simp only [RelTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  simp only [C1, C2, C3, C4, C5, C6] at h1 h2 h3 h4 h5 h6
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3 h4 h5 h6
  refine ⟨fun a b hab => h1 a (mem_allInterps a) b (mem_ups hab),
    fun a b hab => (h2 a (mem_allInterps a) b (mem_cls hab)).1.1,
    fun a b hab => (h2 a (mem_allInterps a) b (mem_cls hab)).1.2,
    fun a b hab => (h2 a (mem_allInterps a) b (mem_cls hab)).2,
    fun π a => h3 π (mem_perms π) a (mem_allInterps a), h4, ?_, h6⟩
  intro a ha
  simpa using h5 a ha

/-- The six laws contain the core laws. -/
theorem Laws.core {c : Interp → Exit} (L : Laws c) : CoreLaws c :=
  ⟨L.mono, L.coh, L.meet, L.join, L.perm, L.total⟩

/-! ## Exit facts -/

theorem Exit.eq_diverge {x : Exit} (h : x.le .diverge = true) : x = .diverge := by
  rcases x with _ | _ | _ | _ <;> simp_all [Exit.le]

theorem Exit.eq_refuse {x : Exit} (h : Exit.refuse.le x = true) : x = .refuse := by
  rcases x with _ | _ | _ | _ <;> simp_all [Exit.le]

theorem Exit.eq_mid {x y : Exit} (hx : x ≠ .diverge) (hx' : x ≠ .refuse) (h1 : x.le y = true)
    (h2 : y.le x = true) : y = x := by
  rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ <;> simp_all [Exit.le]

theorem Exit.pole_of_coh {x : Exit} (h : Exit.diverge.coh x = true) :
    x = .diverge ∨ x = .refuse := by
  rcases x with _ | _ | _ | _ <;> simp_all [Exit.coh, Exit.pole]

theorem Exit.join_refuse {x y : Exit} (hx : x = .diverge ∨ x = .refuse)
    (hy : y = .diverge ∨ y = .refuse) (h : x.join y = .refuse) : x = .refuse ∨ y = .refuse := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [Exit.join]

theorem Exit.eq_fault {x : Exit} (h : x.act .vq = .diverge) : x = .fault := by
  rcases x with _ | _ | _ | _ <;> simp_all [Exit.act, Perm3.app, Exit.ofTag]

/-! ## The slice lemma: constant or strict at one coordinate -/

/-- `c` is strict at `e` on the slice of `b` at `S`: an abnormal answer at `e` is the output. -/
def Strict (c : Interp → Exit) (b : Interp) (S : Sub) (e : Coord) : Prop :=
  ∀ a, inSlice b S a = true → ∀ t, ansAt a e = ansOfTag t → c a = Exit.ofTag t

theorem cube_in (b : Interp) (S T : Sub) : inSlice b S (cube b S T) = true := by
  obtain ⟨s1, s2, s3, s4⟩ := S
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> simp [inSlice, cube]

theorem inSlice_self (b : Interp) (S : Sub) : inSlice b S b = true := by
  simp [inSlice]

theorem sub_all_split : Sub.all =
    (((Sub.single .iF).union (Sub.single .iD)).union (Sub.single .jF)).union (Sub.single .jD) := by
  decide

theorem sub_split (T : Sub) : T =
    (((T.inter (Sub.single .iF)).union (T.inter (Sub.single .iD))).union
      (T.inter (Sub.single .jF))).union (T.inter (Sub.single .jD)) := by
  obtain ⟨a, b, c, d⟩ := T
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sub_inter_single (T : Sub) (e : Coord) :
    T.inter (Sub.single e) = if T.mem e then Sub.single e else Sub.none := by
  obtain ⟨a, b, c, d⟩ := T
  cases e <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem single_inter {e e' : Coord} (h : e ≠ e') :
    (Sub.single e).inter (Sub.single e') = Sub.none := by
  cases e <;> cases e' <;> first | exact absurd rfl h | decide

theorem erase_mem {e e' : Coord} (h : (Sub.all.erase e).mem e' = true) : e' ≠ e := by
  cases e <;> cases e' <;> simp_all [Sub.erase, Sub.inter, Sub.all, Sub.mem]

/-- The slice lemma over the core laws C1 to C4. On the slice of an
all-normal `b` at `S`, the family is constant, or strict at one coordinate of `S`. -/
theorem slice_split_core {c : Interp → Exit} (L : CoreLaws c) (b : Interp)
    (hb : b ∈ normalRows) (S : Sub) :
    (∀ a, inSlice b S a = true → c a = c b) ∨ ∃ e, S.mem e = true ∧ Strict c b S e := by
  have hS := mem_allSubs S
  have hbd : ∀ a, inSlice b S a = true →
      (c (cube b S Sub.none)).le (c a) = true ∧ (c a).le (c (cube b S Sub.all)) = true :=
    fun a ha => have h := cube_bounds b hb S hS a (mem_allInterps a) ha
      ⟨L.mono _ _ h.1, L.mono _ _ h.2⟩
  have hvr : c (cube b S Sub.all) = (c (cube b S Sub.none)).act .vr := by
    rw [← cube_swap b hb S hS]; exact L.perm _ _
  have hlat := cube_lattice b hb S hS
  have hvle := (hbd _ (cube_in b S Sub.all)).1
  have hpole : c (cube b S Sub.none) = .diverge →
      ∀ T, c (cube b S T) = .diverge ∨ c (cube b S T) = .refuse := by
    intro hv T
    have h := L.coh _ _ (hlat Sub.none (mem_allSubs _) T (mem_allSubs _)).1
    rw [hv] at h
    exact Exit.pole_of_coh h
  have hj : ∀ T U, c (cube b S (T.union U)) = (c (cube b S T)).join (c (cube b S U)) := by
    intro T U
    obtain ⟨h1, h2, -⟩ := hlat T (mem_allSubs _) U (mem_allSubs _)
    rw [← h2]
    exact L.join _ _ h1
  have hm : ∀ T U, c (cube b S (T.inter U)) = (c (cube b S T)).meet (c (cube b S U)) := by
    intro T U
    obtain ⟨h1, -, h3⟩ := hlat T (mem_allSubs _) U (mem_allSubs _)
    rw [← h3]
    exact L.meet _ _ h1
  rcases hv : c (cube b S Sub.none) with z | _ | _ | _
  · left
    have hr : c (cube b S Sub.all) = .normal z := by rw [hvr, hv]; rfl
    have key : ∀ a, inSlice b S a = true → c a = .normal z := by
      intro a ha
      obtain ⟨h1, h2⟩ := hbd a ha
      rw [hv] at h1
      rw [hr] at h2
      exact Exit.eq_mid (by simp) (by simp) h1 h2
    intro a ha
    rw [key a ha, key b (inSlice_self b S)]
  · exfalso
    rw [hvr, hv] at hvle
    exact absurd hvle (by decide)
  · exfalso
    have hr : c (cube b S Sub.all) = .fault := by rw [hvr, hv]; rfl
    obtain ⟨h1, h2⟩ := hbd b (inSlice_self b S)
    rw [hv] at h1
    rw [hr] at h2
    have h := Exit.eq_mid (by simp) (by simp) h1 h2
    have ht := L.total b hb
    rw [h] at ht
    simp [Exit.isNormal] at ht
  · right
    have hr : c (cube b S Sub.all) = .refuse := by rw [hvr, hv]; rfl
    have hp := hpole hv
    have hex : ∃ e, c (cube b S (Sub.single e)) = .refuse := by
      rw [sub_all_split, hj, hj, hj] at hr
      rcases Exit.join_refuse (by rw [← hj, ← hj]; exact hp _) (hp _) hr with h | h
      · rcases Exit.join_refuse (by rw [← hj]; exact hp _) (hp _) h with h | h
        · rcases Exit.join_refuse (hp _) (hp _) h with h | h
          · exact ⟨_, h⟩
          · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    obtain ⟨e, he⟩ := hex
    have hSe : S.mem e = true := by
      cases hm' : S.mem e
      · rw [cube_out b hb S hS e (mem_coords e) hm', hv] at he
        cases he
      · rfl
    have hoth : ∀ e', e' ≠ e → c (cube b S (Sub.single e')) = .diverge := by
      intro e' hne
      have h := hm (Sub.single e) (Sub.single e')
      rw [single_inter (Ne.symm hne), hv, he] at h
      rcases hp (Sub.single e') with h' | h'
      · exact h'
      · rw [h'] at h
        simp [Exit.meet] at h
    have hco : c (cube b S (Sub.all.erase e)) = .diverge := by
      have hpart : ∀ e', c (cube b S ((Sub.all.erase e).inter (Sub.single e'))) = .diverge := by
        intro e'
        rw [sub_inter_single]
        split
        · next h => exact hoth e' (erase_mem h)
        · exact hv
      rw [sub_split (Sub.all.erase e), hj, hj, hj, hpart, hpart, hpart, hpart]
      rfl
    refine ⟨e, hSe, ?_⟩
    have hV : ∀ a, inSlice b S a = true → ansAt a e = .diverge → c a = .diverge := by
      intro a ha hae
      apply Exit.eq_diverge
      rw [← hco]
      exact L.mono _ _ ((cube_strict b hb S hS e (mem_coords e) hSe a (mem_allInterps a) ha).1 hae)
    intro a ha t ht
    have hst := cube_strict b hb S hS e (mem_coords e) hSe a (mem_allInterps a) ha
    cases t
    · exact hV a ha ht
    · obtain ⟨h1, h2⟩ := hst.2.2 ht
      have h := hV _ h1 h2
      rw [L.perm] at h
      exact Exit.eq_fault h
    · apply Exit.eq_refuse
      rw [← he]
      exact L.mono _ _ (hst.2.1 ht)

/-- The slice lemma. On the slice of an all-normal `b` at `S`, a lawful
family is constant, or strict at one coordinate of `S`. -/
theorem slice_split {c : Interp → Exit} (L : Laws c) (b : Interp) (hb : b ∈ normalRows)
    (S : Sub) :
    (∀ a, inSlice b S a = true → c a = c b) ∨ ∃ e, S.mem e = true ∧ Strict c b S e :=
  slice_split_core L.core b hb S

/-! ## Rows, substitutions and slices -/

/-- Replace each abnormal coordinate by a normal answer (`true` or unit). -/
def normalize (a : Interp) : Interp :=
  ⟨match a.iF with | .normal x => .normal x | _ => .normal true,
   .normal,
   match a.jF with | .normal x => .normal x | _ => .normal true,
   .normal⟩

/-- All force replies `false`. -/
def allFalse : Interp := ⟨.normal false, .normal, .normal false, .normal⟩

theorem rows_facts : allTrue ∈ normalRows ∧ allFalse ∈ normalRows ∧
    (∀ e ∈ coords, e.op = .F → ansAt allTrue e = .normal (.bool true) ∧
      ansAt allFalse e = .normal (.bool false)) ∧
    (∀ e ∈ coords, e.op = .D → ansAt allTrue e = .normal .unit) := by
  decide +kernel

theorem normalize_facts : ∀ a ∈ allInterps, normalize a ∈ normalRows ∧
    ∀ e ∈ coords, ∀ y ∈ reps, ansAt a e = .normal y →
      ansAt (normalize a) e = .normal y ∧ a.rep e = y := by
  decide +kernel

theorem rep_of {b : Interp} {e : Coord} {y : Rep} (h : ansAt b e = .normal y) : b.rep e = y :=
  ((normalize_facts b (mem_allInterps b)).2 e (mem_coords e) y (mem_reps y) h).2

theorem slice_one : ∀ b ∈ normalRows, ∀ e ∈ coords, ∀ a ∈ allInterps,
    inSlice b (Sub.all.erase e) a = decide (ansAt a e = ansAt b e) := by
  decide +kernel

theorem slice_two : ∀ b ∈ normalRows, ∀ e ∈ coords, ∀ f ∈ coords, ∀ a ∈ allInterps,
    inSlice b ((Sub.all.erase e).erase f) a =
      (decide (ansAt a e = ansAt b e) && decide (ansAt a f = ansAt b f)) := by
  decide +kernel

theorem inSlice_all (b a : Interp) : inSlice b Sub.all a = true := by
  simp [inSlice, Sub.all]

theorem at_put_self (a : Interp) (e : Coord) (t : Tag) : ansAt (a.put e t) e = ansOfTag t := by
  cases e <;> cases t <;> rfl

theorem at_put_ne (a : Interp) {e e' : Coord} (t : Tag) (h : e' ≠ e) :
    ansAt (a.put e t) e' = ansAt a e' := by
  cases e <;> cases e' <;> first | exact absurd rfl h | rfl

theorem at_op_F {a : Interp} {e : Coord} {y : Rep} (hop : e.op = .F)
    (h : ansAt a e = .normal y) :
    ∃ x, y = .bool x := by
  obtain ⟨x1, x2, x3, x4⟩ := a
  cases e <;> simp only [Coord.op, reduceCtorEq] at hop
  · cases x1 <;> simp only [ansAt, Interp.get, AnsF.toAns, Coord.ident, Coord.op, Ans.normal.injEq,
      reduceCtorEq] at h
    exact ⟨_, h.symm⟩
  · cases x3 <;> simp only [ansAt, Interp.get, AnsF.toAns, Coord.ident, Coord.op, Ans.normal.injEq,
      reduceCtorEq] at h
    exact ⟨_, h.symm⟩

theorem at_op_D {a : Interp} {e : Coord} {y : Rep} (hop : e.op = .D)
    (h : ansAt a e = .normal y) :
    y = .unit := by
  obtain ⟨x1, x2, x3, x4⟩ := a
  cases e <;> simp only [Coord.op, reduceCtorEq] at hop
  · cases x2 <;> simp only [ansAt, Interp.get, AnsD.toAns, Coord.ident, Coord.op, Ans.normal.injEq,
      reduceCtorEq] at h
    exact h.symm
  · cases x4 <;> simp only [ansAt, Interp.get, AnsD.toAns, Coord.ident, Coord.op, Ans.normal.injEq,
      reduceCtorEq] at h
    exact h.symm

theorem ident_two {x y : Ident} (z : Ident) (h : x ≠ y) : z = x ∨ z = y := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem ident_other {x y : Ident} (h : y ≠ x) : y = x.other := by
  cases x <;> cases y <;> simp_all [Ident.other]

theorem Exit.ne_refuse {x : Exit} (h : x.isNormal = true) : x ≠ .refuse := by
  rintro rfl
  cases h

/-! ## Dependency sets -/

section Deps

variable {c : Interp → Exit} {a : Interp}

theorem deps_nil (h : ∀ e, dep c a e = false) : deps c a = [] := by
  simp [deps, coords, h]

theorem deps_one {e : Coord} (h : ∀ e', dep c a e' = decide (e' = e)) : deps c a = [e] := by
  have hf : dep c a = fun e' => decide (e' = e) := funext h
  rw [deps, hf]
  cases e <;> decide

theorem deps_two {e f : Coord} (hne : e ≠ f)
    (h : ∀ e', dep c a e' = (decide (e' = e) || decide (e' = f))) :
    deps c a = [e, f] ∨ deps c a = [f, e] := by
  have hf : dep c a = fun e' => decide (e' = e) || decide (e' = f) := funext h
  rw [deps, hf]
  cases e <;> cases f <;> first | exact absurd rfl hne | decide

theorem affine_pair {e f : Coord} (hne : e ≠ f) (hid : e.ident = f.ident)
    (he : dep c a e = true) (hf : dep c a f = true) :
    (!(dep c a .iF && dep c a .iD) && !(dep c a .jF && dep c a .jD)) = false := by
  cases e <;> cases f <;> simp_all [Coord.ident]

end Deps

/-! ## The shape of a tree output -/

/-- The output after the first normal reply `y`, with follow-up `k` at the other identity. -/
def brOut (x : Ident) (y : Rep) (k : Option Op) (a : Interp) : Exit :=
  match k with
  | none => .normal [y]
  | some o => match a.get x.other o with
    | .normal z => .normal [y, z]
    | .refuse => .refuse
    | .fault => .fault
    | .diverge => .diverge

/-- The follow-up after the replies `true`, `false` and unit. -/
def kOf (kt kf ku : Option Op) : Rep → Option Op
  | .bool true => kt
  | .bool false => kf
  | .unit => ku

/-- The output of a tree that first enters `x.o`. -/
def shapeOut (x : Ident) (o : Op) (kt kf ku : Option Op) (a : Interp) : Exit :=
  match a.get x o with
  | .normal y => brOut x y (kOf kt kf ku y) a
  | .refuse => .refuse
  | .fault => .fault
  | .diverge => .diverge

/-- The tree that first enters `x.o`. -/
def mkTree (x : Ident) (kt kf ku : Option Op) : Op → Tree
  | .F => .enterF x kt kf
  | .D => .enterD x ku

/-- The two identities. -/
def idents : List Ident := [.i, .j]

/-- The two operations. -/
def ops : List Op := [.F, .D]

/-- The three follow-ups. -/
def conts : List (Option Op) := [none, some .F, some .D]

theorem eval_shape_all :
    ∀ x ∈ idents, ∀ o ∈ ops, ∀ kt ∈ conts, ∀ kf ∈ conts, ∀ ku ∈ conts,
    ∀ a ∈ allInterps, forget (eval (mkTree x kt kf ku o) a) = shapeOut x o kt kf ku a := by
  decide +kernel

theorem eval_shape (x : Ident) (o : Op) (kt kf ku : Option Op) (a : Interp) :
    forget (eval (mkTree x kt kf ku o) a) = shapeOut x o kt kf ku a := by
  have hx : x ∈ idents := by cases x <;> decide
  have ho : o ∈ ops := by cases o <;> decide
  have hk : ∀ k : Option Op, k ∈ conts := by intro k; rcases k with _ | _ | _ <;> decide
  exact eval_shape_all x hx o ho kt (hk _) kf (hk _) ku (hk _) a (mem_allInterps a)

/-! ## Ownership and relay -/

section Route

variable {c : Interp → Exit} (L : Laws c)

include L

/-- After the first strict coordinate `e` and its normal reply `y` (read at the all-normal row
`b₁`), the family returns `[y]`, or it is strict at one coordinate of the other identity and
returns both replies in route order. -/
theorem branch_shape {e : Coord} (he : Strict c allTrue Sub.all e) {b₁ : Interp}
    (hb₁ : b₁ ∈ normalRows) {y : Rep} (hy : ansAt b₁ e = .normal y) :
    ∃ k : Option Op, ∀ a, ansAt a e = .normal y → c a = brOut e.ident y k a := by
  have hslice : ∀ a, ansAt a e = .normal y → inSlice b₁ (Sub.all.erase e) a = true := by
    intro a ha
    rw [slice_one b₁ hb₁ e (mem_coords e) a (mem_allInterps a), ha, hy]
    simp
  have hdepe : ∀ b : Interp, dep c b e = true := by
    intro b
    simpa [dep, Exit.ofTag] using he (b.put e .R) (inSlice_all _ _) .R (at_put_self b e .R)
  rcases slice_split L b₁ hb₁ (Sub.all.erase e) with hc | ⟨f, hf, hfs⟩
  · refine ⟨none, fun a ha => ?_⟩
    rw [hc a (hslice a ha)]
    have hd : deps c b₁ = [e] := by
      apply deps_one
      intro e'
      by_cases h : e' = e
      · subst h
        simp [hdepe]
      · have h1 : c (b₁.put e' .R) = c b₁ :=
          hc _ (hslice _ (by rw [at_put_ne b₁ .R (Ne.symm h)]; exact hy))
        simp [dep, h1, Exit.ne_refuse (L.total b₁ hb₁), h]
    have hr := L.relay b₁ hb₁
    simp only [relay, hd, decide_eq_true_eq] at hr
    rw [hr, rep_of hy]
    rfl
  · have hfe : f ≠ e := erase_mem hf
    have hdepf : ∀ b : Interp, ansAt b e = .normal y → dep c b f = true := by
      intro b hb
      have h1 := hfs (b.put f .R) (hslice _ (by rw [at_put_ne b .R (Ne.symm hfe)]; exact hb)) .R
        (at_put_self b f .R)
      simpa [dep, Exit.ofTag] using h1
    have hid : f.ident ≠ e.ident := by
      intro hid
      have h := L.affine b₁ hb₁
      rw [affine_pair (Ne.symm hfe) hid.symm (hdepe b₁) (hdepf b₁ hy)] at h
      cases h
    have hfo : f.ident = e.ident.other := ident_other hid
    refine ⟨some f.op, fun a ha => ?_⟩
    have hget : a.get e.ident.other f.op = ansAt a f := by rw [ansAt, hfo]
    rcases hz : ansAt a f with z | _ | _ | _
    · -- both replies normal: the second slice is constant
      have ha' := normalize_facts a (mem_allInterps a)
      have hb₂ := ha'.1
      have hze := ha'.2 e (mem_coords e) y (mem_reps y) ha
      have hzf := ha'.2 f (mem_coords f) z (mem_reps z) hz
      set b₂ := normalize a
      have hslice2 : ∀ a', ansAt a' e = .normal y → ansAt a' f = .normal z →
          inSlice b₂ ((Sub.all.erase e).erase f) a' = true := by
        intro a' h1 h2
        rw [slice_two b₂ hb₂ e (mem_coords e) f (mem_coords f) a' (mem_allInterps a'), h1, h2,
          hze.1, hzf.1]
        simp
      rcases slice_split L b₂ hb₂ ((Sub.all.erase e).erase f) with hc2 | ⟨g, hg, hgs⟩
      · rw [hc2 a (hslice2 a ha hz)]
        have hdep2 : ∀ e', dep c b₂ e' = (decide (e' = e) || decide (e' = f)) := by
          intro e'
          by_cases h1 : e' = e
          · subst h1
            simp [hdepe]
          · by_cases h2 : e' = f
            · subst h2
              simp [hdepf b₂ hze.1]
            · have h3 : c (b₂.put e' .R) = c b₂ := hc2 _ (hslice2 _
                (by rw [at_put_ne b₂ .R (Ne.symm h1)]; exact hze.1)
                (by rw [at_put_ne b₂ .R (Ne.symm h2)]; exact hzf.1))
              simp [dep, h3, Exit.ne_refuse (L.total b₂ hb₂), h1, h2]
        have hr := L.relay b₂ hb₂
        have hout : c b₂ = .normal [y, z] := by
          rcases deps_two (Ne.symm hfe) hdep2 with hd | hd
          · have hp : c ((b₂.put e .R).put f .V) = .refuse := he _ (inSlice_all _ _) .R
              (by rw [at_put_ne _ .V (Ne.symm hfe), at_put_self])
            simp only [relay, hd, hp, decide_eq_true_eq] at hr
            rw [hr, rep_of hze.1, rep_of hzf.1]
          · have hp : c ((b₂.put f .R).put e .V) = .diverge := he _ (inSlice_all _ _) .V
              (at_put_self _ e .V)
            simp only [relay, hd, hp, decide_eq_true_eq] at hr
            rw [hr, rep_of hze.1, rep_of hzf.1]
        rw [hout]
        simp only [brOut, hget, hz]
      · exfalso
        have hge : g ≠ e := fun h => by
          subst h
          simp [Sub.erase, Sub.inter, Sub.mem, Sub.all] at hg
          cases g <;> simp_all
        have hgf : g ≠ f := fun h => by
          subst h
          cases g <;> simp_all [Sub.erase, Sub.inter, Sub.mem, Sub.all]
        have hdepg : dep c b₂ g = true := by
          have h1 := hgs (b₂.put g .R) (hslice2 _
            (by rw [at_put_ne b₂ .R (Ne.symm hge)]; exact hze.1)
            (by rw [at_put_ne b₂ .R (Ne.symm hgf)]; exact hzf.1)) .R (at_put_self b₂ g .R)
          simpa [dep, Exit.ofTag] using h1
        have h := L.affine b₂ hb₂
        rcases ident_two g.ident (Ne.symm hid) with hgi | hgi
        · rw [affine_pair (Ne.symm hge) hgi.symm (hdepe b₂) hdepg] at h
          cases h
        · rw [affine_pair (Ne.symm hgf) hgi.symm (hdepf b₂ hze.1) hdepg] at h
          cases h
    all_goals
      first
      | (rw [hfs a (hslice a ha) .R hz]; simp only [brOut, hget, hz]; rfl)
      | (rw [hfs a (hslice a ha) .Q hz]; simp only [brOut, hget, hz]; rfl)
      | (rw [hfs a (hslice a ha) .V hz]; simp only [brOut, hget, hz]; rfl)

end Route

/-! ## Completeness -/

/-- D1, completeness at the corner (report lines 189-231): a family `Interp → Exit` that
passes C1 to C6 is the public family of one view tree. The proof reads the tree from the
family: the slice lemma gives the first strict coordinate, the branch lemma gives each
follow-up, and C5 and C6 fix the identities, the order and the returned replies. -/
theorem relTest_complete (c : Interp → Exit) (h : RelTest c = true) :
    ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  have L := laws_of_relTest h
  obtain ⟨hT, hF, hFrows, hDrows⟩ := rows_facts
  rcases slice_split L allTrue hT Sub.all with hc | ⟨e, -, he⟩
  · refine ⟨.ret, fun Φ => ?_⟩
    have hk : ∀ a, c a = c allTrue := fun a => hc a (inSlice_all _ _)
    have hd : deps c allTrue = [] := deps_nil fun e => by
      simp [dep, hk, Exit.ne_refuse (L.total allTrue hT)]
    have hr := L.relay allTrue hT
    simp only [relay, hd, decide_eq_true_eq] at hr
    rw [hk Φ, hr]
    rfl
  · have hab : ∀ a t, ansAt a e = ansOfTag t → c a = Exit.ofTag t :=
      fun a t => he a (inSlice_all _ _) t
    cases hop : e.op
    · obtain ⟨hTe, hFe⟩ := hFrows e (mem_coords e) hop
      obtain ⟨kt, hkt⟩ := branch_shape L he hT hTe
      obtain ⟨kf, hkf⟩ := branch_shape L he hF hFe
      refine ⟨mkTree e.ident kt kf none .F, fun Φ => ?_⟩
      have hget : Φ.get e.ident .F = ansAt Φ e := by rw [ansAt, hop]
      rw [eval_shape, shapeOut, hget]
      rcases hz : ansAt Φ e with y | _ | _ | _
      · obtain ⟨x, rfl⟩ := at_op_F hop hz
        cases x
        · rw [hkf Φ hz]
          rfl
        · rw [hkt Φ hz]
          rfl
      · exact hab Φ .R hz
      · exact hab Φ .Q hz
      · exact hab Φ .V hz
    · have hTe := hDrows e (mem_coords e) hop
      obtain ⟨ku, hku⟩ := branch_shape L he hT hTe
      refine ⟨mkTree e.ident none none ku .D, fun Φ => ?_⟩
      have hget : Φ.get e.ident .D = ansAt Φ e := by rw [ansAt, hop]
      rw [eval_shape, shapeOut, hget]
      rcases hz : ansAt Φ e with y | _ | _ | _
      · obtain rfl := at_op_D hop hz
        rw [hku Φ hz]
        rfl
      · exact hab Φ .R hz
      · exact hab Φ .Q hz
      · exact hab Φ .V hz

/-- D1 at the corner: a family passes C1 to C6 if and only if it is the public family of
a view tree. -/
theorem relTest_iff (c : Interp → Exit) :
    RelTest c = true ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  constructor
  · exact relTest_complete c
  · rintro ⟨t, ht⟩
    have hc : c = fun Φ => forget (eval t Φ) := funext ht
    rw [hc]
    exact relTest_sound_tree t

end Minerva.Affect.TrajectoryTwoPortRelationComplete

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelation.Coord.op' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelation.Coord.op

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.ansAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.ansAt

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.ansOfTag' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.ansOfTag

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.mem' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.mem

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.none' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.none

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.all' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.all

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.single' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.single

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.union' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.union

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.inter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.inter

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Sub.erase

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.bools' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.bools

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.allSubs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.allSubs

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.mem_allSubs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.mem_allSubs

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.mem_coords' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.mem_coords

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.cube' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.cube

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.inSlice' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.inSlice

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_bounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_bounds

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_swap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_swap

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_lattice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_lattice

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_out' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_out

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_strict' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_strict

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.AnsF.mem_ups' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.AnsF.mem_ups

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.AnsD.mem_ups' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.AnsD.mem_ups

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.AnsF.mem_cls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.AnsF.mem_cls

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.AnsD.mem_cls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.AnsD.mem_cls

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.mem_ups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.mem_ups

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.mem_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.mem_cls

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.mem_perms' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.mem_perms

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.CoreLaws' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.CoreLaws

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.coreLaws_of_tests' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.coreLaws_of_tests

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Laws' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Laws

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.laws_of_relTest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.laws_of_relTest

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Laws.core' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Laws.core

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.eq_diverge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.eq_diverge

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.eq_refuse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.eq_refuse

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.eq_mid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.eq_mid

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.pole_of_coh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.pole_of_coh

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.join_refuse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.join_refuse

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.eq_fault' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.eq_fault

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Strict' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Strict

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_in' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.cube_in

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.inSlice_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.inSlice_self

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.sub_all_split' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.sub_all_split

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.sub_split' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.sub_split

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.sub_inter_single' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.sub_inter_single

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.single_inter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.single_inter

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.erase_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.erase_mem

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.slice_split_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.slice_split_core

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.slice_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.slice_split

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.normalize' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.normalize

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.allFalse' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.allFalse

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.rows_facts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.rows_facts

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.normalize_facts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.normalize_facts

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.rep_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.rep_of

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.slice_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.slice_one

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.slice_two' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.slice_two

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.inSlice_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.inSlice_all

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.at_put_self' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.at_put_self

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.at_put_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.at_put_ne

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.at_op_F' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.at_op_F

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.at_op_D' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.at_op_D

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.ident_two' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.ident_two

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.ident_other' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.ident_other

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.ne_refuse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.Exit.ne_refuse

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.deps_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.deps_nil

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.deps_one' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.deps_one

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.deps_two' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.deps_two

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.affine_pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.affine_pair

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.brOut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.brOut

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.kOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.kOf

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.shapeOut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.shapeOut

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.mkTree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.mkTree

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.idents' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.idents

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.ops' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.ops

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.conts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.conts

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.eval_shape_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.eval_shape_all

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.eval_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.eval_shape

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.branch_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.branch_shape

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.relTest_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.relTest_complete

/-- info: 'Minerva.Affect.TrajectoryTwoPortRelationComplete.relTest_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortRelationComplete.relTest_iff
