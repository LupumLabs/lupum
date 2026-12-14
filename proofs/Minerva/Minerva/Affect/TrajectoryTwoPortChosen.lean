import Minerva.Affect.TrajectoryTwoPortRelationComplete

/-!
# Chosen bits at the two-entry corner

This module proves Theorem 2 (report lines 734-746) at the two-value instance: a family
`Interp → Exit` whose normal outputs are the two atoms `bitOut false` and `bitOut true` is the
family of one view tree that returns a chosen bit if and only if it passes C1 to C5. C6 is
dropped and is not replaced. The conditions are the landed `C1` to `C5` of
`Minerva.Affect.TrajectoryTwoPortRelation`, applied to the same `Exit` codomain; the two bits
are the normal lists `[bool false]` and `[bool true]` (report line 738).

* `Cont`, `BitTree`, `run`: a tree enters at most two coordinates, at most one per identity,
  and returns a bit at each normal leaf. `allBitTrees` lists the 146 trees (report line 750).
* `run_factor`: each `run t` is the landed tree family `forget ∘ eval (skel t)` with the reply
  list replaced by the bit `pick t` of the observed replies.
* `core_choose`: a bit choice after a family keeps C1 to C5. `run_core` (soundness): each bit
  tree family passes C1 to C5, by `core_choose` and the landed `relTest_sound_tree`.
* `branch_bit`, `leaf_const`, `chosen_complete` (completeness): the proof reads the tree from the
  family with `slice_split_core`, which needs only C1 to C4 (`CoreLaws`). C5 excludes the
  sibling of a strict coordinate and a third strict coordinate.
* `chosen_iff`: the characterization. `pcc_of_core`: the cylinder condition PCC (report lines
  700-710) follows from C1 to C5.
* `collapsed_bit_admitted`: the collapsed-unit family with a chosen bit (report line 764) passes
  C1 to C5, fails C6 and is admitted. `xor_admitted`: the exclusive or of both force replies is
  admitted (report lines 766-772). `sibling_not_admitted`: a family that reads both coordinates
  of `i` passes C1 to C4, fails C5 and is not admitted.

Non-claims. Two return values only, empty captures and empty residual packets. No general finite
return set `B`, no wiring code, no capture valuation and no trajectory extension (report lines
774-780). The test stays an extensional predicate on families; it is not a judgment on `Cmd`.
-/

namespace Minerva.Affect.TrajectoryTwoPortChosen

open Minerva.Affect.TrajectoryTwoPort
open Minerva.Affect.TrajectoryTwoPortRelation
open Minerva.Affect.TrajectoryTwoPortRelationComplete

/-! ## Bits, trees and families -/

/-- The normal atom of a chosen bit. -/
def bitOut (b : Bool) : Exit := .normal [.bool b]

/-- Each normal output is one of the two bit atoms. -/
def TwoValued (c : Interp → Exit) : Prop := ∀ Φ ys, c Φ = .normal ys → ∃ b, ys = [.bool b]

/-- A two-valued family on the listed rows. -/
def twoValuedB (c : Interp → Exit) : Bool :=
  allInterps.all fun Φ => match c Φ with
    | .normal ys => decide (ys = [.bool false]) || decide (ys = [.bool true])
    | _ => true

theorem twoValued_of {c : Interp → Exit} (h : twoValuedB c = true) : TwoValued c := by
  intro Φ ys hc
  simp only [twoValuedB, List.all_eq_true] at h
  have h' := h Φ (mem_allInterps Φ)
  rw [hc] at h'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- The force answer of an identity. -/
def getF (Φ : Interp) : Ident → AnsF
  | .i => Φ.iF
  | .j => Φ.jF

/-- The discard answer of an identity. -/
def getD (Φ : Interp) : Ident → AnsD
  | .i => Φ.iD
  | .j => Φ.jD

/-- Continue after a force answer: a normal reply goes to `k`, an abnormal answer is the output. -/
def onF : AnsF → (Bool → Exit) → Exit
  | .normal b, k => k b
  | .refuse, _ => .refuse
  | .fault, _ => .fault
  | .diverge, _ => .diverge

/-- Continue after a discard answer: a normal reply gives `k`, an abnormal answer is the output. -/
def onD : AnsD → Exit → Exit
  | .normal, k => k
  | .refuse, _ => .refuse
  | .fault, _ => .fault
  | .diverge, _ => .diverge

/-- The follow-up after the first normal reply: return a bit, or enter the other identity once
and return a bit at each normal reply. -/
inductive Cont
  | ret (b : Bool)
  | enterF (bt bf : Bool)
  | enterD (b : Bool)
  deriving DecidableEq

/-- A view tree that returns a chosen bit: at most two entries, no re-entry. -/
inductive BitTree
  | ret (b : Bool)
  | enterF (x : Ident) (kt kf : Cont)
  | enterD (x : Ident) (k : Cont)
  deriving DecidableEq

/-- The output of a follow-up after a first entry at `x`. -/
def Cont.run (x : Ident) (Φ : Interp) : Cont → Exit
  | .ret b => bitOut b
  | .enterF bt bf => onF (getF Φ x.other) fun r => bitOut (if r then bt else bf)
  | .enterD b => onD (getD Φ x.other) (bitOut b)

/-- The family of a bit tree. -/
def run : BitTree → Interp → Exit
  | .ret b, _ => bitOut b
  | .enterF x kt kf, Φ => onF (getF Φ x) fun r => (if r then kt else kf).run x Φ
  | .enterD x k, Φ => onD (getD Φ x) (k.run x Φ)

/-- The eight follow-ups. -/
def allConts : List Cont :=
  (bools.map Cont.ret) ++ (bools.flatMap fun bt => bools.map fun bf => Cont.enterF bt bf) ++
    bools.map Cont.enterD

/-- The 146 bit trees. -/
def allBitTrees : List BitTree :=
  (bools.map BitTree.ret) ++ ([Ident.i, Ident.j].flatMap fun x =>
    (allConts.flatMap fun kt => allConts.map fun kf => BitTree.enterF x kt kf) ++
      allConts.map fun k => BitTree.enterD x k)

theorem mem_bools (b : Bool) : b ∈ bools := by
  cases b <;> decide

theorem mem_allConts (k : Cont) : k ∈ allConts := by
  rcases k with b | ⟨bt, bf⟩ | b
  · cases b <;> decide
  · cases bt <;> cases bf <;> decide
  · cases b <;> decide

theorem mem_allBitTrees (t : BitTree) : t ∈ allBitTrees := by
  rcases t with b | ⟨x, kt, kf⟩ | ⟨x, k⟩
  · cases b <;> decide
  · simp only [allBitTrees, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨x, by cases x <;> decide, Or.inl ⟨kt, mem_allConts kt, kf, mem_allConts kf, rfl⟩⟩
  · simp only [allBitTrees, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨x, by cases x <;> decide, Or.inr ⟨k, mem_allConts k, rfl⟩⟩

/-- 146 trees (report line 750: `2 + 2(8² + 8)`). -/
theorem allBitTrees_length : allBitTrees.length = 146 := by decide +kernel

theorem allBitTrees_nodup : allBitTrees.Nodup := by decide +kernel

/-! ## The bit is a function of the observed replies -/

/-- The second entry of a follow-up. -/
def Cont.op : Cont → Option Op
  | .ret _ => none
  | .enterF _ _ => some .F
  | .enterD _ => some .D

/-- The underlying landed tree: the same entries, with the reply list as return datum. -/
def skel : BitTree → Tree
  | .ret _ => .ret
  | .enterF x kt kf => .enterF x kt.op kf.op
  | .enterD x k => .enterD x k.op

/-- The bit of a follow-up, read from the replies after the first one. -/
def Cont.pick : Cont → List Rep → Bool
  | .ret b, _ => b
  | .enterF bt bf, [.bool r] => if r then bt else bf
  | .enterD b, _ => b
  | _, _ => false

/-- The bit of a tree, read from the observed replies. -/
def pick : BitTree → List Rep → Bool
  | .ret b, _ => b
  | .enterF _ kt kf, .bool r :: ys => (if r then kt else kf).pick ys
  | .enterD _ k, _ :: ys => k.pick ys
  | _, _ => false

/-- Replace a normal reply list by a bit. -/
def chooseBit (G : List Rep → Bool) : Exit → Exit
  | .normal ys => bitOut (G ys)
  | .refuse => .refuse
  | .fault => .fault
  | .diverge => .diverge

/-- Each bit tree family is a landed tree family with the reply list replaced by a bit of the
observed replies. -/
theorem run_factor : ∀ t ∈ allBitTrees, ∀ Φ ∈ allInterps,
    run t Φ = chooseBit (pick t) (forget (eval (skel t) Φ)) := by
  decide +kernel

/-! ## Soundness -/

/-- The five conditions as one Boolean. -/
def Core (c : Interp → Exit) : Bool := C1 c && C2 c && C3 c && C4 c && C5 c

theorem choose_le (G : List Rep → Bool) {x y : Exit} (h : x.le y = true) :
    (chooseBit G x).le (chooseBit G y) = true := by
  rcases x with ys | _ | _ | _ <;> rcases y with zs | _ | _ | _ <;>
    simp_all [chooseBit, Exit.le, bitOut]

theorem choose_coh (G : List Rep → Bool) {x y : Exit} (h : x.coh y = true) :
    (chooseBit G x).coh (chooseBit G y) = true := by
  rcases x with ys | _ | _ | _ <;> rcases y with zs | _ | _ | _ <;>
    simp_all [chooseBit, Exit.coh, Exit.pole, bitOut]

theorem choose_meet (G : List Rep → Bool) {x y : Exit} (h : x.coh y = true) :
    chooseBit G (x.meet y) = (chooseBit G x).meet (chooseBit G y) := by
  rcases x with ys | _ | _ | _ <;> rcases y with zs | _ | _ | _ <;>
    simp_all [chooseBit, Exit.coh, Exit.pole, Exit.meet, bitOut]

theorem choose_join (G : List Rep → Bool) {x y : Exit} (h : x.coh y = true) :
    chooseBit G (x.join y) = (chooseBit G x).join (chooseBit G y) := by
  rcases x with ys | _ | _ | _ <;> rcases y with zs | _ | _ | _ <;>
    simp_all [chooseBit, Exit.coh, Exit.pole, Exit.join, bitOut]

theorem choose_act (G : List Rep → Bool) (π : Perm3) (x : Exit) :
    chooseBit G (x.act π) = (chooseBit G x).act π := by
  rcases x with ys | _ | _ | _ <;> cases π <;> rfl

theorem choose_isNormal (G : List Rep → Bool) (x : Exit) :
    (chooseBit G x).isNormal = x.isNormal := by
  rcases x with ys | _ | _ | _ <;> rfl

theorem dep_choose (G : List Rep → Bool) (c : Interp → Exit) (a : Interp) (e : Coord) :
    dep (fun Φ => chooseBit G (c Φ)) a e = dep c a e := by
  have key : ∀ x : Exit, decide (chooseBit G x = .refuse) = decide (x = .refuse) := by
    intro x
    rcases x with ys | _ | _ | _ <;> simp [chooseBit, bitOut]
  exact key _

/-- A bit choice after a family keeps C1 to C5. -/
theorem core_choose (G : List Rep → Bool) {c : Interp → Exit} (h1 : C1 c = true)
    (h2 : C2 c = true) (h3 : C3 c = true) (h4 : C4 c = true) (h5 : C5 c = true) :
    Core (fun Φ => chooseBit G (c Φ)) = true := by
  simp only [Core, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [C1, List.all_eq_true] at h1 ⊢
    exact fun a ha b hb => choose_le G (h1 a ha b hb)
  · simp only [C2, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
    intro a ha b hb
    obtain ⟨⟨hc, hm⟩, hj⟩ := h2 a ha b hb
    exact ⟨⟨choose_coh G hc, by rw [hm, choose_meet G hc]⟩, by rw [hj, choose_join G hc]⟩
  · simp only [C3, List.all_eq_true, decide_eq_true_eq] at h3 ⊢
    intro π hπ a ha
    rw [h3 π hπ a ha, choose_act]
  · simp only [C4, List.all_eq_true] at h4 ⊢
    intro a ha
    rw [choose_isNormal]
    exact h4 a ha
  · simp only [C5, dep_choose]
    exact h5

/-- Soundness: each bit tree family passes C1 to C5. The proof transfers the landed soundness
`relTest_sound_tree` of `skel t` along the bit choice `pick t`. -/
theorem run_core (t : BitTree) : Core (run t) = true := by
  have hc : run t = fun Φ => chooseBit (pick t) (forget (eval (skel t) Φ)) :=
    funext fun Φ => run_factor t (mem_allBitTrees t) Φ (mem_allInterps Φ)
  have h := relTest_sound_tree (skel t)
  simp only [RelTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := h
  rw [hc]
  exact core_choose (pick t) h1 h2 h3 h4 h5

/-- Each bit tree family is two-valued. -/
theorem run_twoValuedB : ∀ t ∈ allBitTrees, twoValuedB (run t) = true := by
  decide +kernel

theorem run_twoValued (t : BitTree) : TwoValued (run t) :=
  twoValued_of (run_twoValuedB t (mem_allBitTrees t))

/-! ## Coordinates and normal answers -/

/-- Set a normal answer at a coordinate. A reply of the wrong kind leaves the row unchanged. -/
def setN (a : Interp) : Coord → Rep → Interp
  | .iF, .bool b => { a with iF := .normal b }
  | .iD, .unit => { a with iD := .normal }
  | .jF, .bool b => { a with jF := .normal b }
  | .jD, .unit => { a with jD := .normal }
  | _, _ => a

/-- A reply of the kind of the coordinate. -/
def fits : Coord → Rep → Bool
  | .iF, .bool _ => true
  | .iD, .unit => true
  | .jF, .bool _ => true
  | .jD, .unit => true
  | _, _ => false

/-- A set normal answer keeps the row all-normal, is read back, and keeps the other
coordinates. -/
theorem setN_facts : ∀ b ∈ normalRows, ∀ f ∈ coords, ∀ z ∈ reps, fits f z = true →
    setN b f z ∈ normalRows ∧ ansAt (setN b f z) f = .normal z ∧
      ∀ e ∈ coords, e ≠ f → ansAt (setN b f z) e = ansAt b e := by
  decide +kernel

theorem ansAt_F {a : Interp} {e : Coord} (h : e.op = .F) : ansAt a e = (getF a e.ident).toAns := by
  cases e <;> first | rfl | cases h

theorem ansAt_D {a : Interp} {e : Coord} (h : e.op = .D) : ansAt a e = (getD a e.ident).toAns := by
  cases e <;> first | rfl | cases h

theorem op_cases (e : Coord) : e.op = .F ∨ e.op = .D := by
  cases e <;> simp [Coord.op]

/-! ## Completeness -/

section Complete

variable {c : Interp → Exit} (L : CoreLaws c)
  (hA : ∀ a ∈ normalRows, (!(dep c a .iF && dep c a .iD) && !(dep c a .jF && dep c a .jD)) = true)
  (hv : TwoValued c)

include L hv in
/-- An all-normal row gives a bit. -/
theorem normal_bit {b : Interp} (hb : b ∈ normalRows) : ∃ β, c b = bitOut β := by
  have ht := L.total b hb
  rcases hc : c b with ys | _ | _ | _
  · obtain ⟨β, rfl⟩ := hv b ys hc
    exact ⟨β, rfl⟩
  all_goals rw [hc] at ht; cases ht

include L hA hv in
/-- After a first strict coordinate `e` with reply `y` and a second strict coordinate `f` of the
other identity with reply `z`, the family is one bit. A third strict coordinate violates C5. -/
theorem leaf_const {e f : Coord} (he : Strict c allTrue Sub.all e) {b₁ : Interp}
    (hb₁ : b₁ ∈ normalRows) {y : Rep} (hy : ansAt b₁ e = .normal y) (hfe : f ≠ e)
    (hfs : Strict c b₁ (Sub.all.erase e) f) (hid : f.ident ≠ e.ident) {z : Rep}
    (hz : fits f z = true) :
    ∃ β, ∀ a, ansAt a e = .normal y → ansAt a f = .normal z → c a = bitOut β := by
  obtain ⟨hb₂, hzf, hoth⟩ :=
    setN_facts b₁ hb₁ f (mem_coords f) z (mem_reps z) hz
  set b₂ := setN b₁ f z
  have hze : ansAt b₂ e = .normal y := by rw [hoth e (mem_coords e) (Ne.symm hfe), hy]
  have hslice2 : ∀ a', ansAt a' e = .normal y → ansAt a' f = .normal z →
      inSlice b₂ ((Sub.all.erase e).erase f) a' = true := by
    intro a' h1 h2
    rw [slice_two b₂ hb₂ e (mem_coords e) f (mem_coords f) a' (mem_allInterps a'), h1, h2,
      hze, hzf]
    simp
  have hslice : ∀ a, ansAt a e = .normal y → inSlice b₁ (Sub.all.erase e) a = true := by
    intro a ha
    rw [slice_one b₁ hb₁ e (mem_coords e) a (mem_allInterps a), ha, hy]
    simp
  have hdepe : ∀ b : Interp, dep c b e = true := by
    intro b
    simpa [dep, Exit.ofTag] using he (b.put e .R) (inSlice_all _ _) .R (at_put_self b e .R)
  have hdepf : ∀ b : Interp, ansAt b e = .normal y → dep c b f = true := by
    intro b hb
    have h1 := hfs (b.put f .R) (hslice _ (by rw [at_put_ne b .R (Ne.symm hfe)]; exact hb)) .R
      (at_put_self b f .R)
    simpa [dep, Exit.ofTag] using h1
  rcases slice_split_core L b₂ hb₂ ((Sub.all.erase e).erase f) with hc2 | ⟨g, hg, hgs⟩
  · obtain ⟨β, hβ⟩ := normal_bit L hv hb₂
    exact ⟨β, fun a ha hz' => (hc2 a (hslice2 a ha hz')).trans hβ⟩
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
        (by rw [at_put_ne b₂ .R (Ne.symm hge)]; exact hze)
        (by rw [at_put_ne b₂ .R (Ne.symm hgf)]; exact hzf)) .R (at_put_self b₂ g .R)
      simpa [dep, Exit.ofTag] using h1
    have h := hA b₂ hb₂
    rcases ident_two g.ident (Ne.symm hid) with hgi | hgi
    · rw [affine_pair (Ne.symm hge) hgi.symm (hdepe b₂) hdepg] at h
      cases h
    · rw [affine_pair (Ne.symm hgf) hgi.symm (hdepf b₂ hze) hdepg] at h
      cases h

include L hA hv in
/-- After the first strict coordinate `e` and its normal reply `y`, the family is one follow-up
(report lines 738-742). -/
theorem branch_bit {e : Coord} (he : Strict c allTrue Sub.all e) {b₁ : Interp}
    (hb₁ : b₁ ∈ normalRows) {y : Rep} (hy : ansAt b₁ e = .normal y) :
    ∃ k : Cont, ∀ a, ansAt a e = .normal y → c a = k.run e.ident a := by
  have hslice : ∀ a, ansAt a e = .normal y → inSlice b₁ (Sub.all.erase e) a = true := by
    intro a ha
    rw [slice_one b₁ hb₁ e (mem_coords e) a (mem_allInterps a), ha, hy]
    simp
  have hdepe : ∀ b : Interp, dep c b e = true := by
    intro b
    simpa [dep, Exit.ofTag] using he (b.put e .R) (inSlice_all _ _) .R (at_put_self b e .R)
  rcases slice_split_core L b₁ hb₁ (Sub.all.erase e) with hc | ⟨f, hf, hfs⟩
  · obtain ⟨β, hβ⟩ := normal_bit L hv hb₁
    exact ⟨.ret β, fun a ha => (hc a (hslice a ha)).trans hβ⟩
  · have hfe : f ≠ e := erase_mem hf
    have hdepf : ∀ b : Interp, ansAt b e = .normal y → dep c b f = true := by
      intro b hb
      have h1 := hfs (b.put f .R) (hslice _ (by rw [at_put_ne b .R (Ne.symm hfe)]; exact hb)) .R
        (at_put_self b f .R)
      simpa [dep, Exit.ofTag] using h1
    have hid : f.ident ≠ e.ident := by
      intro hid
      have h := hA b₁ hb₁
      rw [affine_pair (Ne.symm hfe) hid.symm (hdepe b₁) (hdepf b₁ hy)] at h
      cases h
    have hfo : f.ident = e.ident.other := ident_other hid
    have hab : ∀ a, ansAt a e = .normal y → ∀ t, ansAt a f = ansOfTag t → c a = Exit.ofTag t :=
      fun a ha t ht => hfs a (hslice a ha) t ht
    rcases op_cases f with hop | hop
    · obtain ⟨βt, hβt⟩ := leaf_const L hA hv he hb₁ hy hfe hfs hid (z := .bool true) (by
        cases f <;> simp_all [Coord.op, fits])
      obtain ⟨βf, hβf⟩ := leaf_const L hA hv he hb₁ hy hfe hfs hid (z := .bool false) (by
        cases f <;> simp_all [Coord.op, fits])
      refine ⟨.enterF βt βf, fun a ha => ?_⟩
      have hg : ansAt a f = (getF a e.ident.other).toAns := by rw [ansAt_F hop, hfo]
      simp only [Cont.run]
      rcases hx : getF a e.ident.other with r | _ | _ | _ <;> rw [hx] at hg <;>
        simp only [onF]
      · cases r
        · exact hβf a ha hg
        · exact hβt a ha hg
      · exact hab a ha .R hg
      · exact hab a ha .Q hg
      · exact hab a ha .V hg
    · obtain ⟨β, hβ⟩ := leaf_const L hA hv he hb₁ hy hfe hfs hid (z := .unit) (by
        cases f <;> simp_all [Coord.op, fits])
      refine ⟨.enterD β, fun a ha => ?_⟩
      have hg : ansAt a f = (getD a e.ident.other).toAns := by rw [ansAt_D hop, hfo]
      simp only [Cont.run]
      rcases hx : getD a e.ident.other with _ | _ | _ | _ <;> rw [hx] at hg <;> simp only [onD]
      · exact hβ a ha hg
      · exact hab a ha .R hg
      · exact hab a ha .Q hg
      · exact hab a ha .V hg

include L hA hv in
/-- Theorem 2, completeness: a two-valued family with C1 to C5 is the family of one bit
tree. -/
theorem chosen_complete : ∃ t : BitTree, ∀ Φ, c Φ = run t Φ := by
  obtain ⟨hT, hF, hFrows, hDrows⟩ := rows_facts
  rcases slice_split_core L allTrue hT Sub.all with hc | ⟨e, -, he⟩
  · obtain ⟨β, hβ⟩ := normal_bit L hv hT
    exact ⟨.ret β, fun Φ => (hc Φ (inSlice_all _ _)).trans hβ⟩
  · have hab : ∀ a t, ansAt a e = ansOfTag t → c a = Exit.ofTag t :=
      fun a t => he a (inSlice_all _ _) t
    rcases op_cases e with hop | hop
    · obtain ⟨hTe, hFe⟩ := hFrows e (mem_coords e) hop
      obtain ⟨kt, hkt⟩ := branch_bit L hA hv he hT hTe
      obtain ⟨kf, hkf⟩ := branch_bit L hA hv he hF hFe
      refine ⟨.enterF e.ident kt kf, fun Φ => ?_⟩
      have hg : ansAt Φ e = (getF Φ e.ident).toAns := ansAt_F hop
      simp only [run]
      rcases hx : getF Φ e.ident with r | _ | _ | _ <;> rw [hx] at hg <;> simp only [onF]
      · cases r
        · exact hkf Φ hg
        · exact hkt Φ hg
      · exact hab Φ .R hg
      · exact hab Φ .Q hg
      · exact hab Φ .V hg
    · have hTe := hDrows e (mem_coords e) hop
      obtain ⟨k, hk⟩ := branch_bit L hA hv he hT hTe
      refine ⟨.enterD e.ident k, fun Φ => ?_⟩
      have hg : ansAt Φ e = (getD Φ e.ident).toAns := ansAt_D hop
      simp only [run]
      rcases hx : getD Φ e.ident with _ | _ | _ | _ <;> rw [hx] at hg <;> simp only [onD]
      · exact hk Φ hg
      · exact hab Φ .R hg
      · exact hab Φ .Q hg
      · exact hab Φ .V hg

end Complete

/-! ## The characterization -/

/-- Theorem 2 at the two-value instance (report lines 734-746): a two-valued family passes
C1 to C5 if and only if it is the family of one bit tree. C6 is not used. -/
theorem chosen_iff (c : Interp → Exit) (hv : TwoValued c) :
    (C1 c = true ∧ C2 c = true ∧ C3 c = true ∧ C4 c = true ∧ C5 c = true) ↔
      ∃ t : BitTree, ∀ Φ, c Φ = run t Φ := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine chosen_complete (coreLaws_of_tests h1 h2 h3 h4) ?_ hv
    simp only [C5, List.all_eq_true] at h5
    intro a ha
    simpa using h5 a ha
  · rintro ⟨t, ht⟩
    have hc : c = run t := funext ht
    have h := run_core t
    rw [← hc] at h
    simp only [Core, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨h1, h2, h3, h4, h5⟩

/-! ## The cylinder condition -/

/-- PCC (report lines 700-710): two all-normal rows that agree on the refusal dependencies of the
first have the same dependencies and the same output. -/
def PCC (c : Interp → Exit) : Bool :=
  normalRows.all fun a => normalRows.all fun a' =>
    !((deps c a).all fun e => decide (ansAt a' e = ansAt a e)) ||
      (decide (deps c a' = deps c a) && decide (c a' = c a))

/-- Each bit tree family satisfies PCC. -/
theorem run_pcc : ∀ t ∈ allBitTrees, PCC (run t) = true := by
  decide +kernel

/-- PCC follows from C1 to C5 (report line 736): it is not an extra condition. -/
theorem pcc_of_core (c : Interp → Exit) (hv : TwoValued c) (h1 : C1 c = true)
    (h2 : C2 c = true) (h3 : C3 c = true) (h4 : C4 c = true) (h5 : C5 c = true) :
    PCC c = true := by
  obtain ⟨t, ht⟩ := (chosen_iff c hv).mp ⟨h1, h2, h3, h4, h5⟩
  have hc : c = run t := funext ht
  rw [hc]
  exact run_pcc t (mem_allBitTrees t)

/-! ## Pins -/

/-- The collapsed-unit family with a chosen bit (report line 764): an abnormal `i.D` answer, else
an abnormal `j.D` answer, else the bit `true`. -/
def collapsedBit (Φ : Interp) : Exit :=
  match Φ.iD, Φ.jD with
  | .refuse, _ => .refuse
  | .fault, _ => .fault
  | .diverge, _ => .diverge
  | .normal, .refuse => .refuse
  | .normal, .fault => .fault
  | .normal, .diverge => .diverge
  | .normal, .normal => bitOut true

/-- Enter `i.D`, then `j.D`, and return `true`. -/
def collapsedBitTree : BitTree := .enterD .i (.enterD true)

/-- The collapsed-unit family with a chosen bit passes C1 to C5 and fails C6. -/
theorem collapsedBit_profile : twoValuedB collapsedBit = true ∧ Core collapsedBit = true ∧
    C6 collapsedBit = false := by
  decide +kernel

/-- The collapsed-unit family with a chosen bit is admitted: C6 is not needed for chosen bits. -/
theorem collapsed_bit_admitted : ∀ Φ, collapsedBit Φ = run collapsedBitTree Φ := by
  intro Φ
  obtain ⟨x1, x2, x3, x4⟩ := Φ
  cases x2 <;> cases x4 <;> rfl

/-- The exclusive or of both force replies, `i` first. -/
def xorFam (Φ : Interp) : Exit := onF Φ.iF fun p => onF Φ.jF fun q => bitOut (p != q)

/-- Enter `i.F`, then `j.F`, and return the exclusive or of the replies. -/
def xorTree : BitTree := .enterF .i (.enterF false true) (.enterF true false)

/-- The exclusive-or family passes C1 to C5 and fails C6. -/
theorem xor_profile : twoValuedB xorFam = true ∧ Core xorFam = true ∧ C6 xorFam = false := by
  decide +kernel

/-- The exclusive-or family is admitted. Its bit depends on both replies, so H4 is false as unary
dependence (report lines 766-772). -/
theorem xor_admitted : ∀ Φ, xorFam Φ = run xorTree Φ := by
  intro Φ
  obtain ⟨x1, x2, x3, x4⟩ := Φ
  rcases x1 with (_ | _) | _ | _ | _ <;> rcases x3 with (_ | _) | _ | _ | _ <;> rfl

/-- The exclusive-or bit changes with each force reply alone. -/
theorem xor_both : xorFam allTrue ≠ xorFam ⟨.normal false, .normal, .normal true, .normal⟩ ∧
    xorFam allTrue ≠ xorFam ⟨.normal true, .normal, .normal false, .normal⟩ := by
  decide

/-- Read `i.D`, then `i.F`, and return `true`: both coordinates of `i`. -/
def siblingFam (Φ : Interp) : Exit := onD Φ.iD (onF Φ.iF fun _ => bitOut true)

/-- The sibling family passes C1 to C4 and fails C5. -/
theorem sibling_profile : twoValuedB siblingFam = true ∧ C1 siblingFam = true ∧
    C2 siblingFam = true ∧ C3 siblingFam = true ∧ C4 siblingFam = true ∧
    C5 siblingFam = false := by
  decide +kernel

/-- The sibling family is not admitted: C5 is needed. -/
theorem sibling_not_admitted : ¬ ∃ t : BitTree, ∀ Φ, siblingFam Φ = run t Φ := by
  intro h
  have h5 := ((chosen_iff siblingFam (twoValued_of sibling_profile.1)).mpr h).2.2.2.2
  rw [sibling_profile.2.2.2.2.2] at h5
  cases h5

end Minerva.Affect.TrajectoryTwoPortChosen

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.bitOut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.bitOut

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.TwoValued' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.TwoValued

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.twoValuedB' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.twoValuedB

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.twoValued_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.twoValued_of

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.getF' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.getF

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.getD' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.getD

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.onF' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.onF

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.onD' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.onD

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.Cont' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.Cont

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.BitTree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.BitTree

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.Cont.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.Cont.run

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.run

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.allConts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.allConts

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.allBitTrees' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.allBitTrees

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.mem_bools' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.mem_bools

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.mem_allConts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.mem_allConts

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.mem_allBitTrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.mem_allBitTrees

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.allBitTrees_length' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.allBitTrees_length

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.allBitTrees_nodup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.allBitTrees_nodup

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.Cont.op' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.Cont.op

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.skel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.skel

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.Cont.pick' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.Cont.pick

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.pick' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.pick

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.chooseBit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.chooseBit

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.run_factor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.run_factor

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.Core' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.Core

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.choose_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.choose_le

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.choose_coh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.choose_coh

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.choose_meet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.choose_meet

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.choose_join' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.choose_join

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.choose_act' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.choose_act

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.choose_isNormal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.choose_isNormal

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.dep_choose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.dep_choose

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.core_choose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.core_choose

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.run_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.run_core

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.run_twoValuedB' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.run_twoValuedB

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.run_twoValued' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.run_twoValued

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.setN' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.setN

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.fits

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.setN_facts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.setN_facts

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.ansAt_F' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.ansAt_F

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.ansAt_D' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.ansAt_D

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.op_cases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.op_cases

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.normal_bit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.normal_bit

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.leaf_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.leaf_const

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.branch_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.branch_bit

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.chosen_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.chosen_complete

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.chosen_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.chosen_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.PCC' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.PCC

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.run_pcc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.run_pcc

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.pcc_of_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.pcc_of_core

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.collapsedBit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.collapsedBit

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.collapsedBitTree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.collapsedBitTree

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.collapsedBit_profile' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.collapsedBit_profile

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.collapsed_bit_admitted' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.collapsed_bit_admitted

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.xorFam' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.xorFam

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.xorTree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.xorTree

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.xor_profile' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.xor_profile

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.xor_admitted' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.xor_admitted

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.xor_both' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.xor_both

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.siblingFam' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.siblingFam

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.sibling_profile' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.sibling_profile

/-- info: 'Minerva.Affect.TrajectoryTwoPortChosen.sibling_not_admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortChosen.sibling_not_admitted
