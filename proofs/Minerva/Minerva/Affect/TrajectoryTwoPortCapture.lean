import Minerva.Affect.TrajectoryTwoPort

/-!
# The capture model of the two-entry corner

This module gives the two-entry corner of `Minerva.Affect.TrajectoryTwoPort` arbitrary finite
disjoint captures. The answer object is the landed `T` of `Minerva.Affect.Trajectory`. The model
is the carrier of the owner-coded legal-probe theorem.

* `Val`: a valuation. Each identity `x` has disjoint captures `A x` and `B x`, and
  `K x = A x ∪ B x`. The captures of `i` and `j` are disjoint (`Val.disj`), and `Val.H` is the
  joint footprint (`Val.joint`). The milestone has `A j = ∅` (`Val.Milestone`); no statement
  here needs it.
* `PayF R Bun A` and `PayD R`: the payloads of normal bodies. A normal force body has residual
  `A x`: it disposes `B x` and returns a reply and an opaque bundle over `A x`. A normal discard
  body has residual `∅`. The reply type `R` is a parameter. A body is an element of `T` at
  `K x`; an abnormal body carries a legal path, and a fault carries a stranded set that the
  policy admits.
* `Interpν`: one independent body per identity and operation (the product domain).
* `Pk`: the canonical packet (report section 2.4): the normal replies in request order, one
  bundle slot per identity, and the unentered identities in custody.
* `enter` and `close` (report section 5.4): the first entry frames its body by the other
  capture and binds the follow-up; the second entry frames its body by the residual of the
  first. They use `T.frame`, `T.bind`, `T.map` and `T.recast`. `evalν` is the direct evaluator
  of the 25 control shapes, with values in `T` at `Val.H`. Sequencing continues only from a
  normal exit, and words concatenate in execution order.
* `α` keeps, per coordinate, the finite reply or the tag; `β` keeps the output tag or the reply
  list (report lines 168-189). `shadow`: `β (evalν t Φ) = forget (eval t (α Φ))` for every tree
  and every interpretation.
* `run_concat` and `disjoint_concat` (report Lemma 1, lines 416-430): the concatenation of two
  paths on disjoint footprints is a path from the joint footprint to the joint residual; a
  framed fault keeps its stranded set, and the policy admits it at the framed residual.
  `fault_reference`: a frame-stable policy with `P ∅ ∅` admits the empty fault at each live
  set. `concat_needs_disjoint`: without disjointness the concatenation can fail.
* Pins: `pin_two_normal` (`i.F` then `j.D`: word `w_i ++ w_j`, residual `A i`, both replies and
  the bundle), `pin_later_refuse` and `pin_later_fault` (the earlier word, the residual
  `R ∪ A i` and the stranded set stay), `pin_first_fault` (the capture of `j` stays as a frame),
  `pin_early_return` and `pin_ret` (the unentered suspensions stay in custody).

Non-claims. No declared observation, no request arguments, no legality relation on families, no
correlation between bodies, no LegalProbe clause and no lifting theorem. The model is a carrier
for N3. The test remains an extensional predicate on families; it is not a judgment on `Cmd`.
-/

namespace Minerva.Affect.TrajectoryTwoPortCapture

open Minerva.Affect.OwnedOnce
open Minerva.Affect.Trajectory
open Minerva.Affect.TrajectoryTwoPort

variable {L : Type} [DecidableEq L]

/-! ## Valuations, payloads and bodies -/

/-- A valuation: disjoint captures `A x` and `B x` for each identity, and disjoint captures for
the two identities. -/
structure Val (L : Type) [DecidableEq L] where
  /-- The capture that a normal force body keeps and returns as a bundle. -/
  A : Ident → Finset L
  /-- The capture that a normal force body disposes. -/
  B : Ident → Finset L
  split : ∀ x, Disjoint (A x) (B x)
  apart : Disjoint (A .i ∪ B .i) (A .j ∪ B .j)

namespace Val

variable (ν : Val L)

/-- The capture of an identity. -/
abbrev K (x : Ident) : Finset L := ν.A x ∪ ν.B x

/-- The joint footprint `K i ∪ K j`. -/
abbrev H : Finset L := ν.K .i ∪ ν.K .j

/-- The milestone valuation: the identity `j` has no bundle capture. -/
def Milestone : Prop := ν.A .j = ∅

/-- The two captures are disjoint. -/
theorem disj (x : Ident) : Disjoint (ν.K x) (ν.K x.other) := by
  cases x
  · exact ν.apart
  · exact ν.apart.symm

/-- The capture of an identity and the capture of the other identity make the joint footprint. -/
theorem joint (x : Ident) : ν.K x ∪ ν.K x.other = ν.H := by
  cases x
  · rfl
  · exact Finset.union_comm _ _

/-- The other capture is disjoint from each part of a capture. -/
theorem apart_of {x : Ident} {G : Finset L} (hG : G ⊆ ν.K x) : Disjoint (ν.K x.other) G :=
  Finset.disjoint_of_subset_right hG (ν.disj x).symm

end Val

/-- The payload of a normal force body with reply type `R`: the residual is exactly `A`, and the
body returns a reply and an opaque bundle over `A`. -/
structure PayF (R : Type) (Bun : Fam L) (A : Finset L) (K : Finset L) : Type where
  grade : K = A
  /-- The finite reply. -/
  reply : R
  /-- The opaque bundle. -/
  bundle : Bun A

/-- The payload of a normal discard body with reply type `R`: the residual is exactly `∅`. -/
structure PayD (R : Type) (K : Finset L) : Type where
  grade : K = ∅
  /-- The finite reply. -/
  reply : R

/-- The residual of a normal force body at `x` lies in the capture of `x`. -/
theorem PayF.sub {ν : Val L} {R : Type} {Bun : Fam L} {x : Ident} {K : Finset L}
    (y : PayF R Bun (ν.A x) K) : K ⊆ ν.K x := by
  rw [y.grade]
  exact Finset.subset_union_left

/-- The residual of a normal discard body lies in each capture. -/
theorem PayD.sub {ν : Val L} {R : Type} {x : Ident} {K : Finset L} (y : PayD R K) :
    K ⊆ ν.K x := by
  rw [y.grade]
  exact Finset.empty_subset _

/-- A force body at `x`: an element of `T` at the capture of `x`, with Boolean reply. -/
abbrev BodyF (S : Sig L) (P : FaultPolicy L) (Bun : Fam L) (ν : Val L) (x : Ident) : Type :=
  T S P (PayF Bool Bun (ν.A x)) (ν.K x)

/-- A discard body at `x`: an element of `T` at the capture of `x`, with unit reply. -/
abbrev BodyD (S : Sig L) (P : FaultPolicy L) (ν : Val L) (x : Ident) : Type :=
  T S P (PayD Unit) (ν.K x)

/-- An interpretation: one independent body for each identity and operation. -/
structure Interpν (S : Sig L) (P : FaultPolicy L) (Bun : Fam L) (ν : Val L) where
  iF : BodyF S P Bun ν .i
  iD : BodyD S P ν .i
  jF : BodyF S P Bun ν .j
  jD : BodyD S P ν .j

variable {S : Sig L} {P : FaultPolicy L} {Bun : Fam L} {ν : Val L}

/-- The force body of an identity. -/
def Interpν.bodyF (Φ : Interpν S P Bun ν) : (x : Ident) → BodyF S P Bun ν x
  | .i => Φ.iF
  | .j => Φ.jF

/-- The discard body of an identity. -/
def Interpν.bodyD (Φ : Interpν S P Bun ν) : (x : Ident) → BodyD S P ν x
  | .i => Φ.iD
  | .j => Φ.jD

/-! ## The packet and the evaluator -/

/-- The canonical packet: the normal replies in request order, one bundle slot per identity, and
the unentered identities in custody, in fixed order. -/
structure Pk (Bun : Fam L) (ν : Val L) : Type where
  /-- The normal replies in request order. -/
  replies : List Rep
  /-- The bundle of `i.F`, if `i.F` returned normally. -/
  bunI : Option (Bun (ν.A .i))
  /-- The bundle of `j.F`, if `j.F` returned normally. -/
  bunJ : Option (Bun (ν.A .j))
  /-- The unentered identities, each with its suspension. -/
  susp : List Ident

/-- Put a bundle in the slot of its identity. -/
def Pk.put : (x : Ident) → Bun (ν.A x) → Pk Bun ν → Pk Bun ν
  | .i, κ, p => { p with bunI := some κ }
  | .j, κ, p => { p with bunJ := some κ }

/-- The output family: a packet at each residual. The residual is the index of `T`. -/
abbrev Out (Bun : Fam L) (ν : Val L) : Fam L := fun _ => Pk Bun ν

/-- The token of an exact footprint: the frame part of a tensor payload is `F`. -/
abbrev Exact (F : Finset L) : Fam L := fun K => PLift (K = F)

/-- The first entry at `x`: frame the body by the other capture, and bind the follow-up `k` at
the residual of the body. -/
def enter (hP : FrameStable P) {Y Z : Fam L} (x : Ident) (b : T S P Y (ν.K x))
    (k : ∀ K, Y K → T S P Z (K ∪ ν.K x.other)) : T S P Z ν.H :=
  T.recast (ν.joint x)
    ((T.frame hP b (ν.disj x) (Y := Exact (ν.K x.other)) ⟨rfl⟩).bind
      fun K (p : tensor₀ Y (Exact (ν.K x.other)) K) =>
        T.recast (by have h := p.1.union; rw [p.2.2.down] at h; exact h) (k p.1.left p.2.1))

/-- The second entry at `x` after a first residual `G`: frame the body by `G`, and read the
packet from the body payload. -/
def close (hP : FrameStable P) {Y : Fam L} (x : Ident) {G : Finset L}
    (hd : Disjoint (ν.K x) G) (b : T S P Y (ν.K x)) (f : ∀ K, Y K → Pk Bun ν) :
    T S P (Out Bun ν) (G ∪ ν.K x) :=
  T.recast (Finset.union_comm _ _)
    ((T.frame hP b hd (Y := Exact G) ⟨rfl⟩).map fun _ p => f _ p.2.1)

/-- The follow-up after a normal first entry at `x` with residual `G` and packet `acc`: return,
or enter the other identity and return. -/
def follow (hP : FrameStable P) (Φ : Interpν S P Bun ν) (x : Ident) (G : Finset L)
    (hG : G ⊆ ν.K x) (acc : Pk Bun ν) : Option Op → T S P (Out Bun ν) (G ∪ ν.K x.other)
  | none => T.pure { acc with susp := [x.other] }
  | some .F => close hP x.other (ν.apart_of hG) (Φ.bodyF x.other) fun _ y =>
      { acc.put x.other y.bundle with replies := acc.replies ++ [.bool y.reply], susp := [] }
  | some .D => close hP x.other (ν.apart_of hG) (Φ.bodyD x.other) fun _ _ =>
      { acc with replies := acc.replies ++ [.unit], susp := [] }

/-- The literal completed answer of a control shape (report section 5.4), as an element of `T`
at the joint footprint. -/
def evalν (hP : FrameStable P) : Tree → Interpν S P Bun ν → T S P (Out Bun ν) ν.H
  | .ret, _ => T.pure ⟨[], none, none, [.i, .j]⟩
  | .enterF x kt kf, Φ => enter hP x (Φ.bodyF x) fun K y =>
      follow hP Φ x K y.sub (Pk.put x y.bundle ⟨[.bool y.reply], none, none, []⟩)
        (branch kt kf (.bool y.reply))
  | .enterD x k, Φ => enter hP x (Φ.bodyD x) fun K y =>
      follow hP Φ x K y.sub ⟨[.unit], none, none, []⟩ k

/-! ## The two forgetful maps and the shadow law -/

/-- The finite reply or the tag of a force body. -/
def αF {A K : Finset L} : T S P (PayF Bool Bun A) K → AnsF
  | .normal _ _ y => .normal y.reply
  | .refuse _ _ => .refuse
  | .fault _ _ _ _ => .fault
  | .diverge _ _ => .diverge

/-- The reply or the tag of a discard body. -/
def αD {K : Finset L} : T S P (PayD Unit) K → AnsD
  | .normal _ _ _ => .normal
  | .refuse _ _ => .refuse
  | .fault _ _ _ _ => .fault
  | .diverge _ _ => .diverge

/-- The corner interpretation: per coordinate, the finite reply or the tag. -/
def α (Φ : Interpν S P Bun ν) : Interp := ⟨αF Φ.iF, αD Φ.iD, αF Φ.jF, αD Φ.jD⟩

/-- The corner exit of an output: the tag, or the reply list. -/
def β {H : Finset L} : T S P (Out Bun ν) H → Exit
  | .normal _ _ p => .normal p.replies
  | .refuse _ _ => .refuse
  | .fault _ _ _ _ => .fault
  | .diverge _ _ => .diverge

/-- The exit of a body, with a given exit after a normal payload. -/
def exitThen {Y : Fam L} {H : Finset L} : T S P Y H → (∀ K, Y K → Exit) → Exit
  | .normal K _ y, g => g K y
  | .refuse _ _, _ => .refuse
  | .fault _ _ _ _, _ => .fault
  | .diverge _ _, _ => .diverge

theorem β_recast {H H' : Finset L} (h : H = H') (t : T S P (Out Bun ν) H) :
    β (T.recast h t) = β t := by
  subst h
  rfl

theorem β_after {H K : Finset L} (τ : Path S H K) (t : T S P (Out Bun ν) K) :
    β (t.after τ) = β t := by
  cases t <;> rfl

/-- The output exit of a first entry. -/
theorem β_enter (hP : FrameStable P) {Y : Fam L} (x : Ident) (b : T S P Y (ν.K x))
    (k : ∀ K, Y K → T S P (Out Bun ν) (K ∪ ν.K x.other)) :
    β (enter hP x b k) = exitThen b fun K y => β (k K y) := by
  cases b <;> simp only [enter, T.frame, T.bind, β_recast, β_after, exitThen] <;> rfl

/-- The output exit of a second entry. -/
theorem β_close (hP : FrameStable P) {Y : Fam L} (x : Ident) {G : Finset L}
    (hd : Disjoint (ν.K x) G) (b : T S P Y (ν.K x)) (f : ∀ K, Y K → Pk Bun ν) :
    β (close hP x hd b f) = exitThen b fun K y => .normal (f K y).replies := by
  cases b <;> simp only [close, T.frame, T.map, β_recast, exitThen] <;> rfl

/-- The corner interpretation reads the force body. -/
theorem α_get_F (Φ : Interpν S P Bun ν) (x : Ident) :
    (α Φ).get x .F = (αF (Φ.bodyF x)).toAns := by
  cases x <;> rfl

/-- The corner interpretation reads the discard body. -/
theorem α_get_D (Φ : Interpν S P Bun ν) (x : Ident) :
    (α Φ).get x .D = (αD (Φ.bodyD x)).toAns := by
  cases x <;> rfl

/-- A corner entry at the shadow of a force body. -/
theorem forget_enterA_F {A H : Finset L} (s : List Step) (x : Ident) (o : Op)
    (b : T S P (PayF Bool Bun A) H) (kk : Rep → List Step → Play) :
    forget (enterA s x o (αF b).toAns kk) =
      exitThen b fun _ y =>
        forget (kk (.bool y.reply) (s ++ [⟨x, o, .normal (.bool y.reply)⟩])) := by
  cases b <;> rfl

/-- A corner entry at the shadow of a discard body. -/
theorem forget_enterA_D {H : Finset L} (s : List Step) (x : Ident) (o : Op)
    (b : T S P (PayD Unit) H) (kk : Rep → List Step → Play) :
    forget (enterA s x o (αD b).toAns kk) =
      exitThen b fun _ _ => forget (kk .unit (s ++ [⟨x, o, .normal .unit⟩])) := by
  cases b <;> rfl

/-- A normal step appends its reply. -/
theorem replies_snoc (s : List Step) (x : Ident) (o : Op) (y : Rep) :
    replies (s ++ [⟨x, o, .normal y⟩]) = replies s ++ [y] := by
  simp [replies, List.filterMap_append]

/-- The shadow law of the follow-up. -/
theorem shadow_follow (hP : FrameStable P) (Φ : Interpν S P Bun ν) (x : Ident) (G : Finset L)
    (hG : G ⊆ ν.K x) (acc : Pk Bun ν) (o : Option Op) (s : List Step)
    (hs : acc.replies = replies s) :
    β (follow hP Φ x G hG acc o) = forget (second (α Φ) x o s) := by
  rcases o with _ | _ | _
  · simp only [follow, second, retPlay, forget, hs]
    rfl
  · simp only [follow, second, β_close, α_get_F]
    rw [forget_enterA_F]
    simp only [retPlay, forget, replies_snoc, hs]
  · simp only [follow, second, β_close, α_get_D]
    rw [forget_enterA_D]
    simp only [retPlay, forget, replies_snoc, hs]

/-- The shadow law (report lines 168-189): the corner exit of the literal answer is the corner
answer of the shadow interpretation, for every tree and every body. -/
theorem shadow (hP : FrameStable P) (t : Tree) (Φ : Interpν S P Bun ν) :
    β (evalν hP t Φ) = forget (eval t (α Φ)) := by
  cases t with
  | ret => rfl
  | enterF x kt kf =>
    simp only [evalν, eval, β_enter, α_get_F, forget_enterA_F]
    congr 1
    funext K y
    exact shadow_follow hP Φ x K _ _ _ _ (by cases x <;> rfl)
  | enterD x k =>
    simp only [evalν, eval, β_enter, α_get_D, forget_enterA_D]
    congr 1
    funext K y
    exact shadow_follow hP Φ x K _ _ _ _ rfl

/-! ## Path conservation (report Lemma 1) -/

/-- A fault exit. -/
def isFault {Y : Fam L} {H : Finset L} : T S P Y H → Bool
  | .fault _ _ _ _ => true
  | _ => false

/-- The path of an element runs from its footprint to its residual. -/
theorem run_path {Y : Fam L} {H : Finset L} (t : T S P Y H) :
    S.run H t.path = some t.residual := by
  cases t with
  | normal _ τ _ => exact τ.2
  | refuse _ τ => exact τ.2
  | fault _ _ _ τ => exact τ.2
  | diverge _ τ => exact τ.2

/-- The policy admits the stranded set of each fault at its residual. -/
theorem admits_of_isFault {Y : Fam L} {H : Finset L} (t : T S P Y H) (h : isFault t = true) :
    P.admits t.residual t.stranded := by
  cases t with
  | fault _ _ hX _ => exact hX
  | _ => cases h

theorem path_recast {Y : Fam L} {H H' : Finset L} (h : H = H') (t : T S P Y H) :
    (T.recast h t).path = t.path := by
  subst h
  rfl

theorem residual_recast {Y : Fam L} {H H' : Finset L} (h : H = H') (t : T S P Y H) :
    (T.recast h t).residual = t.residual := by
  subst h
  rfl

theorem stranded_recast {Y : Fam L} {H H' : Finset L} (h : H = H') (t : T S P Y H) :
    (T.recast h t).stranded = t.stranded := by
  subst h
  rfl

/-- The raw word form of Lemma 1: on disjoint footprints, the concatenation of two paths runs
from the joint footprint to the joint residual. -/
theorem run_concat {K₁ K₂ R₁ R₂ : Finset L} (hd : Disjoint K₁ K₂) (τ₁ : Path S K₁ R₁)
    (τ₂ : Path S K₂ R₂) : S.run (K₁ ∪ K₂) (τ₁.1 ++ τ₂.1) = some (R₁ ∪ R₂) := by
  have h₂ : Disjoint K₂ R₁ :=
    Finset.disjoint_of_subset_right (S.run_sub τ₁.2) hd.symm
  rw [S.run_append, S.run_frame hd τ₁.2, Option.bind_some, Finset.union_comm R₁ K₂,
    S.run_frame h₂ τ₂.2, Finset.union_comm]

/-- Lemma 1 (disjoint path conservation and frame legality of faults). A first path `τ₁`
on `K₁` and a second element `t` on a disjoint `K₂`, framed by the first residual `R₁`, give an
element of `T` at `K₁ ∪ K₂`. Its word is `τ₁ ++ t.path`, a path from `K₁ ∪ K₂` to
`t.residual ∪ R₁`. It keeps the stranded set of `t`, and a fault stays admitted at the framed
residual. -/
theorem disjoint_concat (hP : FrameStable P) {Y Z : Fam L} {K₁ K₂ R₁ : Finset L}
    (hd : Disjoint K₁ K₂) (τ₁ : Path S K₁ R₁) (t : T S P Y K₂) (z : Z R₁) :
    S.run (K₁ ∪ K₂) (τ₁.1 ++ t.path) = some (t.residual ∪ R₁) ∧
      ((T.recast (Finset.union_comm K₂ R₁)
          (T.frame hP t (Finset.disjoint_of_subset_right (S.run_sub τ₁.2) hd.symm) z)).after
          (τ₁.lift hd)).path = τ₁.1 ++ t.path ∧
      ((T.recast (Finset.union_comm K₂ R₁)
          (T.frame hP t (Finset.disjoint_of_subset_right (S.run_sub τ₁.2) hd.symm) z)).after
          (τ₁.lift hd)).residual = t.residual ∪ R₁ ∧
      ((T.recast (Finset.union_comm K₂ R₁)
          (T.frame hP t (Finset.disjoint_of_subset_right (S.run_sub τ₁.2) hd.symm) z)).after
          (τ₁.lift hd)).stranded = t.stranded ∧
      (isFault t = true → P.admits (t.residual ∪ R₁) t.stranded) := by
  have h₂ : Disjoint K₂ R₁ := Finset.disjoint_of_subset_right (S.run_sub τ₁.2) hd.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := run_path (S := S) t
    rw [S.run_append, S.run_frame hd τ₁.2, Option.bind_some, Finset.union_comm R₁ K₂,
      S.run_frame h₂ h]
  · cases t <;> simp only [T.frame, T.after, T.recast_normal, T.recast_refuse, T.recast_fault,
      T.recast_diverge, T.path, Path.comp, Path.lift]
  · cases t <;> simp only [T.frame, T.after, T.recast_normal, T.recast_refuse, T.recast_fault,
      T.recast_diverge, T.residual]
  · cases t <;> simp only [T.frame, T.after, T.recast_normal, T.recast_refuse, T.recast_fault,
      T.recast_diverge, T.stranded]
  · intro h
    exact hP _ _ _ (admits_of_isFault t h)
      (Finset.disjoint_of_subset_left t.residual_sub h₂)

/-- The reference fault (report section 2.2): a frame-stable policy with `P ∅ ∅` admits the
empty stranded set at each live set. -/
theorem fault_reference (hP : FrameStable P) (h0 : P.admits ∅ ∅) (K : Finset L) :
    P.admits K ∅ := by
  have h := hP ∅ ∅ K h0 (Finset.disjoint_empty_left K)
  rwa [Finset.empty_union] at h

/-- The disjointness premise of `run_concat` is needed: two disposals of one label do not run
from the union of their footprints. -/
theorem concat_needs_disjoint :
    ¬ ∀ (K₁ K₂ R₁ R₂ : Finset Unit) (τ₁ : Path ud K₁ R₁) (τ₂ : Path ud K₂ R₂),
      ud.run (K₁ ∪ K₂) (τ₁.1 ++ τ₂.1) = some (R₁ ∪ R₂) := by
  intro h
  have := h {()} {()} ∅ ∅ ⟨[.dispose ()], by decide⟩ ⟨[.dispose ()], by decide⟩
  revert this
  decide

/-- Every literal answer runs from the joint footprint to its residual. -/
theorem evalν_legal (hP : FrameStable P) (t : Tree) (Φ : Interpν S P Bun ν) :
    S.run ν.H (evalν hP t Φ).path = some (evalν hP t Φ).residual :=
  run_path _

/-- The policy admits the stranded set of each faulting literal answer at its residual. -/
theorem evalν_fault_admitted (hP : FrameStable P) (t : Tree) (Φ : Interpν S P Bun ν)
    (h : isFault (evalν hP t Φ) = true) :
    P.admits (evalν hP t Φ).residual (evalν hP t Φ).stranded :=
  admits_of_isFault _ h

/-! ## Unfolding lemmas -/

/-- The normal packet of an output. -/
def out {H : Finset L} : T S P (Out Bun ν) H → Option (Pk Bun ν)
  | .normal _ _ p => some p
  | _ => none

theorem out_recast {H H' : Finset L} (h : H = H') (t : T S P (Out Bun ν) H) :
    out (T.recast h t) = out t := by
  subst h
  rfl

theorem path_after {Y : Fam L} {H K : Finset L} (τ : Path S H K) (t : T S P Y K) :
    (t.after τ).path = τ.1 ++ t.path := by
  cases t <;> rfl

theorem residual_after {Y : Fam L} {H K : Finset L} (τ : Path S H K) (t : T S P Y K) :
    (t.after τ).residual = t.residual := by
  cases t <;> rfl

theorem stranded_after {Y : Fam L} {H K : Finset L} (τ : Path S H K) (t : T S P Y K) :
    (t.after τ).stranded = t.stranded := by
  cases t <;> rfl

theorem out_after {H K : Finset L} (τ : Path S H K) (t : T S P (Out Bun ν) K) :
    out (t.after τ) = out t := by
  cases t <;> rfl

/-- A normal first body: the follow-up runs after the lifted path. -/
theorem enter_normal (hP : FrameStable P) {Y Z : Fam L} (x : Ident) {K : Finset L}
    (τ : Path S (ν.K x) K) (y : Y K) (k : ∀ K, Y K → T S P Z (K ∪ ν.K x.other)) :
    enter hP x (.normal K τ y) k = T.recast (ν.joint x) ((k K y).after (τ.lift (ν.disj x))) :=
  rfl

/-- A faulting first body: control stops, and the other capture joins the residual as a frame. -/
theorem enter_fault (hP : FrameStable P) {Y Z : Fam L} (x : Ident) {K X : Finset L}
    (hX : P.admits K X) (τ : Path S (ν.K x) K) (k : ∀ K, Y K → T S P Z (K ∪ ν.K x.other)) :
    enter hP x (.fault K X hX τ) k = T.recast (ν.joint x) (.fault (K ∪ ν.K x.other) X
      (hP _ _ _ hX (Finset.disjoint_of_subset_left (S.run_sub τ.2) (ν.disj x)))
      (τ.lift (ν.disj x))) :=
  rfl

/-- A second entry keeps the word of its body. -/
theorem close_path (hP : FrameStable P) {Y : Fam L} (x : Ident) {G : Finset L}
    (hd : Disjoint (ν.K x) G) (b : T S P Y (ν.K x)) (f : ∀ K, Y K → Pk Bun ν) :
    (close hP x hd b f).path = b.path := by
  rw [close, path_recast]
  cases b <;> rfl

/-- A second entry adds the first residual to the residual of its body. -/
theorem close_residual (hP : FrameStable P) {Y : Fam L} (x : Ident) {G : Finset L}
    (hd : Disjoint (ν.K x) G) (b : T S P Y (ν.K x)) (f : ∀ K, Y K → Pk Bun ν) :
    (close hP x hd b f).residual = b.residual ∪ G := by
  rw [close, residual_recast]
  cases b <;> rfl

/-- A second entry keeps the stranded set of its body. -/
theorem close_stranded (hP : FrameStable P) {Y : Fam L} (x : Ident) {G : Finset L}
    (hd : Disjoint (ν.K x) G) (b : T S P Y (ν.K x)) (f : ∀ K, Y K → Pk Bun ν) :
    (close hP x hd b f).stranded = b.stranded := by
  rw [close, stranded_recast]
  cases b <;> rfl

/-- A second entry returns the packet of a normal body and no packet otherwise. -/
theorem close_out (hP : FrameStable P) {Y : Fam L} (x : Ident) {G : Finset L}
    (hd : Disjoint (ν.K x) G) (b : T S P Y (ν.K x)) (f : ∀ K, Y K → Pk Bun ν) :
    out (close hP x hd b f) = match b with
      | .normal K _ y => some (f K y)
      | _ => none := by
  rw [close, out_recast]
  cases b <;> rfl

/-! ## Pins -/

/-- `i.F` then `j.D`, both normal: the word is `w_i ++ w_j`, the residual is `A i`, and the
packet has both replies in order and the bundle of `i.F`. -/
theorem pin_two_normal (hP : FrameStable P) (Φ : Interpν S P Bun ν)
    (τi : Path S (ν.K .i) (ν.A .i)) (b : Bool) (κ : Bun (ν.A .i)) (τj : Path S (ν.K .j) ∅)
    (hi : Φ.iF = .normal _ τi ⟨rfl, b, κ⟩) (hj : Φ.jD = .normal _ τj ⟨rfl, ()⟩) :
    (evalν hP (.enterF .i (some .D) (some .D)) Φ).path = τi.1 ++ τj.1 ∧
      (evalν hP (.enterF .i (some .D) (some .D)) Φ).residual = ν.A .i ∧
      out (evalν hP (.enterF .i (some .D) (some .D)) Φ) =
        some ⟨[.bool b, .unit], some κ, none, []⟩ := by
  simp only [evalν, Interpν.bodyF]
  rw [hi, enter_normal]
  simp only [branch, ite_self, follow]
  rw [path_recast, residual_recast, out_recast, path_after, residual_after, out_after,
    close_path, close_residual, close_out]
  dsimp only [Ident.other, Interpν.bodyD]
  rw [hj]
  exact ⟨rfl, Finset.empty_union _, rfl⟩

/-- A later refusal keeps the earlier word, and the residual keeps the earlier residual `A i` as
a frame. -/
theorem pin_later_refuse (hP : FrameStable P) (Φ : Interpν S P Bun ν)
    (τi : Path S (ν.K .i) (ν.A .i)) (b : Bool) (κ : Bun (ν.A .i)) (R : Finset L)
    (τj : Path S (ν.K .j) R)
    (hi : Φ.iF = .normal _ τi ⟨rfl, b, κ⟩) (hj : Φ.jD = .refuse R τj) :
    (evalν hP (.enterF .i (some .D) (some .D)) Φ).path = τi.1 ++ τj.1 ∧
      (evalν hP (.enterF .i (some .D) (some .D)) Φ).residual = R ∪ ν.A .i ∧
      β (evalν hP (.enterF .i (some .D) (some .D)) Φ) = .refuse ∧
      out (evalν hP (.enterF .i (some .D) (some .D)) Φ) = none := by
  simp only [evalν, Interpν.bodyF]
  rw [hi, enter_normal]
  simp only [branch, ite_self, follow]
  rw [path_recast, residual_recast, out_recast, β_recast, path_after, residual_after,
    out_after, β_after, close_path, close_residual, close_out, β_close]
  dsimp only [Ident.other, Interpν.bodyD]
  rw [hj]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A later fault keeps the earlier word and its own stranded set, and the residual keeps the
earlier residual `A i` as a frame. -/
theorem pin_later_fault (hP : FrameStable P) (Φ : Interpν S P Bun ν)
    (τi : Path S (ν.K .i) (ν.A .i)) (b : Bool) (κ : Bun (ν.A .i)) (R X : Finset L)
    (hX : P.admits R X) (τj : Path S (ν.K .j) R)
    (hi : Φ.iF = .normal _ τi ⟨rfl, b, κ⟩) (hj : Φ.jD = .fault R X hX τj) :
    (evalν hP (.enterF .i (some .D) (some .D)) Φ).path = τi.1 ++ τj.1 ∧
      (evalν hP (.enterF .i (some .D) (some .D)) Φ).residual = R ∪ ν.A .i ∧
      (evalν hP (.enterF .i (some .D) (some .D)) Φ).stranded = X ∧
      β (evalν hP (.enterF .i (some .D) (some .D)) Φ) = .fault := by
  simp only [evalν, Interpν.bodyF]
  rw [hi, enter_normal]
  simp only [branch, ite_self, follow]
  rw [path_recast, residual_recast, stranded_recast, β_recast, path_after, residual_after,
    stranded_after, β_after, close_path, close_residual, close_stranded, β_close]
  dsimp only [Ident.other, Interpν.bodyD]
  rw [hj]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A first fault at `i.F` stops control: the word is `w_i`, the stranded set stays, and the
capture of `j` stays in the residual as a frame. -/
theorem pin_first_fault (hP : FrameStable P) (Φ : Interpν S P Bun ν) (kt kf : Option Op)
    (R X : Finset L) (hX : P.admits R X) (τi : Path S (ν.K .i) R)
    (hi : Φ.iF = .fault R X hX τi) :
    (evalν hP (.enterF .i kt kf) Φ).path = τi.1 ∧
      (evalν hP (.enterF .i kt kf) Φ).residual = R ∪ ν.K .j ∧
      (evalν hP (.enterF .i kt kf) Φ).stranded = X := by
  simp only [evalν, Interpν.bodyF]
  rw [hi, enter_fault, path_recast, residual_recast, stranded_recast]
  exact ⟨rfl, rfl, rfl⟩

/-- A return after a normal `i.F`: the word is `w_i`, the capture of `j` stays live, and the
packet keeps the bundle and the suspension of `j`. -/
theorem pin_early_return (hP : FrameStable P) (Φ : Interpν S P Bun ν)
    (τi : Path S (ν.K .i) (ν.A .i)) (b : Bool) (κ : Bun (ν.A .i))
    (hi : Φ.iF = .normal _ τi ⟨rfl, b, κ⟩) :
    (evalν hP (.enterF .i none none) Φ).path = τi.1 ∧
      (evalν hP (.enterF .i none none) Φ).residual = ν.A .i ∪ ν.K .j ∧
      out (evalν hP (.enterF .i none none) Φ) = some ⟨[.bool b], some κ, none, [.j]⟩ := by
  simp only [evalν, Interpν.bodyF]
  rw [hi, enter_normal, path_recast, residual_recast, out_recast, path_after, residual_after,
    out_after]
  simp only [branch, ite_self, follow]
  exact ⟨List.append_nil _, rfl, rfl⟩

/-- An immediate return: the empty word, the joint footprint, and both suspensions in custody. -/
theorem pin_ret (hP : FrameStable P) (Φ : Interpν S P Bun ν) :
    (evalν hP .ret Φ).path = [] ∧ (evalν hP .ret Φ).residual = ν.H ∧
      out (evalν hP .ret Φ) = some ⟨[], none, none, [.i, .j]⟩ :=
  ⟨rfl, rfl, rfl⟩

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.Val.disj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.Val.disj

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.Val.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.Val.joint

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.Val.apart_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.Val.apart_of

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.PayF.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.PayF.sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.PayD.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.PayD.sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.β_recast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.β_recast

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.β_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.β_after

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.β_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.β_enter

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.β_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.β_close

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.α_get_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.α_get_F

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.α_get_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.α_get_D

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.forget_enterA_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.forget_enterA_F

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.forget_enterA_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.forget_enterA_D

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.replies_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.replies_snoc

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.shadow_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.shadow_follow

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.shadow

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.run_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.run_path

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.admits_of_isFault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.admits_of_isFault

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.path_recast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.path_recast

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.residual_recast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.residual_recast

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.stranded_recast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.stranded_recast

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.run_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.run_concat

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.disjoint_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.disjoint_concat

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.fault_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.fault_reference

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.concat_needs_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.concat_needs_disjoint

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.evalν_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.evalν_legal

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.evalν_fault_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.evalν_fault_admitted

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.out_recast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.out_recast

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.path_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.path_after

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.residual_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.residual_after

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.stranded_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.stranded_after

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.out_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.out_after

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.enter_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.enter_normal

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.enter_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.enter_fault

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.close_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.close_path

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.close_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.close_residual

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.close_stranded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.close_stranded

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.close_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.close_out

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.pin_two_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.pin_two_normal

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.pin_later_refuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.pin_later_refuse

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.pin_later_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.pin_later_fault

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.pin_first_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.pin_first_fault

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.pin_early_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.pin_early_return

/-- info: 'Minerva.Affect.TrajectoryTwoPortCapture.pin_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortCapture.pin_ret

end Minerva.Affect.TrajectoryTwoPortCapture
