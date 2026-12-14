import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# The printed dependent extension laws have no finite powerset model

Vákár's Definition 3.2 (arXiv:1512.08009v2) prints three requirements on a
dependent Kleisli extension. The unit law evaluates an extension at a singleton
profile. The composition law compares an extension along a kernel with the
extension of the pulled back body over the pulled back motive. The agreement law
identifies the extension with ordinary Kleisli extension when the motive is
constant.

`PrintedLaws` records exactly those three requirements at one world, with an
empty trailing context and a free motive. The extension operation is data. It is
supplied for every value family over every finite profile type, as the printed
definition demands. The structure uses no naturality, no dependent kernel, no
tail law, and no identity type.

`no_printed_laws` proves that the structure is uninhabited. The witness is the
finite counterexample report. One exceptional profile carries an
empty fiber. Two singleton bodies then reach the full profile by two ordinary
decompositions. The first decomposition avoids the exceptional profile, so
agreement and composition compute the two results apart. The second
decomposition passes through the exceptional profile, where both bodies become
empty, so composition identifies the same two results.

The theorem settles the fixed model question negatively. Erratic choice of the
extension operation is impossible here, not merely dubious. No repair of a
single formula can help, because the statement quantifies over the whole choice
of extension operations. The three laws are jointly inconsistent. The module
names no single law that every candidate must fail.

`MinervaOrder.VakarPowerset.no_finite_extension` is a separate no-go. It uses
ordinary powerset value families whose fibers are subsets of `Unit`, and its
law set replaces agreement by a typing law: a section stays inside its family
whenever the body does. The empty result there comes from that typing law.
Here the fibers are arbitrary types, the empty result comes from an empty
fiber, and the law set is exactly the three printed laws. Neither statement
implies the other.
-/

namespace MinervaOrder.FutureEvidence.Printed

/-- The pulled back body at a source value lands in the fiber over the kernel
image of that value. This is the exact index equation the composition law needs. -/
theorem pullback_fiber {X X' : Type} [DecidableEq X] (D : Finset X → Type)
    (k : X' → Finset X) (x : X') : D (k x) = D (Finset.biUnion {x} k) := by
  rw [Finset.singleton_biUnion]

/-- The three printed laws for dependent Kleisli extension on the finite
powerset monad, at one world, with an empty trailing context and free motives.

`ext` is the extension operation. It is data, given for every finite profile
type and every value family over its profiles. `unit` is the printed unit law.
`comp` is the printed composition law along an ordinary kernel, with the index
cast made exact. `agree` is the printed agreement with ordinary Kleisli
extension, stated for a constant motive, where ordinary extension is union. -/
structure PrintedLaws where
  /-- The dependent extension operation for a value family and a singleton body. -/
  ext : ∀ {X : Type} [Fintype X] [DecidableEq X] (D : Finset X → Type)
      (_u : ∀ x : X, Finset (D {x})) (S : Finset X), Finset (D S)
  /-- The unit law. Extension at a singleton profile returns the body. -/
  unit : ∀ {X : Type} [Fintype X] [DecidableEq X] (D : Finset X → Type)
      (u : ∀ x : X, Finset (D {x})) (x : X), ext D u {x} = u x
  /-- The composition law along an ordinary kernel `k`. Ordinary Kleisli
  extension of `k` sends `T` to `T.biUnion k`. The pulled back family is
  `fun T => D (T.biUnion k)`, and the pulled back body carries the exact
  index cast supplied by `pullback_fiber`. -/
  comp : ∀ {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
      (D : Finset X → Type) (u : ∀ x : X, Finset (D {x}))
      (k : X' → Finset X) (T : Finset X'),
      ext D u (T.biUnion k)
        = ext (fun T' => D (T'.biUnion k))
            (fun x => cast (congrArg Finset (pullback_fiber D k x)) (ext D u (k x))) T
  /-- Agreement with ordinary Kleisli extension on a constant motive. -/
  agree : ∀ {X : Type} [Fintype X] [DecidableEq X] (K : Type) [DecidableEq K]
      (u : ∀ _ : X, Finset K) (S : Finset X),
      ext (fun _ => K) u S = S.biUnion u

/-- An index cast of finite sets preserves inhabitation. -/
theorem nonempty_cast {α β : Type} (h : α = β) (t : Finset α) :
    (cast (congrArg Finset h) t).Nonempty ↔ t.Nonempty := by
  subst h
  exact Iff.rfl

/-- Agreement transported along an equality of families. Function
extensionality identifies a pointwise constant family with the literal constant
family, so no additional law is needed. -/
theorem agree_nonempty (L : PrintedLaws) {X : Type} [Fintype X] [DecidableEq X]
    (Dx : Finset X → Type) (h : Dx = fun _ => Unit)
    (u : ∀ x : X, Finset (Dx {x})) (S : Finset X) :
    (L.ext Dx u S).Nonempty ↔ ∃ x ∈ S, (u x).Nonempty := by
  subst h
  rw [L.agree Unit u S]
  exact Finset.biUnion_nonempty

/-- The exceptional profile of the counterexample. -/
def bad : Finset (Fin 3) := {0, 2}

/-- The value family. Its fiber is empty exactly over the exceptional profile. -/
def fam (S : Finset (Fin 3)) : Type := if S = bad then Empty else Unit

/-- The fiber over the exceptional profile is empty. -/
theorem isEmpty_fam_bad : IsEmpty (fam bad) := by
  show IsEmpty (if bad = bad then Empty else Unit)
  rw [if_pos rfl]
  infer_instance

/-- No singleton profile is the exceptional profile. -/
theorem singleton_ne_bad (x : Fin 3) : ({x} : Finset (Fin 3)) ≠ bad := by
  revert x
  decide

/-- The unique element of a fiber over an ordinary profile. -/
def point {S : Finset (Fin 3)} (h : S ≠ bad) : fam S := by
  show (if S = bad then Empty else Unit)
  rw [if_neg h]
  exact ⟨⟩

/-- The everywhere empty singleton body. -/
def body0 : ∀ x : Fin 3, Finset (fam {x}) := fun _ => ∅

/-- The singleton body that emits one result at the first element. -/
def body1 : ∀ x : Fin 3, Finset (fam {x}) :=
  fun x => if x = 0 then {point (singleton_ne_bad x)} else ∅

/-- Every extension is empty over the exceptional profile, whatever the body,
because that fiber has no element at all. -/
theorem ext_bad (L : PrintedLaws) (u : ∀ x : Fin 3, Finset (fam {x})) :
    L.ext fam u bad = ∅ := by
  haveI := isEmpty_fam_bad
  exact Finset.eq_empty_of_isEmpty _

/-- The first ordinary kernel. It splits the first two elements. -/
def kerJ : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0} else {1}

/-- The second ordinary kernel. It adjoins the last element. -/
def kerK : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}

/-- The third ordinary kernel. It passes through the exceptional profile. -/
def kerL : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then bad else {1}

/-- Composition and agreement over a kernel whose whole image avoids the
exceptional profile. The pulled back family is then pointwise `Unit`, so
ordinary union computes the extension over the kernel image. -/
theorem route (L : PrintedLaws) (u : ∀ x : Fin 3, Finset (fam {x}))
    (k : Fin 2 → Finset (Fin 3)) (hk : ∀ T : Finset (Fin 2), T.biUnion k ≠ bad)
    (T : Finset (Fin 2)) :
    (L.ext fam u (T.biUnion k)).Nonempty ↔ ∃ x ∈ T, (L.ext fam u (k x)).Nonempty := by
  have hfam : (fun T' : Finset (Fin 2) => fam (T'.biUnion k)) = fun _ => Unit :=
    funext fun T' => if_neg (hk T')
  rw [L.comp fam u k T, agree_nonempty L _ hfam]
  exact exists_congr fun x =>
    and_congr_right fun _ => nonempty_cast (pullback_fiber fam k x) _

/-- The binary form of `route` over the full source profile. -/
theorem route_pair (L : PrintedLaws) (u : ∀ x : Fin 3, Finset (fam {x}))
    (k : Fin 2 → Finset (Fin 3)) (hk : ∀ T : Finset (Fin 2), T.biUnion k ≠ bad) :
    (L.ext fam u ((Finset.univ : Finset (Fin 2)).biUnion k)).Nonempty
      ↔ (L.ext fam u (k 0)).Nonempty ∨ (L.ext fam u (k 1)).Nonempty := by
  rw [route L u k hk Finset.univ]
  constructor
  · rintro ⟨x, -, hx⟩
    revert hx
    fin_cases x
    · exact Or.inl
    · exact Or.inr
  · rintro (h | h)
    · exact ⟨0, Finset.mem_univ _, h⟩
    · exact ⟨1, Finset.mem_univ _, h⟩

/-- The first kernel avoids the exceptional profile. -/
theorem kerJ_avoids : ∀ T : Finset (Fin 2), T.biUnion kerJ ≠ bad := by decide

/-- The second kernel avoids the exceptional profile. -/
theorem kerK_avoids : ∀ T : Finset (Fin 2), T.biUnion kerK ≠ bad := by decide

/-- The first kernel reaches the first two elements. -/
theorem kerJ_image : (Finset.univ : Finset (Fin 2)).biUnion kerJ = ({0, 1} : Finset (Fin 3)) := by
  decide

/-- The second kernel reaches every element. -/
theorem kerK_image : (Finset.univ : Finset (Fin 2)).biUnion kerK = ({0, 1, 2} : Finset (Fin 3)) := by
  decide

/-- The third kernel also reaches every element. -/
theorem kerL_image : (Finset.univ : Finset (Fin 2)).biUnion kerL = ({0, 1, 2} : Finset (Fin 3)) := by
  decide

/-- The first route computes the full extension of the empty body as empty. -/
theorem full_body0 (L : PrintedLaws) :
    ¬ (L.ext fam body0 ({0, 1, 2} : Finset (Fin 3))).Nonempty := by
  have hJ := route_pair L body0 kerJ kerJ_avoids
  have hK := route_pair L body0 kerK kerK_avoids
  rw [kerJ_image] at hJ
  rw [kerK_image] at hK
  intro hfull
  rcases hK.mp hfull with h | h
  · show False
    have h01 : (kerK 0) = ({0, 1} : Finset (Fin 3)) := by decide
    rw [h01] at h
    rcases hJ.mp h with h' | h'
    · have h0 : (kerJ 0) = ({(0 : Fin 3)} : Finset (Fin 3)) := by decide
      rw [h0, L.unit fam body0 0] at h'
      exact absurd h' (by simp [body0])
    · have h1 : (kerJ 1) = ({(1 : Fin 3)} : Finset (Fin 3)) := by decide
      rw [h1, L.unit fam body0 1] at h'
      exact absurd h' (by simp [body0])
  · have h2 : (kerK 1) = ({(2 : Fin 3)} : Finset (Fin 3)) := by decide
    rw [h2, L.unit fam body0 2] at h
    exact absurd h (by simp [body0])

/-- The first route computes the full extension of the signalling body as
inhabited. -/
theorem full_body1 (L : PrintedLaws) :
    (L.ext fam body1 ({0, 1, 2} : Finset (Fin 3))).Nonempty := by
  have hJ := route_pair L body1 kerJ kerJ_avoids
  have hK := route_pair L body1 kerK kerK_avoids
  rw [kerJ_image] at hJ
  rw [kerK_image] at hK
  refine hK.mpr (Or.inl ?_)
  have h01 : (kerK 0) = ({0, 1} : Finset (Fin 3)) := by decide
  rw [h01]
  refine hJ.mpr (Or.inl ?_)
  have h0 : (kerJ 0) = ({(0 : Fin 3)} : Finset (Fin 3)) := by decide
  rw [h0, L.unit fam body1 0]
  exact ⟨point (singleton_ne_bad 0), by simp [body1]⟩

/-- The second route identifies the two full extensions. Both pulled back bodies
are empty, at the exceptional profile by the empty fiber and at the other source
value by the unit law, so the composition law applies the same extension function
to the same argument. -/
theorem full_agree (L : PrintedLaws) :
    (L.ext fam body0 ({0, 1, 2} : Finset (Fin 3))).Nonempty
      ↔ (L.ext fam body1 ({0, 1, 2} : Finset (Fin 3))).Nonempty := by
  have hbodies :
      (fun x : Fin 2 =>
          cast (congrArg Finset (pullback_fiber fam kerL x)) (L.ext fam body0 (kerL x)))
        = fun x : Fin 2 =>
          cast (congrArg Finset (pullback_fiber fam kerL x)) (L.ext fam body1 (kerL x)) := by
    refine funext fun x => ?_
    have hx : L.ext fam body0 (kerL x) = L.ext fam body1 (kerL x) := by
      fin_cases x
      · show L.ext fam body0 bad = L.ext fam body1 bad
        rw [ext_bad L body0, ext_bad L body1]
      · show L.ext fam body0 {1} = L.ext fam body1 {1}
        rw [L.unit fam body0 1, L.unit fam body1 1]
        simp [body0, body1]
    rw [hx]
  have key :
      (L.ext fam body0 ((Finset.univ : Finset (Fin 2)).biUnion kerL)).Nonempty
        ↔ (L.ext fam body1 ((Finset.univ : Finset (Fin 2)).biUnion kerL)).Nonempty := by
    rw [L.comp fam body0 kerL Finset.univ, L.comp fam body1 kerL Finset.univ, hbodies]
  rw [kerL_image] at key
  exact key

/-- The three printed laws have no simultaneous model. -/
theorem no_printed_laws : IsEmpty PrintedLaws := by
  refine ⟨fun L => ?_⟩
  exact full_body0 L ((full_agree L).mpr (full_body1 L))

end MinervaOrder.FutureEvidence.Printed

/-- info: 'MinervaOrder.FutureEvidence.Printed.pullback_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.pullback_fiber

/-- info: 'MinervaOrder.FutureEvidence.Printed.nonempty_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.nonempty_cast

/-- info: 'MinervaOrder.FutureEvidence.Printed.agree_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.agree_nonempty

/-- info: 'MinervaOrder.FutureEvidence.Printed.bad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.bad

/-- info: 'MinervaOrder.FutureEvidence.Printed.fam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.fam

/-- info: 'MinervaOrder.FutureEvidence.Printed.isEmpty_fam_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.isEmpty_fam_bad

/-- info: 'MinervaOrder.FutureEvidence.Printed.singleton_ne_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.singleton_ne_bad

/-- info: 'MinervaOrder.FutureEvidence.Printed.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.point

/-- info: 'MinervaOrder.FutureEvidence.Printed.body0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.body0

/-- info: 'MinervaOrder.FutureEvidence.Printed.body1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.body1

/-- info: 'MinervaOrder.FutureEvidence.Printed.ext_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.ext_bad

/-- info: 'MinervaOrder.FutureEvidence.Printed.kerJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.kerJ

/-- info: 'MinervaOrder.FutureEvidence.Printed.kerK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.kerK

/-- info: 'MinervaOrder.FutureEvidence.Printed.kerL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.kerL

/-- info: 'MinervaOrder.FutureEvidence.Printed.route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.route

/-- info: 'MinervaOrder.FutureEvidence.Printed.route_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.route_pair

/-- info: 'MinervaOrder.FutureEvidence.Printed.kerJ_avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.kerJ_avoids

/-- info: 'MinervaOrder.FutureEvidence.Printed.kerK_avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.kerK_avoids

/-- info: 'MinervaOrder.FutureEvidence.Printed.kerJ_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.kerJ_image

/-- info: 'MinervaOrder.FutureEvidence.Printed.kerK_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.kerK_image

/-- info: 'MinervaOrder.FutureEvidence.Printed.kerL_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.kerL_image

/-- info: 'MinervaOrder.FutureEvidence.Printed.full_body0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.full_body0

/-- info: 'MinervaOrder.FutureEvidence.Printed.full_body1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.full_body1

/-- info: 'MinervaOrder.FutureEvidence.Printed.full_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.full_agree

/-- info: 'MinervaOrder.FutureEvidence.Printed.no_printed_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Printed.no_printed_laws
