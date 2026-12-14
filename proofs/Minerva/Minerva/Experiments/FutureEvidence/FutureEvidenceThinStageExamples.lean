import Minerva.Experiments.FutureEvidence.FutureEvidenceThinStage
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Pins for the thin stage judgment

The pins use the world `0 ⟶ 1` and the profiles of `FutureEvidenceDiscardChart`, except `dup`,
which holds at every preorder. Each profile is the denotation of a stage term (`denote_p1`,
`denote_p2`, `denote_p3`, `denote_merge`).

- P1 is the return of the current value; P3 is the seed of `true` born after the arrow. Both
  are well formed, admitted and accepted (`p1_admitted`, `p3_admitted`).
- P2 is the union of the terms of P1 and P3. The merge profile is the union of the returns of
  `false` and `true`. Both are rejected by `Admit`, since the two sides disagree on a row, and
  by the exact rule, since the denotation is not thin (`p2_rejected`, `merge_rejected`).
- The coalescing producer of R:254-262: bind the merge term to the constant return of the unit
  value. Its denotation is the return of the unit value (`denote_coalesce`). It is well formed,
  it is not admitted (its producer is the merge term) and the exact rule accepts it
  (`coalesce_separates`). So `Admit` is strictly smaller than the exact rule.
- A return bound and used twice, `let x ← ret a in ret (x, x)`, is admitted and thin at every
  preorder and every value (`dup_admitted`, `dup_thin`). Two uses of one value do not make
  two outcomes (R:252).
- The seed term of P2 denotes P2 and is not admitted (`p2_reify_not_admitted`): seed unions
  are complete for every profile, and admission needs thinness.
- The union, map and zero rules admit positive cases (`union_admitted`, `map_admitted`,
  `zero_admitted`).
- `splitK` is a natural record whose entry at the anchor is the union of two unequal returns.
  Bound to zero, the bind is well formed with an admitted producer and is not admitted, since
  one entry is not admitted; its denotation is empty and the exact rule accepts it
  (`bind_entry_not_admitted`). Bound to the term of P1, the bind is well formed and the exact rule
  rejects it, with the witness `false` and `true` at the anchor (`bind_rejected`).
- `junk` binds the merge term to a record that is not natural. It is not well formed, its total
  denotation is the empty profile, it is not admitted, and the exact rule rejects it
  (`junk_illformed`). The denotation of such a term has no meaning; `Admit` fails and the
  exact rule rejects it.
- The bridge `denote_bind_eq_extend` at the producer P3 with the unit `thinUnit injection`, for
  a record of seed terms and for a record of returns (`bridge_instance`, `bridge_ret`). At a
  producer that returns P3, with the identity of `thinDiagram injection` as `θ`, the value of
  `θ` at the producer is P3, which is not a return (`bridge_delayed`). The seed records come
  from `reads_exists`.

Placement. A research leaf of `Minerva.Experiments.FutureEvidence` after
`FutureEvidenceThinStage`; its namespace is `Minerva.Experiments.FutureEvidence.ThinStageExamples`.
-/

namespace Minerva.Experiments.FutureEvidence.ThinStageExamples

open MinervaOrder.FutureEvidence
open CategoryTheory DiscardChart ThinStage Seeds
open MinervaOrder.RestrictedEvidence.Examples (World step merging stable)

/-! ## The pins as terms -/

/-- P1: the return of the current value. -/
def termP1 : Term injection 0 := Term.ret (B := injection) (c := 0) ()

/-- The seed of `true`, born after the arrow. -/
def lateSeed : Seed injection (0 : World) := ⟨1, leOfHom step, true⟩

/-- P3: the seed of `true`. -/
def termP3 : Term injection 0 := Term.seed lateSeed

/-- P2: the union of P1 and P3. -/
def termP2 : Term injection 0 := Term.union termP1 termP3

/-- The merge term: the union of the returns of `false` and `true`. -/
def termMerge : Term merging 0 :=
  Term.union (Term.ret (B := merging) (c := 0) false) (Term.ret (B := merging) (c := 0) true)

theorem denote_p1 : denote termP1 = p1 := rfl

theorem denote_p3 : denote termP3 = p3 := by
  apply Behavior.ext_mem
  intro d f b
  change b ∈ lateSeed.trajectory.app f ↔ b ∈ (late true).app f
  rw [Seed.mem_trajectory]
  simp only [late]
  split_ifs with h
  · rw [Finset.mem_singleton]
    exact ⟨fun ⟨_, same⟩ => same.symm, fun same => ⟨h, same.symm⟩⟩
  · exact ⟨fun ⟨k, _⟩ => absurd k h, fun member => absurd member (Finset.notMem_empty _)⟩

theorem denote_p2 : denote termP2 = p2 := by
  change (denote termP1).union (denote termP3) = p1.union (late true)
  rw [denote_p3]
  rfl

theorem denote_merge : denote termMerge = merge := rfl

/-! ## Admitted pins -/

theorem p1_admitted : WF termP1 ∧ Admit termP1 ∧ accept termP1 = true :=
  ⟨trivial, Admit.ret _, admit_accept (Admit.ret _)⟩

theorem p3_admitted : WF termP3 ∧ Admit termP3 ∧ accept termP3 = true :=
  ⟨trivial, Admit.seed _, admit_accept (Admit.seed _)⟩

/-! ## Rejected pins -/

theorem p2_not_admitted : ¬ Admit termP2 := by
  intro h
  obtain ⟨-, -, agree⟩ := admit_union_iff.mp h
  have hfalse : false ∈ (denote termP1).app step := (Behavior.pure_app_mem _ _ _).mpr rfl
  have htrue : true ∈ (denote termP3).app step := by
    rw [denote_p3, p3, late_step]
    exact Finset.mem_singleton_self _
  exact Bool.false_ne_true (agree 1 step false true hfalse htrue)

theorem p2_rejected : WF termP2 ∧ ¬ Admit termP2 ∧ accept termP2 = false :=
  ⟨⟨trivial, trivial⟩, p2_not_admitted, (accept_eq_false_iff _).mpr
    (Or.inr fun thin => p2_not_thin (denote_p2 ▸ thin))⟩

theorem merge_not_admitted : ¬ Admit termMerge := by
  intro h
  obtain ⟨-, -, agree⟩ := admit_union_iff.mp h
  have hfalse : false ∈ (denote (Term.ret (B := merging) (c := 0) false)).app (𝟙 0) := by
    change false ∈ (Behavior.pure (B := merging) (c := 0) false).app (𝟙 0)
    rw [Behavior.pure_current]
    exact Finset.mem_singleton_self _
  have htrue : true ∈ (denote (Term.ret (B := merging) (c := 0) true)).app (𝟙 0) := by
    change true ∈ (Behavior.pure (B := merging) (c := 0) true).app (𝟙 0)
    rw [Behavior.pure_current]
    exact Finset.mem_singleton_self _
  exact Bool.false_ne_true (agree 0 (𝟙 0) false true hfalse htrue)

theorem merge_rejected : WF termMerge ∧ ¬ Admit termMerge ∧ accept termMerge = false :=
  ⟨⟨trivial, trivial⟩, merge_not_admitted, (accept_eq_false_iff _).mpr (Or.inr merge_not_thin)⟩

/-! ## The coalescing producer -/

/-- `let x ← (ret false ⊔ ret true) in ret ()`: the merge term bound to the constant return of
the unit value. -/
def coalesce : Term stable 0 :=
  Term.bind termMerge fun d _ _ => Term.ret (B := stable) (c := d) ()

/-- The constant record of the coalescing producer is natural. -/
theorem coalesce_natural :
    Natural (c := (0 : World)) (A := merging)
      (fun d _ _ => denote (Term.ret (B := stable) (c := d) ())) := by
  intro d e f g a
  exact Behavior.restrict_pure _ _

theorem coalesce_wf : WF coalesce :=
  ⟨⟨trivial, trivial⟩, fun _ _ _ => trivial, coalesce_natural⟩

/-- The continuation coalesces the two producer values: the denotation is a return. -/
theorem denote_coalesce : denote coalesce = Behavior.pure (B := stable) (c := 0) () := by
  apply Behavior.ext_mem
  intro d f b
  change b ∈ (bindRecord merge _).app f ↔ _
  rw [mem_bindRecord _ _ coalesce_natural, Behavior.pure_app_mem]
  constructor
  · intro _
    rfl
  · intro _
    refine ⟨merging.map f false, ?_, ?_⟩
    · exact (CurrentGenerated.mem_union_iff _ _ _ _).mpr
        (Or.inl ((Behavior.pure_app_mem _ _ _).mpr rfl))
    · change b ∈ (Behavior.pure (B := stable) (c := d) ()).app (𝟙 d)
      rw [Behavior.pure_current]
      exact Finset.mem_singleton_self _

theorem coalesce_not_admitted : ¬ Admit coalesce :=
  fun h => merge_not_admitted (admit_bind_iff.mp h).1

theorem coalesce_accepted : accept coalesce = true := by
  rw [accept_iff_thin coalesce_wf, denote_coalesce]
  exact thin_pure _

/-- THEOREM (separation): the coalescing producer is well formed and thin, and `Admit` does not
admit it. -/
theorem coalesce_separates : WF coalesce ∧ ¬ Admit coalesce ∧ accept coalesce = true :=
  ⟨coalesce_wf, coalesce_not_admitted, coalesce_accepted⟩

/-! ## A return used twice -/

section Dup

universe u

variable {W : Type u} [Preorder W] {A : W ⥤ Type u}

/-- `let x ← ret a in ret (x, x)`. -/
def dup {c : W} (a : A.obj c) : Term (FunctorToTypes.prod A A) c :=
  Term.bind (Term.ret a) fun d _ x => Term.ret (B := FunctorToTypes.prod A A) (c := d) (x, x)

theorem dup_wf {c : W} (a : A.obj c) : WF (dup a) := by
  refine ⟨trivial, fun _ _ _ => trivial, ?_⟩
  intro d e f g x
  exact Behavior.restrict_pure _ _

theorem dup_admitted {c : W} (a : A.obj c) : Admit (dup a) :=
  Admit.bind (Admit.ret a) (fun _ _ _ => Admit.ret _) (dup_wf a).2.2

theorem dup_thin {c : W} (a : A.obj c) : Thin (denote (dup a)) :=
  admit_thin (dup_admitted a)

end Dup

/-! ## Seed terms -/

theorem p2_reify_not_admitted :
    denote (ofSeeds (reify p2)) = p2 ∧ ¬ Admit (ofSeeds (reify p2)) :=
  ⟨denote_ofSeeds_reify p2, fun h =>
    p2_not_thin (denote_ofSeeds_reify p2 ▸ admit_thin h)⟩

/-! ## Positive use of the union, map and zero rules -/

/-- The union rule: P1 with itself; the two sides agree on every row. -/
theorem union_admitted :
    WF (Term.union termP1 termP1) ∧ Admit (Term.union termP1 termP1) ∧
      accept (Term.union termP1 termP1) = true :=
  have h : Admit (Term.union termP1 termP1) := Admit.union (Admit.ret _) (Admit.ret _)
    fun _ _ _ _ ha hb => ThinMonad.thin_unique (thin_pure (A := injection) (c := 0) ()) ha hb
  ⟨admit_wf h, h, admit_accept h⟩

/-- The map rule: the identity map on the term of P3. -/
theorem map_admitted :
    Admit (Term.map (𝟙 injection) termP3) ∧ accept (Term.map (𝟙 injection) termP3) = true :=
  ⟨Admit.map _ (Admit.seed _), admit_accept (Admit.map _ (Admit.seed _))⟩

/-- The zero rule. -/
theorem zero_admitted :
    Admit (Term.zero : Term injection 0) ∧ accept (Term.zero : Term injection 0) = true :=
  ⟨Admit.zero, admit_accept Admit.zero⟩

/-! ## Bind rejections -/

/-- A natural record with a nonthin entry at the anchor: the union of the returns of the two
Booleans moved along the arrow. After the arrow both returns are the unit value. -/
def splitK : ∀ d : World, ((0 : World) ⟶ d) → injection.obj d → Term merging d :=
  fun d f _ => Term.union (Term.ret (B := merging) (c := d) (merging.map f false))
    (Term.ret (B := merging) (c := d) (merging.map f true))

theorem splitK_natural : Natural (fun d f a => denote (splitK d f a)) := by
  intro d e f g a
  change ((Behavior.pure (merging.map f false)).union (Behavior.pure (merging.map f true))).restrict
      g = (Behavior.pure (merging.map (f ≫ g) false)).union
        (Behavior.pure (merging.map (f ≫ g) true))
  rw [Behavior.restrict_union, Behavior.restrict_pure, Behavior.restrict_pure,
    merging.map_comp_apply, merging.map_comp_apply]

/-- The entry of `splitK` at the anchor is not admitted: its two sides disagree now. -/
theorem splitK_entry_not_admitted : ¬ Admit (splitK 0 (𝟙 0) ()) := by
  intro h
  obtain ⟨-, -, agree⟩ := admit_union_iff.mp h
  have hfalse : merging.map (𝟙 0) false ∈
      (denote (Term.ret (B := merging) (c := 0) (merging.map (𝟙 0) false))).app (𝟙 0) := by
    change _ ∈ (Behavior.pure (B := merging) (c := 0) _).app (𝟙 0)
    rw [Behavior.pure_current]
    exact Finset.mem_singleton_self _
  have htrue : merging.map (𝟙 0) true ∈
      (denote (Term.ret (B := merging) (c := 0) (merging.map (𝟙 0) true))).app (𝟙 0) := by
    change _ ∈ (Behavior.pure (B := merging) (c := 0) _).app (𝟙 0)
    rw [Behavior.pure_current]
    exact Finset.mem_singleton_self _
  have same := agree 0 (𝟙 0) _ _ hfalse htrue
  rw [merging.map_id_apply, merging.map_id_apply] at same
  exact Bool.false_ne_true same

/-- The bind of zero with `splitK`. -/
def zeroBind : Term merging 0 := Term.bind (Term.zero : Term injection 0) splitK

/-- The bind rule needs every record entry admitted: an admitted producer and one entry that
is not admitted give no admission. The producer is empty, so the denotation is empty and the
exact rule accepts. The judgment is sufficient, not complete: this is a second well-formed term
on which `Admit` and `accept` differ. -/
theorem bind_entry_not_admitted :
    WF zeroBind ∧ Admit (Term.zero : Term injection 0) ∧ ¬ Admit (splitK 0 (𝟙 0) ()) ∧
      ¬ Admit zeroBind ∧ accept zeroBind = true := by
  have wf : WF zeroBind := ⟨trivial, fun _ _ _ => ⟨trivial, trivial⟩, splitK_natural⟩
  refine ⟨wf, Admit.zero, splitK_entry_not_admitted,
    fun h => splitK_entry_not_admitted ((admit_bind_iff.mp h).2.1 0 (𝟙 0) ()), ?_⟩
  rw [accept_iff_thin wf]
  intro d f
  apply Finset.card_le_one.mpr
  intro x hx
  obtain ⟨a, ha, -⟩ := (mem_bindRecord _ _ splitK_natural f x).mp hx
  exact absurd ha (Finset.notMem_empty _)

/-- The bind of the term of P1 with `splitK`. -/
def splitBind : Term merging 0 := Term.bind termP1 splitK

/-- The exact rule rejects a well-formed bind with a nonthin denotation. The witness is the
identity arrow at the anchor with the two values `false` and `true`. -/
theorem bind_rejected :
    WF splitBind ∧ false ∈ (denote splitBind).app (𝟙 0) ∧
      true ∈ (denote splitBind).app (𝟙 0) ∧ accept splitBind = false := by
  have wf : WF splitBind := ⟨trivial, fun _ _ _ => ⟨trivial, trivial⟩, splitK_natural⟩
  have current : () ∈ (denote termP1).app (𝟙 (0 : World)) := by
    change () ∈ (Behavior.pure (B := injection) (c := 0) ()).app (𝟙 0)
    rw [Behavior.pure_current]
    exact Finset.mem_singleton_self _
  have member : ∀ b : Bool, b ∈ (denote splitBind).app (𝟙 0) := by
    intro b
    refine (mem_bindRecord _ _ splitK_natural (𝟙 0) b).mpr ⟨(), current, ?_⟩
    apply (CurrentGenerated.mem_union_iff _ _ _ _).mpr
    cases b
    · left
      exact (Behavior.pure_app_mem _ _ _).mpr
        (by rw [merging.map_id_apply, merging.map_id_apply])
    · right
      exact (Behavior.pure_app_mem _ _ _).mpr
        (by rw [merging.map_id_apply, merging.map_id_apply])
  refine ⟨wf, member false, member true, (accept_eq_false_iff _).mpr (Or.inr ?_)⟩
  exact (not_thin_iff_witness _).mpr
    ⟨0, 𝟙 0, false, true, member false, member true, Bool.false_ne_true⟩

/-! ## A term that is not well formed -/

/-- A record that is not natural: the merge term at the anchor, zero after the arrow. -/
noncomputable def badK : ∀ d : World, ((0 : World) ⟶ d) → merging.obj d → Term merging d :=
  fun d _ _ => if h : d = 0 then h ▸ termMerge else Term.zero

/-- The merge term bound to `badK`. -/
noncomputable def junk : Term merging 0 := Term.bind termMerge badK

theorem badK_not_natural : ¬ Natural (fun d f a => denote (badK d f a)) := by
  intro nat
  have h := nat 0 1 (𝟙 0) step false
  simp only [badK] at h
  have hl : (denote termMerge).restrict step = Behavior.pure (B := merging) (c := 1) () :=
    merge_step
  rw [dif_pos trivial, dif_neg (by decide)] at h
  rw [hl] at h
  have unit : () ∈ (Behavior.pure (B := merging) (c := 1) ()).app (𝟙 1) := by
    rw [Behavior.pure_current]
    exact Finset.mem_singleton_self _
  rw [h] at unit
  exact Finset.notMem_empty _ unit

/-- A term that is not well formed: `junk` is not well formed, and its total denotation, the
empty profile, has no meaning. `Admit` fails and the exact rule rejects it. -/
theorem junk_illformed :
    ¬ WF junk ∧ denote junk = Behavior.empty ∧ ¬ Admit junk ∧ accept junk = false := by
  have notWF : ¬ WF junk := fun w => badK_not_natural w.2.2
  refine ⟨notWF, ?_, fun h => notWF (admit_wf h), (accept_eq_false_iff _).mpr (Or.inl notWF)⟩
  change bindRecord _ _ = _
  unfold bindRecord
  rw [dif_neg badK_not_natural]

/-! ## The bridge at concrete records -/

open ThinExtension ThinMonad in
/-- The bridge at the producer P3 with the unit as `θ` and a record of seed terms. -/
theorem bridge_instance :
    (denote (Term.bind termP3 fun d (_ : (0 : World) ⟶ d) a =>
        ofSeeds (reify ((thinUnit injection).app d a).1))).precompose
        (CategoryOfElements.π base) =
      ((extend injection (constFamily injection ((thinMonad).free.obj (values injection)))
        (constBody _ (lowerMap (thinUnit injection)))).app
        ⟨0, ⟨denote termP3, admit_thin (Admit.seed _)⟩⟩ PUnit.unit).1 :=
  denote_bind_eq_extend (thinUnit injection) (admit_thin (Admit.seed _)) (reads_exists _)

open ThinExtension ThinMonad in
/-- The bridge at the producer P3 with the unit as `θ` and a record of returns. -/
theorem bridge_ret :
    (denote (Term.bind termP3 fun d (_ : (0 : World) ⟶ d) a =>
        Term.ret (B := injection) (c := d) a)).precompose (CategoryOfElements.π base) =
      ((extend injection (constFamily injection ((thinMonad).free.obj (values injection)))
        (constBody _ (lowerMap (thinUnit injection)))).app
        ⟨0, ⟨denote termP3, admit_thin (Admit.seed _)⟩⟩ PUnit.unit).1 :=
  denote_bind_eq_extend (thinUnit injection) (admit_thin (Admit.seed _)) (fun _ _ _ => rfl)

/-- The identity natural map of the thin profiles of the injection diagram. -/
def idThin : ThinMonad.thinDiagram injection ⟶ ThinMonad.thinDiagram injection := 𝟙 _

open ThinExtension ThinMonad in
/-- The bridge at a `θ` whose value at the producer is not a return: `θ` is the identity `idThin` of
`thinDiagram injection`, the producer returns P3, and the record holds seed terms. -/
theorem bridge_delayed :
    (¬ ∃ a, (idThin.app 0 ThinMonad.thinP3).1 = Behavior.pure a) ∧
    (denote (Term.bind (Term.ret (B := thinDiagram injection) (c := 0) ThinMonad.thinP3)
        fun d (_ : (0 : World) ⟶ d) a =>
          ofSeeds (reify (idThin.app d a).1))).precompose
        (CategoryOfElements.π base) =
      ((extend (thinDiagram injection)
        (constFamily _ ((thinMonad).free.obj (values injection)))
        (constBody _ (lowerMap idThin))).app
        ⟨0, ⟨_, admit_thin (Admit.ret ThinMonad.thinP3)⟩⟩ PUnit.unit).1 :=
  ⟨p3_not_return, denote_bind_eq_extend _ (admit_thin (Admit.ret _)) (reads_exists _)⟩

end Minerva.Experiments.FutureEvidence.ThinStageExamples

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.termP1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.termP1

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.lateSeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.lateSeed

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.termP3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.termP3

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.termP2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.termP2

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.termMerge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.termMerge

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.denote_p1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.denote_p1

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.denote_p3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.denote_p3

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.denote_p2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.denote_p2

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.denote_merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.denote_merge

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.p1_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.p1_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.p3_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.p3_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.p2_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.p2_not_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.p2_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.p2_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.merge_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.merge_not_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.merge_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.merge_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce_wf

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.denote_coalesce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.denote_coalesce

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce_not_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce_accepted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.coalesce_separates

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.dup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.dup

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.dup_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.dup_wf

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.dup_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.dup_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.dup_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.dup_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.p2_reify_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.p2_reify_not_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.union_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.union_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.map_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.map_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.zero_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.zero_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.splitK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.splitK

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.splitK_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.splitK_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.splitK_entry_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.splitK_entry_not_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.zeroBind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.zeroBind

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.bind_entry_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.bind_entry_not_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.splitBind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.splitBind

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.bind_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.bind_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.badK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.badK

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.junk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.junk

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.badK_not_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.badK_not_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.junk_illformed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.junk_illformed

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.bridge_instance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.bridge_instance

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.bridge_ret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.bridge_ret

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.idThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.idThin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageExamples.bridge_delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageExamples.bridge_delayed
