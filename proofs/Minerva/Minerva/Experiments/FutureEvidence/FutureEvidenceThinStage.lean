import MinervaOrder.FutureEvidenceSeeds
import Minerva.Experiments.FutureEvidence.FutureEvidenceThinExtension
import MinervaOrder.FutureEvidenceSafeDecision

/-!
# The thin stage judgment on finite preorder worlds

THEOREM. On a preorder of worlds, the compositional judgment `Admit` on stage terms is sound
for thinness (`admit_thin`). On finite worlds the exact rule `accept` holds exactly for the
well-formed terms with a thin denotation (`accept_iff`). Every profile at an anchor of a finite
preorder is the denotation of its seed list (`denote_reify`), the seed term of a thin profile is
admitted (`reify_admit`), and so every accepted term has an admitted seed normal form with the
same denotation (`accept_normal`). This is the stage language (R:363-383), its
compositional judgment (R:403-411) and its exact rule (R:423-429), at the free fragment over a
preorder. Of Theorem FIN (R:451-462) the module proves clause 2 (`accept_iff`), clause 3
(`accept_normal`) and clause 4 at one anchor (`reify_admit`). It does not prove clause 1 (no
normalizer) or the second half of clause 4 (a natural record for a natural section).

Setting. `W` is a preorder, read as a category with at most one arrow between two worlds. A
value diagram is a functor `W ⥤ Type u`. A term (`Term B c`) has a result diagram `B` and an
anchor `c`. The constructors are `zero`, `ret`, `seed` (a `Seeds.Seed`: a birth above the
anchor and a value at the birth), `union`, `map` along a natural map, and `bind` with a
continuation record. The record holds a term at every arrow out of the anchor and every value
at its target (R:377-383).

Semantics. `denote` uses the shipped operations: `Behavior.empty`, `Behavior.pure`,
`Seed.trajectory`, `Behavior.union`, `Behavior.map` and `Behavior.join`. A natural record
gives a profile of profiles (`mapRecord`); its join is the bind (`bindRecord`). For a record
read off a natural map into the profile diagram, this is the shipped Kleisli bind
`(R.map θ).join` (`bindRecord_global`). `WF` asks naturality of every record (`Natural`).
`denote` is total: at a bind with a record that is not natural it gives the empty profile. The
denotation of a term that is not well formed has no meaning. `Admit` fails for such a term,
since `Admit` implies `WF` (`admit_wf`), and the exact rule rejects it (`accept_iff`).
`ThinStageExamples.junk_illformed` pins this.

Rules.
- `Admit` is the proof-based form of R:403-407, as R:407 requires it to be described. Zero,
  return and seed are admitted; map keeps admission; bind needs an admitted producer, every
  record entry admitted and a natural record; union needs both sides admitted and agreement of
  values wherever both rows are inhabited (`Agree`). The union premise and the bind premise are
  proofs about denotations, not a finite syntax-directed check. `Admit` is the report's "well
  formed and admitted" (`admit_wf`). The seed premise of R:405 holds on every preorder
  (`seed_coherent`). On thin profiles, `Agree` is the compatibility of partial elements
  (`agree_iff_compatible`, from `union_thin_iff_compatible`).
- `accept` (R:425-427) first rejects a term that is not well formed, then tests every row.
  `WF` is decided classically and `Thin` through the shipped `SafeDecision.decidableThin`.
  `accept_iff` is the definition read as an equivalence; the content is `decidableThin`. A
  rejection of a well-formed term has a witness: an arrow and two unequal values in its row
  (`not_thin_iff_witness`).

Laws.
- `seed_thin`: every seed trajectory is thin, since arrows are unique.
- `admit_wf`, `admit_thin`: an admitted term is well formed and has a thin denotation.
  `admit_accept` is the corollary for the exact rule.
- `denote_reify`: the seed list `reify R` holds one seed for each arrow out of the anchor and
  each value in its row; its denotation is `R`, thin or not. `reify_admit`: for thin `R` the
  term `ofSeeds (reify R)` is admitted; `wf_ofSeeds` gives well-formedness of every seed term.
- `accept_normal` (clause 3 of Theorem FIN): an accepted term has an admitted seed normal form
  `ofSeeds (reify (denote e))` with the same denotation.
- `toThin`, `acceptThin`: an admitted term, or an accepted term, is a point of the shipped
  `thinDiagram`, with the denotation as its profile. So `ThinExtension.extend` applies at that
  point (`extendAt`, `extendAt_eq`).
- `reads_exists`: on finite worlds, for every thin-valued natural map `θ` the record of seed
  terms `ofSeeds (reify (θ.app d a).1)` reads `θ`, so the premises of the bridge hold for every
  `θ`.
- `extend_eq_bind`, `denote_bind_eq_extend`: let a record read a thin-valued natural map
  `θ : A ⟶ thinDiagram B`, and let the producer be thin. Then the bind, read over the worlds
  (`lower`, precomposition with the projection), is the thin extension of the constant body
  `lowerMap θ` over the free family at the point of the producer. The proof is E3
  (`extend_agree`) and the row formula of the bind (`mem_bindRecord`).

Claims: soundness of `Admit`, exactness of `accept` on well-formed terms, completeness of seed
unions, admitted seed normal forms of accepted terms, on preorder worlds; the bind as a thin
extension for records read off a thin-valued natural map. The pins are in
`FutureEvidenceThinStageExamples`.

Non-claims.
- `Admit` is not complete: the coalescing producer of R:254-262 is well formed and thin and not
  admitted (`ThinStageExamples.coalesce_separates`). Q405 stays open.
- `accept` reads the definition through finite quantifiers and a classical decision of `WF`.
  The denotation uses classical unions, so the kernel does not evaluate it; the pins prove
  membership. No normalizer in the extractable shape and no complexity bound (Q407).
- The bind-as-extension identity holds only for records that read a natural map on all
  worlds. A general stage record is indexed by the arrows out of one anchor, and a
  `ThinExtension.Body` is a section over the return points of all worlds, so no body exists for
  it without an extension of the record to all worlds. The identity is over the worlds
  (`lower`), at the free family pulled back from the worlds; there is no claim for other
  families.
- Hypotheses. The laws need no finite carriers and no decidable value equality: rows are
  finite sets already. `reify` and `denote_reify` need finitely many worlds; `accept` needs
  finitely many worlds and arrows.

Excluded shapes.

| Shape | Status |
| --- | --- |
| worlds that are not a preorder (model III) | excluded; a seed can be nonthin |
| contexts and captures (R:385-389) | excluded; terms are closed at an anchor |
| recursion, unbounded or cyclic programs | excluded; terms are well-founded trees |
| signed contexts, positive maps, contextual extension (Q404) | excluded |
| dependent result types and algebra families (Theorem CE) | excluded; only free computations |
| cost or complexity of `accept` | no claim |
| a Rust twin, extraction or a runtime checker | none |

Placement. A research leaf of `Minerva.Experiments.FutureEvidence` after
`FutureEvidenceThinExtension` and the legacy modules `MinervaOrder.FutureEvidenceSeeds` and
`MinervaOrder.FutureEvidenceSafeDecision`; its namespace is
`Minerva.Experiments.FutureEvidence.ThinStage`.
-/

namespace Minerva.Experiments.FutureEvidence.ThinStage

open MinervaOrder.FutureEvidence
open CategoryTheory DiscardChart ThinMonad Seeds

universe u

variable {W : Type u} [Preorder W]

/-! ## Records and the bind -/

/-- A record of profiles over the arrows out of `c` is natural when restriction moves an entry
to the entry at the transported value (R:379-381). -/
def Natural {A B : W ⥤ Type u} {c : W} (κ : ∀ d : W, (c ⟶ d) → A.obj d → Behavior B d) :
    Prop :=
  ∀ (d e : W) (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d),
    (κ d f a).restrict g = κ e (f ≫ g) (A.map g a)

open scoped Classical in
/-- The profile of profiles of a natural record: at each arrow, the record entries at the
values of the row. -/
noncomputable def mapRecord {A B : W ⥤ Type u} {c : W} (R : Behavior A c)
    (κ : ∀ d : W, (c ⟶ d) → A.obj d → Behavior B d) (nat : Natural κ) :
    Behavior (MinervaOrder.FutureEvidence.diagram B) c where
  app {d} f := (R.app f).image (κ d f)
  transport := by
    intro d e f g r member
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr ⟨A.map g a, R.transport f g ha, ?_⟩
    change _ = (κ d f a).restrict g
    exact (nat d e f g a).symm

theorem mem_mapRecord {A B : W ⥤ Type u} {c d : W} (R : Behavior A c)
    (κ : ∀ d : W, (c ⟶ d) → A.obj d → Behavior B d) (nat : Natural κ) (f : c ⟶ d)
    (r : Behavior B d) : r ∈ (mapRecord R κ nat).app f ↔ ∃ a ∈ R.app f, κ d f a = r := by
  classical
  change r ∈ (R.app f).image (κ d f) ↔ _
  rw [Finset.mem_image]

open scoped Classical in
/-- The bind of a profile with a record: the join of `mapRecord` for a natural record, and the
empty profile otherwise. -/
noncomputable def bindRecord {A B : W ⥤ Type u} {c : W} (R : Behavior A c)
    (κ : ∀ d : W, (c ⟶ d) → A.obj d → Behavior B d) : Behavior B c :=
  if nat : Natural κ then (mapRecord R κ nat).join else Behavior.empty

theorem bindRecord_of_natural {A B : W ⥤ Type u} {c : W} (R : Behavior A c)
    (κ : ∀ d : W, (c ⟶ d) → A.obj d → Behavior B d) (nat : Natural κ) :
    bindRecord R κ = (mapRecord R κ nat).join := by
  classical
  unfold bindRecord
  rw [dif_pos nat]

theorem mem_bindRecord {A B : W ⥤ Type u} {c d : W} (R : Behavior A c)
    (κ : ∀ d : W, (c ⟶ d) → A.obj d → Behavior B d) (nat : Natural κ) (f : c ⟶ d)
    (b : B.obj d) :
    b ∈ (bindRecord R κ).app f ↔ ∃ a ∈ R.app f, b ∈ (κ d f a).app (𝟙 d) := by
  classical
  rw [bindRecord_of_natural R κ nat]
  change b ∈ ((mapRecord R κ nat).app f).biUnion (fun r => r.app (𝟙 d)) ↔ _
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨r, hr, hb⟩
    obtain ⟨a, ha, rfl⟩ := (mem_mapRecord R κ nat f r).mp hr
    exact ⟨a, ha, hb⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨κ d f a, (mem_mapRecord R κ nat f _).mpr ⟨a, ha, rfl⟩, hb⟩

/-- The record of a natural map into the profile diagram is natural. -/
theorem natural_global {A B : W ⥤ Type u} {c : W} (θ : A ⟶ MinervaOrder.FutureEvidence.diagram B) :
    Natural (c := c) (fun d _ a => θ.app d a) := by
  intro d e f g a
  exact (θ.naturality_apply g a).symm

/-- On the record of a natural map, the bind is the shipped Kleisli bind. -/
theorem bindRecord_global {A B : W ⥤ Type u} {c : W} (R : Behavior A c)
    (θ : A ⟶ MinervaOrder.FutureEvidence.diagram B) :
    bindRecord R (fun d _ a => θ.app d a) = (R.map θ).join := by
  rw [bindRecord_of_natural R _ (natural_global θ)]
  congr 1

/-! ## Terms, denotation and well-formedness -/

/-- Stage terms with result diagram `B` at the anchor `c` (R:367). -/
inductive Term : (W ⥤ Type u) → W → Type (u + 1) where
  /-- Permanent absence. -/
  | zero {B : W ⥤ Type u} {c : W} : Term B c
  /-- The return of a value at the anchor. -/
  | ret {B : W ⥤ Type u} {c : W} (b : B.obj c) : Term B c
  /-- A value born at a world above the anchor. -/
  | seed {B : W ⥤ Type u} {c : W} (s : Seed B c) : Term B c
  /-- Union at one type and anchor. -/
  | union {B : W ⥤ Type u} {c : W} (e e' : Term B c) : Term B c
  /-- Transport along a natural map. -/
  | map {A B : W ⥤ Type u} {c : W} (θ : A ⟶ B) (e : Term A c) : Term B c
  /-- A producer and a continuation record over the arrows out of the anchor. -/
  | bind {A B : W ⥤ Type u} {c : W} (e : Term A c)
      (K : ∀ d : W, (c ⟶ d) → A.obj d → Term B d) : Term B c

/-- The denotation, by the shipped profile operations. -/
noncomputable def denote : {B : W ⥤ Type u} → {c : W} → Term B c → Behavior B c
  | _, _, .zero => Behavior.empty
  | _, _, .ret b => Behavior.pure b
  | _, _, .seed s => s.trajectory
  | _, _, .union e e' => (denote e).union (denote e')
  | _, _, .map θ e => (denote e).map θ
  | _, _, .bind e K => bindRecord (denote e) (fun d f a => denote (K d f a))

/-- Well-formedness: every continuation record is natural (R:383). -/
def WF : {B : W ⥤ Type u} → {c : W} → Term B c → Prop
  | _, _, .zero => True
  | _, _, .ret _ => True
  | _, _, .seed _ => True
  | _, _, .union e e' => WF e ∧ WF e'
  | _, _, .map _ e => WF e
  | _, _, .bind e K =>
      WF e ∧ (∀ d f a, WF (K d f a)) ∧ Natural (fun d f a => denote (K d f a))

/-! ## The compositional judgment -/

/-- Two profiles agree when their values are equal wherever both rows are inhabited. -/
def Agree {B : W ⥤ Type u} {c : W} (R S : Behavior B c) : Prop :=
  ∀ (d : W) (f : c ⟶ d) (a b : B.obj d), a ∈ R.app f → b ∈ S.app f → a = b

/-- The compositional thin judgment of R:403-407, in its proof-based form (R:407). The union
premise (agreement) and the bind premise (naturality of the record) are proofs about
denotations, not a finite syntax-directed check. An admitted term is well formed (`admit_wf`),
so `Admit` is the report's "well formed and admitted". -/
inductive Admit : {B : W ⥤ Type u} → {c : W} → Term B c → Prop where
  | zero {B : W ⥤ Type u} {c : W} : Admit (Term.zero : Term B c)
  | ret {B : W ⥤ Type u} {c : W} (b : B.obj c) : Admit (Term.ret b)
  | seed {B : W ⥤ Type u} {c : W} (s : Seed B c) : Admit (Term.seed s)
  | union {B : W ⥤ Type u} {c : W} {e e' : Term B c} :
      Admit e → Admit e' → Agree (denote e) (denote e') → Admit (Term.union e e')
  | map {A B : W ⥤ Type u} {c : W} (θ : A ⟶ B) {e : Term A c} :
      Admit e → Admit (Term.map θ e)
  | bind {A B : W ⥤ Type u} {c : W} {e : Term A c}
      {K : ∀ d : W, (c ⟶ d) → A.obj d → Term B d} :
      Admit e → (∀ d f a, Admit (K d f a)) → Natural (fun d f a => denote (K d f a)) →
        Admit (Term.bind e K)

/-- Inversion of the union rule. -/
theorem admit_union_iff {B : W ⥤ Type u} {c : W} {e e' : Term B c} :
    Admit (Term.union e e') ↔ Admit e ∧ Admit e' ∧ Agree (denote e) (denote e') := by
  constructor
  · intro h
    cases h with
    | union he he' agree => exact ⟨he, he', agree⟩
  · rintro ⟨he, he', agree⟩
    exact Admit.union he he' agree

/-- Inversion of the bind rule. -/
theorem admit_bind_iff {A B : W ⥤ Type u} {c : W} {e : Term A c}
    {K : ∀ d : W, (c ⟶ d) → A.obj d → Term B d} :
    Admit (Term.bind e K) ↔
      Admit e ∧ (∀ d f a, Admit (K d f a)) ∧ Natural (fun d f a => denote (K d f a)) := by
  constructor
  · intro h
    cases h with
    | bind he hK nat => exact ⟨he, hK, nat⟩
  · rintro ⟨he, hK, nat⟩
    exact Admit.bind he hK nat

/-- An admitted term is well formed. -/
theorem admit_wf {B : W ⥤ Type u} {c : W} {e : Term B c} (h : Admit e) : WF e := by
  induction h with
  | zero => trivial
  | ret _ => trivial
  | seed _ => trivial
  | union _ _ _ ih ih' => exact ⟨ih, ih'⟩
  | map _ _ ih => exact ih
  | bind _ _ nat ih ihK => exact ⟨ih, ihK, nat⟩

/-! ## Soundness -/

/-- The seed premise of R:405 holds on a preorder: two arrows out of the birth with one target
transport the value equally. -/
theorem seed_coherent {B : W ⥤ Type u} {c : W} (s : Seed B c) {w : W} (g g' : s.birth ⟶ w) :
    B.map g s.value = B.map g' s.value := by
  rw [Subsingleton.elim g g']

/-- On a preorder every seed trajectory is thin. -/
theorem seed_thin {B : W ⥤ Type u} {c : W} (s : Seed B c) : Thin s.trajectory := by
  intro w f
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨h, rfl⟩ := (Seed.mem_trajectory s f a).mp ha
  obtain ⟨h', rfl⟩ := (Seed.mem_trajectory s f b).mp hb
  rfl

/-- The union of two thin profiles is thin exactly when they agree. -/
theorem union_thin_iff_agree {B : W ⥤ Type u} {c : W} {R S : Behavior B c} (hR : Thin R)
    (hS : Thin S) : Thin (R.union S) ↔ Agree R S := by
  constructor
  · intro thin d f a b ha hb
    exact thin_unique thin ((CurrentGenerated.mem_union_iff _ _ _ _).mpr (Or.inl ha))
      ((CurrentGenerated.mem_union_iff _ _ _ _).mpr (Or.inr hb))
  · intro agree d f
    apply Finset.card_le_one.mpr
    intro a ha b hb
    rcases (CurrentGenerated.mem_union_iff _ _ _ _).mp ha with ha | ha <;>
      rcases (CurrentGenerated.mem_union_iff _ _ _ _).mp hb with hb | hb
    · exact thin_unique hR ha hb
    · exact agree d f a b ha hb
    · exact (agree d f b a hb ha).symm
    · exact thin_unique hS ha hb

/-- On thin profiles, agreement is the compatibility of the partial elements. -/
theorem agree_iff_compatible {B : W ⥤ Type u} {c : W} (R S : (thinDiagram B).obj c) :
    Agree R.1 S.1 ↔ (toPartial R).Compatible (toPartial S) :=
  (union_thin_iff_agree R.2 S.2).symm.trans (union_thin_iff_compatible R S)

/-- A natural record of thin entries binds a thin profile to a thin profile. -/
theorem bindRecord_thin {A B : W ⥤ Type u} {c : W} {R : Behavior A c}
    {κ : ∀ d : W, (c ⟶ d) → A.obj d → Behavior B d} (nat : Natural κ) (hR : Thin R)
    (hκ : ∀ d f a, Thin (κ d f a)) : Thin (bindRecord R κ) := by
  intro d f
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨a, ha, hx⟩ := (mem_bindRecord R κ nat f x).mp hx
  obtain ⟨b, hb, hy⟩ := (mem_bindRecord R κ nat f y).mp hy
  obtain rfl := thin_unique hR ha hb
  exact thin_unique (hκ d f a) hx hy

/-- THEOREM (soundness): an admitted term has a thin denotation. -/
theorem admit_thin {B : W ⥤ Type u} {c : W} {e : Term B c} (h : Admit e) :
    Thin (denote e) := by
  induction h with
  | zero => exact (Behavior.sub_iff_thin _).mp Behavior.empty_sub
  | ret b => exact thin_pure b
  | seed s => exact seed_thin s
  | union _ _ agree ih ih' => exact (union_thin_iff_agree ih ih').mpr agree
  | map θ _ ih => exact (Behavior.sub_iff_thin _).mp (Behavior.Sub.map θ ih)
  | bind _ _ nat ih ihK => exact bindRecord_thin nat ih ihK

/-! ## The exact rule -/

section Exact

variable [Fintype W] [∀ c d : W, Fintype (c ⟶ d)]

/-- The exact rule of R:425-427: reject a term whose records are not natural, then test every
row of the denotation. Well-formedness is decided classically; thinness through the shipped
`SafeDecision.decidableThin`. -/
noncomputable def accept {B : W ⥤ Type u} {c : W} (e : Term B c) : Bool :=
  @decide (WF e ∧ Thin (denote e))
    (@instDecidableAnd _ _ (Classical.propDecidable _) (SafeDecision.decidableThin (denote e)))

/-- The definition of `accept`, read as an equivalence. The content is the decision procedure
`SafeDecision.decidableThin`, not this equivalence. -/
theorem accept_iff {B : W ⥤ Type u} {c : W} (e : Term B c) :
    accept e = true ↔ WF e ∧ Thin (denote e) := by
  unfold accept
  exact @decide_eq_true_iff _
    (@instDecidableAnd _ _ (Classical.propDecidable _) (SafeDecision.decidableThin (denote e)))

/-- On a well-formed term the exact rule accepts exactly when the denotation is thin. -/
theorem accept_iff_thin {B : W ⥤ Type u} {c : W} {e : Term B c} (wf : WF e) :
    accept e = true ↔ Thin (denote e) :=
  (accept_iff e).trans ⟨And.right, fun thin => ⟨wf, thin⟩⟩

/-- The exact rule rejects a term exactly when it is not well formed or not thin. -/
theorem accept_eq_false_iff {B : W ⥤ Type u} {c : W} (e : Term B c) :
    accept e = false ↔ ¬ WF e ∨ ¬ Thin (denote e) := by
  rw [← Bool.not_eq_true, accept_iff, not_and_or]

/-- The exact rule accepts every admitted term. -/
theorem admit_accept {B : W ⥤ Type u} {c : W} {e : Term B c} (h : Admit e) :
    accept e = true :=
  (accept_iff e).mpr ⟨admit_wf h, admit_thin h⟩

end Exact

/-- A rejection has a witness: an arrow and two unequal values in its row (R:427). -/
theorem not_thin_iff_witness {B : W ⥤ Type u} {c : W} (R : Behavior B c) :
    ¬ Thin R ↔ ∃ (d : W) (f : c ⟶ d) (a b : B.obj d), a ∈ R.app f ∧ b ∈ R.app f ∧ a ≠ b := by
  constructor
  · intro h
    by_contra none
    apply h
    intro d f
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    exact none ⟨d, f, a, b, ha, hb, ne⟩
  · rintro ⟨d, f, a, b, ha, hb, ne⟩ thin
    exact ne (thin_unique thin ha hb)

/-! ## Seed normal forms -/

/-- The term of a seed list: the union of its seeds, ending in zero. -/
def ofSeeds {B : W ⥤ Type u} {c : W} : List (Seed B c) → Term B c
  | [] => Term.zero
  | s :: p => Term.union (Term.seed s) (ofSeeds p)

theorem denote_ofSeeds {B : W ⥤ Type u} {c : W} (p : List (Seed B c)) :
    denote (ofSeeds p) = Seeds.denote p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change s.trajectory.union (denote (ofSeeds p)) = s.trajectory.union (Seeds.denote p)
    rw [ih]

theorem wf_ofSeeds {B : W ⥤ Type u} {c : W} (p : List (Seed B c)) : WF (ofSeeds p) := by
  induction p with
  | nil => trivial
  | cons s p ih => exact ⟨trivial, ih⟩

/-- A seed list whose trajectories lie inside a thin profile has an admitted term. -/
theorem admit_ofSeeds {B : W ⥤ Type u} {c : W} {R : Behavior B c} (hR : Thin R)
    (p : List (Seed B c))
    (inside : ∀ s ∈ p, ∀ (w : W) (f : c ⟶ w) (b : B.obj w), b ∈ s.trajectory.app f →
      b ∈ R.app f) :
    Admit (ofSeeds p) := by
  induction p with
  | nil => exact Admit.zero
  | cons s p ih =>
    refine Admit.union (Admit.seed s) (ih fun t ht => inside t (List.mem_cons_of_mem s ht)) ?_
    intro w f a b ha hb
    rw [denote_ofSeeds, mem_denote] at hb
    obtain ⟨t, ht, reaches⟩ := hb
    exact thin_unique hR (inside s List.mem_cons_self w f a ha)
      (inside t (List.mem_cons_of_mem s ht) w f b ((Seed.mem_trajectory t f b).mpr reaches))

section Reify

variable [Fintype W]

open scoped Classical in
/-- The seed list of a profile: one seed for each arrow out of the anchor and each value in its
row (R:443). -/
noncomputable def reify {B : W ⥤ Type u} {c : W} (R : Behavior B c) : List (Seed B c) :=
  (Finset.univ : Finset W).toList.flatMap fun w =>
    if h : c ≤ w then (R.app (homOfLE h)).toList.map fun a => ⟨w, h, a⟩ else []

theorem mem_reify {B : W ⥤ Type u} {c : W} (R : Behavior B c) (s : Seed B c) :
    s ∈ reify R ↔ s.value ∈ R.app (homOfLE s.after) := by
  classical
  unfold reify
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨w, -, hs⟩
    split_ifs at hs with h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      exact Finset.mem_toList.mp ha
    · exact absurd hs List.not_mem_nil
  · intro hs
    refine ⟨s.birth, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    rw [dif_pos s.after]
    exact List.mem_map.mpr ⟨s.value, Finset.mem_toList.mpr hs, rfl⟩

/-- Each seed of `reify R` is a subprofile of `R`. -/
theorem reify_inside {B : W ⥤ Type u} {c : W} (R : Behavior B c) {s : Seed B c}
    (hs : s ∈ reify R) {w : W} (f : c ⟶ w) {b : B.obj w} (hb : b ∈ s.trajectory.app f) :
    b ∈ R.app f := by
  obtain ⟨k, rfl⟩ := (Seed.mem_trajectory s f b).mp hb
  have moved := R.transport (homOfLE s.after) (homOfLE k) ((mem_reify R s).mp hs)
  rwa [Subsingleton.elim (homOfLE s.after ≫ homOfLE k) f] at moved

/-- THEOREM (completeness of seed unions): every profile at an anchor of a finite preorder is
the denotation of its seed list. -/
theorem denote_reify {B : W ⥤ Type u} {c : W} (R : Behavior B c) :
    Seeds.denote (reify R) = R := by
  apply Behavior.ext_mem
  intro w f b
  rw [mem_denote]
  constructor
  · rintro ⟨s, hs, reaches⟩
    exact reify_inside R hs f ((Seed.mem_trajectory s f b).mpr reaches)
  · intro hb
    refine ⟨⟨w, leOfHom f, b⟩, (mem_reify R _).mpr ?_, seed_at_birth _⟩
    change b ∈ R.app (homOfLE (leOfHom f))
    rwa [Subsingleton.elim (homOfLE (leOfHom f)) f]

/-- The seed term of a profile denotes the profile. -/
theorem denote_ofSeeds_reify {B : W ⥤ Type u} {c : W} (R : Behavior B c) :
    denote (ofSeeds (reify R)) = R :=
  (denote_ofSeeds _).trans (denote_reify R)

/-- THEOREM (seed admission): the seed term of a thin profile is admitted. -/
theorem reify_admit {B : W ⥤ Type u} {c : W} {R : Behavior B c} (hR : Thin R) :
    Admit (ofSeeds (reify R)) :=
  admit_ofSeeds hR _ fun _ hs _ f _ hb => reify_inside R hs f hb

end Reify

/-- THEOREM (normal form, clause 3 of Theorem FIN): every accepted term has an admitted seed
normal form with the same denotation. -/
theorem accept_normal [Fintype W] [∀ c d : W, Fintype (c ⟶ d)] {B : W ⥤ Type u} {c : W}
    {e : Term B c} (acc : accept e = true) :
    Admit (ofSeeds (reify (denote e))) ∧ denote (ofSeeds (reify (denote e))) = denote e :=
  ⟨reify_admit ((accept_iff e).mp acc).2, denote_ofSeeds_reify _⟩

/-! ## Points of the thin diagram -/

/-- An admitted term as a point of the shipped thin diagram. -/
noncomputable def toThin {B : W ⥤ Type u} {c : W} (e : Term B c) (h : Admit e) :
    (thinDiagram B).obj c :=
  ⟨denote e, admit_thin h⟩

/-- The inclusion of thin profiles reads back the denotation. -/
theorem incl_toThin {B : W ⥤ Type u} {c : W} (e : Term B c) (h : Admit e) :
    (incl B).app c (toThin e h) = denote e :=
  rfl

/-- An accepted term as a point of the shipped thin diagram. -/
noncomputable def acceptThin [Fintype W] [∀ c d : W, Fintype (c ⟶ d)] {B : W ⥤ Type u}
    {c : W} (e : Term B c) (acc : accept e = true) : (thinDiagram B).obj c :=
  ⟨denote e, ((accept_iff e).mp acc).2⟩

/-- The thin extension of a body, at the point of an admitted term. -/
noncomputable def extendAt {B : W ⥤ Type u} {c : W} (X : ThinExtension.Family B)
    (n : ThinExtension.Body X) (e : Term B c) (h : Admit e) :
    X.A.obj ⟨c, toThin e h⟩ :=
  (ThinExtension.extend B X n).app ⟨c, toThin e h⟩ PUnit.unit

/-- At the point of an admitted term, the extension is the family action on the evidence
profile of the body. -/
theorem extendAt_eq {B : W ⥤ Type u} {c : W} (X : ThinExtension.Family B)
    (n : ThinExtension.Body X) (e : Term B c) (h : Admit e) :
    extendAt X n e h = X.a.app ⟨c, toThin e h⟩
      ⟨ThinExtension.evidence n ⟨c, toThin e h⟩,
        ThinExtension.evidence_thin n ⟨c, toThin e h⟩⟩ :=
  ThinExtension.extend_app X n _

/-! ## Bind as a thin extension -/

section Bridge

open ThinExtension

variable {A B : W ⥤ Type u}

/-- A thin-valued natural map, read over the elements of the worlds. -/
noncomputable def lowerMap (θ : A ⟶ thinDiagram B) : values A ⟶ thinDiagram (values B) where
  app y := ↾fun a => lower (θ.app y.1 a)
  naturality y z g := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (θ.app z.1 (A.map g.1 a)).1.precompose (CategoryOfElements.π base) =
      ((θ.app y.1 a).1.precompose (CategoryOfElements.π base)).restrict g
    rw [θ.naturality_apply]
    rfl

/-- The record of a thin-valued natural map is natural. -/
theorem natural_thin {c : W} (θ : A ⟶ thinDiagram B) :
    Natural (c := c) (fun d _ a => (θ.app d a).1) := by
  intro d e f g a
  exact congrArg Subtype.val (θ.naturality_apply g a).symm

/-- The bind of a thin profile with the record of a thin-valued natural map, as a thin
profile. -/
noncomputable def thinBind {c : W} (θ : A ⟶ thinDiagram B) (R : (thinDiagram A).obj c) :
    (thinDiagram B).obj c :=
  ⟨bindRecord R.1 (fun d _ a => (θ.app d a).1),
    bindRecord_thin (natural_thin θ) R.2 fun d _ a => (θ.app d a).2⟩

/-- THEOREM (bind as extension): for a thin-valued natural map, the thin extension of its
constant body over the free family at a thin profile is the bind, read over the worlds. The
proof is E3 (`extend_agree`) and the row formula of the bind. -/
theorem extend_eq_bind {c : W} (θ : A ⟶ thinDiagram B) (R : (thinDiagram A).obj c) :
    (extend A (constFamily A ((thinMonad).free.obj (values B))) (constBody _ (lowerMap θ))).app
        ⟨c, R⟩ PUnit.unit = lower (thinBind θ R) := by
  classical
  rw [extend_agree]
  apply Subtype.ext
  apply Behavior.ext_mem
  intro y g b
  change b ∈ ((((lower R).1.map (lowerMap θ)).map (incl (values B))).app g).biUnion
      (fun r => r.app (𝟙 y)) ↔ b ∈ (bindRecord R.1 (fun d _ a => (θ.app d a).1)).app g.1
  rw [Finset.mem_biUnion]
  refine Iff.trans ?_ (mem_bindRecord (d := y.1) R.1 _ (natural_thin θ) g.1 b).symm
  constructor
  · rintro ⟨r, hr, hb⟩
    obtain ⟨S, hS, rfl⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hr
    obtain ⟨a, ha, rfl⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hS
    exact ⟨a, ha, hb⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨_, (CurrentGenerated.mem_map_iff _ _ _ _).mpr
      ⟨_, (CurrentGenerated.mem_map_iff _ _ _ _).mpr ⟨a, ha, rfl⟩, rfl⟩, hb⟩

/-- THEOREM (stage bind as extension): let a stage bind have a thin producer and a record
that reads a thin-valued natural map. Then its denotation, read over the worlds, is the thin
extension of the constant body over the free family at the point of the producer. No
admission premise is used. -/
theorem denote_bind_eq_extend {c : W} (θ : A ⟶ thinDiagram B) {e : Term A c}
    {K : ∀ d : W, (c ⟶ d) → A.obj d → Term B d} (hR : Thin (denote e))
    (reads : ∀ d f a, denote (K d f a) = (θ.app d a).1) :
    (denote (Term.bind e K)).precompose (CategoryOfElements.π base) =
      ((extend A (constFamily A ((thinMonad).free.obj (values B))) (constBody _ (lowerMap θ))).app
        ⟨c, ⟨denote e, hR⟩⟩ PUnit.unit).1 := by
  rw [extend_eq_bind]
  have same : denote (Term.bind e K) = bindRecord (denote e) (fun d _ a => (θ.app d a).1) := by
    change bindRecord (denote e) (fun d f a => denote (K d f a)) = _
    congr 1
    funext d f a
    exact reads d f a
  rw [same]
  rfl
/-- On finite worlds, the record of seed terms of a thin-valued natural map reads the map. So
the premise `reads` of `denote_bind_eq_extend` holds for every such map. -/
theorem reads_exists [Fintype W] {c : W} (θ : A ⟶ thinDiagram B) :
    ∀ (d : W) (_ : c ⟶ d) (a : A.obj d), denote (ofSeeds (reify (θ.app d a).1)) = (θ.app d a).1 :=
  fun _ _ _ => denote_ofSeeds_reify _

end Bridge

end Minerva.Experiments.FutureEvidence.ThinStage

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.Natural' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.Natural

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.mapRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.mapRecord

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.mem_mapRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.mem_mapRecord

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.bindRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.bindRecord

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.bindRecord_of_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.bindRecord_of_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.mem_bindRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.mem_bindRecord

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.natural_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.natural_global

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.bindRecord_global' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.bindRecord_global

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.Term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.Term

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.denote

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.WF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.WF

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.Agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.Agree

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.Admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.Admit

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.admit_union_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.admit_union_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.admit_bind_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.admit_bind_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.admit_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.admit_wf

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.seed_coherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.seed_coherent

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.seed_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.seed_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.union_thin_iff_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.union_thin_iff_agree

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.agree_iff_compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.agree_iff_compatible

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.bindRecord_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.bindRecord_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.admit_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.admit_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.accept

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.accept_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.accept_iff_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.accept_iff_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.accept_eq_false_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.accept_eq_false_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.admit_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.admit_accept

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.not_thin_iff_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.not_thin_iff_witness

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.ofSeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.ofSeeds

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.denote_ofSeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.denote_ofSeeds

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.wf_ofSeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.wf_ofSeeds

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.admit_ofSeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.admit_ofSeeds

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.reify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.reify

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.mem_reify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.mem_reify

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.reify_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.reify_inside

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.denote_reify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.denote_reify

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.denote_ofSeeds_reify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.denote_ofSeeds_reify

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.reify_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.reify_admit

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.accept_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.accept_normal

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.toThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.toThin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.incl_toThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.incl_toThin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.acceptThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.acceptThin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.extendAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.extendAt

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.extendAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.extendAt_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.lowerMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.lowerMap

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.natural_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.natural_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.thinBind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.thinBind

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.extend_eq_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.extend_eq_bind

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.denote_bind_eq_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.denote_bind_eq_extend

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.reads_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.reads_exists
