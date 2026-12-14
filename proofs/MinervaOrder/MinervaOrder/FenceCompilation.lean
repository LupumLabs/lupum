/-
Fence compilation over a state equation.

The question. A visible occurrence reads a state and must show a fixed
value. When is the schedule language, with that observation fixed, the
basic-word language of an antimatroid?

What the module owns:

* the state equation of a reader, `stateOf b q s = b ⊔ s.sup q`, and
  exact observation as three conditions: the baseline is below the
  target, no executed writer exceeds it, each deficient coordinate has
  an executed witness (`stateOf_eq_iff`, `stateOf_eq_iff_spoils`);
* the fence relation: a writer spoils the observation exactly when its
  contribution is not below the target; a spoiling writer is permanent,
  a smaller contribution needs no fence, and at an exact state spoiling
  is exactly the loss of exactness (`stateOf_ne_of_spoils`,
  `stateOf_insert_of_le`, `spoils_iff_of_eq`);
* fence systems over a monotone base: the early reading checks the
  fence on the visible occurrence, the late reading moves it to the
  writer as a precedence (`FenceSystem.early`, `FenceSystem.late`); the
  late reading is monotone, so its legal words are the basic words of
  an antimatroid (`late_locallyPersistent`, `late_legal_iff`); both
  readings are base legality plus fence order
  (`legalFrom_early_iff`, `legalFrom_late_iff`), so they agree on
  fence-closed words (`early_iff_late`) and on complete words
  (`complete_iff`);
* semantics (a), the run fixes the observation: prefixes of complete
  words are late words (`late_of_prefixOfComplete`); the prefix closure
  of the complete language is the late language exactly when the full
  carrier is late-reachable (`prefixOfComplete_iff_reachable`);
* semantics (b), only shown observations are fixed: the early words of
  one support are the basic words of the positive system at that
  support (`early_support_iff`);
* commitment: under (a), two prefixes of complete words are joined by
  swaps through late words exactly when their canonical words agree,
  and the canonical word is again such a prefix
  (`prefix_connected_iff_canon_eq`, `canon_prefixOfComplete`); under
  (b), at each support (`canon_support_early`);
* the exhibits, decided: the target, not the transient state, sets the
  fence (`five_row`, the contributions `3`, `5`, `6`); the
  two-letter fence and its readings, the early reading not locally
  persistent, the positive system depending on the support
  (`oneFence_readings`, `oneFence_early_not_locallyPersistent`,
  `oneFence_support_row`); a base guard and a fence in a cycle, so the
  full carrier is not late-reachable (`cycleFence_row`).

Placement. This module extends the existing schedule-language family
of `FiberConnectivity`, `CanonicalWords`, and `LocalPersistence` and
adds no new family to the flat `MinervaOrder` tree. It is a leaf of
that family because its readings are `MonotoneGate`s and its results
use the criterion of `LocalPersistence`. As in the other modules of the
family, the namespace follows the module name.

Premise. Each coordinate is a natural-number counter; contributions do
not depend on the schedule; a writer that is not relevant contributes
zero. Enabling reads the executed set only.

Statement discipline. The fence relation is exact relative to an exact
state (`spoils_iff_of_eq`). A global form is false: when the target is
not attainable, no writer keeps the state exact, and a writer need not
spoil. Semantics (a) carries late-reachability of the full carrier as
a premise or as the right side of an equivalence; no theorem here
derives it.

Non-claims. No state equation for a machine here: `FenceBridge`
instantiates the compilation on the base machine of
`TwoPlaneRealizability`. No decision procedure. Prefix semantics is a
product decision; this module states both readings and adopts
neither.
-/
import MinervaOrder.LocalPersistence

namespace MinervaOrder

namespace FenceCompilation

open FiberConnectivity LocalPersistence

/-! ## The state equation -/

section StateEquation

variable {α ι : Type*}

/-- The state a reader sees before it runs: its baseline joined with
the fixed contributions of the executed writers. A writer that is not
relevant contributes the bottom vector. -/
def stateOf (b : ι → ℕ) (q : α → ι → ℕ) (s : Finset α) : ι → ℕ :=
  b ⊔ s.sup q

/-- The lower part of an exact observation: each coordinate that the
baseline leaves below the target has an executed witness that reaches
it. -/
def Witnessed (b θ : ι → ℕ) (q : α → ι → ℕ) (s : Finset α) : Prop :=
  ∀ j, b j < θ j → ∃ r ∈ s, θ j ≤ q r j

theorem witnessed_mono {b θ : ι → ℕ} {q : α → ι → ℕ} {s t : Finset α} (hst : s ⊆ t)
    (h : Witnessed b θ q s) : Witnessed b θ q t := fun j hj =>
  let ⟨r, hr, hq⟩ := h j hj
  ⟨r, hst hr, hq⟩

instance [Fintype ι] (b θ : ι → ℕ) (q : α → ι → ℕ) (s : Finset α) :
    Decidable (Witnessed b θ q s) :=
  inferInstanceAs (Decidable (∀ j, b j < θ j → ∃ r ∈ s, θ j ≤ q r j))

theorem stateOf_apply (b : ι → ℕ) (q : α → ι → ℕ) (s : Finset α) (j : ι) :
    stateOf b q s j = max (b j) (s.sup fun r => q r j) := by
  rw [stateOf, Pi.sup_apply, Finset.sup_apply]

/-- **Exact observation is three conditions**: the baseline is below
the target, no executed writer exceeds the target, and each deficient
coordinate has an executed witness. -/
theorem stateOf_eq_iff (b θ : ι → ℕ) (q : α → ι → ℕ) (s : Finset α) :
    stateOf b q s = θ ↔ b ≤ θ ∧ (∀ r ∈ s, q r ≤ θ) ∧ Witnessed b θ q s := by
  constructor
  · rintro rfl
    refine ⟨le_sup_left, fun r hr => le_sup_of_le_right (Finset.le_sup hr), fun j hj => ?_⟩
    rw [stateOf_apply] at hj ⊢
    have hlt : b j < s.sup fun r => q r j := by
      rcases le_total (s.sup fun r => q r j) (b j) with h | h
      · rw [max_eq_left h] at hj
        exact absurd hj (lt_irrefl _)
      · rw [max_eq_right h] at hj
        exact hj
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hlt
    obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup s hne fun r => q r j
    refine ⟨r, hr, ?_⟩
    rw [max_eq_right hlt.le, hsup]
  · rintro ⟨hb, hup, hw⟩
    funext j
    apply le_antisymm
    · exact (sup_le hb (Finset.sup_le hup)) j
    · by_cases hj : b j < θ j
      · obtain ⟨r, hr, hq⟩ := hw j hj
        rw [stateOf_apply]
        exact le_max_of_le_right (le_trans hq (Finset.le_sup (f := fun r => q r j) hr))
      · rw [stateOf_apply]
        exact le_max_of_le_left (not_lt.mp hj)

/-- A writer spoils an exact observation when its contribution is not
below the target. -/
def Spoils (θ : ι → ℕ) (q : α → ι → ℕ) (r : α) : Prop := ¬q r ≤ θ

/-- Exact observation: the baseline condition, no spoiling writer, and
the witnesses. -/
theorem stateOf_eq_iff_spoils (b θ : ι → ℕ) (q : α → ι → ℕ) (s : Finset α) :
    stateOf b q s = θ ↔ b ≤ θ ∧ (∀ r ∈ s, ¬Spoils θ q r) ∧ Witnessed b θ q s := by
  simp only [Spoils, not_not]
  exact stateOf_eq_iff b θ q s

/-- **A spoiling writer is permanent.** Once it has run, no later
state is exact. -/
theorem stateOf_ne_of_spoils {b θ : ι → ℕ} {q : α → ι → ℕ} {r : α} {s : Finset α}
    (h : Spoils θ q r) (hr : r ∈ s) : stateOf b q s ≠ θ := fun he =>
  h (((stateOf_eq_iff b θ q s).mp he).2.1 r hr)

/-- **A smaller contribution needs no fence.** -/
theorem stateOf_insert_of_le [DecidableEq α] {b θ : ι → ℕ} {q : α → ι → ℕ} {r : α}
    {s : Finset α} (hr : q r ≤ θ) (hs : stateOf b q s = θ) : stateOf b q (insert r s) = θ := by
  rw [stateOf, Finset.sup_insert, sup_left_comm, ← stateOf, hs, sup_eq_right.mpr hr]

/-- **The fence relation is exact.** At an exact state, a writer spoils
the observation exactly when adding it breaks exactness. -/
theorem spoils_iff_of_eq [DecidableEq α] {b θ : ι → ℕ} {q : α → ι → ℕ} {r : α} {s : Finset α}
    (hs : stateOf b q s = θ) : Spoils θ q r ↔ stateOf b q (insert r s) ≠ θ :=
  ⟨fun h => stateOf_ne_of_spoils h (Finset.mem_insert_self r s),
    fun h hr => h (stateOf_insert_of_le hr hs)⟩

end StateEquation

/-! ## Fence systems: the early and the late reading -/

variable {α : Type*} [DecidableEq α]

/-- A fence system: a monotone base gate and a fence relation.
`fence v r` says that the visible occurrence `v` must precede the
writer `r`. -/
structure FenceSystem (α : Type*) where
  /-- The positive part: prerequisites, thresholds, static checks. -/
  base : MonotoneGate α
  /-- The fences, visible end first. -/
  fence : α → α → Prop
  /-- No occurrence is fenced from itself. -/
  irrefl : ∀ v, ¬fence v v

/-! ## Prefix closure -/

/-- A word is a prefix of a complete word of the gate over `E`. -/
def PrefixOfComplete (G : α → Finset α → Prop) (E : Finset α) (u : List α) : Prop :=
  ∃ v, Legal G (u ++ v) ∧ (u ++ v).toFinset = E

/-- Every letter of a legal word is enabled somewhere, so a gate that
enables only letters of `E` writes only letters of `E`. -/
theorem mem_of_legalFrom {G : α → Finset α → Prop} {E : Finset α}
    (hG : ∀ x s, G x s → x ∈ E) :
    ∀ (s : Finset α) (w : List α), LegalFrom G s w → ∀ x ∈ w, x ∈ E
  | _, [], _ => fun _ h => (List.not_mem_nil h).elim
  | s, y :: w, ⟨_, hy, hw⟩ => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hG _ s hy
    · exact mem_of_legalFrom hG (insert y s) w hw x hx

namespace FenceSystem

variable (S : FenceSystem α)

/-- The early reading: the visible occurrence checks, when it runs,
that no writer it is fenced from has run. -/
def early (x : α) (s : Finset α) : Prop :=
  S.base.Enabled x s ∧ ∀ r ∈ s, ¬S.fence x r

/-- The late reading: a writer waits for every visible occurrence it
is fenced from. -/
def late (x : α) (s : Finset α) : Prop :=
  S.base.Enabled x s ∧ ∀ v, S.fence v x → v ∈ s

/-- The late reading is positive. -/
def lateGate : MonotoneGate α where
  Enabled := S.late
  mono x s t hst h := ⟨S.base.mono x s t hst h.1, fun v hv => hst (h.2 v hv)⟩

/-- **The late reading is locally persistent.** -/
theorem late_locallyPersistent : LocallyPersistent S.late :=
  monotone_locallyPersistent S.lateGate

/-- The late legal words are the basic words of an antimatroid. -/
theorem late_legal_iff (w : List α) :
    Legal S.late w ↔ Basic (family S.late_locallyPersistent) w :=
  legal_iff S.late_locallyPersistent w

/-- The early reading from a set: base legality, no fence back into the
start set, and every fence respected in word order. -/
theorem legalFrom_early_iff :
    ∀ (s : Finset α) (w : List α),
      LegalFrom S.early s w ↔
        LegalFrom S.base.Enabled s w ∧ (∀ x ∈ w, ∀ r ∈ s, ¬S.fence x r) ∧
          w.Pairwise (fun a b => ¬S.fence b a)
  | s, [] => by simp [LegalFrom]
  | s, x :: w => by
    rw [legalFrom_cons, legalFrom_cons, legalFrom_early_iff (insert x s) w, List.pairwise_cons]
    constructor
    · rintro ⟨hx, ⟨hb, hf⟩, hw, hout, hp⟩
      refine ⟨⟨hx, hb, hw⟩, fun y hy r hr => ?_, fun y hy => hout y hy x
        (Finset.mem_insert_self x s), hp⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hf r hr
      · exact hout y hy r (Finset.mem_insert_of_mem hr)
    · rintro ⟨⟨hx, hb, hw⟩, hout, hxw, hp⟩
      refine ⟨hx, ⟨hb, fun r hr => hout x List.mem_cons_self r hr⟩, hw, fun y hy r hr => ?_, hp⟩
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hxw y hy
      · exact hout y (List.mem_cons_of_mem x hy) r hr

/-- The late reading from a set, when the start set and the word hold
every fence source of the word's writers. -/
theorem legalFrom_late_iff :
    ∀ (s : Finset α) (w : List α), (∀ v r, S.fence v r → r ∈ w → v ∈ s ∨ v ∈ w) →
      (LegalFrom S.late s w ↔
        LegalFrom S.base.Enabled s w ∧ w.Pairwise (fun a b => ¬S.fence b a))
  | s, [], _ => by simp [LegalFrom]
  | s, x :: w, hcl => by
    have hcl' : ∀ v r, S.fence v r → r ∈ w → v ∈ insert x s ∨ v ∈ w := by
      intro v r hv hr
      rcases hcl v r hv (List.mem_cons_of_mem x hr) with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (Finset.mem_insert_self v s)
        · exact Or.inr h
    rw [legalFrom_cons, legalFrom_cons, legalFrom_late_iff (insert x s) w hcl', List.pairwise_cons]
    constructor
    · rintro ⟨hx, ⟨hb, hf⟩, hw, hp⟩
      refine ⟨⟨hx, hb, hw⟩, fun y hy hfy => ?_, hp⟩
      exact (legalFrom_nodup _ _ hw).2 y hy (Finset.mem_insert_of_mem (hf y hfy))
    · rintro ⟨⟨hx, hb, hw⟩, hxw, hp⟩
      refine ⟨hx, ⟨hb, fun v hv => ?_⟩, hw, hp⟩
      rcases hcl v x hv List.mem_cons_self with h | h
      · exact h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd hv (S.irrefl v)
        · exact absurd hv (hxw v h)

/-- **The readings agree on fence-closed words.** -/
theorem early_iff_late {w : List α} (hcl : ∀ v r, S.fence v r → r ∈ w → v ∈ w) :
    Legal S.early w ↔ Legal S.late w := by
  unfold Legal
  rw [legalFrom_early_iff, legalFrom_late_iff S ∅ w fun v r h hr => Or.inr (hcl v r h hr)]
  simp

/-- **Complete words agree.** Over a carrier that holds every fence's
visible end, the early and late readings admit the same words of full
support. -/
theorem complete_iff {E : Finset α} (hE : ∀ v r, S.fence v r → v ∈ E) {w : List α}
    (hw : w.toFinset = E) : Legal S.early w ↔ Legal S.late w :=
  S.early_iff_late fun v r h _ => by
    rw [← List.mem_toFinset, hw]
    exact hE v r h

/-! ### Semantics (a): the run fixes the observation -/

/-- Prefixes of complete words are late words. -/
theorem late_of_prefixOfComplete {E : Finset α} (hE : ∀ v r, S.fence v r → v ∈ E) {u : List α}
    (h : PrefixOfComplete S.early E u) : Legal S.late u := by
  obtain ⟨v, hv, hvE⟩ := h
  have hl := (S.complete_iff hE hvE).mp hv
  unfold Legal at hl
  rw [legalFrom_append] at hl
  exact hl.1

/-- **Semantics (a).** When the base gate enables only letters of the
carrier, the prefix closure of the complete language is the late
language exactly when the full carrier is late-reachable. -/
theorem prefixOfComplete_iff_reachable {E : Finset α} (hE : ∀ v r, S.fence v r → v ∈ E)
    (hcarrier : ∀ x s, S.base.Enabled x s → x ∈ E) :
    (∀ u, PrefixOfComplete S.early E u ↔ Legal S.late u) ↔ Reachable S.late E := by
  constructor
  · intro h
    obtain ⟨v, hv, hvE⟩ := (h []).mpr trivial
    rw [List.nil_append] at hv hvE
    have := reachable_of_legalFrom Reachable.empty ((S.complete_iff hE hvE).mp hv)
    rwa [Finset.union_empty, hvE] at this
  · intro hR u
    refine ⟨S.late_of_prefixOfComplete hE, fun hu => ?_⟩
    obtain ⟨w, hw, hwE⟩ := exists_legal_of_reachable hR
    obtain ⟨g, hg, hset⟩ := merge S.late_locallyPersistent u w Reachable.empty hu hw
    have hsub : u.toFinset ⊆ E := fun x hx =>
      mem_of_legalFrom (fun x s h => hcarrier x s h.1) ∅ u hu x (List.mem_toFinset.mp hx)
    have hfull : (u ++ g).toFinset = E := by
      rw [hset, hwE, Finset.union_eq_right.mpr hsub]
    exact ⟨g, (S.complete_iff hE hfull).mpr hg, hfull⟩

/-! ### Semantics (b): only the shown observations are fixed -/

/-- The fence system at a support: only fences whose visible end lies
in the support. -/
def restrict (X : Finset α) : FenceSystem α where
  base := S.base
  fence v r := v ∈ X ∧ S.fence v r
  irrefl v h := S.irrefl v h.2

/-- **Semantics (b), support by support.** The early words of support
`X` are the basic words of support `X` of the positive system at `X`. -/
theorem early_support_iff {X : Finset α} {w : List α} (hw : w.toFinset = X) :
    Legal S.early w ↔ Basic (S.restrict X).lateGate.family w := by
  rw [← MonotoneGate.legal_iff]
  show Legal S.early w ↔ Legal (S.restrict X).late w
  have hcl : ∀ v r, (S.restrict X).fence v r → r ∈ w → v ∈ (∅ : Finset α) ∨ v ∈ w :=
    fun v r h _ => Or.inr (by rw [← List.mem_toFinset, hw]; exact h.1)
  unfold Legal
  rw [legalFrom_early_iff, legalFrom_late_iff (S.restrict X) ∅ w hcl]
  have hp : w.Pairwise (fun a b => ¬S.fence b a) ↔
      w.Pairwise (fun a b => ¬(S.restrict X).fence b a) := by
    refine List.Pairwise.iff_of_mem fun {a b} _ hb => ?_
    have hbX : b ∈ X := by rw [← hw]; exact List.mem_toFinset.mpr hb
    exact not_congr ⟨fun h => ⟨hbX, h⟩, fun h => h.2⟩
  rw [hp]
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
  rfl

end FenceSystem

/-! ### Commitment -/

section Commitment

variable [LinearOrder α] (S : FenceSystem α)
  [DecidablePred (family S.late_locallyPersistent).Feasible]

/-- **Sound commitment under semantics (a).** Two prefixes of complete
words are joined by a path through late words exactly when the
canonical words of their executed sets agree. -/
theorem prefix_connected_iff_canon_eq {E : Finset α} (hE : ∀ v r, S.fence v r → v ∈ E)
    {u v : List α} (hu : PrefixOfComplete S.early E u) (hv : PrefixOfComplete S.early E v) :
    CanonicalWords.Connected (family S.late_locallyPersistent) u v ↔
      CanonicalWords.canon (family S.late_locallyPersistent) u.toFinset =
        CanonicalWords.canon (family S.late_locallyPersistent) v.toFinset :=
  legal_connected_iff_canon_eq S.late_locallyPersistent (S.late_of_prefixOfComplete hE hu)
    (S.late_of_prefixOfComplete hE hv)

/-- **The canonical word is committable.** When the full carrier is
late-reachable, the canonical word of a prefix's executed set is again
a prefix of a complete word. -/
theorem canon_prefixOfComplete {E : Finset α} (hE : ∀ v r, S.fence v r → v ∈ E)
    (hcarrier : ∀ x s, S.base.Enabled x s → x ∈ E) (hR : Reachable S.late E) {u : List α}
    (hu : PrefixOfComplete S.early E u) :
    PrefixOfComplete S.early E
      (CanonicalWords.canon (family S.late_locallyPersistent) u.toFinset) := by
  have hiff := (S.prefixOfComplete_iff_reachable hE hcarrier).mpr hR
  apply (hiff _).mpr
  apply canon_legal S.late_locallyPersistent
  have := reachable_of_legalFrom Reachable.empty (S.late_of_prefixOfComplete hE hu)
  rwa [Finset.union_empty] at this

omit [DecidablePred (family S.late_locallyPersistent).Feasible] in
/-- **Commitment under semantics (b), at one support.** An early word
of support `X` lies in the class of the canonical word of the positive
system at `X`, and that canonical word is early. -/
theorem canon_support_early {X : Finset α} [DecidablePred (S.restrict X).lateGate.family.Feasible]
    {w : List α} (hw : Legal S.early w) (hwX : w.toFinset = X) :
    Legal S.early (CanonicalWords.canon (S.restrict X).lateGate.family X) ∧
      CanonicalWords.Connected (S.restrict X).lateGate.family w
        (CanonicalWords.canon (S.restrict X).lateGate.family X) := by
  have hb : Basic (S.restrict X).lateGate.family w := (S.early_support_iff hwX).mp hw
  have hsp : CanonicalWords.Spanned (S.restrict X).lateGate.family X := ⟨w, hb, hwX⟩
  refine ⟨(S.early_support_iff (CanonicalWords.canon_toFinset _ hsp)).mpr
    (CanonicalWords.canon_basic _ hsp), ?_⟩
  have := CanonicalWords.connected_canon (S.restrict X).lateGate.family hb
  rwa [hwX] at this

end Commitment

/-! ## Exhibits of the abstract compilation -/

section Exhibits

/-- Baseline `0`, target `5`; the writers contribute `3`, `5`, `6`. -/
def fiveQ : Fin 3 → Unit → ℕ
  | 0, _ => 3
  | 1, _ => 5
  | _, _ => 6

/-- **The fixed target, not the transient state, sets the fence.** The
contribution `3` raises the state and needs no fence; the witness `5`
completes the observation; the contribution `6` spoils it permanently. -/
theorem five_row :
    stateOf (fun _ => 0) fiveQ {0} ≠ (fun _ => 5) ∧
      stateOf (fun _ => 0) fiveQ {0, 1} = (fun _ => 5) ∧
      ¬Spoils (fun _ => 5) fiveQ 0 ∧ Spoils (fun _ => 5) fiveQ 2 ∧
      stateOf (fun _ => 0) fiveQ {0, 1, 2} ≠ (fun _ => 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [stateOf, Spoils, fiveQ, funext_iff, Pi.le_def]

/-- The free base gate. -/
def freeGate (α : Type*) : MonotoneGate α := ⟨fun _ _ => True, fun _ _ _ _ _ => trivial⟩

/-- One fence: the visible `0` precedes the writer `1`. -/
def oneFence : FenceSystem (Fin 2) where
  base := freeGate (Fin 2)
  fence v r := v = 0 ∧ r = 1
  irrefl v h := by rw [h.1] at h; exact absurd h.2 (by decide)

instance : ∀ x s, Decidable (oneFence.early x s) := fun x s =>
  inferInstanceAs (Decidable (True ∧ ∀ r ∈ s, ¬(x = 0 ∧ r = 1)))

instance : ∀ x s, Decidable (oneFence.late x s) := fun x s =>
  inferInstanceAs (Decidable (True ∧ ∀ v, v = 0 ∧ x = 1 → v ∈ s))

/-- The compiled readings are the two-letter fences of
`LocalPersistence`. -/
theorem oneFence_readings (x : Fin 2) (s : Finset (Fin 2)) :
    (oneFence.early x s ↔ earlyFenceEnabled x s) ∧ (oneFence.late x s ↔ lateFenceEnabled x s) := by
  revert x s
  decide

/-- **The early reading is not one antimatroid language.** -/
theorem oneFence_early_not_locallyPersistent : ¬LocallyPersistent oneFence.early := by
  have h : oneFence.early = earlyFenceEnabled :=
    funext fun x => funext fun s => propext (oneFence_readings x s).1
  rw [h]
  exact earlyFence_not_locallyPersistent

/-- **The positive system depends on the support.** The early word
`[1]` is late-legal in the system restricted to `{1}` and not in the
system restricted to `{0, 1}`. -/
theorem oneFence_support_row :
    Legal oneFence.early ([1] : List (Fin 2)) ∧
      ¬Legal (oneFence.restrict {0, 1}).late ([1] : List (Fin 2)) ∧
      Legal (oneFence.restrict {1}).late ([1] : List (Fin 2)) := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨-, ⟨-, h⟩, -⟩
    exact absurd (h 0 ⟨by decide, rfl, rfl⟩) (by decide)
  · refine ⟨by decide, ⟨trivial, fun v hv => absurd hv.1 ?_⟩, trivial⟩
    rcases hv with ⟨hv1, rfl, -⟩
    decide

/-- A base guard and a fence in a cycle: the base asks `1` before `0`,
the fence asks `0` before `1`. -/
def cycleFence : FenceSystem (Fin 2) where
  base := ⟨fun x s => x = 0 → 1 ∈ s, fun _ _ _ hst h hx => hst (h hx)⟩
  fence v r := v = 0 ∧ r = 1
  irrefl v h := by rw [h.1] at h; exact absurd h.2 (by decide)

/-- **The completion premise is not free.** The late reading of the
cycle admits only the empty word, so the full carrier is not
late-reachable, and the prefix closure of the complete language is not
the late language. -/
theorem cycleFence_row :
    ¬Reachable cycleFence.late {0, 1} ∧
      ¬∀ u, PrefixOfComplete cycleFence.early {0, 1} u ↔ Legal cycleFence.late u := by
  have hnil : ∀ x : Fin 2, ¬cycleFence.late x ∅ := by
    intro x ⟨hb, hf⟩
    fin_cases x
    · exact absurd (hb rfl) (Finset.notMem_empty 1)
    · exact absurd (hf 0 ⟨rfl, rfl⟩) (Finset.notMem_empty 0)
  have hR : ¬Reachable cycleFence.late {0, 1} := by
    intro h
    obtain ⟨w, hw, hwE⟩ := exists_legal_of_reachable h
    cases w with
    | nil => exact absurd hwE (by decide)
    | cons x w => exact hnil x hw.2.1
  refine ⟨hR, fun h => hR ((cycleFence.prefixOfComplete_iff_reachable ?_ ?_).mp h)⟩
  · intro v r hv
    rw [hv.1]
    decide
  · intro x _ _
    fin_cases x <;> decide

end Exhibits

end FenceCompilation

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.FenceCompilation.witnessed_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.witnessed_mono

/-- info: 'MinervaOrder.FenceCompilation.stateOf_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.stateOf_apply

/-- info: 'MinervaOrder.FenceCompilation.stateOf_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.stateOf_eq_iff

/-- info: 'MinervaOrder.FenceCompilation.stateOf_eq_iff_spoils' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.stateOf_eq_iff_spoils

/-- info: 'MinervaOrder.FenceCompilation.stateOf_ne_of_spoils' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.stateOf_ne_of_spoils

/-- info: 'MinervaOrder.FenceCompilation.stateOf_insert_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.stateOf_insert_of_le

/-- info: 'MinervaOrder.FenceCompilation.spoils_iff_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.spoils_iff_of_eq

/-- info: 'MinervaOrder.FenceCompilation.mem_of_legalFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.mem_of_legalFrom

/-- info: 'MinervaOrder.FenceCompilation.FenceSystem.late_locallyPersistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.FenceSystem.late_locallyPersistent

/-- info: 'MinervaOrder.FenceCompilation.FenceSystem.late_legal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.FenceSystem.late_legal_iff

/-- info: 'MinervaOrder.FenceCompilation.FenceSystem.legalFrom_early_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.FenceSystem.legalFrom_early_iff

/-- info: 'MinervaOrder.FenceCompilation.FenceSystem.legalFrom_late_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.FenceSystem.legalFrom_late_iff

/-- info: 'MinervaOrder.FenceCompilation.FenceSystem.early_iff_late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.FenceSystem.early_iff_late

/-- info: 'MinervaOrder.FenceCompilation.FenceSystem.complete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.FenceSystem.complete_iff

/-- info: 'MinervaOrder.FenceCompilation.FenceSystem.late_of_prefixOfComplete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.FenceSystem.late_of_prefixOfComplete

/-- info: 'MinervaOrder.FenceCompilation.FenceSystem.prefixOfComplete_iff_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.FenceSystem.prefixOfComplete_iff_reachable

/-- info: 'MinervaOrder.FenceCompilation.FenceSystem.early_support_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.FenceSystem.early_support_iff

/-- info: 'MinervaOrder.FenceCompilation.prefix_connected_iff_canon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.prefix_connected_iff_canon_eq

/-- info: 'MinervaOrder.FenceCompilation.canon_prefixOfComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.canon_prefixOfComplete

/-- info: 'MinervaOrder.FenceCompilation.canon_support_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.canon_support_early

/-- info: 'MinervaOrder.FenceCompilation.five_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.five_row

/-- info: 'MinervaOrder.FenceCompilation.oneFence_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.oneFence_readings

/-- info: 'MinervaOrder.FenceCompilation.oneFence_early_not_locallyPersistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.oneFence_early_not_locallyPersistent

/-- info: 'MinervaOrder.FenceCompilation.oneFence_support_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.oneFence_support_row

/-- info: 'MinervaOrder.FenceCompilation.cycleFence_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceCompilation.cycleFence_row

end MinervaOrder
