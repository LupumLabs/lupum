import Mathlib.Combinatorics.SetFamily.LYM
import MinervaOrder.MedianFamily

/-!
# Configuration families: runs, representation, and seeds (S828 intake)

The question. A floor family is a set of states. Three questions stay open after the grade
taxonomy. Which families are the states a machine can actually walk into one event at a time,
and is a fixed-point family such a set? Which grade combination is exactly the class of prime
structures with binary conflict, so that a proposed atom is priced by one decision? And when
intersection closure fails, so some seed has no least extension, what replaces it?

The model. A family is a finite set of finite sets over the active carrier, the union of its
members. A run is a repetition-free word whose every prefix is a member, so a run adds one
event at a time. The reach of a family is the set of members that a run attains.

What the module owns:

* the run layer: `mem_reach_iff` reads the reach as the run-attainable members, `reach_subset`
  and `reach_accessible` place the reach inside the family as an accessible subfamily,
  `subset_reach_of_accessible` makes it the largest such, and `reach_eq_iff_accessible` is the
  headline. `reach_fixedFamily_iff` instantiates it at a monotone round, and
  `not_fixedFamily_of_univ_notMem` bars every extensive round from a family that omits the
  universe. Coincidence-freeness is necessary and not sufficient: `gap_row` and
  `gap_fixedFamily` exhibit a rooted coincidence-free intersection-closed fixed family whose
  reach is proper;
* the representation layer: `exists_agree_of_majorityClosed` is two-decomposability by the
  elementary three-voter argument, `eq_conf_of_majorityClosed` puts a rooted majority-closed
  family in canonical form, and `primeBinary_iff_rooted_coincidenceFree_majorityClosed` and
  `primeBinary_iff_accessible_majorityClosed` are the class equality. `primeBinary_unionClosed_iff`
  and `primeBinary_unionClosed_iff_eq_ideals` price the empty conflict, and
  `majorityClosed_iff_binaryConflict` with `majorityClosed_iff_pairwiseConsistentUnion` places
  majority as the binary-conflict grade inside the stable base class;
* the seed layer: `interClosed_iff_fiber_hasLeast` and `boundedInter_iff_seedInterval_hasLeast`
  say which closure grade gives a least extension, globally and inside an interval. Without it
  the least state is replaced by the antichain `minExt` of minimal extensions
  (`minExt_antichain`, `minExt_singleton_iff`), whose width obeys the Sperner bound
  `card_minExt_le`. For a prime family with binary conflict the extension is computed by one
  guarded causal closure (`guardedClose_spec`);
* the exhibits, decided: the atomic bundle, the chain, the conflict pair, the alternative
  history, the van Glabbeek and Plotkin triangle, the three-event hyperconflict, the two-skeleton, and a
  five-event family with six minimal extensions attaining the Sperner bound although every
  pair of events co-occurs.

Non-claims. No native event-structure definition is formalized: the prime class with binary
conflict is stated in canonical form on the active carrier, and the correspondence to a
syntactic presentation stays with the report. No asymmetric-conflict structure is formalized;
the non-realizability of the two-skeleton family is decided in the Rust twin only. No domain
theory, no infinite family, and no complexity claim.
-/

namespace MinervaOrder.ConfigurationFamily

open FloorFamily MedianFamily

variable {α : Type*} [DecidableEq α]

/-! ## Runs and reach

A run adds one event at a time. The reach is computed by stages: stage `k` holds the members
that a run of length at most `k` attains. -/

/-- A run is a repetition-free word whose every prefix is a member. -/
def IsRun (C : Family α) (w : List α) : Prop :=
  w.Nodup ∧ ∀ k, (w.take k).toFinset ∈ C

/-- The members a run of length at most `k` attains. -/
def reachStage (C : Family α) : ℕ → Family α
  | 0 => C.filter (· = ∅)
  | k + 1 => reachStage C k ∪ C.filter fun x => ∃ e ∈ x, x.erase e ∈ reachStage C k

/-- The run-attainable members of a family. -/
def reach (C : Family α) : Family α := reachStage C (carrier C).card

theorem reachStage_zero (C : Family α) : reachStage C 0 = C.filter (· = ∅) := rfl

theorem reachStage_succ (C : Family α) (k : ℕ) :
    reachStage C (k + 1) =
      reachStage C k ∪ C.filter fun x => ∃ e ∈ x, x.erase e ∈ reachStage C k := rfl

theorem toFinset_concat (w : List α) (e : α) : (w ++ [e]).toFinset = insert e w.toFinset := by
  ext a
  simp only [List.toFinset_append, Finset.mem_union, List.toFinset_cons, List.toFinset_nil,
    Finset.insert_empty, Finset.mem_singleton, Finset.mem_insert]
  tauto

theorem run_toFinset_mem {C : Family α} {w : List α} (h : IsRun C w) : w.toFinset ∈ C := by
  have h' := h.2 w.length
  rwa [List.take_length] at h'

/-- Extending a run by a fresh event whose closed word is a member is a run. -/
theorem isRun_concat {C : Family α} {w : List α} {e : α} (h : IsRun C w) (he : e ∉ w)
    (hx : insert e w.toFinset ∈ C) : IsRun C (w ++ [e]) := by
  refine ⟨((List.perm_append_singleton e w).nodup_iff).mpr (List.nodup_cons.mpr ⟨he, h.1⟩),
    fun k => ?_⟩
  by_cases hk : k ≤ w.length
  · rw [List.take_append_of_le_length hk]
    exact h.2 k
  · rw [List.take_of_length_le (by simp; omega), toFinset_concat]
    exact hx

theorem notMem_of_isRun_concat {C : Family α} {w : List α} {e : α} (h : IsRun C (w ++ [e])) :
    e ∉ w :=
  (List.nodup_cons.mp (((List.perm_append_singleton e w).nodup_iff).mp h.1)).1

/-- Every prefix of a run is a run. -/
theorem isRun_of_concat {C : Family α} {w : List α} {e : α} (h : IsRun C (w ++ [e])) :
    IsRun C w := by
  refine ⟨List.Nodup.sublist (List.sublist_append_left w [e]) h.1, fun k => ?_⟩
  by_cases hk : k ≤ w.length
  · have h' := h.2 k
    rwa [List.take_append_of_le_length hk] at h'
  · rw [List.take_of_length_le (Nat.not_le.mp hk).le]
    have h' := h.2 w.length
    rwa [List.take_append_of_le_length le_rfl, List.take_length] at h'

theorem mem_reachStage_iff {C : Family α} {x : Finset α} {k : ℕ} :
    x ∈ reachStage C k ↔ ∃ w, IsRun C w ∧ w.toFinset = x ∧ w.length ≤ k := by
  induction k generalizing x with
  | zero =>
    rw [reachStage_zero, Finset.mem_filter]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨[], ⟨List.nodup_nil, fun _ => by simpa using hx⟩, List.toFinset_nil, le_rfl⟩
    · rintro ⟨w, hw, rfl, hlen⟩
      obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      exact ⟨by simpa using hw.2 0, List.toFinset_nil⟩
  | succ k ih =>
    constructor
    · intro hx
      rw [reachStage_succ, Finset.mem_union, Finset.mem_filter] at hx
      rcases hx with hx | ⟨hxC, e, he, hek⟩
      · obtain ⟨w, hw, hwx, hlen⟩ := ih.mp hx
        exact ⟨w, hw, hwx, hlen.trans (Nat.le_succ k)⟩
      · obtain ⟨w, hw, hwx, hlen⟩ := ih.mp hek
        have hew : e ∉ w := by
          rw [← List.mem_toFinset, hwx]
          exact Finset.notMem_erase e x
        have hins : insert e w.toFinset = x := by
          rw [hwx]
          exact Finset.insert_erase he
        exact ⟨w ++ [e], isRun_concat hw hew (hins ▸ hxC), by rw [toFinset_concat, hins], by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
    · rintro ⟨w, hw, rfl, hlen⟩
      rw [reachStage_succ, Finset.mem_union, Finset.mem_filter]
      by_cases hk : w.length ≤ k
      · exact Or.inl (ih.mpr ⟨w, hw, rfl, hk⟩)
      · rcases List.eq_nil_or_concat w with rfl | ⟨w', e, rfl⟩
        · exact absurd (Nat.zero_le k) hk
        · rw [List.concat_eq_append] at hw hlen hk ⊢
          have hew : e ∉ w'.toFinset := by
            rw [List.mem_toFinset]
            exact notMem_of_isRun_concat hw
          refine Or.inr ⟨run_toFinset_mem hw, e, ?_, ?_⟩
          · rw [toFinset_concat]
            exact Finset.mem_insert_self e w'.toFinset
          · rw [toFinset_concat, Finset.erase_insert hew]
            refine ih.mpr ⟨w', isRun_of_concat hw, rfl, ?_⟩
            simp only [List.length_append, List.length_cons, List.length_nil] at hk hlen
            omega

/-- **The reach is the run-attainable part.** -/
theorem mem_reach_iff {C : Family α} {x : Finset α} :
    x ∈ reach C ↔ ∃ w, IsRun C w ∧ w.toFinset = x := by
  rw [reach, mem_reachStage_iff]
  refine ⟨fun ⟨w, hw, hwx, _⟩ => ⟨w, hw, hwx⟩, fun ⟨w, hw, hwx⟩ => ⟨w, hw, hwx, ?_⟩⟩
  rw [← List.toFinset_card_of_nodup hw.1]
  exact Finset.card_le_card fun a ha =>
    Finset.le_sup (f := id) (run_toFinset_mem hw) ha

theorem reachStage_subset (C : Family α) (k : ℕ) : reachStage C k ⊆ C := by
  induction k with
  | zero => exact Finset.filter_subset _ _
  | succ k ih =>
    rw [reachStage_succ]
    exact Finset.union_subset ih (Finset.filter_subset _ _)

theorem reachStage_mono (C : Family α) {k m : ℕ} (h : k ≤ m) :
    reachStage C k ⊆ reachStage C m := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (by rw [reachStage_succ]; exact Finset.subset_union_left)
    · rw [le_antisymm h hge]

theorem reach_subset (C : Family α) : reach C ⊆ C := reachStage_subset C _

theorem reachStage_accessible (C : Family α) (k : ℕ) : Accessible (reachStage C k) := by
  induction k with
  | zero =>
    intro x hx hne
    rw [reachStage_zero, Finset.mem_filter] at hx
    exact absurd hx.2 hne
  | succ k ih =>
    intro x hx hne
    rw [reachStage_succ, Finset.mem_union, Finset.mem_filter] at hx
    have hmono := reachStage_mono C (Nat.le_succ k)
    rcases hx with hx | ⟨_, e, he, hek⟩
    · obtain ⟨e, he, hxe⟩ := ih x hx hne
      exact ⟨e, he, hmono hxe⟩
    · exact ⟨e, he, hmono hek⟩

/-- **The reach is accessible.** -/
theorem reach_accessible (C : Family α) : Accessible (reach C) := reachStage_accessible C _

/-- **The reach is the largest accessible subfamily.** -/
theorem subset_reach_of_accessible {C D : Family α} (hD : D ⊆ C) (ha : Accessible D) :
    D ⊆ reach C := by
  have key : ∀ n, ∀ x ∈ D, x.card = n → x ∈ reachStage C n := by
    intro n
    induction n with
    | zero =>
      intro x hx hc
      rw [reachStage_zero, Finset.mem_filter]
      exact ⟨hD hx, Finset.card_eq_zero.mp hc⟩
    | succ n ih =>
      intro x hx hc
      have hne : x ≠ ∅ := by
        rintro rfl
        simp at hc
      obtain ⟨e, he, hxe⟩ := ha x hx hne
      rw [reachStage_succ, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hD hx, e, he, ih _ hxe (by rw [Finset.card_erase_of_mem he, hc]; omega)⟩
  intro x hx
  refine reachStage_mono C ?_ (key x.card x hx rfl)
  exact Finset.card_le_card fun a ha' => Finset.le_sup (f := id) (hD hx) ha'

/-- **Reach completeness.** A family is its own reach exactly when it is accessible: every member is
attained by a one-event walk through members. Whether a machine's runs are such walks is the
machine's premise, not this theorem's. -/
theorem reach_eq_iff_accessible (C : Family α) : reach C = C ↔ Accessible C := by
  constructor
  · intro h
    rw [← h]
    exact reach_accessible C
  · intro h
    exact Finset.Subset.antisymm (reach_subset C) (subset_reach_of_accessible subset_rfl h)

/-- The reach of a fixed family is the whole family exactly when the family is accessible. -/
theorem reach_fixedFamily_iff [Fintype α] (Φ : Finset α → Finset α) :
    reach (fixedFamily Φ) = fixedFamily Φ ↔ Accessible (fixedFamily Φ) :=
  reach_eq_iff_accessible _

/-- **The impossibility.** An extensive round fixes the universe, so no extensive round has a
family that omits it. -/
theorem not_fixedFamily_of_univ_notMem [Fintype α] {C : Family α} (h : Finset.univ ∉ C)
    (Φ : Finset α → Finset α) (he : Extensive Φ) : fixedFamily Φ ≠ C := by
  rintro rfl
  exact h (univ_mem_fixedFamily he)

/-- The gap family: a coincidence-free fixed family whose reach is proper. -/
def gap : Family (Fin 3) := {∅, {0}, {1}, {0, 1, 2}}

set_option maxRecDepth 4096 in
/-- Coincidence-freeness is necessary and not sufficient for accessibility: the gap family is
rooted, coincidence-free and intersection-closed, and its reach misses the universe. -/
theorem gap_row :
    Rooted gap ∧ CoincidenceFree gap ∧ InterClosed gap ∧ Finset.univ ∈ gap ∧
      ¬Accessible gap ∧ ¬BoundedUnion gap ∧ reach gap = {∅, {0}, {1}} := by
  decide

/-- The gap family is the fixed family of a monotone extensive round. -/
theorem gap_fixedFamily : fixedFamily (close gap (by decide)) = gap :=
  fixedFamily_close _ (by decide)

/-! ## The canonical down-set

The events forced by a seed, read inside the active carrier. -/

/-- The canonical down-set of a seed inside the active carrier. -/
def downSet (C : Family α) (S : Finset α) : Finset α :=
  (carrier C).filter fun e => ∃ s ∈ S, canon C e s

theorem mem_downSet {C : Family α} {S : Finset α} {e : α} :
    e ∈ downSet C S ↔ e ∈ carrier C ∧ ∃ s ∈ S, canon C e s := Finset.mem_filter

theorem subset_downSet {C : Family α} {S : Finset α} (hS : S ⊆ carrier C) : S ⊆ downSet C S :=
  fun s hs => mem_downSet.mpr ⟨hS hs, s, hs, canon_refl C s⟩

/-- The down-set of a seed is an ideal of the canonical relation. -/
theorem downSet_isIdeal (C : Family α) (S : Finset α) :
    IsIdeal (canon C) (carrier C) (downSet C S) := by
  refine ⟨Finset.filter_subset _ _, fun e he d hd hde => ?_⟩
  obtain ⟨-, s, hs, hes⟩ := mem_downSet.mp he
  exact mem_downSet.mpr ⟨hd, s, hs, canon_trans hde hes⟩

/-- Every member above a seed is above the seed's down-set. -/
theorem downSet_subset_of_mem {C : Family α} {S y : Finset α} (hy : y ∈ C) (hSy : S ⊆ y) :
    downSet C S ⊆ y := by
  intro e he
  obtain ⟨-, s, hs, hes⟩ := mem_downSet.mp he
  exact hes y hy (hSy hs)

/-! ## Two-decomposability and the prime class

Binary conflict is the failure of co-occurrence. A rooted majority-closed family is a
Baker and Pixley situation at arity two: agreement on every pair of coordinates lifts to
agreement on the carrier, and the family is then the conflict-free ideals of its canonical
relation. -/

/-- Two events never occur in one member. -/
def noCooccur (C : Family α) (e f : α) : Prop := ∀ x ∈ C, ¬(e ∈ x ∧ f ∈ x)

instance (C : Family α) : DecidableRel (noCooccur C) :=
  fun e f => inferInstanceAs (Decidable (∀ x ∈ C, ¬(e ∈ x ∧ f ∈ x)))

omit [DecidableEq α] in
/-- Non-co-occurrence is symmetric. -/
theorem noCooccur_symm {C : Family α} {e f : α} (h : noCooccur C e f) : noCooccur C f e :=
  fun x hx hfe => h x hx ⟨hfe.2, hfe.1⟩

omit [DecidableEq α] in
/-- Non-co-occurrence rides upward along the canonical relation. -/
theorem noCooccur_of_canon {C : Family α} {e f g : α} (h : noCooccur C e f) (hfg : canon C f g) :
    noCooccur C e g :=
  fun x hx hxg => h x hx ⟨hxg.1, hfg x hx hxg.2⟩

theorem pair_subset {w : Finset α} {e f : α} (he : e ∈ w) (hf : f ∈ w) :
    ({e, f} : Finset α) ⊆ w :=
  Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf)

/-- Two sets agreeing on two coordinates cut the pair equally. -/
theorem inter_pair_eq {x y : Finset α} {e f : α} (he : e ∈ x ↔ e ∈ y) (hf : f ∈ x ↔ f ∈ y) :
    x ∩ {e, f} = y ∩ {e, f} := by
  ext a
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hax, rfl | rfl⟩
    · exact ⟨he.mp hax, Or.inl rfl⟩
    · exact ⟨hf.mp hax, Or.inr rfl⟩
  · rintro ⟨hay, rfl | rfl⟩
    · exact ⟨he.mpr hay, Or.inl rfl⟩
    · exact ⟨hf.mpr hay, Or.inr rfl⟩

/-- Coordinatewise agreement over a set is agreement on that set. -/
theorem inter_eq_of_forall_mem_iff {x y T : Finset α} (h : ∀ a ∈ T, (a ∈ x ↔ a ∈ y)) :
    x ∩ T = y ∩ T := by
  ext a
  simp only [Finset.mem_inter]
  exact ⟨fun ha => ⟨(h a ha.2).mp ha.1, ha.2⟩, fun ha => ⟨(h a ha.2).mpr ha.1, ha.2⟩⟩

/-- A co-occurring pair has a witness. -/
theorem exists_of_not_noCooccur {C : Family α} {e f : α} (h : ¬noCooccur C e f) :
    ∃ z ∈ C, e ∈ z ∧ f ∈ z := by
  by_contra hcon
  exact h fun z hz hz' => hcon ⟨z, hz, hz'⟩

/-- A failed precedence has a witness. -/
theorem exists_of_not_canon {C : Family α} {d e : α} (h : ¬canon C d e) :
    ∃ z ∈ C, e ∈ z ∧ d ∉ z := by
  by_contra hcon
  exact h fun z hz hez => not_not.mp fun hdz => hcon ⟨z, hz, hez, hdz⟩

/-- Membership through the canonical form. -/
theorem mem_of_conf_form {C : Family α} (hC : C = Conf (canon C) (noCooccur C) (carrier C))
    {x : Finset α} (hideal : IsIdeal (canon C) (carrier C) x)
    (hcf : ∀ e ∈ x, ∀ f ∈ x, ¬noCooccur C e f) : x ∈ C := by
  rw [hC, mem_Conf]
  exact ⟨hideal, hcf⟩

/-- Two matching voters determine membership in their majority. -/
theorem mem_majority_iff_of_two {x y₁ y₂ y₃ : Finset α} {a : α}
    (h : ((a ∈ x ↔ a ∈ y₁) ∧ (a ∈ x ↔ a ∈ y₂)) ∨
      ((a ∈ x ↔ a ∈ y₂) ∧ (a ∈ x ↔ a ∈ y₃)) ∨
      ((a ∈ x ↔ a ∈ y₃) ∧ (a ∈ x ↔ a ∈ y₁))) :
    a ∈ FloorFamily.majority y₁ y₂ y₃ ↔ a ∈ x := by
  rw [mem_majority]
  rcases h with h | h | h <;> tauto

/-- **Two-decomposability.** In a majority-closed family, a set matched by a member on every
pair of a coordinate set is matched by one member on the whole set. -/
theorem exists_agree_of_majorityClosed {C : Family α} (hm : FloorFamily.MajorityClosed C)
    (hne : C.Nonempty)
    (x : Finset α) : ∀ T : Finset α,
      (∀ e ∈ T, ∀ f ∈ T, ∃ y ∈ C, x ∩ {e, f} = y ∩ {e, f}) → ∃ y ∈ C, x ∩ T = y ∩ T := by
  intro T
  induction T using Finset.strongInduction with
  | _ T ih =>
    intro hpair
    have hstep : ∀ T' y' : Finset α, x ∩ T' = y' ∩ T' → ∀ a ∈ T', (a ∈ x ↔ a ∈ y') := by
      intro T' y' heq a ha
      constructor
      · intro hax
        have hm' : a ∈ x ∩ T' := Finset.mem_inter.mpr ⟨hax, ha⟩
        rw [heq] at hm'
        exact (Finset.mem_inter.mp hm').1
      · intro hay
        have hm' : a ∈ y' ∩ T' := Finset.mem_inter.mpr ⟨hay, ha⟩
        rw [← heq] at hm'
        exact (Finset.mem_inter.mp hm').1
    by_cases hT : T.card ≤ 2
    · rcases Finset.eq_empty_or_nonempty T with rfl | ⟨a, ha⟩
      · obtain ⟨y, hy⟩ := hne
        exact ⟨y, hy, by simp⟩
      · obtain ⟨e, f, rfl⟩ : ∃ e f, T = {e, f} := by
          rcases Nat.lt_or_ge T.card 2 with h1 | h2
          · have hone : T.card = 1 :=
              le_antisymm (Nat.lt_succ_iff.mp h1) (Finset.card_pos.mpr ⟨a, ha⟩)
            obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hone
            exact ⟨b, b, by rw [hb]; simp⟩
          · obtain ⟨b, c, -, hbc⟩ := Finset.card_eq_two.mp (le_antisymm hT h2)
            exact ⟨b, c, hbc⟩
        exact hpair e (Finset.mem_insert_self e {f}) f
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self f))
    · rw [Nat.not_le] at hT
      obtain ⟨e₁, he₁⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
      have h2 : 1 < (T.erase e₁).card := by
        rw [Finset.card_erase_of_mem he₁]
        omega
      obtain ⟨e₂, he₂, e₃, he₃, h23⟩ := Finset.one_lt_card.mp h2
      obtain ⟨h21, he₂T⟩ := Finset.mem_erase.mp he₂
      obtain ⟨h31, he₃T⟩ := Finset.mem_erase.mp he₃
      obtain ⟨y₁, hy₁, heq₁⟩ := ih (T.erase e₁) (Finset.erase_ssubset he₁)
        fun e he f hf => hpair e (Finset.erase_subset _ _ he) f (Finset.erase_subset _ _ hf)
      obtain ⟨y₂, hy₂, heq₂⟩ := ih (T.erase e₂) (Finset.erase_ssubset he₂T)
        fun e he f hf => hpair e (Finset.erase_subset _ _ he) f (Finset.erase_subset _ _ hf)
      obtain ⟨y₃, hy₃, heq₃⟩ := ih (T.erase e₃) (Finset.erase_ssubset he₃T)
        fun e he f hf => hpair e (Finset.erase_subset _ _ he) f (Finset.erase_subset _ _ hf)
      refine ⟨FloorFamily.majority y₁ y₂ y₃, hm _ hy₁ _ hy₂ _ hy₃,
        inter_eq_of_forall_mem_iff ?_⟩
      intro a ha
      have m₁ : a ≠ e₁ → (a ∈ x ↔ a ∈ y₁) := fun h =>
        hstep _ _ heq₁ a (Finset.mem_erase.mpr ⟨h, ha⟩)
      have m₂ : a ≠ e₂ → (a ∈ x ↔ a ∈ y₂) := fun h =>
        hstep _ _ heq₂ a (Finset.mem_erase.mpr ⟨h, ha⟩)
      have m₃ : a ≠ e₃ → (a ∈ x ↔ a ∈ y₃) := fun h =>
        hstep _ _ heq₃ a (Finset.mem_erase.mpr ⟨h, ha⟩)
      symm
      apply mem_majority_iff_of_two
      by_cases ha₁ : a = e₁
      · have b₂ := m₂ (by rintro rfl; exact h21 ha₁)
        have b₃ := m₃ (by rintro rfl; exact h31 ha₁)
        exact Or.inr (Or.inl ⟨b₂, b₃⟩)
      · by_cases ha₂ : a = e₂
        · have b₁ := m₁ ha₁
          have b₃ := m₃ (by rintro rfl; exact h23 ha₂.symm)
          exact Or.inr (Or.inr ⟨b₃, b₁⟩)
        · have b₁ := m₁ ha₁
          have b₂ := m₂ ha₂
          exact Or.inl ⟨b₁, b₂⟩

/-- **Canonical form.** A rooted majority-closed family is the conflict-free ideals of its
canonical relation on its active carrier. -/
theorem eq_conf_of_majorityClosed {C : Family α} (hr : Rooted C)
    (hm : FloorFamily.MajorityClosed C) :
    C = Conf (canon C) (noCooccur C) (carrier C) := by
  ext x
  rw [mem_Conf]
  constructor
  · intro hx
    exact ⟨isIdeal_canon_of_mem hx, fun e he f hf hcc => hcc x hx ⟨he, hf⟩⟩
  · rintro ⟨hideal, hcf⟩
    have hpairs : ∀ e ∈ carrier C, ∀ f ∈ carrier C, ∃ y ∈ C, x ∩ {e, f} = y ∩ {e, f} := by
      intro e he f hf
      by_cases hex : e ∈ x <;> by_cases hfx : f ∈ x
      · obtain ⟨z, hz, hez, hfz⟩ := exists_of_not_noCooccur (hcf e hex f hfx)
        exact ⟨z, hz, inter_pair_eq (iff_of_true hex hez) (iff_of_true hfx hfz)⟩
      · obtain ⟨z, hz, hez, hfz⟩ :=
          exists_of_not_canon fun hc => hfx (hideal.2 e hex f hf hc)
        exact ⟨z, hz, inter_pair_eq (iff_of_true hex hez) (iff_of_false hfx hfz)⟩
      · obtain ⟨z, hz, hfz, hez⟩ :=
          exists_of_not_canon fun hc => hex (hideal.2 f hfx e he hc)
        exact ⟨z, hz, inter_pair_eq (iff_of_false hex hez) (iff_of_true hfx hfz)⟩
      · exact ⟨∅, hr, inter_pair_eq (iff_of_false hex (Finset.notMem_empty e))
          (iff_of_false hfx (Finset.notMem_empty f))⟩
    obtain ⟨y, hy, heq⟩ := exists_agree_of_majorityClosed hm ⟨∅, hr⟩ x (carrier C) hpairs
    rw [Finset.inter_eq_left.mpr hideal.1,
      Finset.inter_eq_left.mpr (isIdeal_canon_of_mem hy).1] at heq
    exact heq ▸ hy

/-- A prime structure with binary hereditary conflict, in canonical form on its active
carrier. -/
def PrimeBinary (C : Family α) : Prop :=
  (∀ d ∈ carrier C, ∀ e ∈ carrier C, canon C d e → canon C e d → d = e) ∧
    C = Conf (canon C) (noCooccur C) (carrier C)

instance (C : Family α) : Decidable (PrimeBinary C) :=
  inferInstanceAs (Decidable ((∀ d ∈ carrier C, ∀ e ∈ carrier C,
    canon C d e → canon C e d → d = e) ∧ C = Conf (canon C) (noCooccur C) (carrier C)))

/-- A predecessor-closed subset of a member is a member. -/
theorem mem_of_subset_ideal {C : Family α} (h : PrimeBinary C) {x y : Finset α} (hx : x ∈ C)
    (hyx : y ⊆ x) (hd : ∀ a ∈ y, ∀ d ∈ carrier C, canon C d a → d ∈ y) : y ∈ C := by
  rw [h.2, mem_Conf]
  exact ⟨⟨hyx.trans (isIdeal_canon_of_mem hx).1, hd⟩,
    fun a ha b hb hcc => hcc x hx ⟨hyx ha, hyx hb⟩⟩

/-- Coincidence-freeness makes the canonical relation antisymmetric on the carrier. -/
theorem canon_antisymm_of_coincidenceFree {C : Family α} (hc : CoincidenceFree C) :
    ∀ d ∈ carrier C, ∀ e ∈ carrier C, canon C d e → canon C e d → d = e := by
  intro d _ e he hde hed
  by_contra hne
  obtain ⟨x, hx, hex⟩ := mem_carrier.mp he
  obtain ⟨y, hy, -, hiff⟩ := hc x hx d (hde x hx hex) e hex hne
  by_cases hdy : d ∈ y
  · exact hiff.mp hdy (hed y hy hdy)
  · exact hdy (hde y hy (not_not.mp fun h => hdy (hiff.mpr h)))

/-- A prime family with binary conflict is coincidence-free: the canonical down-set of one of
the two events inside a member separates them. -/
theorem coincidenceFree_of_primeBinary {C : Family α} (h : PrimeBinary C) :
    CoincidenceFree C := by
  intro x hx e he f hf hef
  have hcar : ∀ a ∈ x, a ∈ carrier C := fun a ha => (isIdeal_canon_of_mem hx).1 ha
  have hdown : ∀ g : α, x.filter (canon C · g) ∈ C := by
    intro g
    refine mem_of_subset_ideal h hx (Finset.filter_subset _ _) fun a ha d hd hda => ?_
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨hda x hx ha.1, canon_trans hda ha.2⟩
  by_cases hfe : canon C f e
  · have hnef : ¬canon C e f := fun hef' => hef (h.1 e (hcar e he) f (hcar f hf) hef' hfe)
    refine ⟨x.filter (canon C · f), hdown f, Finset.filter_subset _ _, ?_⟩
    have h1 : e ∉ x.filter (canon C · f) := fun hmem => hnef (Finset.mem_filter.mp hmem).2
    have h2 : f ∈ x.filter (canon C · f) := Finset.mem_filter.mpr ⟨hf, canon_refl C f⟩
    simp [h1, h2]
  · refine ⟨x.filter (canon C · e), hdown e, Finset.filter_subset _ _, ?_⟩
    have h1 : e ∈ x.filter (canon C · e) := Finset.mem_filter.mpr ⟨he, canon_refl C e⟩
    have h2 : f ∉ x.filter (canon C · e) := fun hmem => hfe (Finset.mem_filter.mp hmem).2
    simp [h1, h2]

/-- A prime family with binary conflict is accessible: erase an event with the largest
canonical history inside the member. -/
theorem accessible_of_primeBinary {C : Family α} (h : PrimeBinary C) : Accessible C := by
  intro x hx hne
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image x (fun a => (x.filter (canon C · a)).card)
    (Finset.nonempty_iff_ne_empty.mpr hne)
  refine ⟨e, he, mem_of_subset_ideal h hx (Finset.erase_subset e x) fun a ha d hd hda => ?_⟩
  rw [Finset.mem_erase] at ha ⊢
  refine ⟨fun hde => ?_, hda x hx ha.2⟩
  rw [hde] at hda
  have hcar : ∀ b ∈ x, b ∈ carrier C := fun b hb => (isIdeal_canon_of_mem hx).1 hb
  have hna : ¬canon C a e := fun hca => ha.1 (h.1 a (hcar a ha.2) e (hcar e he) hca hda)
  have hsub : x.filter (canon C · e) ⊆ x.filter (canon C · a) := by
    intro b hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, canon_trans hb.2 hda⟩
  have hlt : (x.filter (canon C · e)).card < (x.filter (canon C · a)).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha.2, canon_refl C a⟩,
        fun hmem => hna (Finset.mem_filter.mp hmem).2⟩)
  exact absurd (hmax a ha.2) (not_le.mpr hlt)

/-- **Theorem M.** The prime families with binary conflict are exactly the rooted
coincidence-free majority-closed families. -/
theorem primeBinary_iff_rooted_coincidenceFree_majorityClosed (C : Family α) :
    PrimeBinary C ↔ Rooted C ∧ CoincidenceFree C ∧ FloorFamily.MajorityClosed C := by
  constructor
  · intro h
    refine ⟨?_, coincidenceFree_of_primeBinary h, ?_⟩
    · rw [h.2]
      exact Conf_rooted _ _ _
    · rw [h.2]
      exact Conf_majority _ _ _
  · rintro ⟨hr, hc, hm⟩
    exact ⟨canon_antisymm_of_coincidenceFree hc, eq_conf_of_majorityClosed hr hm⟩

/-- **Theorem M, accessible form.** Over a nonempty family, the prime class with binary
conflict is accessibility plus majority closure. -/
theorem primeBinary_iff_accessible_majorityClosed {C : Family α} (hne : C.Nonempty) :
    PrimeBinary C ↔ Accessible C ∧ FloorFamily.MajorityClosed C := by
  constructor
  · intro h
    refine ⟨accessible_of_primeBinary h, ?_⟩
    rw [h.2]
    exact Conf_majority _ _ _
  · rintro ⟨ha, hm⟩
    exact (primeBinary_iff_rooted_coincidenceFree_majorityClosed C).mpr
      ⟨ha.rooted hne, ha.coincidenceFree, hm⟩

/-- **Empty conflict is the missing premise for union closure.** -/
theorem primeBinary_unionClosed_iff {C : Family α} (h : PrimeBinary C) :
    UnionClosed C ↔ ∀ e ∈ carrier C, ∀ f ∈ carrier C, ¬noCooccur C e f := by
  constructor
  · intro hu e he f hf hcc
    obtain ⟨x, hx, hex⟩ := mem_carrier.mp he
    obtain ⟨y, hy, hfy⟩ := mem_carrier.mp hf
    exact hcc (x ∪ y) (hu x hx y hy) ⟨Finset.mem_union_left _ hex, Finset.mem_union_right _ hfy⟩
  · intro hno x hx y hy
    rw [h.2, mem_Conf] at hx hy ⊢
    have hsub : x ∪ y ⊆ carrier C := Finset.union_subset hx.1.1 hy.1.1
    exact ⟨mem_ideals.mp (ideals_unionClosed _ _ x (mem_ideals.mpr hx.1) y (mem_ideals.mpr hy.1)),
      fun a ha b hb => hno a (hsub ha) b (hsub hb)⟩

/-- A prime family with binary conflict is union-closed exactly when it is the ideal family of
its canonical relation. -/
theorem primeBinary_unionClosed_iff_eq_ideals {C : Family α} (h : PrimeBinary C) :
    UnionClosed C ↔ C = ideals (canon C) (carrier C) := by
  have hr : Rooted C := by
    rw [h.2]
    exact Conf_rooted _ _ _
  have hi : InterClosed C := by
    rw [h.2]
    exact Conf_interClosed _ _ _
  rw [← closed_iff_eq_ideals]
  exact ⟨fun hu => ⟨hr, hu, hi⟩, fun hc => hc.2.1⟩

/-- Two events of a majority are carried together by one of the three voters. -/
theorem consistent_pair_of_mem_majority {C : Family α} {x y z : Finset α} (hx : x ∈ C)
    (hy : y ∈ C) (hz : z ∈ C) {e f : α} (he : e ∈ FloorFamily.majority x y z)
    (hf : f ∈ FloorFamily.majority x y z) :
    Consistent C {e, f} := by
  rw [mem_majority] at he hf
  rcases he with ⟨hex, hey⟩ | ⟨hey, hez⟩ | ⟨hez, hex⟩ <;>
    rcases hf with ⟨hfx, hfy⟩ | ⟨hfy, hfz⟩ | ⟨hfz, hfx⟩
  · exact ⟨x, hx, pair_subset hex hfx⟩
  · exact ⟨y, hy, pair_subset hey hfy⟩
  · exact ⟨x, hx, pair_subset hex hfx⟩
  · exact ⟨y, hy, pair_subset hey hfy⟩
  · exact ⟨y, hy, pair_subset hey hfy⟩
  · exact ⟨z, hz, pair_subset hez hfz⟩
  · exact ⟨x, hx, pair_subset hex hfx⟩
  · exact ⟨z, hz, pair_subset hez hfz⟩
  · exact ⟨z, hz, pair_subset hez hfz⟩

/-- **Majority is the binary-conflict grade.** Inside the stable base class, majority closure
is exactly the reduction of consistency to pairs. -/
theorem majorityClosed_iff_binaryConflict {C : Family α} (hr : Rooted C) (hb : BoundedUnion C)
    (hi : InterClosed C) : FloorFamily.MajorityClosed C ↔ BinaryConflict C := by
  constructor
  · intro hm u hu hpair
    rw [Finset.mem_powerset] at hu
    refine ⟨downSet C u, mem_of_conf_form (eq_conf_of_majorityClosed hr hm)
      (downSet_isIdeal C u) fun a ha b hb hcc => ?_, subset_downSet hu⟩
    obtain ⟨-, s, hs, has⟩ := mem_downSet.mp ha
    obtain ⟨-, t, ht, hbt⟩ := mem_downSet.mp hb
    obtain ⟨w, hw, hst⟩ := hpair s hs t ht
    exact hcc w hw ⟨has w hw (hst (Finset.mem_insert_self s {t})),
      hbt w hw (hst (Finset.mem_insert_of_mem (Finset.mem_singleton_self t)))⟩
  · intro hbc x hx y hy z hz
    obtain ⟨w, hw, hmaj⟩ : Consistent C (FloorFamily.majority x y z) := by
      refine hbc _ (Finset.mem_powerset.mpr ?_) fun e he f hf =>
        consistent_pair_of_mem_majority hx hy hz he hf
      exact (majority_subset_union x y z).trans
        (Finset.union_subset (isIdeal_canon_of_mem hx).1 (isIdeal_canon_of_mem hy).1)
    have hmaj' : x ∩ y ∪ y ∩ z ∪ z ∩ x ⊆ w := hmaj
    have hu1 : x ∩ y ∪ y ∩ z ∈ C :=
      hb _ (hi x hx y hy) _ (hi y hy z hz) ⟨w, hw, Finset.subset_union_left.trans hmaj'⟩
    exact hb _ hu1 _ (hi z hz x hx) ⟨w, hw, hmaj'⟩

/-- The pairwise-consistent union grade coincides with majority closure over a rooted
intersection-closed family. -/
theorem majorityClosed_iff_pairwiseConsistentUnion {C : Family α} (hr : Rooted C)
    (hi : InterClosed C) : FloorFamily.MajorityClosed C ↔ PairwiseConsistentUnion C := by
  constructor
  · intro hm A hA hpair
    rw [Finset.mem_powerset] at hA
    refine mem_of_conf_form (eq_conf_of_majorityClosed hr hm)
      ⟨fun e he => ?_, fun e he d hd hde => ?_⟩ fun e he f hf hcc => ?_
    · obtain ⟨u, hu, heu⟩ := mem_carrier.mp he
      exact (isIdeal_canon_of_mem (hA hu)).1 heu
    · obtain ⟨u, hu, heu⟩ := mem_carrier.mp he
      exact mem_carrier.mpr ⟨u, hu, hde u (hA hu) heu⟩
    · obtain ⟨w, hw, hef⟩ := hpair e he f hf
      exact hcc w hw ⟨hef (Finset.mem_insert_self e {f}),
        hef (Finset.mem_insert_of_mem (Finset.mem_singleton_self f))⟩
  · intro hpcu x hx y hy z hz
    have hcar : carrier ({x ∩ y, y ∩ z, z ∩ x} : Family α) =
        FloorFamily.majority x y z := by
      ext a
      simp only [mem_carrier, Finset.mem_insert, Finset.mem_singleton, mem_majority]
      constructor
      · rintro ⟨u, (rfl | rfl | rfl), hau⟩ <;> rw [Finset.mem_inter] at hau <;> tauto
      · rintro (h | h | h)
        · exact ⟨x ∩ y, Or.inl rfl, Finset.mem_inter.mpr h⟩
        · exact ⟨y ∩ z, Or.inr (Or.inl rfl), Finset.mem_inter.mpr h⟩
        · exact ⟨z ∩ x, Or.inr (Or.inr rfl), Finset.mem_inter.mpr h⟩
    have hA : ({x ∩ y, y ∩ z, z ∩ x} : Family α) ∈ C.powerset := by
      rw [Finset.mem_powerset]
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hi x hx y hy
      · exact hi y hy z hz
      · exact hi z hz x hx
    have hmem := hpcu _ hA (by
      rw [hcar]
      exact fun e he f hf => consistent_pair_of_mem_majority hx hy hz he hf)
    rwa [hcar] at hmem

/-! ## Seeds, least extensions, and the Sperner width

Without intersection closure some seed has no least extension. What survives is the antichain of
minimal extensions, and its width is a Sperner width. -/

/-- The members above a seed. -/
def fiber (C : Family α) (S : Finset α) : Family α := C.filter (S ⊆ ·)

theorem mem_fiber {C : Family α} {S x : Finset α} : x ∈ fiber C S ↔ x ∈ C ∧ S ⊆ x :=
  Finset.mem_filter

/-- The members above a seed and below a cap. -/
def seedInterval (C : Family α) (S z : Finset α) : Family α :=
  C.filter fun x => S ⊆ x ∧ x ⊆ z

theorem mem_seedInterval {C : Family α} {S z x : Finset α} :
    x ∈ seedInterval C S z ↔ x ∈ C ∧ S ⊆ x ∧ x ⊆ z := Finset.mem_filter

theorem fiber_interClosed {C : Family α} (hi : InterClosed C) (S : Finset α) :
    InterClosed (fiber C S) := by
  intro x hx y hy
  rw [mem_fiber] at hx hy ⊢
  exact ⟨hi x hx.1 y hy.1, Finset.subset_inter hx.2 hy.2⟩

/-- **Intersection closure is the least-extension grade.** -/
theorem interClosed_iff_fiber_hasLeast (C : Family α) :
    InterClosed C ↔ ∀ S, (fiber C S).Nonempty → HasLeast (fiber C S) := by
  constructor
  · exact fun hi S hne => hasLeast_of_interClosed (fiber_interClosed hi S) hne
  · intro h x hx y hy
    obtain ⟨l, hl, hmin⟩ := h (x ∩ y) ⟨x, mem_fiber.mpr ⟨hx, Finset.inter_subset_left⟩⟩
    rw [mem_fiber] at hl
    have h1 := hmin x (mem_fiber.mpr ⟨hx, Finset.inter_subset_left⟩)
    have h2 := hmin y (mem_fiber.mpr ⟨hy, Finset.inter_subset_right⟩)
    exact Finset.Subset.antisymm (Finset.subset_inter h1 h2) hl.2 ▸ hl.1

/-- The least extension is the meet of the fiber. -/
theorem fiber_least_eq_inf {C : Family α} (hi : InterClosed C) {S : Finset α}
    (h : (fiber C S).Nonempty) : (fiber C S).inf' h id ∈ fiber C S :=
  Finset.mem_coe.mp (Finset.inf'_mem (↑(fiber C S) : Set (Finset α))
    (fun x hx y hy => fiber_interClosed hi S x hx y hy) _ h id fun _ hx => hx)

theorem seedInterval_interClosed {C : Family α} (hb : BoundedInter C) {z : Finset α} (hz : z ∈ C)
    (S : Finset α) : InterClosed (seedInterval C S z) := by
  intro x hx y hy
  rw [mem_seedInterval] at hx hy ⊢
  exact ⟨hb x hx.1 y hy.1 ⟨z, hz, Finset.union_subset hx.2.2 hy.2.2⟩,
    Finset.subset_inter hx.2.1 hy.2.1, Finset.inter_subset_left.trans hx.2.2⟩

/-- **Stability is the least-extension grade inside an interval.** -/
theorem boundedInter_iff_seedInterval_hasLeast (C : Family α) :
    BoundedInter C ↔ ∀ z ∈ C, ∀ S ⊆ z, HasLeast (seedInterval C S z) := by
  constructor
  · exact fun hb z hz S hS => hasLeast_of_interClosed (seedInterval_interClosed hb hz S)
      ⟨z, mem_seedInterval.mpr ⟨hz, hS, subset_rfl⟩⟩
  · intro h x hx y hy ⟨z, hz, hxyz⟩
    have hxz : x ⊆ z := Finset.subset_union_left.trans hxyz
    have hyz : y ⊆ z := Finset.subset_union_right.trans hxyz
    obtain ⟨l, hl, hmin⟩ := h z hz (x ∩ y) (Finset.inter_subset_left.trans hxz)
    rw [mem_seedInterval] at hl
    have h1 := hmin x (mem_seedInterval.mpr ⟨hx, Finset.inter_subset_left, hxz⟩)
    have h2 := hmin y (mem_seedInterval.mpr ⟨hy, Finset.inter_subset_right, hyz⟩)
    exact Finset.Subset.antisymm (Finset.subset_inter h1 h2) hl.2.1 ▸ hl.1

/-- The minimal extensions of a seed. -/
def minExt (C : Family α) (S : Finset α) : Family α :=
  (fiber C S).filter fun x => ∀ y ∈ fiber C S, y ⊆ x → x ⊆ y

theorem mem_minExt {C : Family α} {S x : Finset α} :
    x ∈ minExt C S ↔ x ∈ fiber C S ∧ ∀ y ∈ fiber C S, y ⊆ x → x ⊆ y := Finset.mem_filter

theorem minExt_subset_fiber (C : Family α) (S : Finset α) : minExt C S ⊆ fiber C S :=
  Finset.filter_subset _ _

/-- Every extension of a seed is above a minimal one. -/
theorem exists_minExt_subset {C : Family α} {S x : Finset α} (hx : x ∈ fiber C S) :
    ∃ m ∈ minExt C S, m ⊆ x := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image ((fiber C S).filter (· ⊆ x)) Finset.card
    ⟨x, Finset.mem_filter.mpr ⟨hx, subset_rfl⟩⟩
  rw [Finset.mem_filter] at hm
  exact ⟨m, mem_minExt.mpr ⟨hm.1, fun y hy hym => (Finset.eq_of_subset_of_card_le hym
    (hmin y (Finset.mem_filter.mpr ⟨hy, hym.trans hm.2⟩))).ge⟩, hm.2⟩

theorem minExt_nonempty {C : Family α} {S : Finset α} (h : (fiber C S).Nonempty) :
    (minExt C S).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨m, hm, -⟩ := exists_minExt_subset hx
  exact ⟨m, hm⟩

/-- **The minimal extensions form an antichain.** -/
theorem minExt_antichain (C : Family α) (S : Finset α) :
    IsAntichain (· ⊆ ·) (minExt C S : Set (Finset α)) := by
  intro x hx y hy hne hxy
  rw [Finset.mem_coe, mem_minExt] at hx hy
  exact hne (Finset.Subset.antisymm hxy (hy.2 x hx.1 hxy))

/-- **One minimal extension is a least extension.** -/
theorem minExt_singleton_iff {C : Family α} {S : Finset α} :
    (minExt C S).card = 1 ↔ HasLeast (fiber C S) := by
  constructor
  · intro hcard
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
    refine ⟨m, minExt_subset_fiber C S (hm ▸ Finset.mem_singleton_self m), fun x hx => ?_⟩
    obtain ⟨m', hm', hm'x⟩ := exists_minExt_subset hx
    rw [hm, Finset.mem_singleton] at hm'
    exact hm' ▸ hm'x
  · rintro ⟨l, hl, hmin⟩
    have hlm : minExt C S = {l} := by
      ext x
      rw [Finset.mem_singleton, mem_minExt]
      constructor
      · rintro ⟨hx, hxmin⟩
        exact Finset.Subset.antisymm (hxmin l hl (hmin x hx)) (hmin x hx)
      · rintro rfl
        exact ⟨hl, fun y hy _ => hmin y hy⟩
    rw [hlm, Finset.card_singleton]

/-- The residue of an extension, read inside the residual carrier. -/
def residue (S E x : Finset α) : Finset {a : α // a ∈ E} := (x \ S).subtype (· ∈ E)

theorem mem_residue {S E x : Finset α} {a : {b : α // b ∈ E}} :
    a ∈ residue S E x ↔ (a : α) ∈ x \ S := Finset.mem_subtype

/-- Residues compare exactly as their extensions do. -/
theorem residue_subset_iff {S E x y : Finset α} (hx : x \ S ⊆ E) (hSy : S ⊆ y) :
    residue S E x ⊆ residue S E y ↔ x ⊆ y := by
  constructor
  · intro h a ha
    by_cases haS : a ∈ S
    · exact hSy haS
    · have hax : a ∈ x \ S := Finset.mem_sdiff.mpr ⟨ha, haS⟩
      exact (Finset.mem_sdiff.mp (mem_residue.mp
        (h ((mem_residue (a := ⟨a, hx hax⟩)).mpr hax)))).1
  · intro h a ha
    rw [mem_residue] at ha ⊢
    exact Finset.mem_sdiff.mpr ⟨h (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩

/-- **The Sperner bound on the width of a seed.** The minimal extensions of a seed are at most
the middle layer of the residual carrier. -/
theorem card_minExt_le (C : Family α) (S : Finset α) :
    (minExt C S).card ≤ (carrier C \ S).card.choose ((carrier C \ S).card / 2) := by
  set E := carrier C \ S with hE
  have hsdiff : ∀ x ∈ minExt C S, x \ S ⊆ E := by
    intro x hx a ha
    rw [mem_minExt, mem_fiber] at hx
    rw [Finset.mem_sdiff] at ha
    exact Finset.mem_sdiff.mpr ⟨(isIdeal_canon_of_mem hx.1.1).1 ha.1, ha.2⟩
  have hS : ∀ x ∈ minExt C S, S ⊆ x := fun x hx => (mem_fiber.mp (minExt_subset_fiber C S hx)).2
  have hinj : Set.InjOn (residue S E) (minExt C S) := fun x hx y hy hxy =>
    Finset.Subset.antisymm ((residue_subset_iff (hsdiff x hx) (hS y hy)).mp hxy.subset)
      ((residue_subset_iff (hsdiff y hy) (hS x hx)).mp hxy.symm.subset)
  have hanti : IsAntichain (· ⊆ ·) (((minExt C S).image (residue S E)) : Set (Finset ↥E)) := by
    rintro u hu v hv hne huv
    rw [Finset.mem_coe, Finset.mem_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    exact minExt_antichain C S hx hy (fun heq => hne (by rw [heq]))
      ((residue_subset_iff (hsdiff x hx) (hS y hy)).mp huv)
  have hcard := hanti.sperner
  rwa [Finset.card_image_of_injOn hinj, Fintype.card_coe] at hcard

/-- The guarded causal closure of a seed: the canonical down-set when it is conflict-free. -/
def guardedClose (C : Family α) (S : Finset α) : Option (Finset α) :=
  if S ⊆ carrier C ∧ ∀ e ∈ downSet C S, ∀ f ∈ downSet C S, ¬noCooccur C e f then
    some (downSet C S)
  else none

/-- **The guarded closure decides the seed.** For a prime family with binary conflict it
returns the least extension of the seed, and fails exactly when the seed has none. -/
theorem guardedClose_spec {C : Family α} (h : PrimeBinary C) (S : Finset α) :
    (∀ x, guardedClose C S = some x ↔ x ∈ fiber C S ∧ ∀ y ∈ fiber C S, x ⊆ y) ∧
      (guardedClose C S = none ↔ fiber C S = ∅) := by
  unfold guardedClose
  split_ifs with hg
  · have hmem : downSet C S ∈ fiber C S :=
      mem_fiber.mpr ⟨mem_of_conf_form h.2 (downSet_isIdeal C S) hg.2, subset_downSet hg.1⟩
    have hleast : ∀ y ∈ fiber C S, downSet C S ⊆ y := fun y hy =>
      downSet_subset_of_mem (mem_fiber.mp hy).1 (mem_fiber.mp hy).2
    refine ⟨fun x => ?_, ?_⟩
    · rw [Option.some_inj]
      exact ⟨by rintro rfl; exact ⟨hmem, hleast⟩,
        fun hx => Finset.Subset.antisymm (hleast x hx.1) (hx.2 _ hmem)⟩
    · simp only [false_iff]
      intro hemp
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
  · have hempty : fiber C S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hyC, hSy⟩ := mem_fiber.mp hy
      exact hg ⟨hSy.trans (isIdeal_canon_of_mem hyC).1, fun e he f hf hcc => hcc y hyC
        ⟨downSet_subset_of_mem hyC hSy he, downSet_subset_of_mem hyC hSy hf⟩⟩
    refine ⟨fun x => ?_, ⟨fun _ => hempty, fun _ => rfl⟩⟩
    simp only [false_iff, not_and]
    intro hx
    rw [hempty] at hx
    exact absurd hx (Finset.notMem_empty _)

/-! ## Exhibits

Each row is decided in the kernel over an explicit finite family. -/

/-- The atomic two-event bundle. -/
def bundle : Family (Fin 2) := {∅, {0, 1}}

/-- The atomic bundle is a premium family that no run attains: its reach is the root alone. -/
theorem bundle_row :
    Rooted bundle ∧ UnionClosed bundle ∧ InterClosed bundle ∧
      FloorFamily.MajorityClosed bundle ∧
      ¬Accessible bundle ∧ ¬CoincidenceFree bundle ∧ reach bundle = {∅} := by
  decide

/-- The two-event chain. -/
def chain : Family (Fin 2) := {∅, {0}, {0, 1}}

/-- The chain is prime with binary conflict and union-closed: its conflict is empty. -/
theorem chain_row : PrimeBinary chain ∧ UnionClosed chain := by
  decide

/-- Two initially enabled conflicting events. -/
def conf : Family (Fin 2) := {∅, {0}, {1}}

/-- The conflict pair is prime with binary conflict, loses union closure, and omits the
universe. -/
theorem conf_row : PrimeBinary conf ∧ ¬UnionClosed conf ∧ Finset.univ ∉ conf := by
  decide

/-- No extensive round has the conflict pair as its fixed family. -/
theorem conf_not_fixedFamily :
    ∀ Φ : Finset (Fin 2) → Finset (Fin 2), Extensive Φ → fixedFamily Φ ≠ conf :=
  fun Φ he => not_fixedFamily_of_univ_notMem (by decide) Φ he

/-- One event with two alternative histories. -/
def alt : Family (Fin 3) := {∅, {1}, {2}, {0, 1}, {0, 2}}

/-- The alternative-history family is stable, coherent, and has binary conflict, and is not
prime: majority is the prime grade, not the binary-conflict grade. Its seed has two minimal
extensions. -/
theorem alt_row :
    Rooted alt ∧ Accessible alt ∧ BoundedUnion alt ∧ BoundedInter alt ∧ BinaryConflict alt ∧
      Coherent alt ∧ ¬InterClosed alt ∧ ¬FloorFamily.MajorityClosed alt ∧
      minExt alt {0} = {{0, 1}, {0, 2}} := by
  decide

/-- The van Glabbeek and Plotkin triangle. -/
def triangle : Family (Fin 3) := {∅, {0}, {1}, {0, 1}, {0, 2}, {1, 2}}

/-- The triangle is stable and coherent, and separates coherence from the pairwise-consistent
union and from binary conflict. -/
theorem triangle_row :
    Rooted triangle ∧ Accessible triangle ∧ BoundedUnion triangle ∧ BoundedInter triangle ∧
      Coherent triangle ∧ ¬PairwiseConsistentUnion triangle ∧ ¬BinaryConflict triangle := by
  decide

/-- The three-event hypercube with its top removed. -/
def hyper : Family (Fin 3) := Finset.univ.powerset.erase Finset.univ

/-- The hypercube gap keeps intersections and loses union, binary conflict, and majority. -/
theorem hyper_row :
    Rooted hyper ∧ Accessible hyper ∧ BoundedUnion hyper ∧ InterClosed hyper ∧
      ¬UnionClosed hyper ∧ ¬BinaryConflict hyper ∧ ¬FloorFamily.MajorityClosed hyper := by
  decide

/-- The two-skeleton on four events. -/
def skel : Family (Fin 4) := Finset.univ.powerset.filter fun x => x.card ≤ 2

/-- The two-skeleton has the profile of the hypercube gap at four events. -/
theorem skel_row :
    Rooted skel ∧ Accessible skel ∧ BoundedUnion skel ∧ InterClosed skel ∧
      ¬UnionClosed skel ∧ ¬BinaryConflict skel ∧ ¬FloorFamily.MajorityClosed skel := by
  decide

/-- Four free events and one event that consumes exactly two of them. -/
def six : Family (Fin 5) :=
  Finset.univ.powerset.filter fun x => 4 ∈ x → (x.erase 4).card = 2

/-- The consuming family is rooted, accessible, and stable, and is not intersection-closed. -/
theorem six_row : Rooted six ∧ Accessible six ∧ BoundedInter six ∧ ¬InterClosed six := by
  decide

/-- Every pair of events of the consuming family co-occurs, so no clique bound applies. -/
theorem six_pairs : ∀ e f : Fin 5, ∃ x ∈ six, e ∈ x ∧ f ∈ x := by
  decide

set_option maxRecDepth 8192 in
/-- The consuming seed has six incomparable minimal extensions, attaining the Sperner bound
of its residual carrier. -/
theorem six_minExt :
    (minExt six {4}).card = 6 ∧ (carrier six \ {4}).card.choose 2 = 6 := by
  decide

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.ConfigurationFamily.reachStage_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.reachStage_zero

/-- info: 'MinervaOrder.ConfigurationFamily.reachStage_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.reachStage_succ

/-- info: 'MinervaOrder.ConfigurationFamily.toFinset_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.toFinset_concat

/-- info: 'MinervaOrder.ConfigurationFamily.run_toFinset_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.run_toFinset_mem

/-- info: 'MinervaOrder.ConfigurationFamily.isRun_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.isRun_concat

/-- info: 'MinervaOrder.ConfigurationFamily.notMem_of_isRun_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.notMem_of_isRun_concat

/-- info: 'MinervaOrder.ConfigurationFamily.isRun_of_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.isRun_of_concat

/-- info: 'MinervaOrder.ConfigurationFamily.mem_reachStage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.mem_reachStage_iff

/-- info: 'MinervaOrder.ConfigurationFamily.mem_reach_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.mem_reach_iff

/-- info: 'MinervaOrder.ConfigurationFamily.reachStage_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.reachStage_subset

/-- info: 'MinervaOrder.ConfigurationFamily.reachStage_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.reachStage_mono

/-- info: 'MinervaOrder.ConfigurationFamily.reach_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.reach_subset

/-- info: 'MinervaOrder.ConfigurationFamily.reachStage_accessible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.reachStage_accessible

/-- info: 'MinervaOrder.ConfigurationFamily.reach_accessible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.reach_accessible

/-- info: 'MinervaOrder.ConfigurationFamily.subset_reach_of_accessible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.subset_reach_of_accessible

/-- info: 'MinervaOrder.ConfigurationFamily.reach_eq_iff_accessible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.reach_eq_iff_accessible

/-- info: 'MinervaOrder.ConfigurationFamily.reach_fixedFamily_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.reach_fixedFamily_iff

/-- info: 'MinervaOrder.ConfigurationFamily.not_fixedFamily_of_univ_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.not_fixedFamily_of_univ_notMem

/-- info: 'MinervaOrder.ConfigurationFamily.gap_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.gap_row

/-- info: 'MinervaOrder.ConfigurationFamily.gap_fixedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.gap_fixedFamily

/-- info: 'MinervaOrder.ConfigurationFamily.mem_downSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.mem_downSet

/-- info: 'MinervaOrder.ConfigurationFamily.subset_downSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.subset_downSet

/-- info: 'MinervaOrder.ConfigurationFamily.downSet_isIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.downSet_isIdeal

/-- info: 'MinervaOrder.ConfigurationFamily.downSet_subset_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.downSet_subset_of_mem

/-- info: 'MinervaOrder.ConfigurationFamily.noCooccur_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.noCooccur_symm

/-- info: 'MinervaOrder.ConfigurationFamily.noCooccur_of_canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.noCooccur_of_canon

/-- info: 'MinervaOrder.ConfigurationFamily.pair_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.pair_subset

/-- info: 'MinervaOrder.ConfigurationFamily.inter_pair_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.inter_pair_eq

/-- info: 'MinervaOrder.ConfigurationFamily.inter_eq_of_forall_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.inter_eq_of_forall_mem_iff

/-- info: 'MinervaOrder.ConfigurationFamily.exists_of_not_noCooccur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.exists_of_not_noCooccur

/-- info: 'MinervaOrder.ConfigurationFamily.exists_of_not_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.exists_of_not_canon

/-- info: 'MinervaOrder.ConfigurationFamily.mem_of_conf_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.mem_of_conf_form

/-- info: 'MinervaOrder.ConfigurationFamily.mem_majority_iff_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.mem_majority_iff_of_two

/-- info: 'MinervaOrder.ConfigurationFamily.exists_agree_of_majorityClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.exists_agree_of_majorityClosed

/-- info: 'MinervaOrder.ConfigurationFamily.eq_conf_of_majorityClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.eq_conf_of_majorityClosed

/-- info: 'MinervaOrder.ConfigurationFamily.mem_of_subset_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.mem_of_subset_ideal

/-- info: 'MinervaOrder.ConfigurationFamily.canon_antisymm_of_coincidenceFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.canon_antisymm_of_coincidenceFree

/-- info: 'MinervaOrder.ConfigurationFamily.coincidenceFree_of_primeBinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.coincidenceFree_of_primeBinary

/-- info: 'MinervaOrder.ConfigurationFamily.accessible_of_primeBinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.accessible_of_primeBinary

/-- info: 'MinervaOrder.ConfigurationFamily.primeBinary_iff_rooted_coincidenceFree_majorityClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.primeBinary_iff_rooted_coincidenceFree_majorityClosed

/-- info: 'MinervaOrder.ConfigurationFamily.primeBinary_iff_accessible_majorityClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.primeBinary_iff_accessible_majorityClosed

/-- info: 'MinervaOrder.ConfigurationFamily.primeBinary_unionClosed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.primeBinary_unionClosed_iff

/-- info: 'MinervaOrder.ConfigurationFamily.primeBinary_unionClosed_iff_eq_ideals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.primeBinary_unionClosed_iff_eq_ideals

/-- info: 'MinervaOrder.ConfigurationFamily.consistent_pair_of_mem_majority' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.consistent_pair_of_mem_majority

/-- info: 'MinervaOrder.ConfigurationFamily.majorityClosed_iff_binaryConflict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.majorityClosed_iff_binaryConflict

/-- info: 'MinervaOrder.ConfigurationFamily.majorityClosed_iff_pairwiseConsistentUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.majorityClosed_iff_pairwiseConsistentUnion

/-- info: 'MinervaOrder.ConfigurationFamily.mem_fiber' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.mem_fiber

/-- info: 'MinervaOrder.ConfigurationFamily.mem_seedInterval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.mem_seedInterval

/-- info: 'MinervaOrder.ConfigurationFamily.fiber_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.fiber_interClosed

/-- info: 'MinervaOrder.ConfigurationFamily.interClosed_iff_fiber_hasLeast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.interClosed_iff_fiber_hasLeast

/-- info: 'MinervaOrder.ConfigurationFamily.fiber_least_eq_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.fiber_least_eq_inf

/-- info: 'MinervaOrder.ConfigurationFamily.seedInterval_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.seedInterval_interClosed

/-- info: 'MinervaOrder.ConfigurationFamily.boundedInter_iff_seedInterval_hasLeast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.boundedInter_iff_seedInterval_hasLeast

/-- info: 'MinervaOrder.ConfigurationFamily.mem_minExt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.mem_minExt

/-- info: 'MinervaOrder.ConfigurationFamily.minExt_subset_fiber' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.minExt_subset_fiber

/-- info: 'MinervaOrder.ConfigurationFamily.exists_minExt_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.exists_minExt_subset

/-- info: 'MinervaOrder.ConfigurationFamily.minExt_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.minExt_nonempty

/-- info: 'MinervaOrder.ConfigurationFamily.minExt_antichain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.minExt_antichain

/-- info: 'MinervaOrder.ConfigurationFamily.minExt_singleton_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.minExt_singleton_iff

/-- info: 'MinervaOrder.ConfigurationFamily.mem_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.mem_residue

/-- info: 'MinervaOrder.ConfigurationFamily.residue_subset_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.residue_subset_iff

/-- info: 'MinervaOrder.ConfigurationFamily.card_minExt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.card_minExt_le

/-- info: 'MinervaOrder.ConfigurationFamily.guardedClose_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.guardedClose_spec

/-- info: 'MinervaOrder.ConfigurationFamily.bundle_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.bundle_row

/-- info: 'MinervaOrder.ConfigurationFamily.chain_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.chain_row

/-- info: 'MinervaOrder.ConfigurationFamily.conf_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.conf_row

/-- info: 'MinervaOrder.ConfigurationFamily.conf_not_fixedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.conf_not_fixedFamily

/-- info: 'MinervaOrder.ConfigurationFamily.alt_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.alt_row

/-- info: 'MinervaOrder.ConfigurationFamily.triangle_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.triangle_row

/-- info: 'MinervaOrder.ConfigurationFamily.hyper_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.hyper_row

/-- info: 'MinervaOrder.ConfigurationFamily.skel_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.skel_row

/-- info: 'MinervaOrder.ConfigurationFamily.six_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.six_row

/-- info: 'MinervaOrder.ConfigurationFamily.six_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.six_pairs

/-- info: 'MinervaOrder.ConfigurationFamily.six_minExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ConfigurationFamily.six_minExt
end MinervaOrder.ConfigurationFamily
