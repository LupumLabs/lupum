/-
Floor families in the configuration-structure taxonomy (S819
intake).

The question. The graded bridge prices what survives when
only some hidden applications can be thinned. Its objects are finite
families of application sets: an ideal interval under five bespoke
assumptions, two incomparable maximal members under a one-shot token,
the fixed points of a monotone map under state-dependent forcedness.
 asked whether these are the configuration families of known
event-structure classes, so that a proposed language atom is priced
by which taxonomy axioms its floor family keeps. The report's answer
is layered: after subtracting a realized core, the interval families
are exactly poset ideals; optional tokens are binary conflict;
mandatory consumption is an endpoint filter, not a conflict; monotone
forcedness lands in Moore families, where only `Real ⊆ Fix` is known.
This module mechanizes the finite theorem shapes the report marks as
equivalences, over explicit finite families, and corrects one claim.

What the module owns:

* the grades as decidable predicates on a finite family: rooted,
  accessible, coincidence-free, bounded and global union, bounded and
  global intersection, pairwise-consistent union, coherence, binary
  conflict, and majority closure (`grades` packs the report's eleven
  columns); least and greatest members are derived properties;
* the inseparability theorems: a nonempty accessible family is
  rooted, an accessible family is coincidence-free, and a rooted
  family closed under bounded unions is accessible exactly when it is
  coincidence-free (`accessible_iff_coincidenceFree`). Rootedness is
  a premise of that equivalence. The report states it without one;
  the eager singleton `{{e}}` is coincidence-free and closed under
  bounded unions, neither rooted nor accessible, and refutes the
  unrooted reading (`eagerSingleton_refutes`);
* the class-independent computations: a greatest member below a
  candidate exists exactly when the union of the members below it is
  a member (`greatestBelow_iff`); a nonempty family closed under
  intersection has a least member and one closed under union a
  greatest (`hasLeast_of_interClosed`, `hasGreatest_of_unionClosed`);
* the poset-ideal calibration: a family is rooted and closed under
  union and intersection exactly when it is the ideal family of its
  canonical relation on its active carrier (`closed_iff_eq_ideals`);
  accessibility makes that relation antisymmetric
  (`canon_antisymm_of_accessible`); for accessible families this is
  Björner and Ziegler, Introduction to greedoids, in White (ed.),
  Matroid Applications, CUP 1992, Proposition 8.7.7, p. 325, with the
  poset greedoid of Section 8.3.B, Example (1), p. 294; that the poset
  is the family's precedence, and the form without accessibility, are
  ours (Birkhoff, Lattice Theory, 3rd ed., 1967, section not opened);
  the ideals of a partial order are
  accessible (`ideals_accessible`); the re-rooting of an ideal
  interval is the ideal family of the induced relation on the
  residual carrier, over any relation (`reroot_interval`);
* the monotone-gate placement: the reachable family of a monotone gate
  is an antimatroid (`MonotoneGate.antimatroid`) and the disjunctive
  gate's family is not closed under intersection
  (`orGate_not_interClosed`): the gate lane's `Or` refusal is the
  poset-antimatroid tripwire of the cut-antimatroid note;
* the Moore calibration: fixed points of a monotone extensive map are
  closed under intersection and contain the universe
  (`fixedFamily_interClosed`), every such family is the fixed family
  of its own closure (`fixedFamily_close`), and it is the model
  family of a definite Horn presentation over the S811 kernel, whose
  least model is that closure (`isHornModel_iff_mem`,
  `hornClosure_eq_close`); the Horn trigger `{a, b} → c` has a rooted,
  accessible, intersection-closed fixed family that is not closed
  under bounded unions (`hornTrigger_row`);
* the mandatory filter: conditioning a family on a terminal event is
  rooted exactly when the terminal event alone is a member
  (`rooted_condition_iff`); one edge, a path, and a triangle of
  mandatory pair tokens give `{{a}, {b}}`, `{{b}, {a, c}}`, and the
  empty family (`mandatory_edge`, `mandatory_path`,
  `mandatory_triangle`);
* the witness matrix: the report's seven separating families with
  their eleven grades decided (`fork_row` … `rensink_row`);
* the least closed floor: over one witness of the S816 bridge, the
  closed floors are closed under pointwise minimum and maximum, the
  pointwise minimum of all of them is a closed floor
  (`leastFloor_closedFloor`), and it is attained by a same-evidence
  run of the witness's skeleton, below every delivery endpoint of that
  skeleton (`leastFloor_attained`). This is the joint minimum the
  S816 module reduced its owed remainder to, per skeleton.

Premises and non-claims. Every family is finite and explicit. No
carrier of the trace machine is classified here; the one-shot and
eager carriers are graded at carrier size in
`minerva/src/metis/tests/history/family_audit.rs`, beside the
asymmetric-conflict reverse counterexample. Optional tokens as binary
conflict and the terminal-bundle representation are the report's
carrier-level claims and stay with it. The least floor is per witness
skeleton: runs with another testimony table have another floor
family, and no cross-skeleton minimum is claimed. `Real ⊆ Fix` is an
inclusion; fixed-point completeness is a replay obligation this module
does not discharge.
-/
import MinervaOrder.EvidenceClosure
import MinervaOrder.FiberConnectivity
import MinervaOrder.TwoPlaneBridge

namespace MinervaOrder

namespace FloorFamily

variable {α : Type*} [DecidableEq α]

/-! ## The grades

A family is a finite set of finite sets. Each grade is one axiom of
the configuration-structure literature, stated at the finite level,
with a decision procedure. -/

/-- A finite family of finite sets. -/
abbrev Family (α : Type*) := Finset (Finset α)

/-- The active carrier: the union of the members. -/
def carrier (C : Family α) : Finset α := C.sup id

theorem mem_carrier {C : Family α} {e : α} : e ∈ carrier C ↔ ∃ x ∈ C, e ∈ x := by
  simp [carrier, Finset.mem_sup]

/-- A set is consistent when some member contains it. -/
def Consistent (C : Family α) (u : Finset α) : Prop := ∃ z ∈ C, u ⊆ z

/-- The empty set is a member. -/
def Rooted (C : Family α) : Prop := ∅ ∈ C

/-- Every nonempty member loses one element and stays a member. This
is connectedness in the finite case. -/
def Accessible (C : Family α) : Prop := ∀ x ∈ C, x ≠ ∅ → ∃ e ∈ x, x.erase e ∈ C

/-- Two distinct elements of a member are separated by a sub-member. -/
def CoincidenceFree (C : Family α) : Prop :=
  ∀ x ∈ C, ∀ e ∈ x, ∀ f ∈ x, e ≠ f → ∃ y ∈ C, y ⊆ x ∧ (e ∈ y ↔ f ∉ y)

/-- Members with a common upper member have their union as a member. -/
def BoundedUnion (C : Family α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, Consistent C (x ∪ y) → x ∪ y ∈ C

/-- Closure under binary union. -/
def UnionClosed (C : Family α) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ∪ y ∈ C

/-- Members with a common upper member have their intersection as a
member: stability. -/
def BoundedInter (C : Family α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, Consistent C (x ∪ y) → x ∩ y ∈ C

/-- Binary bounded union equals closure over nonempty bounded subfamilies. -/
theorem boundedUnion_iff_nonempty_subfamily (C : Family α) :
    BoundedUnion C ↔ ∀ A ∈ C.powerset, A.Nonempty → Consistent C (carrier A) → carrier A ∈ C := by
  constructor
  · intro hb A hAC hA hconsistent
    rw [carrier, ← Finset.sup'_eq_sup hA id]
    have hAC' := Finset.mem_powerset.mp hAC
    let S : Set (Finset α) := {x | x ∈ C ∧ x ⊆ carrier A}
    have hclosed : ∀ x ∈ S, ∀ y ∈ S, x ∪ y ∈ S := by
      rintro x ⟨hxC, hxA⟩ y ⟨hyC, hyA⟩
      refine ⟨hb x hxC y hyC ?_, Finset.union_subset hxA hyA⟩
      obtain ⟨z, hzC, hAz⟩ := hconsistent
      exact ⟨z, hzC, (Finset.union_subset hxA hyA).trans hAz⟩
    have hmem := Finset.sup'_mem S hclosed A hA id fun x hx =>
      ⟨hAC' hx, Finset.le_sup (f := id) hx⟩
    change A.sup' hA id ∈ C ∧ A.sup' hA id ⊆ carrier A at hmem
    exact hmem.1
  · intro hs x hx y hy hconsistent
    simpa [carrier, Finset.union_comm] using
      hs {x, y} (Finset.mem_powerset.mpr (by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hx, hy⟩)) (by simp) (by simpa [carrier] using hconsistent)

/-- Binary bounded union plus a root equals closure over all bounded subfamilies. -/
theorem boundedUnion_iff_subfamily (C : Family α) (hr : Rooted C) :
    BoundedUnion C ↔ ∀ A ∈ C.powerset, Consistent C (carrier A) → carrier A ∈ C := by
  constructor
  · intro hb A hAC hconsistent
    by_cases hA : A.Nonempty
    · exact (boundedUnion_iff_nonempty_subfamily C).mp hb A hAC hA hconsistent
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simpa [Rooted, carrier] using hr
  · intro hs
    exact (boundedUnion_iff_nonempty_subfamily C).mpr fun A hAC _ => hs A hAC

/-- Binary bounded intersection equals closure over nonempty bounded subfamilies. -/
theorem boundedInter_iff_subfamily (C : Family α) :
    BoundedInter C ↔ ∀ A ∈ C.powerset, ∀ hA : A.Nonempty,
      Consistent C (carrier A) → A.inf' hA id ∈ C := by
  constructor
  · intro hb A hAC hA hconsistent
    have hAC' := Finset.mem_powerset.mp hAC
    let S : Set (Finset α) := {x | x ∈ C ∧ x ⊆ carrier A}
    have hclosed : ∀ x ∈ S, ∀ y ∈ S, x ∩ y ∈ S := by
      rintro x ⟨hxC, hxA⟩ y ⟨hyC, hyA⟩
      refine ⟨hb x hxC y hyC ?_, Finset.inter_subset_left.trans hxA⟩
      obtain ⟨z, hzC, hAz⟩ := hconsistent
      exact ⟨z, hzC, (Finset.union_subset hxA hyA).trans hAz⟩
    have hmem := Finset.inf'_mem S hclosed A hA id fun x hx =>
      ⟨hAC' hx, Finset.le_sup (f := id) hx⟩
    change A.inf' hA id ∈ C ∧ A.inf' hA id ⊆ carrier A at hmem
    exact hmem.1
  · intro hs x hx y hy hconsistent
    have hxy : ({x, y} : Finset (Finset α)).Nonempty := by simp
    simpa [Finset.inf'_eq_inf, carrier, Finset.union_comm] using
      hs {x, y} (Finset.mem_powerset.mpr (by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hx, hy⟩)) hxy (by simpa [carrier] using hconsistent)

/-- Closure under binary intersection. -/
def InterClosed (C : Family α) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ∩ y ∈ C

/-- The coordinate majority of three sets. -/
def majority (x y z : Finset α) : Finset α := (x ∩ y) ∪ (y ∩ z) ∪ (z ∩ x)

/-- Closure under coordinate majority. -/
def MajorityClosed (C : Family α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, majority x y z ∈ C

/-- A subfamily whose elements are pairwise consistent has its union
as a member. -/
def PairwiseConsistentUnion (C : Family α) : Prop :=
  ∀ A ∈ C.powerset, (∀ e ∈ carrier A, ∀ f ∈ carrier A, Consistent C {e, f}) →
    carrier A ∈ C

/-- A subfamily whose members are pairwise consistent has its union as
a member. -/
def Coherent (C : Family α) : Prop :=
  ∀ A ∈ C.powerset, (∀ x ∈ A, ∀ y ∈ A, Consistent C (x ∪ y)) → carrier A ∈ C

/-- Consistency is decided by pairs. -/
def BinaryConflict (C : Family α) : Prop :=
  ∀ u ∈ (carrier C).powerset, (∀ e ∈ u, ∀ f ∈ u, Consistent C {e, f}) → Consistent C u

/-- A member below every member. -/
def HasLeast (C : Family α) : Prop := ∃ l ∈ C, ∀ x ∈ C, l ⊆ x

/-- A member above every member. -/
def HasGreatest (C : Family α) : Prop := ∃ g ∈ C, ∀ x ∈ C, x ⊆ g

/-- Accessible and union-closed. -/
def Antimatroid (C : Family α) : Prop := Accessible C ∧ UnionClosed C

instance (C : Family α) (u : Finset α) : Decidable (Consistent C u) :=
  Finset.decidableExistsAndFinset

instance (C : Family α) : Decidable (Rooted C) :=
  inferInstanceAs (Decidable (∅ ∈ C))

instance (C : Family α) : Decidable (Accessible C) :=
  inferInstanceAs (Decidable (∀ x ∈ C, x ≠ ∅ → ∃ e ∈ x, x.erase e ∈ C))

instance (C : Family α) : Decidable (CoincidenceFree C) :=
  inferInstanceAs (Decidable
    (∀ x ∈ C, ∀ e ∈ x, ∀ f ∈ x, e ≠ f → ∃ y ∈ C, y ⊆ x ∧ (e ∈ y ↔ f ∉ y)))

instance (C : Family α) : Decidable (BoundedUnion C) :=
  inferInstanceAs (Decidable (∀ x ∈ C, ∀ y ∈ C, Consistent C (x ∪ y) → x ∪ y ∈ C))

instance (C : Family α) : Decidable (UnionClosed C) :=
  inferInstanceAs (Decidable (∀ x ∈ C, ∀ y ∈ C, x ∪ y ∈ C))

instance (C : Family α) : Decidable (BoundedInter C) :=
  inferInstanceAs (Decidable (∀ x ∈ C, ∀ y ∈ C, Consistent C (x ∪ y) → x ∩ y ∈ C))

instance (C : Family α) : Decidable (InterClosed C) :=
  inferInstanceAs (Decidable (∀ x ∈ C, ∀ y ∈ C, x ∩ y ∈ C))

instance (C : Family α) : Decidable (MajorityClosed C) :=
  inferInstanceAs (Decidable (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, majority x y z ∈ C))

instance (C : Family α) : Decidable (PairwiseConsistentUnion C) :=
  inferInstanceAs (Decidable (∀ A ∈ C.powerset,
    (∀ e ∈ carrier A, ∀ f ∈ carrier A, Consistent C {e, f}) → carrier A ∈ C))

instance (C : Family α) : Decidable (Coherent C) :=
  inferInstanceAs (Decidable (∀ A ∈ C.powerset,
    (∀ x ∈ A, ∀ y ∈ A, Consistent C (x ∪ y)) → carrier A ∈ C))

instance (C : Family α) : Decidable (BinaryConflict C) :=
  inferInstanceAs (Decidable (∀ u ∈ (carrier C).powerset,
    (∀ e ∈ u, ∀ f ∈ u, Consistent C {e, f}) → Consistent C u))

instance (C : Family α) : Decidable (HasLeast C) :=
  inferInstanceAs (Decidable (∃ l ∈ C, ∀ x ∈ C, l ⊆ x))

instance (C : Family α) : Decidable (HasGreatest C) :=
  inferInstanceAs (Decidable (∃ g ∈ C, ∀ x ∈ C, x ⊆ g))

instance (C : Family α) : Decidable (Antimatroid C) :=
  inferInstanceAs (Decidable (Accessible C ∧ UnionClosed C))

/-- The report's eleven grade columns, in its order. -/
structure Grades where
  rooted : Bool
  accessible : Bool
  coincidenceFree : Bool
  boundedUnion : Bool
  unionClosed : Bool
  boundedInter : Bool
  interClosed : Bool
  pairwiseConsistentUnion : Bool
  coherent : Bool
  binaryConflict : Bool
  majorityClosed : Bool
  deriving DecidableEq, Repr

/-- The decided grades of a family. -/
def grades (C : Family α) : Grades :=
  ⟨decide (Rooted C), decide (Accessible C), decide (CoincidenceFree C),
    decide (BoundedUnion C), decide (UnionClosed C), decide (BoundedInter C),
    decide (InterClosed C), decide (PairwiseConsistentUnion C), decide (Coherent C),
    decide (BinaryConflict C), decide (MajorityClosed C)⟩

/-! ## Inseparability

Three grades are coupled by theorem. A nonempty accessible family is
rooted, an accessible family is coincidence-free, and under
rootedness and bounded unions the converse holds. The last
equivalence needs the root: without it the eager singleton is a
countermodel. -/

/-- A nonempty accessible family is rooted. -/
theorem Accessible.rooted {C : Family α} (h : Accessible C) (hne : C.Nonempty) :
    Rooted C := by
  obtain ⟨x, hx⟩ := hne
  suffices ∀ n, ∀ x ∈ C, x.card = n → ∅ ∈ C from this x.card x hx rfl
  intro n
  induction n with
  | zero =>
    intro x hx hc
    rwa [Finset.card_eq_zero.mp hc] at hx
  | succ n ih =>
    intro x hx hc
    have hne : x ≠ ∅ := by
      rintro rfl
      simp at hc
    obtain ⟨e, he, hxe⟩ := h x hx hne
    exact ih _ hxe (by rw [Finset.card_erase_of_mem he, hc]; omega)

/-- An accessible family is coincidence-free: walk the deletion chain
until one of the two elements leaves. -/
theorem Accessible.coincidenceFree {C : Family α} (h : Accessible C) :
    CoincidenceFree C := by
  suffices ∀ n, ∀ x ∈ C, x.card = n → ∀ e ∈ x, ∀ f ∈ x, e ≠ f →
      ∃ y ∈ C, y ⊆ x ∧ (e ∈ y ↔ f ∉ y) from
    fun x hx e he f hf hef => this x.card x hx rfl e he f hf hef
  intro n
  induction n with
  | zero =>
    intro x _ hc e he
    rw [Finset.card_eq_zero.mp hc] at he
    exact absurd he (Finset.notMem_empty e)
  | succ n ih =>
    intro x hx hc e he f hf hef
    obtain ⟨g, hg, hxg⟩ := h x hx (Finset.ne_empty_of_mem he)
    by_cases hge : g = e
    · subst hge
      refine ⟨x.erase g, hxg, Finset.erase_subset g x, ?_⟩
      simp [hef.symm, hf]
    · by_cases hgf : g = f
      · subst hgf
        refine ⟨x.erase g, hxg, Finset.erase_subset g x, ?_⟩
        simp [hef, he]
      · have hcard : (x.erase g).card = n := by
          rw [Finset.card_erase_of_mem hg, hc]; omega
        obtain ⟨y, hy, hyx, hiff⟩ := ih (x.erase g) hxg hcard e
          (Finset.mem_erase.mpr ⟨Ne.symm hge, he⟩) f
          (Finset.mem_erase.mpr ⟨Ne.symm hgf, hf⟩) hef
        exact ⟨y, hy, hyx.trans (Finset.erase_subset g x), hiff⟩

/-- **Coincidence-freeness gives accessibility under a root and bounded
unions.** A maximal proper sub-member misses exactly one element: two
missing elements would be separated by a sub-member whose bounded
union with the maximal one is larger and still proper. -/
theorem accessible_of_coincidenceFree {C : Family α} (hr : Rooted C)
    (hb : BoundedUnion C) (hc : CoincidenceFree C) : Accessible C := by
  intro x hx hne
  have hS : (C.filter (· ⊂ x)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr
      ⟨hr, Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr hne)⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ Finset.card hS
  rw [Finset.mem_filter] at hy
  obtain ⟨hyC, hyx⟩ := hy
  obtain ⟨hsub, hne'⟩ := Finset.ssubset_iff_subset_ne.mp hyx
  have hres : (x \ y).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => hne' (le_antisymm hsub h)
  have hone : (x \ y).card = 1 := by
    by_contra hcard
    have hlt : 1 < (x \ y).card := by
      have := Finset.card_pos.mpr hres
      omega
    obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp hlt
    obtain ⟨z, hz, hzx, hiff⟩ :=
      hc x hx e (Finset.mem_sdiff.mp he).1 f (Finset.mem_sdiff.mp hf).1 hef
    obtain ⟨g, hg, h', hh', hgz, hhz⟩ :
        ∃ g ∈ x \ y, ∃ h ∈ x \ y, g ∈ z ∧ h ∉ z := by
      by_cases hez : e ∈ z
      · exact ⟨e, he, f, hf, hez, hiff.mp hez⟩
      · exact ⟨f, hf, e, he, not_not.mp fun hfz => hez (hiff.mpr hfz), hez⟩
    have hw : y ∪ z ∈ C := hb y hyC z hz ⟨x, hx, Finset.union_subset hsub hzx⟩
    have hwx : y ∪ z ⊂ x := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.union_subset hsub hzx, fun heq => ?_⟩
      have hmem : h' ∈ y ∪ z := by
        rw [heq]
        exact (Finset.mem_sdiff.mp hh').1
      rcases Finset.mem_union.mp hmem with hy' | hz'
      · exact (Finset.mem_sdiff.mp hh').2 hy'
      · exact hhz hz'
    have hylt : y.card < (y ∪ z).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, fun heq => ?_⟩
      have hgy : g ∈ y := by
        rw [heq]
        exact Finset.mem_union_right y hgz
      exact (Finset.mem_sdiff.mp hg).2 hgy
    exact absurd (hmax _ (Finset.mem_filter.mpr ⟨hw, hwx⟩)) (not_le.mpr hylt)
  obtain ⟨e, hexy⟩ := Finset.card_eq_one.mp hone
  have he' : e ∈ x \ y := by
    rw [hexy]
    exact Finset.mem_singleton_self e
  refine ⟨e, (Finset.mem_sdiff.mp he').1, ?_⟩
  have hxe : x.erase e = y := by
    ext a
    rw [Finset.mem_erase]
    constructor
    · rintro ⟨hae, hax⟩
      by_contra hay
      have hmem : a ∈ x \ y := Finset.mem_sdiff.mpr ⟨hax, hay⟩
      rw [hexy, Finset.mem_singleton] at hmem
      exact hae hmem
    · intro hay
      refine ⟨fun hae => ?_, hsub hay⟩
      exact (Finset.mem_sdiff.mp he').2 (hae ▸ hay)
  rw [hxe]
  exact hyC

/-- **Accessibility and coincidence-freeness coincide under a root and
bounded unions.** -/
theorem accessible_iff_coincidenceFree {C : Family α} (hr : Rooted C)
    (hb : BoundedUnion C) : Accessible C ↔ CoincidenceFree C :=
  ⟨Accessible.coincidenceFree, accessible_of_coincidenceFree hr hb⟩

/-- The eager singleton `{{e}}`. -/
def eagerSingleton : Family (Fin 1) := {{0}}

/-- The root is load-bearing: the eager singleton is coincidence-free
and closed under bounded unions, neither rooted nor accessible. -/
theorem eagerSingleton_refutes :
    CoincidenceFree eagerSingleton ∧ BoundedUnion eagerSingleton ∧
      ¬Rooted eagerSingleton ∧ ¬Accessible eagerSingleton := by
  decide

/-! ## Least, greatest, and greatest below a candidate

The class-independent computations: each extremal member, when it
exists, is a union or intersection scan followed by one membership
test. -/

/-- The members below a candidate. -/
def below (C : Family α) (Q : Finset α) : Family α := C.filter (· ⊆ Q)

/-- **Greatest member below a candidate.** It exists exactly when the
union of the members below the candidate is itself a member. -/
theorem greatestBelow_iff (C : Family α) (Q : Finset α) :
    (∃ g ∈ C, g ⊆ Q ∧ ∀ x ∈ C, x ⊆ Q → x ⊆ g) ↔ carrier (below C Q) ∈ C := by
  constructor
  · rintro ⟨g, hg, hgQ, hmax⟩
    have hgb : g ∈ below C Q := Finset.mem_filter.mpr ⟨hg, hgQ⟩
    have heq : carrier (below C Q) = g := by
      apply le_antisymm
      · exact Finset.sup_le fun x hx =>
          hmax x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      · exact Finset.le_sup (f := id) hgb
    rw [heq]
    exact hg
  · intro h
    refine ⟨_, h, ?_, fun x hx hxQ => ?_⟩
    · show carrier (below C Q) ≤ Q
      exact Finset.sup_le fun x hx => (Finset.mem_filter.mp hx).2
    · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hx, hxQ⟩)

theorem hasGreatest_iff (C : Family α) : HasGreatest C ↔ carrier C ∈ C := by
  constructor
  · rintro ⟨g, hg, hmax⟩
    have heq : carrier C = g :=
      le_antisymm (Finset.sup_le fun x hx => hmax x hx) (Finset.le_sup (f := id) hg)
    rw [heq]
    exact hg
  · exact fun h => ⟨_, h, fun x hx => Finset.le_sup (f := id) hx⟩

theorem hasLeast_iff (C : Family α) (h : C.Nonempty) :
    HasLeast C ↔ C.inf' h id ∈ C := by
  constructor
  · rintro ⟨l, hl, hmin⟩
    have heq : C.inf' h id = l :=
      le_antisymm (Finset.inf'_le id hl) (Finset.le_inf' h id fun x hx => hmin x hx)
    rw [heq]
    exact hl
  · exact fun hm => ⟨_, hm, fun x hx => Finset.inf'_le id hx⟩

/-- A nonempty union-closed family has a greatest member. -/
theorem hasGreatest_of_unionClosed {C : Family α} (hu : UnionClosed C)
    (h : C.Nonempty) : HasGreatest C := by
  rw [hasGreatest_iff, carrier, ← Finset.sup'_eq_sup h id]
  exact Finset.mem_coe.mp (Finset.sup'_mem (↑C : Set (Finset α))
    (fun x hx y hy => hu x hx y hy) C h id fun x hx => hx)

/-- A nonempty intersection-closed family has a least member. -/
theorem hasLeast_of_interClosed {C : Family α} (hi : InterClosed C)
    (h : C.Nonempty) : HasLeast C := by
  rw [hasLeast_iff C h]
  exact Finset.mem_coe.mp (Finset.inf'_mem (↑C : Set (Finset α))
    (fun x hx y hy => hi x hx y hy) C h id fun x hx => hx)

/-! ## Poset ideals and re-rooting

The premium grade. A family closed under union and intersection with
a root is the ideal family of its canonical relation; accessibility
makes the relation antisymmetric; ideals of a partial order are
accessible. Subtracting a realized core from an ideal interval gives
the ideals of the induced relation on the residual carrier, over any
relation. -/

/-- The canonical relation: `d` precedes `e` when every member
containing `e` contains `d`. -/
def canon (C : Family α) (d e : α) : Prop := ∀ x ∈ C, e ∈ x → d ∈ x

instance (C : Family α) : DecidableRel (canon C) :=
  fun d e => inferInstanceAs (Decidable (∀ x ∈ C, e ∈ x → d ∈ x))

omit [DecidableEq α] in
theorem canon_refl (C : Family α) (e : α) : canon C e e := fun _ _ h => h

omit [DecidableEq α] in
theorem canon_trans {C : Family α} {c d e : α} (h₁ : canon C c d) (h₂ : canon C d e) :
    canon C c e :=
  fun x hx he => h₁ x hx (h₂ x hx he)

/-- An ideal of a relation inside a carrier: a subset of the carrier
closed under predecessors taken from the carrier. -/
def IsIdeal (r : α → α → Prop) (E x : Finset α) : Prop :=
  x ⊆ E ∧ ∀ e ∈ x, ∀ d ∈ E, r d e → d ∈ x

instance (r : α → α → Prop) [DecidableRel r] (E x : Finset α) :
    Decidable (IsIdeal r E x) :=
  inferInstanceAs (Decidable (x ⊆ E ∧ ∀ e ∈ x, ∀ d ∈ E, r d e → d ∈ x))

/-- The ideal family of a relation over a carrier. -/
def ideals (r : α → α → Prop) [DecidableRel r] (E : Finset α) : Family α :=
  E.powerset.filter (IsIdeal r E)

theorem mem_ideals {r : α → α → Prop} [DecidableRel r] {E x : Finset α} :
    x ∈ ideals r E ↔ IsIdeal r E x := by
  rw [ideals, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem ideals_rooted (r : α → α → Prop) [DecidableRel r] (E : Finset α) :
    Rooted (ideals r E) :=
  mem_ideals.mpr ⟨Finset.empty_subset E, fun e he => absurd he (Finset.notMem_empty e)⟩

theorem ideals_unionClosed (r : α → α → Prop) [DecidableRel r] (E : Finset α) :
    UnionClosed (ideals r E) := by
  intro x hx y hy
  rw [mem_ideals] at hx hy ⊢
  refine ⟨Finset.union_subset hx.1 hy.1, fun e he d hd hde => ?_⟩
  rcases Finset.mem_union.mp he with he | he
  · exact Finset.mem_union_left _ (hx.2 e he d hd hde)
  · exact Finset.mem_union_right _ (hy.2 e he d hd hde)

theorem ideals_interClosed (r : α → α → Prop) [DecidableRel r] (E : Finset α) :
    InterClosed (ideals r E) := by
  intro x hx y hy
  rw [mem_ideals] at hx hy ⊢
  refine ⟨Finset.inter_subset_left.trans hx.1, fun e he d hd hde => ?_⟩
  rw [Finset.mem_inter] at he ⊢
  exact ⟨hx.2 e he.1 d hd hde, hy.2 e he.2 d hd hde⟩

/-- Ideals of a partial order are accessible: delete a maximal
element. -/
theorem ideals_accessible [PartialOrder α] [DecidableLE α] (E : Finset α) :
    Accessible (ideals (· ≤ ·) E) := by
  intro x hx hne
  rw [mem_ideals] at hx
  obtain ⟨m, hm⟩ := Finset.exists_maximal (Finset.nonempty_iff_ne_empty.mpr hne)
  refine ⟨m, hm.prop, mem_ideals.mpr
    ⟨(Finset.erase_subset m x).trans hx.1, fun e he d hd hde => ?_⟩⟩
  rw [Finset.mem_erase] at he ⊢
  refine ⟨fun hdm => ?_, hx.2 e he.2 d hd hde⟩
  subst hdm
  exact he.1 (le_antisymm (hm.le_of_ge he.2 hde) hde)

/-- Every member is an ideal of the canonical relation on the
carrier. -/
theorem isIdeal_canon_of_mem {C : Family α} {x : Finset α} (hx : x ∈ C) :
    IsIdeal (canon C) (carrier C) x :=
  ⟨Finset.le_sup (f := id) hx, fun _ he _ _ hde => hde x hx he⟩

/-- Membership in a finite meet of finite sets. -/
theorem mem_inf'_iff {ι : Type*} {s : Finset ι} (H : s.Nonempty) (f : ι → Finset α)
    {d : α} : d ∈ s.inf' H f ↔ ∀ i ∈ s, d ∈ f i := by
  constructor
  · intro h i hi
    exact Finset.inf'_le f hi h
  · intro h
    have hsub : {d} ⊆ s.inf' H f :=
      Finset.le_inf' H f fun i hi => Finset.singleton_subset_iff.mpr (h i hi)
    exact hsub (Finset.mem_singleton_self d)

/-- The principal history of an element: the meet of the members
containing it, or empty when none does. -/
def principal (C : Family α) (e : α) : Finset α :=
  if h : (C.filter (e ∈ ·)).Nonempty then (C.filter (e ∈ ·)).inf' h id else ∅

theorem mem_principal {C : Family α} {e : α} (he : e ∈ carrier C) {d : α} :
    d ∈ principal C e ↔ canon C d e := by
  obtain ⟨x, hx, hex⟩ := mem_carrier.mp he
  have h : (C.filter (e ∈ ·)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hex⟩⟩
  unfold principal
  rw [dif_pos h, mem_inf'_iff]
  simp only [Finset.mem_filter, and_imp, id]
  exact Iff.rfl

theorem principal_mem {C : Family α} (hr : Rooted C) (hi : InterClosed C) (e : α) :
    principal C e ∈ C := by
  unfold principal
  split_ifs with h
  · exact Finset.mem_coe.mp (Finset.inf'_mem (↑C : Set (Finset α))
      (fun x hx y hy => hi x hx y hy) _ h id fun x hx => (Finset.mem_filter.mp hx).1)
  · exact hr

/-- **The premium grade is the ideal family of the canonical relation.**
A rooted family closed under union and intersection is exactly the
ideals of its canonical relation on its active carrier: every member
is an ideal, and every ideal is the union of the principal histories
of its elements. -/
theorem eq_ideals_canon {C : Family α} (hr : Rooted C) (hu : UnionClosed C)
    (hi : InterClosed C) : C = ideals (canon C) (carrier C) := by
  ext D
  rw [mem_ideals]
  constructor
  · exact isIdeal_canon_of_mem
  · rintro ⟨hDE, hD⟩
    have hsup : D.sup (principal C) = D := by
      apply le_antisymm
      · refine Finset.sup_le fun e he d hd => ?_
        have hde : canon C d e := (mem_principal (hDE he)).mp hd
        obtain ⟨x, hx, hex⟩ := mem_carrier.mp (hDE he)
        exact hD e he d (mem_carrier.mpr ⟨x, hx, hde x hx hex⟩) hde
      · intro e he
        exact Finset.mem_sup.mpr ⟨e, he, (mem_principal (hDE he)).mpr (canon_refl C e)⟩
    rw [← hsup]
    exact Finset.mem_coe.mp (Finset.sup_mem (↑C : Set (Finset α)) hr
      (fun x hx y hy => hu x hx y hy) D _ fun e _ => principal_mem hr hi e)

/-- The exchange: rooted plus union and intersection closure is
exactly "equal to the ideals of the canonical relation". -/
theorem closed_iff_eq_ideals (C : Family α) :
    (Rooted C ∧ UnionClosed C ∧ InterClosed C) ↔ C = ideals (canon C) (carrier C) := by
  constructor
  · rintro ⟨hr, hu, hi⟩
    exact eq_ideals_canon hr hu hi
  · intro h
    rw [h]
    exact ⟨ideals_rooted _ _, ideals_unionClosed _ _, ideals_interClosed _ _⟩

/-- **Accessibility makes the canonical relation antisymmetric** on the
carrier: two elements that always occur together are not separated by
any deletion chain. -/
theorem canon_antisymm_of_accessible {C : Family α} (h : Accessible C) {d e : α}
    (he : e ∈ carrier C) (hde : canon C d e) (hed : canon C e d) : d = e := by
  obtain ⟨x, hx, hex⟩ := mem_carrier.mp he
  have hdx : d ∈ x := hde x hx hex
  suffices ∀ n, ∀ x ∈ C, x.card = n → d ∈ x → e ∈ x → d = e from
    this x.card x hx rfl hdx hex
  intro n
  induction n with
  | zero =>
    intro x _ hc hdx
    rw [Finset.card_eq_zero.mp hc] at hdx
    exact absurd hdx (Finset.notMem_empty d)
  | succ n ih =>
    intro x hx hc hdx hex
    obtain ⟨g, hg, hxg⟩ := h x hx (Finset.ne_empty_of_mem hdx)
    by_contra hne
    have hcard : (x.erase g).card = n := by
      rw [Finset.card_erase_of_mem hg, hc]; omega
    by_cases hgd : g = d
    · subst hgd
      exact (Finset.mem_erase.mp
        (hde _ hxg (Finset.mem_erase.mpr ⟨Ne.symm hne, hex⟩))).1 rfl
    · by_cases hge : g = e
      · subst hge
        exact (Finset.mem_erase.mp
          (hed _ hxg (Finset.mem_erase.mpr ⟨hne, hdx⟩))).1 rfl
      · exact hne (ih _ hxg hcard (Finset.mem_erase.mpr ⟨Ne.symm hgd, hdx⟩)
          (Finset.mem_erase.mpr ⟨Ne.symm hge, hex⟩))

/-- The ideals of a relation between a core and a cap. -/
def interval (r : α → α → Prop) [DecidableRel r] (E B H : Finset α) : Family α :=
  (ideals r E).filter fun J => B ⊆ J ∧ J ⊆ H

/-- Subtract a core from every member. -/
def reroot (B : Finset α) (C : Family α) : Family α := C.image (· \ B)

/-- **Re-rooting an ideal interval.** Between two ideals, subtracting
the lower one gives exactly the ideals of the induced relation on the
residual carrier. -/
theorem reroot_interval (r : α → α → Prop) [DecidableRel r] {E B H : Finset α}
    (hB : IsIdeal r E B) (hH : IsIdeal r E H) (hBH : B ⊆ H) :
    reroot B (interval r E B H) = ideals r (H \ B) := by
  ext K
  rw [reroot, Finset.mem_image, mem_ideals]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    rw [interval, Finset.mem_filter, mem_ideals] at hJ
    obtain ⟨⟨_, hJ⟩, _, hJH⟩ := hJ
    refine ⟨fun d hd => ?_, fun e he d hd hde => ?_⟩
    · rw [Finset.mem_sdiff] at hd ⊢
      exact ⟨hJH hd.1, hd.2⟩
    · rw [Finset.mem_sdiff] at he hd ⊢
      exact ⟨hJ e he.1 d (hH.1 hd.1) hde, hd.2⟩
  · rintro ⟨hKQ, hK⟩
    have hKH : K ⊆ H := hKQ.trans Finset.sdiff_subset
    refine ⟨B ∪ K, ?_, ?_⟩
    · rw [interval, Finset.mem_filter, mem_ideals]
      refine ⟨⟨Finset.union_subset hB.1 (hKH.trans hH.1), fun e he d hd hde => ?_⟩,
        Finset.subset_union_left, Finset.union_subset hBH hKH⟩
      rcases Finset.mem_union.mp he with he | he
      · exact Finset.mem_union_left _ (hB.2 e he d hd hde)
      · by_cases hdB : d ∈ B
        · exact Finset.mem_union_left _ hdB
        · have hdH : d ∈ H := hH.2 e (hKH he) d hd hde
          exact Finset.mem_union_right _ (hK e he d (Finset.mem_sdiff.mpr ⟨hdH, hdB⟩) hde)
    · ext a
      rw [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hB'⟩
        · exact absurd h hB'
        · exact h
      · intro ha
        exact ⟨Or.inr ha, (Finset.mem_sdiff.mp (hKQ ha)).2⟩

/-! ## Moore families and Horn presentations

The home of monotone forcedness. Fixed points of a monotone extensive
map are closed under intersection and contain the universe; every
such family is the fixed family of its own closure; and it is the
model family of a definite Horn presentation over the S811 kernel. -/

section Moore

variable [Fintype α]

/-- Every set lies below its image. -/
def Extensive (Φ : Finset α → Finset α) : Prop := ∀ J, J ⊆ Φ J

/-- The fixed points of a map on sets. -/
def fixedFamily (Φ : Finset α → Finset α) : Family α :=
  Finset.univ.powerset.filter fun J => Φ J = J

instance (Φ : Finset α → Finset α) : Decidable (Extensive Φ) :=
  inferInstanceAs (Decidable (∀ J, J ⊆ Φ J))

theorem mem_fixedFamily {Φ : Finset α → Finset α} {J : Finset α} :
    J ∈ fixedFamily Φ ↔ Φ J = J := by
  simp [fixedFamily]

omit [DecidableEq α] [Fintype α] in
/-- Under extensivity the pre-fixed points are the fixed points. -/
theorem prefixed_iff_fixed {Φ : Finset α → Finset α} (h : Extensive Φ) (J : Finset α) :
    Φ J ⊆ J ↔ Φ J = J :=
  ⟨fun hle => le_antisymm hle (h J), fun heq => by rw [heq]⟩

/-- **Fixed points of a monotone extensive map are closed under
intersection.** -/
theorem fixedFamily_interClosed {Φ : Finset α → Finset α} (hm : Monotone Φ)
    (he : Extensive Φ) : InterClosed (fixedFamily Φ) := by
  intro x hx y hy
  rw [mem_fixedFamily] at hx hy ⊢
  apply le_antisymm
  · have h1 : Φ (x ∩ y) ⊆ Φ x := hm Finset.inter_subset_left
    have h2 : Φ (x ∩ y) ⊆ Φ y := hm Finset.inter_subset_right
    rw [hx] at h1
    rw [hy] at h2
    exact Finset.subset_inter h1 h2
  · exact he _

theorem univ_mem_fixedFamily {Φ : Finset α → Finset α} (he : Extensive Φ) :
    Finset.univ ∈ fixedFamily Φ :=
  mem_fixedFamily.mpr (le_antisymm (Finset.subset_univ _) (he _))

/-- The closure of a family containing the universe: the meet of the
members above a set. -/
def close (F : Family α) (hF : Finset.univ ∈ F) (J : Finset α) : Finset α :=
  (F.filter (J ⊆ ·)).inf' ⟨Finset.univ, Finset.mem_filter.mpr ⟨hF, Finset.subset_univ J⟩⟩ id

theorem subset_close (F : Family α) (hF : Finset.univ ∈ F) (J : Finset α) :
    J ⊆ close F hF J :=
  show J ≤ close F hF J from Finset.le_inf' _ _ fun _ hx => (Finset.mem_filter.mp hx).2

theorem close_le (F : Family α) (hF : Finset.univ ∈ F) {J X : Finset α} (hJX : J ⊆ X)
    (hX : X ∈ F) : close F hF J ⊆ X :=
  Finset.inf'_le id (Finset.mem_filter.mpr ⟨hX, hJX⟩)

theorem close_mono (F : Family α) (hF : Finset.univ ∈ F) : Monotone (close F hF) :=
  fun _ _ hJK => Finset.le_inf' _ _ fun _ hx =>
    close_le F hF (hJK.trans (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hx).1

theorem close_extensive (F : Family α) (hF : Finset.univ ∈ F) : Extensive (close F hF) :=
  subset_close F hF

theorem close_mem {F : Family α} (hF : Finset.univ ∈ F) (hi : InterClosed F) (J : Finset α) :
    close F hF J ∈ F :=
  Finset.mem_coe.mp (Finset.inf'_mem (↑F : Set (Finset α)) (fun x hx y hy => hi x hx y hy)
    _ _ id fun _ hx => (Finset.mem_filter.mp hx).1)

theorem close_eq_iff {F : Family α} (hF : Finset.univ ∈ F) (hi : InterClosed F)
    (J : Finset α) : close F hF J = J ↔ J ∈ F :=
  ⟨fun h => h ▸ close_mem hF hi J,
    fun h => le_antisymm (close_le F hF subset_rfl h) (subset_close F hF J)⟩

/-- **Every Moore family is the fixed family of its closure.** -/
theorem fixedFamily_close {F : Family α} (hF : Finset.univ ∈ F) (hi : InterClosed F) :
    fixedFamily (close F hF) = F := by
  ext J
  rw [mem_fixedFamily, close_eq_iff hF hi]

open EvidenceClosure

instance : DecidableEq (HornRule α) := fun r s =>
  decidable_of_iff (r.body = s.body ∧ r.head = s.head) (by cases r; cases s; simp)

/-- The complete definite Horn presentation of a Moore family: one rule
per body and each head in the body's closure. -/
def hornRules (F : Family α) (hF : Finset.univ ∈ F) : Finset (HornRule α) :=
  ((Finset.univ.powerset ×ˢ Finset.univ).filter
    fun p : Finset α × α => p.2 ∈ close F hF p.1).image fun p => ⟨p.1, p.2⟩

theorem mem_hornRules {F : Family α} {hF : Finset.univ ∈ F} {r : HornRule α} :
    r ∈ hornRules F hF ↔ r.head ∈ close F hF r.body := by
  rw [hornRules, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2
  · intro h
    exact ⟨(r.body, r.head), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_univ _⟩, h⟩, rfl⟩

/-- **The Horn models of a Moore family are its members above the
seed.** The cryptomorphism, over the S811 kernel. -/
theorem isHornModel_iff_mem {F : Family α} (hF : Finset.univ ∈ F) (hi : InterClosed F)
    {X₀ X : Finset α} : IsHornModel (hornRules F hF) X₀ X ↔ X₀ ⊆ X ∧ X ∈ F := by
  constructor
  · rintro ⟨h0, hrules⟩
    refine ⟨h0, (close_eq_iff hF hi X).mp
      (le_antisymm (fun e he => ?_) (subset_close F hF X))⟩
    exact hrules ⟨X, e⟩ (mem_hornRules.mpr he) subset_rfl
  · rintro ⟨h0, hX⟩
    refine ⟨h0, fun r hr hbody => ?_⟩
    have hmono := close_mono F hF hbody
    rw [(close_eq_iff hF hi X).mpr hX] at hmono
    exact hmono (mem_hornRules.mp hr)

/-- The least Horn model above a seed is the seed's closure. -/
theorem hornClosure_eq_close {F : Family α} (hF : Finset.univ ∈ F) (hi : InterClosed F)
    (J : Finset α) : hornClosure (hornRules F hF) J = close F hF J := by
  apply le_antisymm
  · exact hornClosure_subset _ _
      ((isHornModel_iff_mem hF hi).mpr ⟨subset_close F hF J, close_mem hF hi J⟩)
  · have h := (isHornModel_iff_mem hF hi).mp (isHornModel_hornClosure (hornRules F hF) J)
    exact close_le F hF h.1 h.2

end Moore

/-- The Horn trigger `{a, b} → c` on three atoms. -/
def hornTrigger (J : Finset (Fin 3)) : Finset (Fin 3) :=
  if {0, 1} ⊆ J then insert 2 J else J

theorem hornTrigger_mono : Monotone hornTrigger := by
  unfold Monotone
  decide

theorem hornTrigger_extensive : Extensive hornTrigger := by
  decide

/-- The trigger's fixed family omits exactly `{a, b}`: rooted,
accessible, coincidence-free, intersection-closed, and not closed under
bounded unions. -/
theorem hornTrigger_row :
    fixedFamily hornTrigger = Finset.univ.powerset.erase {0, 1} ∧
      Rooted (fixedFamily hornTrigger) ∧ Accessible (fixedFamily hornTrigger) ∧
      CoincidenceFree (fixedFamily hornTrigger) ∧ InterClosed (fixedFamily hornTrigger) ∧
      ¬BoundedUnion (fixedFamily hornTrigger) := by
  decide

/-! ## The mandatory filter

Mandatory consumption is an endpoint clause, not a conflict. -/

/-- Configurations of a discrete prime structure with the given
conflict sets. -/
def primeConf (E : Finset α) (T : Family α) : Family α :=
  E.powerset.filter fun J => ∀ t ∈ T, ¬t ⊆ J

/-- The configurations that consume every token exactly once. -/
def mandatory (E : Finset α) (T : Family α) : Family α :=
  (primeConf E T).filter fun J => ∀ t ∈ T, (J ∩ t).card = 1

/-- Condition on a terminal event and project it away. -/
def condition (ω : α) (C : Family α) : Family α :=
  (C.filter (ω ∈ ·)).image (·.erase ω)

/-- **Conditioning keeps the root exactly when the terminal event alone
is a member.** -/
theorem rooted_condition_iff {ω : α} {C : Family α} :
    Rooted (condition ω C) ↔ {ω} ∈ C := by
  simp only [Rooted, condition, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hωx⟩, hxe⟩
    have hsing : x = {ω} := by
      ext a
      rw [Finset.mem_singleton]
      constructor
      · intro ha
        by_contra hne
        have hmem : a ∈ x.erase ω := Finset.mem_erase.mpr ⟨hne, ha⟩
        rw [hxe] at hmem
        exact Finset.notMem_empty a hmem
      · rintro rfl
        exact hωx
    rw [← hsing]
    exact hx
  · intro h
    exact ⟨{ω}, ⟨h, Finset.mem_singleton_self ω⟩, Finset.erase_singleton ω⟩

theorem mandatory_edge :
    mandatory {0, 1} {{0, 1}} = ({{0}, {1}} : Family (Fin 3)) := by
  decide

theorem mandatory_path :
    mandatory {0, 1, 2} {{0, 1}, {1, 2}} = ({{1}, {0, 2}} : Family (Fin 3)) := by
  decide

theorem mandatory_triangle :
    mandatory {0, 1, 2} {{0, 1}, {1, 2}, {0, 2}} = (∅ : Family (Fin 3)) := by
  decide

/-- The two-alternative bundle, conditioned on its terminal event, is
the fork. -/
theorem bundle_condition :
    condition 2 ({∅, {0}, {1}, {0, 2}, {1, 2}} : Family (Fin 3)) = {{0}, {1}} := by
  decide

/-! ## The witness matrix

The report's separating families, each with its eleven grades decided.
`W4` and `W7` are one family. -/

/-- `W0`: the rootless mandatory fork. -/
def fork : Family (Fin 3) := {{0}, {1}}

/-- `W1`: the eager singleton on a three-atom carrier. -/
def eager : Family (Fin 3) := {{0}}

/-- `W2`: the Horn trigger's fixed family. -/
def trigger : Family (Fin 3) := Finset.univ.powerset.erase {0, 1}

/-- `W3`: a disjunctive cause. -/
def disjunctive : Family (Fin 3) := Finset.univ.powerset.erase {2}

/-- `W4`, `W7`: a coincident pair. -/
def coincident : Family (Fin 3) := {∅, {0, 1}}

/-- `W5`: pure ternary conflict. -/
def ternary : Family (Fin 3) := Finset.univ.powerset.erase {0, 1, 2}

/-- `W6`: the Rensink family. -/
def rensink : Family (Fin 3) := {∅, {0}, {1}, {0, 1}, {0, 2}, {1, 2}}

theorem fork_row :
    grades fork = ⟨false, false, true, true, false, true, false, false, false, true, true⟩ := by
  decide

theorem eager_row :
    grades eager = ⟨false, false, true, true, true, true, true, false, false, true, true⟩ := by
  decide

theorem trigger_row :
    grades trigger = ⟨true, true, true, false, false, true, true, false, false, true, false⟩ := by
  decide

/-- The disjunctive family has the most consistent subfamilies, so its
coherence column is decided in the kernel directly; the elaborator's
`decide` exceeds its heartbeat budget on this row alone. -/
theorem disjunctive_row :
    grades disjunctive = ⟨true, true, true, true, true, false, false, true, true, true, false⟩ := by
  decide +kernel

theorem coincident_row :
    grades coincident = ⟨true, false, false, true, true, true, true, true, true, true, true⟩ := by
  decide

theorem ternary_row :
    grades ternary = ⟨true, true, true, true, false, true, true, false, false, false, false⟩ := by
  decide

theorem rensink_row :
    grades rensink = ⟨true, true, true, true, false, true, false, false, true, false, false⟩ := by
  decide

/-- The fork has no least and no greatest member, and no greatest
member below the candidate `{a, b}`. -/
theorem fork_extremals :
    ¬HasLeast fork ∧ ¬HasGreatest fork ∧ carrier (below fork {0, 1}) ∉ fork := by
  decide

end FloorFamily

/-! ## Monotone gates are antimatroids

The reachable family of a monotone gate is accessible and union-closed.
The disjunctive gate shows the family need not be intersection-closed,
so a monotone gate is a poset antimatroid only on the conjunctive
fragment. -/

namespace FiberConnectivity

variable {α : Type*} [DecidableEq α]

/-- A nonempty reachable set loses its last occurrence and stays
reachable. -/
theorem MonotoneGate.erase_feasible (G : MonotoneGate α) {s : Finset α}
    (hs : G.Feasible s) (hne : s ≠ ∅) : ∃ e ∈ s, G.Feasible (s.erase e) := by
  cases hs with
  | empty => exact absurd rfl hne
  | @insert s' x hs' hx _ =>
    exact ⟨x, Finset.mem_insert_self x s', by rw [Finset.erase_insert hx]; exact hs'⟩

/-- **The reachable family of a monotone gate is an antimatroid.** -/
theorem MonotoneGate.antimatroid [Fintype α] (G : MonotoneGate α)
    [DecidablePred G.Feasible] :
    FloorFamily.Antimatroid (Finset.univ.powerset.filter G.Feasible) := by
  refine ⟨fun x hx hne => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨e, he, hf⟩ := G.erase_feasible (Finset.mem_filter.mp hx).2 hne
    exact ⟨e, he, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hf⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      G.feasible_union x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2⟩

/-- The disjunctive gate reaches the report after either receipt, and
never the report alone. -/
theorem orGate_feasible_pair :
    orGate.Feasible {0, 2} ∧ orGate.Feasible {1, 2} ∧ ¬orGate.Feasible {2} := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : orGate.Feasible {0} :=
      MonotoneGate.Feasible.insert MonotoneGate.Feasible.empty (Finset.notMem_empty 0) trivial
    rw [Finset.pair_comm]
    exact MonotoneGate.Feasible.insert h0 (by decide) (Or.inl (by decide))
  · have h1 : orGate.Feasible {1} :=
      MonotoneGate.Feasible.insert MonotoneGate.Feasible.empty (Finset.notMem_empty 1) trivial
    rw [Finset.pair_comm]
    exact MonotoneGate.Feasible.insert h1 (by decide) (Or.inr (by decide))
  · intro h
    obtain ⟨s', hs', hen⟩ := orGate.exists_enabled_of_mem h (Finset.mem_singleton_self 2)
    rw [Finset.erase_singleton] at hs'
    rw [Finset.subset_empty.mp hs'] at hen
    exact hen.elim (fun h => Finset.notMem_empty _ h) (fun h => Finset.notMem_empty _ h)

open Classical in
/-- The disjunctive gate's reachable family is an antimatroid. -/
theorem orGate_antimatroid :
    FloorFamily.Antimatroid (Finset.univ.powerset.filter orGate.Feasible) :=
  orGate.antimatroid

open Classical in
/-- **The disjunctive gate's family is not intersection-closed**: the
gate lane's `Or` refusal is the poset-antimatroid tripwire. -/
theorem orGate_not_interClosed :
    ¬FloorFamily.InterClosed (Finset.univ.powerset.filter orGate.Feasible) := by
  intro h
  have hmem := h _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), orGate_feasible_pair.1⟩)
    _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), orGate_feasible_pair.2.1⟩)
  rw [Finset.mem_filter] at hmem
  have hinter : ({0, 2} : Finset (Fin 4)) ∩ {1, 2} = {2} := by decide
  rw [hinter] at hmem
  exact orGate_feasible_pair.2.2 hmem.2

end FiberConnectivity

/-! ## The least closed floor

Over one witness of the S816 bridge, the closed floors are a lattice
under pointwise minimum and maximum, their pointwise minimum is a
closed floor, and it is attained by a run of the witness's skeleton
that sits below every delivery endpoint of that skeleton. -/

namespace TwoPlaneRealizability

open FrontierRealizability (Cut)

section Floors

variable {P : Type*} [DecidableEq P]

/-- A closed floor reads the witness only through its observer row,
receipt endpoint, and testimony table. -/
theorem ClosedFloor.congr {o : P} {E : List (Atom P)} {c c' : Config P} {Q : P → Cut P}
    (hdel : c'.delivered o = c.delivered o) (hobs : c'.observed = c.observed)
    (hdep : c'.dep = c.dep) (h : ClosedFloor o E c Q) : ClosedFloor o E c' Q where
  observer_exact := h.observer_exact.trans hdel.symm
  below_receipt := by
    rw [hobs]
    exact h.below_receipt
  floor_closed := by
    rw [hdep]
    exact h.floor_closed
  seeded := h.seeded

/-- Closed floors are closed under pointwise minimum. -/
theorem ClosedFloor.meet {o : P} {E : List (Atom P)} {c : Config P} {Q Q' : P → Cut P}
    (hQ : ClosedFloor o E c Q) (hQ' : ClosedFloor o E c Q') :
    ClosedFloor o E c fun s a => min (Q s a) (Q' s a) where
  observer_exact := by
    funext a
    rw [hQ.observer_exact, hQ'.observer_exact]
    exact min_self (c.delivered o a)
  below_receipt := by
    intro s a
    exact le_trans (min_le_left _ _) (hQ.below_receipt s a)
  floor_closed := by
    intro s a k h1 h2 b
    have h2l : k ≤ Q s a := le_trans h2 (min_le_left _ _)
    have h2r : k ≤ Q' s a := le_trans h2 (min_le_right _ _)
    exact le_min (hQ.floor_closed s a k h1 h2l b) (hQ'.floor_closed s a k h1 h2r b)
  seeded := by
    intro s a
    exact le_min (hQ.seeded s a) (hQ'.seeded s a)

/-- Closed floors are closed under pointwise maximum. -/
theorem ClosedFloor.join {o : P} {E : List (Atom P)} {c : Config P} {Q Q' : P → Cut P}
    (hQ : ClosedFloor o E c Q) (hQ' : ClosedFloor o E c Q') :
    ClosedFloor o E c fun s a => max (Q s a) (Q' s a) where
  observer_exact := by
    funext a
    rw [hQ.observer_exact, hQ'.observer_exact]
    exact max_self (c.delivered o a)
  below_receipt := by
    intro s a
    exact max_le (hQ.below_receipt s a) (hQ'.below_receipt s a)
  floor_closed := by
    intro s a k h1 h2 b
    rcases le_max_iff.mp h2 with h2l | h2r
    · exact le_trans (hQ.floor_closed s a k h1 h2l b) (le_max_left _ _)
    · exact le_trans (hQ'.floor_closed s a k h1 h2r b) (le_max_right _ _)
  seeded := by
    intro s a
    exact le_trans (hQ.seeded s a) (le_max_left _ _)

/-- The pointwise minimum of all closed floors over a witness. -/
noncomputable def leastFloor (o : P) (E : List (Atom P)) (c : Config P) : P → Cut P :=
  fun s a => sInf {n | ∃ Q, ClosedFloor o E c Q ∧ Q s a = n}

theorem leastFloor_le {o : P} {E : List (Atom P)} {c : Config P} {Q : P → Cut P}
    (hQ : ClosedFloor o E c Q) (s : P) : leastFloor o E c s ≤ Q s :=
  fun _ => Nat.sInf_le ⟨Q, hQ, rfl⟩

/-- **The least closed floor is a closed floor.** Each clause passes to
the pointwise infimum. -/
theorem leastFloor_closedFloor {o : P} {E : List (Atom P)} {c : Config P}
    (hex : ∃ Q, ClosedFloor o E c Q) : ClosedFloor o E c (leastFloor o E c) where
  observer_exact := by
    obtain ⟨Q, hQ⟩ := hex
    funext a
    apply le_antisymm
    · have h : leastFloor o E c o a ≤ Q o a := leastFloor_le hQ o a
      rwa [hQ.observer_exact] at h
    · apply le_csInf
      · exact ⟨Q o a, Q, hQ, rfl⟩
      · rintro n ⟨Q', hQ', rfl⟩
        exact le_of_eq (congrFun hQ'.observer_exact a).symm
  below_receipt := by
    intro s a
    obtain ⟨Q, hQ⟩ := hex
    exact le_trans (leastFloor_le hQ s a) (hQ.below_receipt s a)
  floor_closed := by
    intro s a k h1 h2 b
    apply le_csInf
    · exact ⟨_, hex.choose, hex.choose_spec, rfl⟩
    · rintro n ⟨Q, hQ, rfl⟩
      exact hQ.floor_closed s a k h1 (le_trans h2 (leastFloor_le hQ s a)) b
  seeded := by
    intro s a
    apply le_csInf
    · exact ⟨_, hex.choose, hex.choose_spec, rfl⟩
    · rintro n ⟨Q, hQ, rfl⟩
      exact hQ.seeded s a

end Floors

section Attained

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- Two runs share a skeleton: the same receipt endpoint, authored
counts, and testimony table. -/
def SameSkeleton (tr tr' : List (Act P)) : Prop :=
  (runOn (init P) tr').observed = (runOn (init P) tr).observed ∧
    (runOn (init P) tr').minted = (runOn (init P) tr).minted ∧
    (runOn (init P) tr').dep = (runOn (init P) tr).dep

omit [Fintype P] in
/-- The observer's delivery row is the same across a fiber. -/
theorem delivered_observer_eq {o : P} {E : List (Atom P)} {tr tr' : List (Act P)}
    (htr : tr ∈ Fib o E) (htr' : tr' ∈ Fib o E) :
    (runOn (init P) tr').delivered o = (runOn (init P) tr).delivered o := by
  rw [← selfDelivered_evidence o (init P) tr', ← selfDelivered_evidence o (init P) tr,
    htr.2, htr'.2]

/-- **The skeleton minimum is attained.** The least closed floor of a
fiber witness is the delivery endpoint of a same-evidence run of the
witness's skeleton, and it sits below the delivery endpoint of every
run of that skeleton. -/
theorem leastFloor_attained {o : P} {E : List (Atom P)} {tr : List (Act P)}
    (htr : tr ∈ Fib o E) :
    ∃ tr' ∈ Fib o E, SameSkeleton tr tr' ∧
      (runOn (init P) tr').delivered = leastFloor o E (runOn (init P) tr) ∧
      ∀ tr'' ∈ Fib o E, SameSkeleton tr tr'' →
        ∀ s, leastFloor o E (runOn (init P) tr) s ≤ (runOn (init P) tr'').delivered s := by
  have hex : ∃ Q, ClosedFloor o E (runOn (init P) tr) Q := ⟨_, endpoint_closedFloor htr⟩
  obtain ⟨tr', htr', hobs, hdel, hmint, hdep⟩ :=
    closedFloor_replay htr (leastFloor_closedFloor hex)
  refine ⟨tr', htr', ⟨hobs, hmint, hdep⟩, hdel, fun tr'' htr'' hsk s => ?_⟩
  have hfloor : ClosedFloor o E (runOn (init P) tr) (runOn (init P) tr'').delivered :=
    (endpoint_closedFloor htr'').congr (delivered_observer_eq htr'' htr) hsk.1.symm hsk.2.2.symm
  exact leastFloor_le hfloor s

end Attained

end TwoPlaneRealizability

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.FloorFamily.mem_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.mem_carrier

/-- info: 'MinervaOrder.FloorFamily.boundedUnion_iff_nonempty_subfamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.boundedUnion_iff_nonempty_subfamily

/-- info: 'MinervaOrder.FloorFamily.boundedUnion_iff_subfamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.boundedUnion_iff_subfamily

/-- info: 'MinervaOrder.FloorFamily.boundedInter_iff_subfamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.boundedInter_iff_subfamily

/-- info: 'MinervaOrder.FloorFamily.Accessible.rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.Accessible.rooted

/-- info: 'MinervaOrder.FloorFamily.Accessible.coincidenceFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.Accessible.coincidenceFree

/-- info: 'MinervaOrder.FloorFamily.accessible_of_coincidenceFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.accessible_of_coincidenceFree

/-- info: 'MinervaOrder.FloorFamily.accessible_iff_coincidenceFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.accessible_iff_coincidenceFree

/-- info: 'MinervaOrder.FloorFamily.eagerSingleton_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.eagerSingleton_refutes

/-- info: 'MinervaOrder.FloorFamily.greatestBelow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.greatestBelow_iff

/-- info: 'MinervaOrder.FloorFamily.hasGreatest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.hasGreatest_iff

/-- info: 'MinervaOrder.FloorFamily.hasLeast_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.hasLeast_iff

/-- info: 'MinervaOrder.FloorFamily.hasGreatest_of_unionClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.hasGreatest_of_unionClosed

/-- info: 'MinervaOrder.FloorFamily.hasLeast_of_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.hasLeast_of_interClosed

/-- info: 'MinervaOrder.FloorFamily.canon_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.canon_refl

/-- info: 'MinervaOrder.FloorFamily.canon_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.canon_trans

/-- info: 'MinervaOrder.FloorFamily.mem_ideals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.mem_ideals

/-- info: 'MinervaOrder.FloorFamily.ideals_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.ideals_rooted

/-- info: 'MinervaOrder.FloorFamily.ideals_unionClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.ideals_unionClosed

/-- info: 'MinervaOrder.FloorFamily.ideals_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.ideals_interClosed

/-- info: 'MinervaOrder.FloorFamily.ideals_accessible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.ideals_accessible

/-- info: 'MinervaOrder.FloorFamily.isIdeal_canon_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.isIdeal_canon_of_mem

/-- info: 'MinervaOrder.FloorFamily.mem_inf'_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.mem_inf'_iff

/-- info: 'MinervaOrder.FloorFamily.mem_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.mem_principal

/-- info: 'MinervaOrder.FloorFamily.principal_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.principal_mem

/-- info: 'MinervaOrder.FloorFamily.eq_ideals_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.eq_ideals_canon

/-- info: 'MinervaOrder.FloorFamily.closed_iff_eq_ideals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.closed_iff_eq_ideals

/-- info: 'MinervaOrder.FloorFamily.canon_antisymm_of_accessible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.canon_antisymm_of_accessible

/-- info: 'MinervaOrder.FloorFamily.reroot_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.reroot_interval

/-- info: 'MinervaOrder.FloorFamily.mem_fixedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.mem_fixedFamily

/-- info: 'MinervaOrder.FloorFamily.prefixed_iff_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.prefixed_iff_fixed

/-- info: 'MinervaOrder.FloorFamily.fixedFamily_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.fixedFamily_interClosed

/-- info: 'MinervaOrder.FloorFamily.univ_mem_fixedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.univ_mem_fixedFamily

/-- info: 'MinervaOrder.FloorFamily.subset_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.subset_close

/-- info: 'MinervaOrder.FloorFamily.close_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.close_le

/-- info: 'MinervaOrder.FloorFamily.close_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.close_mono

/-- info: 'MinervaOrder.FloorFamily.close_extensive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.close_extensive

/-- info: 'MinervaOrder.FloorFamily.close_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.close_mem

/-- info: 'MinervaOrder.FloorFamily.close_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.close_eq_iff

/-- info: 'MinervaOrder.FloorFamily.fixedFamily_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.fixedFamily_close

/-- info: 'MinervaOrder.FloorFamily.mem_hornRules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.mem_hornRules

/-- info: 'MinervaOrder.FloorFamily.isHornModel_iff_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.isHornModel_iff_mem

/-- info: 'MinervaOrder.FloorFamily.hornClosure_eq_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.hornClosure_eq_close

/-- info: 'MinervaOrder.FloorFamily.hornTrigger_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.hornTrigger_mono

/-- info: 'MinervaOrder.FloorFamily.hornTrigger_extensive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.hornTrigger_extensive

/-- info: 'MinervaOrder.FloorFamily.hornTrigger_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.hornTrigger_row

/-- info: 'MinervaOrder.FloorFamily.rooted_condition_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.rooted_condition_iff

/-- info: 'MinervaOrder.FloorFamily.mandatory_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.mandatory_edge

/-- info: 'MinervaOrder.FloorFamily.mandatory_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.mandatory_path

/-- info: 'MinervaOrder.FloorFamily.mandatory_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.mandatory_triangle

/-- info: 'MinervaOrder.FloorFamily.bundle_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.bundle_condition

/-- info: 'MinervaOrder.FloorFamily.fork_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.fork_row

/-- info: 'MinervaOrder.FloorFamily.eager_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.eager_row

/-- info: 'MinervaOrder.FloorFamily.trigger_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.trigger_row

/-- info: 'MinervaOrder.FloorFamily.disjunctive_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.disjunctive_row

/-- info: 'MinervaOrder.FloorFamily.coincident_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.coincident_row

/-- info: 'MinervaOrder.FloorFamily.ternary_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.ternary_row

/-- info: 'MinervaOrder.FloorFamily.rensink_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.rensink_row

/-- info: 'MinervaOrder.FloorFamily.fork_extremals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FloorFamily.fork_extremals

/-- info: 'MinervaOrder.FiberConnectivity.MonotoneGate.erase_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.MonotoneGate.erase_feasible

/-- info: 'MinervaOrder.FiberConnectivity.MonotoneGate.antimatroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.MonotoneGate.antimatroid

/-- info: 'MinervaOrder.FiberConnectivity.orGate_feasible_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.orGate_feasible_pair

/-- info: 'MinervaOrder.FiberConnectivity.orGate_antimatroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.orGate_antimatroid

/-- info: 'MinervaOrder.FiberConnectivity.orGate_not_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.orGate_not_interClosed

/-- info: 'MinervaOrder.TwoPlaneRealizability.ClosedFloor.congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.ClosedFloor.congr

/-- info: 'MinervaOrder.TwoPlaneRealizability.ClosedFloor.meet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.ClosedFloor.meet

/-- info: 'MinervaOrder.TwoPlaneRealizability.ClosedFloor.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.ClosedFloor.join

/-- info: 'MinervaOrder.TwoPlaneRealizability.leastFloor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.leastFloor_le

/-- info: 'MinervaOrder.TwoPlaneRealizability.leastFloor_closedFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.leastFloor_closedFloor

/-- info: 'MinervaOrder.TwoPlaneRealizability.delivered_observer_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.delivered_observer_eq

/-- info: 'MinervaOrder.TwoPlaneRealizability.leastFloor_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.leastFloor_attained

end MinervaOrder
