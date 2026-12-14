/-
Receiver descent at the equivocation seam (S822).

The question. The one-shot quorum model prices lies in one report
vector; there Q2 is the whole obstruction. Cross-receiver equivocation,
one station speaking differently to different receivers, was priced
only operationally: a divergent pair names the liar and the window
wedges. asked whether equivocation is a gluing failure, whether
Q3 is the descent condition, whether the obstruction has a computable
certificate, and what the meet and majority reads are under it. The
report's answer: yes, once the local object is typed as one candidate
vector whose mismatches fit some admissible corrupt set; descent at
local arity `k` holds exactly when every minimal nonface of the
adversary complex has at most `k` stations; Q3 is incomparable with
that condition; the complete certificate is an inadmissible set of
stations with one divergent pair each; and any unanimity-preserving
aggregate across receivers is a global candidate whenever a world
exists. This module mechanizes those finite shapes.

What the module owns:

* adversary complexes: downward closure, minimal nonfaces, and
  determination by the `k`-skeleton; a family is determined by its
  `k`-skeleton exactly when every minimal nonface has at most `k`
  members (`skeleton_iff_minNonface_card_le`); determination by the
  `2`-skeleton is closure under the coordinate majority of the S820
  module (`skeleton_two_iff_majorityClosed`); the symmetric budget
  `f` is determined by its `k`-skeleton exactly when `f + 1 ≤ k`
  (`skeleton_symmFamily_iff`);
* the covering conditions `Q q` for every `q`, agreeing with the
  S393 `Q2` at `q = 2` (`q_two_iff`), monotone in `q`, and all holding
  as soon as one station is never corruptible
  (`q_of_uncorruptible`);
* receiver scenarios with partial delivery: the mismatch set of a
  candidate over a receiver coalition, the conflict set of a coalition,
  and the possible-world criteria: a candidate is explained by some
  admissible set exactly when its mismatch set is admissible
  (`candidate_iff_mismatch_mem`), and some world exists exactly when the
  conflict set is admissible (`explained_iff_conflict_mem`); the
  candidate presheaf on receiver coalitions with identity restriction
  (`Sol`, `restrict`) and the gluing of a retained witness
  (`mismatch_biUnion_subset`);
* candidate descent: over a receiver type with more than `k` members
  and two values, arity-`k` descent of candidates holds for every
  scenario exactly when the family is determined by its `k`-skeleton
  (`candidateDescent_iff_skeleton`), through the union form
  (`unionDescent_iff_skeleton`);
* row descent under complete delivery: arity-`k` conflict admissibility
  glues exactly when the family is determined by its `k`-skeleton, for
  `k ≥ 2`, more than `k` receivers, and two values
  (`rowDescent_iff_skeleton`); finite cut lists give the sufficiency
  bound and singleton receiver groups give the sharp countermodel;
* row descent under fixed partial delivery: active minimal nonfaces
  glue exactly when every supported cut assignment has a common
  crossing set of at most `k` receivers
  (`partialRowDescent_iff_cutCompact`), with binary cut scenarios
  supplying necessity; at arity two this is exactly equality of all
  listener supports, with obstructions of three or more stations
  confined to one two-receiver support
  (`partialRowDescent_two_iff_pairSupportShape`);
* certificates: a divergent atom forces its station into every
  explaining corrupt set (`Atom.mem_corrupt`); a certificate is an
  inadmissible station set with a divergent pair at each station; it is
  sound (`Certificate.sound`) and complete with an inclusion-minimal
  core (`exists_certificate`);
* reads: every unanimity-preserving aggregate across receivers has its
  mismatch set inside the conflict set
  (`mismatch_aggregate_subset_conflict`), so it is a global candidate
  whenever a world exists (`aggregate_candidate`); rowwise meets differ
  across receivers although a world exists (`rowwise_meet_differs`);
* the exhibits, decided: the `3/2/2` carrier, the partial-delivery
  `3/3/2` carrier, the complete-delivery `4/3/2` carrier, and the
  incomparability of `Q 2`, `Q 3`, and `2`-skeleton determination.

Non-claims. No Grothendieck topology, sieve, or Čech complex is
formalized; the report's site packaging is a re-description of
skeleton determination and stays with the report. Facet-factor
recognition and the worst-case theorem over all hearing relations are
not mechanized. The four carriers are decided at their
own sizes; their minimality over all
smaller carriers is the report's claim and is not mechanized. The
second-source door is a local
equalizer in the report's reading and is not restated here. No
detector, signature, or eviction policy is modeled; the certificate
consumes the divergence of two delivered values and nothing about who
attests them.
-/
import MinervaOrder.FloorFamily
import MinervaOrder.MedianFamily
import MinervaOrder.QuorumCollapse

namespace MinervaOrder

namespace ReceiverDescent

open FloorFamily MedianFamily

variable {S : Type*} [DecidableEq S]

/-! ## Adversary complexes

An adversary structure is a family of station sets. Downward closure
makes it an abstract simplicial complex; the corrupt sets are its
faces. -/

/-- Every subset of an admissible set is admissible. -/
def Downward (𝒜 : Family S) : Prop := ∀ B ∈ 𝒜, ∀ C, C ⊆ B → C ∈ 𝒜

instance (𝒜 : Family S) : Decidable (Downward 𝒜) :=
  decidable_of_iff (∀ B ∈ 𝒜, ∀ C ∈ B.powerset, C ∈ 𝒜) (by simp [Downward])

omit [DecidableEq S] in
theorem Downward.empty_mem {𝒜 : Family S} (hD : Downward 𝒜) (h : 𝒜.Nonempty) : ∅ ∈ 𝒜 :=
  let ⟨B, hB⟩ := h
  hD B hB ∅ (Finset.empty_subset B)

/-- A minimal nonface: inadmissible, with every proper subset admissible. -/
def MinNonface (𝒜 : Family S) (C : Finset S) : Prop := C ∉ 𝒜 ∧ ∀ D, D ⊂ C → D ∈ 𝒜

/-- Every inadmissible set contains a minimal nonface. -/
theorem exists_minNonface_subset {𝒜 : Family S} {B : Finset S} (hB : B ∉ 𝒜) :
    ∃ C ⊆ B, MinNonface 𝒜 C := by
  obtain ⟨m, hm⟩ := Finset.exists_minimal (s := B.powerset.filter fun D => D ∉ 𝒜)
    ⟨B, by simp [hB]⟩
  have hmB : m ⊆ B ∧ m ∉ 𝒜 := by simpa using hm.prop
  refine ⟨m, hmB.1, hmB.2, fun D hD => ?_⟩
  by_contra hDA
  have hDm : D ∈ B.powerset.filter fun D => D ∉ 𝒜 := by
    simp [hD.subset.trans hmB.1, hDA]
  exact hD.not_subset (hm.2 hDm hD.subset)

/-- Determination by the `k`-skeleton: a set is admissible as soon as
each of its subsets of at most `k` stations is. -/
def Skeleton (k : ℕ) (𝒜 : Family S) : Prop :=
  ∀ B : Finset S, (∀ C, C ⊆ B → C.card ≤ k → C ∈ 𝒜) → B ∈ 𝒜

instance [Fintype S] (k : ℕ) (𝒜 : Family S) : Decidable (Skeleton k 𝒜) :=
  decidable_of_iff (∀ B : Finset S, (∀ C ∈ B.powerset, C.card ≤ k → C ∈ 𝒜) → B ∈ 𝒜)
    (by simp [Skeleton])

/-- **Skeleton determination is the minimal-nonface bound.** No
downward closure is needed in either direction. -/
theorem skeleton_iff_minNonface_card_le {k : ℕ} {𝒜 : Family S} :
    Skeleton k 𝒜 ↔ ∀ C, MinNonface 𝒜 C → C.card ≤ k := by
  constructor
  · intro hk C hC
    by_contra hcard
    refine hC.1 (hk C fun D hD hDk => hC.2 D ?_)
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hD, fun h => hcard (h ▸ hDk)⟩
  · intro h B hB
    by_contra hBA
    obtain ⟨C, hCB, hC⟩ := exists_minNonface_subset hBA
    exact hC.1 (hB C hCB (h C hC))

omit [DecidableEq S] in
theorem Skeleton.mono {k l : ℕ} {𝒜 : Family S} (hkl : k ≤ l) (h : Skeleton k 𝒜) :
    Skeleton l 𝒜 :=
  fun B hB => h B fun C hC hCk => hB C hC (hCk.trans hkl)

omit [DecidableEq S] in
/-- The full skeleton determines every family. -/
theorem skeleton_card [Fintype S] (𝒜 : Family S) : Skeleton (Fintype.card S) 𝒜 :=
  fun B hB => hB B subset_rfl (Finset.card_le_univ B)

/-- Two-skeleton membership from a pairwise cover: a set whose every
two stations lie together in some admissible set is admissible under
`2`-skeleton determination. -/
theorem mem_of_skeleton_two {𝒜 : Family S} (hk : Skeleton 2 𝒜) (hD : Downward 𝒜)
    (h0 : ∅ ∈ 𝒜) {B : Finset S} (h : ∀ s ∈ B, ∀ t ∈ B, ∃ A ∈ 𝒜, s ∈ A ∧ t ∈ A) : B ∈ 𝒜 := by
  refine hk B fun C hCB hC => ?_
  rcases Nat.lt_or_ge C.card 2 with hlt | hge
  · rcases Nat.lt_or_ge C.card 1 with hlt1 | hge1
    · rw [Nat.lt_one_iff, Finset.card_eq_zero] at hlt1
      exact hlt1 ▸ h0
    · obtain ⟨s, rfl⟩ := (Finset.card_eq_one (s := C)).mp (by omega)
      have hs := hCB (Finset.mem_singleton_self s)
      obtain ⟨A, hA, hsA, -⟩ := h s hs s hs
      exact hD A hA {s} (Finset.singleton_subset_iff.mpr hsA)
  · obtain ⟨s, t, hst, rfl⟩ := (Finset.card_eq_two (s := C)).mp (by omega)
    have hs := hCB (Finset.mem_insert_self s {t})
    have ht := hCB (Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
    obtain ⟨A, hA, hsA, htA⟩ := h s hs t ht
    exact hD A hA {s, t} (Finset.insert_subset hsA (Finset.singleton_subset_iff.mpr htA))

/-- **Pair descent is majority closure.** A downward-closed family is
determined by its `2`-skeleton exactly when it is closed under the
coordinate majority of three members. -/
theorem skeleton_two_iff_majorityClosed {𝒜 : Family S} (hD : Downward 𝒜) :
    Skeleton 2 𝒜 ↔ FloorFamily.MajorityClosed 𝒜 := by
  constructor
  · intro hk x hx y hy z hz
    refine mem_of_skeleton_two hk hD (hD.empty_mem ⟨x, hx⟩) fun s hs t ht => ?_
    rw [mem_majority] at hs ht
    rcases hs with ⟨hsx, hsy⟩ | ⟨hsy, hsz⟩ | ⟨hsz, hsx⟩ <;>
      rcases ht with ⟨htx, hty⟩ | ⟨hty, htz⟩ | ⟨htz, htx⟩
    · exact ⟨x, hx, hsx, htx⟩
    · exact ⟨y, hy, hsy, hty⟩
    · exact ⟨x, hx, hsx, htx⟩
    · exact ⟨y, hy, hsy, hty⟩
    · exact ⟨y, hy, hsy, hty⟩
    · exact ⟨z, hz, hsz, htz⟩
    · exact ⟨x, hx, hsx, htx⟩
    · exact ⟨z, hz, hsz, htz⟩
    · exact ⟨z, hz, hsz, htz⟩
  · intro hm
    rw [skeleton_iff_minNonface_card_le]
    intro C hC
    by_contra hcard
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Finset.two_lt_card (s := C)).mp (by omega)
    have hmaj : FloorFamily.majority (C.erase a) (C.erase b) (C.erase c) = C := by
      ext e
      rw [mem_majority]
      simp only [Finset.mem_erase]
      constructor
      · rintro (⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩) <;> exact h
      · intro he
        by_cases hea : e = a
        · subst hea; exact Or.inr (Or.inl ⟨⟨hab, he⟩, hac, he⟩)
        by_cases heb : e = b
        · subst heb; exact Or.inr (Or.inr ⟨⟨hbc, he⟩, Ne.symm hab, he⟩)
        exact Or.inl ⟨⟨hea, he⟩, heb, he⟩
    refine hC.1 (hmaj ▸ hm _ ?_ _ ?_ _ ?_)
    · exact hC.2 _ (Finset.erase_ssubset ha)
    · exact hC.2 _ (Finset.erase_ssubset hb)
    · exact hC.2 _ (Finset.erase_ssubset hc)

/-! ## The covering conditions -/

section Covering

variable [Fintype S]

/-- `Q q`: no `q` admissible sets, repetition allowed, cover the roster. -/
def Q (q : ℕ) (𝒜 : Family S) : Prop :=
  ∀ Bs : Fin q → Finset S, (∀ i, Bs i ∈ 𝒜) → Finset.univ.biUnion Bs ≠ Finset.univ

instance (q : ℕ) (𝒜 : Family S) : Decidable (Q q 𝒜) :=
  inferInstanceAs (Decidable (∀ Bs : Fin q → Finset S, (∀ i, Bs i ∈ 𝒜) →
    Finset.univ.biUnion Bs ≠ Finset.univ))

/-- `Q 2` is the S393 condition. -/
theorem q_two_iff {n : ℕ} {𝒜 : AdversaryStructure n} : Q 2 𝒜 ↔ Q2 𝒜 := by
  constructor
  · intro h A hA B hB
    have := h ![A, B] (by intro i; fin_cases i <;> assumption)
    rwa [show (Finset.univ.biUnion ![A, B] : Finset (Fin n)) = A ∪ B by
      ext e; simp [Fin.exists_fin_two]] at this
  · intro h Bs hBs
    rw [show (Finset.univ.biUnion Bs : Finset (Fin n)) = Bs 0 ∪ Bs 1 by
      ext e; simp [Fin.exists_fin_two]]
    exact h (hBs 0) (hBs 1)

/-- A rooted family satisfying `Q (q + 1)` satisfies `Q q`. -/
theorem Q.of_succ {q : ℕ} {𝒜 : Family S} (h0 : ∅ ∈ 𝒜) (h : Q (q + 1) 𝒜) : Q q 𝒜 := by
  intro Bs hBs heq
  refine h (Fin.cons ∅ Bs) (fun i => ?_) ?_
  · refine Fin.cases ?_ ?_ i
    · simpa using h0
    · intro j; simpa using hBs j
  · rw [← heq]
    ext e
    simp [Fin.exists_fin_succ]

/-- A station outside every admissible set makes every `Q q` hold. -/
theorem q_of_uncorruptible {𝒜 : Family S} {d : S} (hd : ∀ B ∈ 𝒜, d ∉ B) (q : ℕ) : Q q 𝒜 := by
  intro Bs hBs heq
  have : d ∈ Finset.univ.biUnion Bs := heq ▸ Finset.mem_univ d
  rw [Finset.mem_biUnion] at this
  obtain ⟨i, -, hi⟩ := this
  exact hd (Bs i) (hBs i) hi

end Covering

/-! ## The symmetric budget -/

section Symmetric

variable {n : ℕ}

theorem symmFamily_downward (n f : ℕ) : Downward (symmFamily n f) := by
  intro B hB C hCB
  rw [mem_symmFamily] at hB ⊢
  exact (Finset.card_le_card hCB).trans hB

/-- The minimal nonfaces of the budget `f` are the sets of `f + 1` stations. -/
theorem minNonface_symmFamily_iff {f : ℕ} {C : Finset (Fin n)} :
    MinNonface (symmFamily n f) C ↔ C.card = f + 1 := by
  constructor
  · rintro ⟨hC, hmin⟩
    rw [mem_symmFamily, not_le] at hC
    by_contra hne
    obtain ⟨D, hDC, hD⟩ := Finset.exists_subset_card_eq (show f + 1 ≤ C.card by omega)
    have hDss : D ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hDC, fun h => hne (by rw [← h, hD])⟩
    have := hmin D hDss
    rw [mem_symmFamily] at this
    omega
  · intro hC
    refine ⟨?_, fun D hD => ?_⟩
    · rw [mem_symmFamily]; omega
    · rw [mem_symmFamily]
      have := Finset.card_lt_card hD
      omega

/-- **The detection arity of the symmetric budget.** With at least
`f + 1` stations, the budget `f` is determined by its `k`-skeleton
exactly when `f + 1 ≤ k`. -/
theorem skeleton_symmFamily_iff {f k : ℕ} (hn : f + 1 ≤ n) :
    Skeleton k (symmFamily n f) ↔ f + 1 ≤ k := by
  rw [skeleton_iff_minNonface_card_le]
  constructor
  · intro h
    obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq
      (show f + 1 ≤ (Finset.univ : Finset (Fin n)).card by simpa using hn)
    exact hC ▸ h C (minNonface_symmFamily_iff.mpr hC)
  · intro h C hC
    rw [minNonface_symmFamily_iff] at hC
    omega

end Symmetric

/-! ## Receiver scenarios

Each receiver hears a subset of the stations and holds one value per
station it heard. A correct station delivers one value to every
receiver that hears it; a corrupt station may deliver anything.
Absence is a domain fact, never a value. -/

section Scenario

variable {R V : Type*} [DecidableEq V]

/-- A receiver-indexed report matrix with partial delivery. `view r s`
is read only at stations `s ∈ heard r`. -/
structure Scenario (S R V : Type*) where
  /-- The stations a receiver heard. -/
  heard : R → Finset S
  /-- The value a receiver holds at a station. -/
  view : R → S → V

namespace Scenario

variable (x : Scenario S R V)

/-- The stations at which some receiver of `U` heard a value other
than the candidate's. -/
def mismatch (U : Finset R) (h : S → V) : Finset S :=
  U.biUnion fun r => (x.heard r).filter fun s => x.view r s ≠ h s

theorem mem_mismatch {U : Finset R} {h : S → V} {s : S} :
    s ∈ x.mismatch U h ↔ ∃ r ∈ U, s ∈ x.heard r ∧ x.view r s ≠ h s := by
  simp [mismatch]

/-- The stations two receivers of `U` both heard with unequal values. -/
def conflict (U : Finset R) : Finset S :=
  U.biUnion fun r => U.biUnion fun t =>
    (x.heard r ∩ x.heard t).filter fun s => x.view r s ≠ x.view t s

theorem mem_conflict {U : Finset R} {s : S} :
    s ∈ x.conflict U ↔
      ∃ r ∈ U, ∃ t ∈ U, s ∈ x.heard r ∧ s ∈ x.heard t ∧ x.view r s ≠ x.view t s := by
  simp [conflict, and_assoc]

theorem mismatch_mono {U U' : Finset R} (hU : U ⊆ U') (h : S → V) :
    x.mismatch U h ⊆ x.mismatch U' h :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hU

theorem conflict_mono {U U' : Finset R} (hU : U ⊆ U') : x.conflict U ⊆ x.conflict U' := by
  intro s hs
  rw [mem_conflict] at hs ⊢
  obtain ⟨r, hr, t, ht, h⟩ := hs
  exact ⟨r, hU hr, t, hU ht, h⟩

/-- The mismatch set of a coalition is the union of its receivers'
mismatch sets. -/
theorem mismatch_eq_biUnion (U : Finset R) (h : S → V) :
    x.mismatch U h = U.biUnion fun r => x.mismatch {r} h := by
  ext s
  simp [mem_mismatch]

/-- **A retained witness glues.** One admissible set covering every
local mismatch set covers the mismatch set of the union. -/
theorem mismatch_biUnion_subset [DecidableEq R] {ι : Type*} (I : Finset ι) (U : ι → Finset R)
    (h : S → V)
    {B : Finset S} (hB : ∀ i ∈ I, x.mismatch (U i) h ⊆ B) :
    x.mismatch (I.biUnion U) h ⊆ B := by
  intro s hs
  rw [mem_mismatch] at hs
  obtain ⟨r, hr, hsr, hne⟩ := hs
  rw [Finset.mem_biUnion] at hr
  obtain ⟨i, hi, hri⟩ := hr
  exact hB i hi (x.mem_mismatch.mpr ⟨r, hri, hsr, hne⟩)

/-! ### Possible worlds -/

/-- The set `B` explains candidate `h` over `U`: every value delivered
to `U` outside `B` agrees with `h`. -/
def ExplainsCandidate (B : Finset S) (U : Finset R) (h : S → V) : Prop :=
  ∀ r ∈ U, ∀ s ∈ x.heard r, s ∉ B → x.view r s = h s

theorem explainsCandidate_iff {B : Finset S} {U : Finset R} {h : S → V} :
    x.ExplainsCandidate B U h ↔ x.mismatch U h ⊆ B := by
  constructor
  · intro hE s hs
    rw [mem_mismatch] at hs
    obtain ⟨r, hr, hsr, hne⟩ := hs
    by_contra hsB
    exact hne (hE r hr s hsr hsB)
  · intro hsub r hr s hsr hsB
    by_contra hne
    exact hsB (hsub (x.mem_mismatch.mpr ⟨r, hr, hsr, hne⟩))

/-- A candidate is explained over `U` when some admissible set explains it. -/
def Candidate (𝒜 : Family S) (U : Finset R) (h : S → V) : Prop :=
  ∃ B ∈ 𝒜, x.ExplainsCandidate B U h

/-- **The candidate criterion.** Some admissible set explains `h` over
`U` exactly when the mismatch set of `h` over `U` is admissible. -/
theorem candidate_iff_mismatch_mem {𝒜 : Family S} (hD : Downward 𝒜) {U : Finset R} {h : S → V} :
    x.Candidate 𝒜 U h ↔ x.mismatch U h ∈ 𝒜 := by
  constructor
  · rintro ⟨B, hB, hE⟩
    exact hD B hB _ (x.explainsCandidate_iff.mp hE)
  · intro hm
    exact ⟨_, hm, x.explainsCandidate_iff.mpr subset_rfl⟩

/-- Some world explains `U`: an admissible set and a candidate it explains. -/
def Explained (𝒜 : Family S) (U : Finset R) : Prop := ∃ h : S → V, x.Candidate 𝒜 U h

theorem conflict_subset_of_explains {B : Finset S} {U : Finset R} {h : S → V}
    (hE : x.ExplainsCandidate B U h) : x.conflict U ⊆ B := by
  intro s hs
  rw [mem_conflict] at hs
  obtain ⟨r, hr, t, ht, hsr, hst, hne⟩ := hs
  by_contra hsB
  exact hne ((hE r hr s hsr hsB).trans (hE t ht s hst hsB).symm)

/-- **The row criterion.** Some world explains `U` exactly when the
conflict set of `U` is admissible. Stations nobody heard take an
arbitrary value. -/
theorem explained_iff_conflict_mem [Nonempty V] {𝒜 : Family S} (hD : Downward 𝒜)
    {U : Finset R} : x.Explained 𝒜 U ↔ x.conflict U ∈ 𝒜 := by
  constructor
  · rintro ⟨h, B, hB, hE⟩
    exact hD B hB _ (x.conflict_subset_of_explains hE)
  · intro hc
    classical
    refine ⟨fun s => if hs : ∃ r ∈ U, s ∈ x.heard r then x.view hs.choose s
      else Classical.arbitrary V, _, hc, fun r hr s hsr hsB => ?_⟩
    have hs : ∃ r ∈ U, s ∈ x.heard r := ⟨r, hr, hsr⟩
    dsimp only
    rw [dif_pos hs]
    by_contra hne
    apply hsB
    rw [mem_conflict]
    exact ⟨r, hr, hs.choose, hs.choose_spec.1, hsr, hs.choose_spec.2, hne⟩

/-! ### The candidate presheaf

The report's `Sol_x`: over each receiver coalition, the candidates
whose mismatch set is admissible. Restriction to a smaller coalition
is the identity on the candidate, so the functor laws are
definitional. -/

/-- The candidates admissible over a coalition. -/
def Sol (𝒜 : Family S) (U : Finset R) := {h : S → V // x.mismatch U h ∈ 𝒜}

/-- Restriction along an inclusion of coalitions. -/
def Sol.restrict {𝒜 : Family S} (hD : Downward 𝒜) {U U' : Finset R} (hU : U ⊆ U')
    (h : x.Sol 𝒜 U') : x.Sol 𝒜 U :=
  ⟨h.1, hD _ h.2 _ (x.mismatch_mono hU h.1)⟩

theorem Sol.restrict_val {𝒜 : Family S} (hD : Downward 𝒜) {U U' : Finset R} (hU : U ⊆ U')
    (h : x.Sol 𝒜 U') : (Sol.restrict x hD hU h).1 = h.1 := rfl

theorem Sol.restrict_refl {𝒜 : Family S} (hD : Downward 𝒜) {U : Finset R} (h : x.Sol 𝒜 U) :
    Sol.restrict x hD subset_rfl h = h := rfl

theorem Sol.restrict_trans {𝒜 : Family S} (hD : Downward 𝒜) {U U' U'' : Finset R}
    (hU : U ⊆ U') (hU' : U' ⊆ U'') (h : x.Sol 𝒜 U'') :
    Sol.restrict x hD hU (Sol.restrict x hD hU' h) = Sol.restrict x hD (hU.trans hU') h := rfl

end Scenario

end Scenario

/-! ## Candidate descent

Descent at local arity `k`: a candidate admissible over every coalition
of at most `k` receivers is admissible over all receivers. The
condition is a property of the adversary complex alone. -/

section Descent

variable (R V : Type*) [DecidableEq R] [Fintype R] [DecidableEq V]

/-- Arity-`k` union descent: whenever every union of at most `k` of
the receivers' sets is admissible, the total union is. -/
def UnionDescent (k : ℕ) (𝒜 : Family S) : Prop :=
  ∀ E : R → Finset S, (∀ U : Finset R, U.card ≤ k → U.biUnion E ∈ 𝒜) →
    (Finset.univ : Finset R).biUnion E ∈ 𝒜

/-- Arity-`k` candidate descent over the receiver type, for every
scenario and every candidate. -/
def CandidateDescent (k : ℕ) (𝒜 : Family S) : Prop :=
  ∀ (x : Scenario S R V) (h : S → V),
    (∀ U : Finset R, U.card ≤ k → x.mismatch U h ∈ 𝒜) → x.mismatch Finset.univ h ∈ 𝒜

variable {R V}

theorem unionDescent_of_skeleton {k : ℕ} {𝒜 : Family S} (hD : Downward 𝒜) (hk : Skeleton k 𝒜) :
    UnionDescent R k 𝒜 := by
  intro E hE
  refine hk _ fun C hC hCk => ?_
  have hpick : ∀ c ∈ C, ∃ r, c ∈ E r := fun c hc => by simpa using hC hc
  choose f hf using hpick
  let U : Finset R := C.attach.image fun c => f c.1 c.2
  have hU : U.card ≤ k :=
    (Finset.card_image_le.trans (by simp)).trans hCk
  refine hD _ (hE U hU) C fun c hc => ?_
  rw [Finset.mem_biUnion]
  exact ⟨f c hc, Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩, hf c hc⟩

/-- **Necessity.** With more than `k` receivers, union descent at
arity `k` forces every minimal nonface to have at most `k` stations:
spread a larger minimal nonface over `k + 1` receivers. -/
theorem skeleton_of_unionDescent {k : ℕ} {𝒜 : Family S} (hR : k + 1 ≤ Fintype.card R)
    (h : UnionDescent R k 𝒜) : Skeleton k 𝒜 := by
  rw [skeleton_iff_minNonface_card_le]
  intro C hC
  by_contra hcard
  obtain ⟨D, hDC, hD⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ C.card by omega)
  have hcardD : Fintype.card D ≤ Fintype.card R := by
    rw [Fintype.card_coe, hD]
    exact hR
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcardD
  have hDne : D.Nonempty := by
    rw [← Finset.card_pos]
    omega
  let d₀ : D := ⟨hDne.choose, hDne.choose_spec⟩
  let g : S → R := fun c => if hc : c ∈ D then e ⟨c, hc⟩ else e d₀
  have hg : Set.InjOn g D := by
    intro c₁ hc₁ c₂ hc₂ heq
    simp only [g, dif_pos (Finset.mem_coe.mp hc₁), dif_pos (Finset.mem_coe.mp hc₂)] at heq
    exact Subtype.mk.inj (e.injective heq)
  let E : R → Finset S := fun r => C.filter fun c => g c = r
  have htotal : (Finset.univ : Finset R).biUnion E = C := by
    ext c
    simp [E]
  have hlocal : ∀ U : Finset R, U.card ≤ k → U.biUnion E ∈ 𝒜 := by
    intro U hU
    refine hC.2 _ (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.biUnion_subset.mpr fun r _ => Finset.filter_subset _ _, fun heq => ?_⟩)
    have himg : D.image g ⊆ U := by
      intro r hr
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
      have hdC : d ∈ U.biUnion E := heq ▸ hDC hd
      obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp hdC
      exact (Finset.mem_filter.mp hdr).2 ▸ hr
    have := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hg, hD] at this
    omega
  exact hC.1 (htotal ▸ h E hlocal)

/-- **Union descent is skeleton determination** over any receiver type
with more than `k` members. -/
theorem unionDescent_iff_skeleton {k : ℕ} {𝒜 : Family S} (hD : Downward 𝒜)
    (hR : k + 1 ≤ Fintype.card R) : UnionDescent R k 𝒜 ↔ Skeleton k 𝒜 :=
  ⟨skeleton_of_unionDescent hR, unionDescent_of_skeleton hD⟩

omit [DecidableEq R] in
theorem candidateDescent_of_unionDescent {k : ℕ} {𝒜 : Family S} (h : UnionDescent R k 𝒜) :
    CandidateDescent R V k 𝒜 := by
  intro x c hc
  rw [x.mismatch_eq_biUnion]
  refine h _ fun U hU => ?_
  rw [← x.mismatch_eq_biUnion]
  exact hc U hU

omit [DecidableEq R] in
/-- Two values realize every union family as a mismatch family: each
receiver hears exactly its set and reports the other value there. -/
theorem unionDescent_of_candidateDescent {k : ℕ} {𝒜 : Family S} {v w : V} (hvw : v ≠ w)
    (h : CandidateDescent R V k 𝒜) : UnionDescent R k 𝒜 := by
  intro E hE
  let x : Scenario S R V := ⟨E, fun _ _ => w⟩
  have hm : ∀ U : Finset R, x.mismatch U (fun _ => v) = U.biUnion E := by
    intro U
    ext s
    simp [x, Scenario.mem_mismatch, hvw.symm]
  rw [← hm]
  exact h x _ fun U hU => (hm U).symm ▸ hE U hU

/-- **Candidate descent is skeleton determination** over any receiver
type with more than `k` members and any value type with two values. -/
theorem candidateDescent_iff_skeleton {k : ℕ} {𝒜 : Family S} (hD : Downward 𝒜)
    (hR : k + 1 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) :
    CandidateDescent R V k 𝒜 ↔ Skeleton k 𝒜 :=
  ⟨fun h => skeleton_of_unionDescent hR (unionDescent_of_candidateDescent hvw h),
    fun h => candidateDescent_of_unionDescent (unionDescent_of_skeleton hD h)⟩

end Descent

/-! ## Row descent under complete delivery

Raw rows glue differently from a fixed candidate: pairwise conflict
sets are admissible while the total is not, unless the complex is
determined by its `2`-skeleton. Sufficiency is a fact about two cuts
of a complete graph; necessity is a three-group scenario. -/

section Rows

variable {R V : Type*} [DecidableEq V]

/-- A nontrivial bipartition of `D`, represented by one side. -/
def ValidCut [DecidableEq R] (D B : Finset R) : Prop :=
  B ⊆ D ∧ B.Nonempty ∧ (D \ B).Nonempty

/-- `K` meets both sides of the cut `B | D \ B`. -/
def Crosses [DecidableEq R] (K D B : Finset R) : Prop :=
  (K ∩ B).Nonempty ∧ (K ∩ (D \ B)).Nonempty

omit [DecidableEq V] in
theorem Crosses.mono [DecidableEq R] {K L D B : Finset R} (h : Crosses K D B) (hKL : K ⊆ L) :
    Crosses L D B := by
  obtain ⟨p, hp⟩ := h.1
  obtain ⟨q, hq⟩ := h.2
  rw [Finset.mem_inter] at hp hq
  exact ⟨⟨p, Finset.mem_inter.mpr ⟨hKL hp.1, hp.2⟩⟩,
    ⟨q, Finset.mem_inter.mpr ⟨hKL hq.1, hq.2⟩⟩⟩

/-- Every receiver heard every station. -/
def Scenario.Complete [Fintype S] (x : Scenario S R V) : Prop := ∀ r, x.heard r = Finset.univ

/-- Arity-`k` row descent over the receiver type, under complete
delivery: whenever the conflict set of every coalition of at most `k`
receivers is admissible, the total conflict set is. -/
def RowDescent (R V : Type*) [Fintype S] [Fintype R] [DecidableEq V] (k : ℕ) (𝒜 : Family S) :
    Prop :=
  ∀ x : Scenario S R V, x.Complete →
    (∀ U : Finset R, U.card ≤ k → x.conflict U ∈ 𝒜) → x.conflict Finset.univ ∈ 𝒜

/-- The receivers whose hearing sets contain `s`. -/
def ListenerSupport [DecidableEq R] [Fintype R] (H : R → Finset S) (s : S) : Finset R :=
  Finset.univ.filter fun r => s ∈ H r

/-- Every station of `C` has at least two listeners. -/
def Active [DecidableEq R] [Fintype R] (H : R → Finset S) (C : Finset S) : Prop :=
  ∀ s ∈ C, 2 ≤ (ListenerSupport H s).card

/-- Every supported cut assignment on `C` has a common crossing set
of at most `k` receivers. -/
def CutCompact [DecidableEq R] [Fintype R] (H : R → Finset S) (C : Finset S) (k : ℕ) : Prop :=
  ∀ B : ↑C → Finset R,
    (∀ s : ↑C, ValidCut (ListenerSupport H s) (B s)) →
      ∃ K : Finset R, K.card ≤ k ∧
        ∀ s : ↑C, Crosses K (ListenerSupport H s) (B s)

/-- The exact listener-support shape for pairwise row descent. All
stations use one support; an obstruction of three or more stations can
share a receiver pair only. -/
def PairSupportShape [DecidableEq R] [Fintype R] (H : R → Finset S) (C : Finset S) : Prop :=
  (∀ s t : ↑C, ListenerSupport H s = ListenerSupport H t) ∧
    (3 ≤ C.card → ∀ s : ↑C, (ListenerSupport H s).card = 2)

omit [DecidableEq S] [DecidableEq V] in
theorem validCut_singleton [DecidableEq R] {D : Finset R} {p : R}
    (hp : p ∈ D) (hD : 2 ≤ D.card) : ValidCut D {p} := by
  obtain ⟨q, hqD, hpq⟩ : ∃ q ∈ D, q ≠ p := by
    by_contra h
    simp only [not_exists, not_and] at h
    have hsub : D ⊆ {p} := fun q hq => Finset.mem_singleton.mpr (not_ne_iff.mp (h q hq))
    have := Finset.card_le_card hsub
    simp at this
    omega
  exact ⟨Finset.singleton_subset_iff.mpr hp, Finset.singleton_nonempty p,
    ⟨q, Finset.mem_sdiff.mpr ⟨hqD, by simpa using hpq⟩⟩⟩

omit [DecidableEq S] [DecidableEq V] in
theorem mem_of_crosses_singleton [DecidableEq R] {K D : Finset R} {p : R}
    (h : Crosses K D {p}) : p ∈ K := by
  obtain ⟨q, hq⟩ := h.1
  rw [Finset.mem_inter, Finset.mem_singleton] at hq
  simpa [hq.2] using hq.1

omit [DecidableEq S] [DecidableEq V] in
/-- Two nontrivial cuts of one listener support share a crossing
receiver pair. -/
theorem exists_supported_crossing_pair [DecidableEq R] {D A B : Finset R}
    (hA : ValidCut D A) (hB : ValidCut D B) :
    ∃ K : Finset R, K.card ≤ 2 ∧ Crosses K D A ∧ Crosses K D B := by
  by_cases h1 : (A ∩ B).Nonempty
  · by_cases h2 : ((D \ A) ∩ (D \ B)).Nonempty
    · obtain ⟨p, hp⟩ := h1
      obtain ⟨q, hq⟩ := h2
      rw [Finset.mem_inter] at hp hq
      refine ⟨{p, q}, Finset.card_insert_le _ _, ?_, ?_⟩
      · exact ⟨⟨p, Finset.mem_inter.mpr ⟨by simp, hp.1⟩⟩,
          ⟨q, Finset.mem_inter.mpr ⟨by simp, hq.1⟩⟩⟩
      · exact ⟨⟨p, Finset.mem_inter.mpr ⟨by simp, hp.2⟩⟩,
          ⟨q, Finset.mem_inter.mpr ⟨by simp, hq.2⟩⟩⟩
    · obtain ⟨p, hp⟩ := hB.2.2
      obtain ⟨q, hq⟩ := hA.2.2
      have hpA : p ∈ A := by
        by_contra hpA
        exact h2 ⟨p, Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, hpA⟩, hp⟩⟩
      have hqB : q ∈ B := by
        by_contra hqB
        exact h2 ⟨q, Finset.mem_inter.mpr
          ⟨hq, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, hqB⟩⟩⟩
      refine ⟨{p, q}, Finset.card_insert_le _ _, ?_, ?_⟩
      · exact ⟨⟨p, Finset.mem_inter.mpr ⟨by simp, hpA⟩⟩,
          ⟨q, Finset.mem_inter.mpr ⟨by simp, hq⟩⟩⟩
      · exact ⟨⟨q, Finset.mem_inter.mpr ⟨by simp, hqB⟩⟩,
          ⟨p, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩⟩
  · obtain ⟨p, hp⟩ := hA.2.1
    obtain ⟨q, hq⟩ := hB.2.1
    have hpB : p ∉ B := fun hpB => h1 ⟨p, Finset.mem_inter.mpr ⟨hp, hpB⟩⟩
    have hqA : q ∉ A := fun hqA => h1 ⟨q, Finset.mem_inter.mpr ⟨hqA, hq⟩⟩
    refine ⟨{p, q}, Finset.card_insert_le _ _, ?_, ?_⟩
    · exact ⟨⟨p, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩,
        ⟨q, Finset.mem_inter.mpr ⟨by simp,
          Finset.mem_sdiff.mpr ⟨hB.1 hq, hqA⟩⟩⟩⟩
    · exact ⟨⟨q, Finset.mem_inter.mpr ⟨by simp, hq⟩⟩,
        ⟨p, Finset.mem_inter.mpr ⟨by simp,
          Finset.mem_sdiff.mpr ⟨hA.1 hp, hpB⟩⟩⟩⟩

omit [DecidableEq V] in
/-- Pair compactness forces every station in the obstruction to have
the same listener support. -/
theorem listenerSupport_eq_of_cutCompact_two [DecidableEq R] [Fintype R]
    {H : R → Finset S} {C : Finset S} (hactive : Active H C)
    (hcompact : CutCompact H C 2) (s t : ↑C) :
    ListenerSupport H s = ListenerSupport H t := by
  classical
  have support_subset : ∀ a b : ↑C, ListenerSupport H a ⊆ ListenerSupport H b := by
    intro a b p hpA
    by_contra hpB
    have hab : a ≠ b := fun hab => hpB (hab ▸ hpA)
    have hvalid : ∀ i : ↑C, ∃ B, ValidCut (ListenerSupport H i) B := by
      intro i
      have hi := hactive i i.property
      have hine : (ListenerSupport H i).Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨{hine.choose}, validCut_singleton hine.choose_spec hi⟩
    choose base hbase using hvalid
    let cuts : ↑C → Finset R := fun i => if i = a then {p} else base i
    have hcuts : ∀ i : ↑C, ValidCut (ListenerSupport H i) (cuts i) := by
      intro i
      by_cases hi : i = a
      · subst i
        simpa [cuts] using validCut_singleton hpA (hactive a a.property)
      · simpa [cuts, hi] using hbase i
    obtain ⟨K, hKcard, hcross⟩ := hcompact cuts hcuts
    have hpK : p ∈ K := by
      apply mem_of_crosses_singleton
      simpa [cuts] using hcross a
    have hba : b ≠ a := Ne.symm hab
    have hbCross : Crosses K (ListenerSupport H b) (base b) := by
      simpa [cuts, hba] using hcross b
    obtain ⟨q, hq⟩ := hbCross.1
    obtain ⟨r, hr⟩ := hbCross.2
    rw [Finset.mem_inter] at hq hr
    have hqB : q ∈ ListenerSupport H b := (hbase b).1 hq.2
    have hrB : r ∈ ListenerSupport H b := (Finset.mem_sdiff.mp hr.2).1
    have hpq : p ≠ q := fun heq => hpB (by simpa [heq] using hqB)
    have hpr : p ≠ r := fun heq => hpB (by simpa [heq] using hrB)
    have hqr : q ≠ r := fun heq => (Finset.mem_sdiff.mp hr.2).2 (heq ▸ hq.2)
    have hsub : ({p, q, r} : Finset R) ⊆ K := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hpK, hq.1, hr.1⟩
    have hcard := Finset.card_le_card hsub
    have hthree : ({p, q, r} : Finset R).card = 3 := by
      simp [hpq, hpr, hqr]
    omega
  exact Finset.Subset.antisymm (support_subset s t) (support_subset t s)

omit [DecidableEq V] in
/-- Three stations can share a crossing receiver pair for every cut
assignment only when their common support is that pair. -/
theorem listenerSupport_card_eq_two_of_cutCompact_three [DecidableEq R] [Fintype R]
    {H : R → Finset S} {C : Finset S} (hactive : Active H C)
    (hcompact : CutCompact H C 2) (hC : 3 ≤ C.card) (s : ↑C) :
    (ListenerSupport H s).card = 2 := by
  classical
  apply Nat.le_antisymm
  · by_contra hle
    have hsupportCard : 2 < (ListenerSupport H s).card := by omega
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < C.card)
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ :=
      Finset.two_lt_card_iff.mp hsupportCard
    let sa : ↑C := ⟨a, ha⟩
    let sb : ↑C := ⟨b, hb⟩
    let sc : ↑C := ⟨c, hc⟩
    have hsab : sa ≠ sb := fun h => hab (Subtype.ext_iff.mp h)
    have hsac : sa ≠ sc := fun h => hac (Subtype.ext_iff.mp h)
    have hsbc : sb ≠ sc := fun h => hbc (Subtype.ext_iff.mp h)
    have hsa := listenerSupport_eq_of_cutCompact_two hactive hcompact sa s
    have hsb := listenerSupport_eq_of_cutCompact_two hactive hcompact sb s
    have hsc := listenerSupport_eq_of_cutCompact_two hactive hcompact sc s
    have hpA : p ∈ ListenerSupport H sa := by simpa [hsa] using hp
    have hqB : q ∈ ListenerSupport H sb := by simpa [hsb] using hq
    have hrC : r ∈ ListenerSupport H sc := by simpa [hsc] using hr
    have hvalid : ∀ i : ↑C, ∃ B, ValidCut (ListenerSupport H i) B := by
      intro i
      have hi := hactive i i.property
      have hine : (ListenerSupport H i).Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨{hine.choose}, validCut_singleton hine.choose_spec hi⟩
    choose base hbase using hvalid
    let cuts : ↑C → Finset R := fun i =>
      if i = sa then {p} else if i = sb then {q} else if i = sc then {r} else base i
    have hcuts : ∀ i : ↑C, ValidCut (ListenerSupport H i) (cuts i) := by
      intro i
      by_cases hia : i = sa
      · subst i
        simpa [cuts] using validCut_singleton hpA (hactive sa sa.property)
      by_cases hib : i = sb
      · subst i
        simpa [cuts, Ne.symm hsab] using validCut_singleton hqB (hactive sb sb.property)
      by_cases hic : i = sc
      · subst i
        simpa [cuts, Ne.symm hsac, Ne.symm hsbc] using
          validCut_singleton hrC (hactive sc sc.property)
      · simpa [cuts, hia, hib, hic] using hbase i
    obtain ⟨K, hKcard, hcross⟩ := hcompact cuts hcuts
    have hpK : p ∈ K := by
      apply mem_of_crosses_singleton
      simpa [cuts] using hcross sa
    have hqK : q ∈ K := by
      apply mem_of_crosses_singleton
      simpa [cuts, Ne.symm hsab] using hcross sb
    have hrK : r ∈ K := by
      apply mem_of_crosses_singleton
      simpa [cuts, Ne.symm hsac, Ne.symm hsbc] using hcross sc
    have hsub : ({p, q, r} : Finset R) ⊆ K := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hpK, hqK, hrK⟩
    have hcard := Finset.card_le_card hsub
    have hthree : ({p, q, r} : Finset R).card = 3 := by
      simp [hpq, hpr, hqr]
    omega
  · exact hactive s s.property

omit [DecidableEq V] in
/-- The listener-support shape is sufficient for pair compactness. -/
theorem cutCompact_two_of_pairSupportShape [DecidableEq R] [Fintype R]
    {H : R → Finset S} {C : Finset S} (hactive : Active H C)
    (hshape : PairSupportShape H C) : CutCompact H C 2 := by
  classical
  intro B hcut
  by_cases hC0 : C = ∅
  · subst C
    refine ⟨∅, by simp, fun s => ?_⟩
    exact (Finset.notMem_empty (s : S) s.property).elim
  by_cases hC3 : 3 ≤ C.card
  · have hCne : C.Nonempty := by simpa [Finset.nonempty_iff_ne_empty]
    let s : ↑C := ⟨hCne.choose, hCne.choose_spec⟩
    let K := ListenerSupport H s
    refine ⟨K, by simpa [K] using (hshape.2 hC3 s).le, fun t => ?_⟩
    have heq := hshape.1 t s
    change Crosses (ListenerSupport H s) (ListenerSupport H t) (B t)
    rw [heq]
    have ht := hcut t
    rw [heq] at ht
    exact ⟨ht.2.1.mono fun p hp => Finset.mem_inter.mpr ⟨ht.1 hp, hp⟩,
      ht.2.2.mono fun p hp => Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hp⟩⟩
  by_cases hC1 : C.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hC1
    let s : ↑({a} : Finset S) := ⟨a, by simp⟩
    obtain ⟨p, hp⟩ := (hcut s).2.1
    obtain ⟨q, hq⟩ := (hcut s).2.2
    refine ⟨{p, q}, Finset.card_insert_le _ _, fun t => ?_⟩
    have htval : (t : S) = a := Finset.mem_singleton.mp t.property
    have ht : t = s := Subtype.ext htval
    subst t
    exact ⟨⟨p, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩,
      ⟨q, Finset.mem_inter.mpr ⟨by simp, hq⟩⟩⟩
  · have hC2 : C.card = 2 := by
      have hCpos : 0 < C.card := Finset.card_pos.mpr (by simpa [Finset.nonempty_iff_ne_empty])
      omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hC2
    let sa : ↑({a, b} : Finset S) := ⟨a, by simp⟩
    let sb : ↑({a, b} : Finset S) := ⟨b, by simp⟩
    have heq := hshape.1 sa sb
    obtain ⟨K, hKcard, hKa, hKb⟩ :=
      exists_supported_crossing_pair (hcut sa) (heq ▸ hcut sb)
    refine ⟨K, hKcard, fun t => ?_⟩
    rcases Finset.mem_insert.mp t.property with ht | ht
    · have : t = sa := Subtype.ext ht
      subst t
      exact hKa
    · have : t = sb := Subtype.ext (Finset.mem_singleton.mp ht)
      subst t
      rw [← heq]
      exact hKb

omit [DecidableEq V] in
/-- **Pair compactness is exact listener-support shape** on an active
station set. -/
theorem cutCompact_two_iff_pairSupportShape [DecidableEq R] [Fintype R]
    {H : R → Finset S} {C : Finset S} (hactive : Active H C) :
    CutCompact H C 2 ↔ PairSupportShape H C := by
  constructor
  · intro hcompact
    exact ⟨listenerSupport_eq_of_cutCompact_two hactive hcompact,
      fun hC s => listenerSupport_card_eq_two_of_cutCompact_three hactive hcompact hC s⟩
  · exact cutCompact_two_of_pairSupportShape hactive

/-- Arity-`k` row descent for every value assignment with the fixed
hearing relation `H`. -/
def PartialRowDescent (R V : Type*) [Fintype S] [Fintype R] [DecidableEq V]
    (H : R → Finset S) (k : ℕ) (𝒜 : Family S) : Prop :=
  ∀ x : Scenario S R V, x.heard = H →
    (∀ U : Finset R, U.card ≤ k → x.conflict U ∈ 𝒜) → x.conflict Finset.univ ∈ 𝒜

omit [DecidableEq S] in
/-- **Two cuts of a complete graph share a crossing edge.** -/
theorem exists_crossing_pair [DecidableEq R] [Fintype R] {A B : Finset R} (hA : A.Nonempty)
    (hA' : Aᶜ.Nonempty) (hB : B.Nonempty) (hB' : Bᶜ.Nonempty) :
    ∃ p q : R, (p ∈ A ↔ q ∉ A) ∧ (p ∈ B ↔ q ∉ B) := by
  by_cases h1 : (A ∩ B).Nonempty
  · by_cases h2 : (Aᶜ ∩ Bᶜ).Nonempty
    · obtain ⟨p, hp⟩ := h1
      obtain ⟨q, hq⟩ := h2
      rw [Finset.mem_inter] at hp hq
      rw [Finset.mem_compl, Finset.mem_compl] at hq
      exact ⟨p, q, by tauto, by tauto⟩
    · obtain ⟨p, hp⟩ := hB'
      obtain ⟨q, hq⟩ := hA'
      rw [Finset.not_nonempty_iff_eq_empty] at h2
      have hpA : p ∈ A := by
        by_contra hpA
        have : p ∈ Aᶜ ∩ Bᶜ := Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hpA, hp⟩
        rw [h2] at this
        exact Finset.notMem_empty p this
      have hqB : q ∈ B := by
        by_contra hqB
        have : q ∈ Aᶜ ∩ Bᶜ := Finset.mem_inter.mpr ⟨hq, Finset.mem_compl.mpr hqB⟩
        rw [h2] at this
        exact Finset.notMem_empty q this
      rw [Finset.mem_compl] at hp hq
      exact ⟨p, q, by tauto, by tauto⟩
  · obtain ⟨p, hp⟩ := hA
    obtain ⟨q, hq⟩ := hB
    rw [Finset.not_nonempty_iff_eq_empty] at h1
    have hpB : p ∉ B := fun hpB => by
      have : p ∈ A ∩ B := Finset.mem_inter.mpr ⟨hp, hpB⟩
      rw [h1] at this
      exact Finset.notMem_empty p this
    have hqA : q ∉ A := fun hqA => by
      have : q ∈ A ∩ B := Finset.mem_inter.mpr ⟨hqA, hq⟩
      rw [h1] at this
      exact Finset.notMem_empty q this
    exact ⟨p, q, by tauto, by tauto⟩

omit [DecidableEq V] in
/-- A nonempty receiver set can be extended by at most one receiver to
cross one complete-support cut. -/
theorem exists_crossing_insert [DecidableEq R] [Fintype R] {K B : Finset R}
    (hK : K.Nonempty) (hB : B.Nonempty) (hB' : (Finset.univ \ B).Nonempty) :
    ∃ L : Finset R, K ⊆ L ∧ L.card ≤ K.card + 1 ∧ Crosses L Finset.univ B := by
  by_cases hleft : (K ∩ B).Nonempty
  · by_cases hright : (K ∩ (Finset.univ \ B)).Nonempty
    · exact ⟨K, Finset.Subset.rfl, by omega, hleft, hright⟩
    · obtain ⟨q, hq⟩ := hB'
      refine ⟨insert q K, Finset.subset_insert q K, Finset.card_insert_le q K, ?_⟩
      obtain ⟨p, hp⟩ := hleft
      rw [Finset.mem_inter] at hp
      exact ⟨⟨p, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hp.1, hp.2⟩⟩,
        ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_insert_self q K, hq⟩⟩⟩
  · obtain ⟨p, hpB⟩ := hB
    obtain ⟨q, hqK⟩ := hK
    have hqB : q ∉ B := fun hqB =>
      hleft ⟨q, Finset.mem_inter.mpr ⟨hqK, hqB⟩⟩
    refine ⟨insert p K, Finset.subset_insert p K, Finset.card_insert_le p K, ?_⟩
    exact ⟨⟨p, Finset.mem_inter.mpr ⟨Finset.mem_insert_self p K, hpB⟩⟩,
      ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hqK, by simp [hqB]⟩⟩⟩

omit [DecidableEq V] in
/-- Extend a nonempty receiver set to cross a finite list of
complete-support cuts, adding at most one receiver per cut. -/
theorem exists_crossing_superset [DecidableEq R] [Fintype R] {I : Type*} [DecidableEq I]
    (B : I → Finset R) (C : Finset I)
    (hcut : ∀ i ∈ C, ValidCut Finset.univ (B i)) {K : Finset R} (hK : K.Nonempty) :
    ∃ L : Finset R, K ⊆ L ∧ L.card ≤ K.card + C.card ∧
      ∀ i ∈ C, Crosses L Finset.univ (B i) := by
  classical
  induction C using Finset.induction_on generalizing K with
  | empty => exact ⟨K, Finset.Subset.rfl, by simp, by simp⟩
  | @insert a C ha ih =>
      have hcutC : ∀ i ∈ C, ValidCut Finset.univ (B i) :=
        fun i hi => hcut i (Finset.mem_insert_of_mem hi)
      obtain ⟨L, hKL, hcardL, hcrossL⟩ := ih hcutC hK
      have hL : L.Nonempty := hK.mono hKL
      have hcutA := hcut a (Finset.mem_insert_self a C)
      obtain ⟨M, hLM, hcardM, hcrossA⟩ :=
        exists_crossing_insert hL hcutA.2.1 hcutA.2.2
      refine ⟨M, hKL.trans hLM, ?_, ?_⟩
      · simp [ha]
        omega
      · intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · exact hcrossA
        · exact (hcrossL i hi).mono hLM

omit [DecidableEq V] in
/-- A list of complete-support cuts has a common crossing set of size
at most the larger of two and the list size. -/
theorem exists_crossing_finset [DecidableEq R] [Fintype R] {I : Type*} [DecidableEq I]
    (B : I → Finset R) (C : Finset I)
    (hcut : ∀ i ∈ C, ValidCut Finset.univ (B i)) :
    ∃ K : Finset R, K.card ≤ max 2 C.card ∧ ∀ i ∈ C, Crosses K Finset.univ (B i) := by
  classical
  by_cases hC0 : C = ∅
  · subst C
    exact ⟨∅, by simp, by simp⟩
  by_cases hC1 : C.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hC1
    have hcutA := hcut a (by simp)
    obtain ⟨p, hp⟩ := hcutA.2.1
    obtain ⟨q, hq⟩ := hcutA.2.2
    refine ⟨{p, q}, by simpa using Finset.card_insert_le p {q}, ?_⟩
    intro i hi
    simp only [Finset.mem_singleton] at hi
    subst i
    exact ⟨⟨p, Finset.mem_inter.mpr (by simp [hp])⟩,
      ⟨q, Finset.mem_inter.mpr (by simp [hq])⟩⟩
  have hC2 : 2 ≤ C.card := by
    have := Finset.card_pos.mpr (by simpa [Finset.nonempty_iff_ne_empty] using hC0)
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hcutA := hcut a ha
  have hcutB := hcut b hb
  obtain ⟨p, q, hpqA, hpqB⟩ := exists_crossing_pair hcutA.2.1 hcutA.2.2 hcutB.2.1 hcutB.2.2
  let K₀ : Finset R := {p, q}
  have crosses_pair (D : Finset R) (hpq : p ∈ D ↔ q ∉ D) :
      Crosses K₀ Finset.univ D := by
    by_cases hp : p ∈ D
    · have hq : q ∉ D := hpq.mp hp
      exact ⟨⟨p, Finset.mem_inter.mpr (by simp [K₀, hp])⟩,
        ⟨q, Finset.mem_inter.mpr (by simp [K₀, hq])⟩⟩
    · have hq : q ∈ D := by simpa [hp] using hpq
      exact ⟨⟨q, Finset.mem_inter.mpr (by simp [K₀, hq])⟩,
        ⟨p, Finset.mem_inter.mpr (by simp [K₀, hp])⟩⟩
  have hcrossA : Crosses K₀ Finset.univ (B a) := crosses_pair (B a) hpqA
  have hcrossB : Crosses K₀ Finset.univ (B b) := crosses_pair (B b) hpqB
  let D := (C.erase a).erase b
  have hcutD : ∀ i ∈ D, ValidCut Finset.univ (B i) := by
    intro i hi
    exact hcut i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have hK₀ : K₀.Nonempty := ⟨p, by simp [K₀]⟩
  obtain ⟨K, hK₀K, hcardK, hcrossD⟩ := exists_crossing_superset B D hcutD hK₀
  have hb' : b ∈ C.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have hcardA := Finset.card_erase_of_mem ha
  have hcardB := Finset.card_erase_of_mem hb'
  refine ⟨K, ?_, ?_⟩
  · have hK₀card : K₀.card ≤ 2 := by
      dsimp [K₀]
      simpa using Finset.card_insert_le p {q}
    dsimp [D] at hcardK
    omega
  · intro i hi
    by_cases hia : i = a
    · subst i
      exact hcrossA.mono hK₀K
    by_cases hib : i = b
    · subst i
      exact hcrossB.mono hK₀K
    exact hcrossD i (by simp [D, hi, hia, hib])

/-- Under complete delivery, a finite set of conflict stations is
witnessed by at most the larger of two and its cardinality receivers. -/
theorem exists_small_conflict [DecidableEq R] [Fintype R] [Fintype S]
    (x : Scenario S R V) (hx : x.Complete) {C : Finset S}
    (hC : C ⊆ x.conflict Finset.univ) :
    ∃ U : Finset R, U.card ≤ max 2 C.card ∧ C ⊆ x.conflict U := by
  classical
  have hwit : ∀ s : ↑C, ∃ r t : R, x.view r s ≠ x.view t s := by
    intro s
    have hsconf := hC s.property
    rw [Scenario.mem_conflict] at hsconf
    obtain ⟨r, -, t, -, -, -, hne⟩ := hsconf
    exact ⟨r, t, hne⟩
  choose r t hne using hwit
  let B : ↑C → Finset R := fun s => Finset.univ.filter fun q => x.view q s = x.view (r s) s
  have hcut : ∀ s ∈ (Finset.univ : Finset ↑C), ValidCut Finset.univ (B s) := by
    intro s _
    refine ⟨Finset.filter_subset _ _, ⟨r s, by simp [B]⟩, ⟨t s, by simp [B, Ne.symm (hne s)]⟩⟩
  obtain ⟨U, hUcard, hcross⟩ :=
    exists_crossing_finset B (Finset.univ : Finset ↑C) hcut
  refine ⟨U, by simpa using hUcard, fun s hs => ?_⟩
  let c : ↑C := ⟨s, hs⟩
  have hc := hcross c (Finset.mem_univ c)
  obtain ⟨p, hp⟩ := hc.1
  obtain ⟨q, hq⟩ := hc.2
  rw [Finset.mem_inter] at hp hq
  have hpval : x.view p s = x.view (r c) s := by
    simpa [B, c] using (Finset.mem_filter.mp hp.2).2
  have hqval : x.view q s ≠ x.view (r c) s := by
    simpa [B, c] using (Finset.mem_sdiff.mp hq.2).2
  rw [Scenario.mem_conflict]
  exact ⟨p, hp.1, q, hq.1, by rw [hx]; exact Finset.mem_univ _,
    by rw [hx]; exact Finset.mem_univ _, fun hpq => hqval (hpq.symm.trans hpval)⟩

/-- Under complete delivery, any two stations of the total conflict
set are both in conflict for one receiver pair. -/
theorem exists_pair_conflict_pair [DecidableEq R] [Fintype R] [Fintype S] (x : Scenario S R V)
    (hx : x.Complete) {s t : S} (hs : s ∈ x.conflict Finset.univ)
    (ht : t ∈ x.conflict Finset.univ) :
    ∃ p q : R, s ∈ x.conflict {p, q} ∧ t ∈ x.conflict {p, q} := by
  rw [Scenario.mem_conflict] at hs ht
  obtain ⟨r₁, -, r₂, -, -, -, hs⟩ := hs
  obtain ⟨u₁, -, u₂, -, -, -, ht⟩ := ht
  let A : Finset R := Finset.univ.filter fun r => x.view r s = x.view r₁ s
  let B : Finset R := Finset.univ.filter fun r => x.view r t = x.view u₁ t
  have hA : A.Nonempty := ⟨r₁, by simp [A]⟩
  have hA' : Aᶜ.Nonempty := ⟨r₂, by simp [A, Ne.symm hs]⟩
  have hB : B.Nonempty := ⟨u₁, by simp [B]⟩
  have hB' : Bᶜ.Nonempty := ⟨u₂, by simp [B, Ne.symm ht]⟩
  obtain ⟨p, q, hpqA, hpqB⟩ := exists_crossing_pair hA hA' hB hB'
  simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpqA hpqB
  refine ⟨p, q, ?_, ?_⟩
  · rw [Scenario.mem_conflict]
    refine ⟨p, by simp, q, by simp, by rw [hx]; exact Finset.mem_univ _,
      by rw [hx]; exact Finset.mem_univ _, fun heq => ?_⟩
    rw [heq] at hpqA
    exact iff_not_self hpqA
  · rw [Scenario.mem_conflict]
    refine ⟨p, by simp, q, by simp, by rw [hx]; exact Finset.mem_univ _,
      by rw [hx]; exact Finset.mem_univ _, fun heq => ?_⟩
    rw [heq] at hpqB
    exact iff_not_self hpqB

/-- **Sufficiency.** Under `k`-skeleton determination, arity-`k`
row admissibility glues under complete delivery. -/
theorem rowDescent_of_skeleton [DecidableEq R] [Fintype R] [Fintype S] {k : ℕ}
    {𝒜 : Family S} (hk2 : 2 ≤ k) (hD : Downward 𝒜) (hk : Skeleton k 𝒜) :
    RowDescent R V k 𝒜 := by
  intro x hx hlocal
  refine hk _ fun C hC hCcard => ?_
  obtain ⟨U, hUcard, hCU⟩ := exists_small_conflict x hx hC
  have hUcard' : U.card ≤ k := by omega
  exact hD _ (hlocal U hUcard') C hCU

/-- **Sufficiency.** Under `2`-skeleton determination, pairwise row
admissibility glues under complete delivery. -/
theorem rowDescent_two_of_skeleton [DecidableEq R] [Fintype R] [Fintype S] {𝒜 : Family S}
    (hD : Downward 𝒜) (hk : Skeleton 2 𝒜) : RowDescent R V 2 𝒜 := by
  exact rowDescent_of_skeleton (by omega) hD hk

/-- A complete binary scenario where `owner s` alone reports `w` at
each station of `C`; every other entry is `v`. -/
def singletonGroup [DecidableEq R] [Fintype S] (owner : S → R) (C : Finset S) (v w : V) :
    Scenario S R V where
  heard _ := Finset.univ
  view r s := if s ∈ C ∧ r = owner s then w else v

omit [DecidableEq V] in
theorem singletonGroup_complete [DecidableEq R] [Fintype S]
    (owner : S → R) (C : Finset S) (v w : V) :
    (singletonGroup owner C v w).Complete := fun _ => rfl

theorem singletonGroup_conflict_subset [DecidableEq R] [Fintype S] (owner : S → R) (C : Finset S)
    (v w : V) (U : Finset R) : (singletonGroup owner C v w).conflict U ⊆ C := by
  intro s hs
  rw [Scenario.mem_conflict] at hs
  obtain ⟨r, -, t, -, -, -, hne⟩ := hs
  by_contra hsC
  exact hne (by simp [singletonGroup, hsC])

/-- A station whose owner is absent from `U` cannot conflict in `U`. -/
theorem singletonGroup_conflict_ssubset [DecidableEq R] [Fintype S] {owner : S → R} {C : Finset S}
    {v w : V} {s : S} (hsC : s ∈ C) {U : Finset R} (howner : owner s ∉ U) :
    (singletonGroup owner C v w).conflict U ⊂ C := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨singletonGroup_conflict_subset owner C v w U, fun heq => ?_⟩
  have hsconf : s ∈ (singletonGroup owner C v w).conflict U := heq.symm ▸ hsC
  rw [Scenario.mem_conflict] at hsconf
  obtain ⟨r, hrU, t, htU, -, -, hne⟩ := hsconf
  have hr : r ≠ owner s := fun hrs => howner (hrs ▸ hrU)
  have ht : t ≠ owner s := fun hts => howner (hts ▸ htU)
  exact hne (by simp [singletonGroup, hsC, hr, ht])

/-- With two distinct receivers and two values, every station of `C`
conflicts in the full singleton-group scenario. -/
theorem singletonGroup_conflict_univ [DecidableEq R] [Fintype R] [Fintype S] {owner : S → R}
    {C : Finset S} {v w : V} {r₀ r₁ : R} (hr : r₀ ≠ r₁) (hvw : v ≠ w) :
    (singletonGroup owner C v w).conflict Finset.univ = C := by
  apply Finset.Subset.antisymm (singletonGroup_conflict_subset owner C v w _)
  intro s hsC
  let t := if owner s = r₀ then r₁ else r₀
  have ht : t ≠ owner s := by
    by_cases h : owner s = r₀
    · simpa [t, h] using hr.symm
    · simpa [t, h] using Ne.symm h
  rw [Scenario.mem_conflict]
  exact ⟨owner s, Finset.mem_univ _, t, Finset.mem_univ _, by simp [singletonGroup],
    by simp [singletonGroup], by simp [singletonGroup, hsC, ht, hvw.symm]⟩

/-- **Necessity.** With more than `k` receivers, failure of
`k`-skeleton determination yields a complete binary countermodel to
arity-`k` row descent. -/
theorem not_rowDescent_of_not_skeleton [DecidableEq R] [Fintype R] [Fintype S]
    {k : ℕ} {𝒜 : Family S} (hk2 : 2 ≤ k) (hk : ¬Skeleton k 𝒜)
    (hR : k + 1 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) :
    ¬RowDescent R V k 𝒜 := by
  intro h
  rw [skeleton_iff_minNonface_card_le] at hk
  simp only [not_forall, not_le] at hk
  obtain ⟨C, hC, hCcard⟩ := hk
  obtain ⟨D, hDC, hDcard⟩ :=
    Finset.exists_subset_card_eq (show k + 1 ≤ C.card by omega)
  have hDR : Fintype.card D ≤ Fintype.card R := by
    rw [Fintype.card_coe, hDcard]
    exact hR
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hDR
  have hDne : D.Nonempty := by
    rw [← Finset.card_pos, hDcard]
    omega
  let d₀ : D := ⟨hDne.choose, hDne.choose_spec⟩
  let owner : S → R := fun s => if hs : s ∈ D then e ⟨s, hs⟩ else e d₀
  have howner : Set.InjOn owner D := by
    intro s hs t ht heq
    simp only [owner, dif_pos (Finset.mem_coe.mp hs), dif_pos (Finset.mem_coe.mp ht)] at heq
    exact Subtype.mk.inj (e.injective heq)
  obtain ⟨r₀, r₁, r₂, hr₀₁, -, -⟩ :=
    (Fintype.two_lt_card_iff (α := R)).mp (by omega)
  have hlocal : ∀ U : Finset R, U.card ≤ k →
      (singletonGroup owner C v w).conflict U ∈ 𝒜 := by
    intro U hU
    have hnot : ¬D.image owner ⊆ U := by
      intro hsub
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn howner, hDcard] at hcard
      omega
    obtain ⟨r, hrD, hrU⟩ := Finset.not_subset.mp hnot
    obtain ⟨s, hsD, rfl⟩ := Finset.mem_image.mp hrD
    exact hC.2 _ (singletonGroup_conflict_ssubset (hDC hsD) hrU)
  have htotal := h (singletonGroup owner C v w)
    (singletonGroup_complete owner C v w) hlocal
  rw [singletonGroup_conflict_univ hr₀₁ hvw] at htotal
  exact hC.1 htotal

/-- **Complete-delivery row descent is `k`-skeleton determination**
for `k ≥ 2`, more than `k` receivers, and any value type with two
distinct values. -/
theorem rowDescent_iff_skeleton [DecidableEq R] [Fintype R] [Fintype S]
    {k : ℕ} {𝒜 : Family S} (hk2 : 2 ≤ k) (hD : Downward 𝒜)
    (hR : k + 1 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) :
    RowDescent R V k 𝒜 ↔ Skeleton k 𝒜 :=
  ⟨fun h => Classical.byContradiction fun hk =>
      not_rowDescent_of_not_skeleton hk2 hk hR hvw h,
    rowDescent_of_skeleton hk2 hD⟩

/-- Every station already present in a conflict set is active for the
scenario's hearing relation. -/
theorem Scenario.active_of_subset_conflict [DecidableEq R] [Fintype R]
    (x : Scenario S R V) {H : R → Finset S} (hx : x.heard = H) {C : Finset S}
    (hC : C ⊆ x.conflict Finset.univ) : Active H C := by
  intro s hs
  have hsconf := hC hs
  rw [Scenario.mem_conflict] at hsconf
  obtain ⟨r, -, t, -, hrs, hts, hne⟩ := hsconf
  have hrt : r ≠ t := fun hrt => hne (by rw [hrt])
  have hrH : r ∈ ListenerSupport H s := by
    simp [ListenerSupport, ← hx, hrs]
  have htH : t ∈ ListenerSupport H s := by
    simp [ListenerSupport, ← hx, hts]
  have := Finset.one_lt_card.mpr ⟨r, hrH, t, htH, hrt⟩
  omega

/-- **Partial-delivery sufficiency.** Supported cut compactness on
every active minimal nonface makes arity-`k` conflicts descend for the
fixed hearing relation. -/
theorem partialRowDescent_of_cutCompact [DecidableEq R] [Fintype R] [Fintype S]
    {H : R → Finset S} {k : ℕ} {𝒜 : Family S} (hD : Downward 𝒜)
    (hcompact : ∀ C, MinNonface 𝒜 C → Active H C → CutCompact H C k) :
    PartialRowDescent R V H k 𝒜 := by
  intro x hx hlocal
  by_contra htotal
  obtain ⟨C, hCsub, hCmin⟩ := exists_minNonface_subset htotal
  have hactive := x.active_of_subset_conflict hx hCsub
  have hwit : ∀ s : ↑C, ∃ r t : R,
      (s : S) ∈ x.heard r ∧ (s : S) ∈ x.heard t ∧ x.view r s ≠ x.view t s := by
    intro s
    have hsconf := hCsub s.property
    rw [Scenario.mem_conflict] at hsconf
    obtain ⟨r, -, t, -, hrs, hts, hne⟩ := hsconf
    exact ⟨r, t, hrs, hts, hne⟩
  choose r t hrs hts hne using hwit
  let B : ↑C → Finset R := fun s =>
    (ListenerSupport H s).filter fun q => x.view q s = x.view (r s) s
  have hcut : ∀ s : ↑C, ValidCut (ListenerSupport H s) (B s) := by
    intro s
    have hrs' := hrs s
    have hts' := hts s
    rw [hx] at hrs' hts'
    have hrH : r s ∈ ListenerSupport H s := by
      simp [ListenerSupport, hrs']
    have htH : t s ∈ ListenerSupport H s := by
      simp [ListenerSupport, hts']
    refine ⟨Finset.filter_subset _ _, ⟨r s, Finset.mem_filter.mpr ⟨hrH, rfl⟩⟩,
      ⟨t s, Finset.mem_sdiff.mpr ⟨htH, ?_⟩⟩⟩
    simp [B, Ne.symm (hne s)]
  obtain ⟨K, hKcard, hcross⟩ := hcompact C hCmin hactive B hcut
  have hCK : C ⊆ x.conflict K := by
    intro s hs
    let c : ↑C := ⟨s, hs⟩
    have hc := hcross c
    obtain ⟨p, hp⟩ := hc.1
    obtain ⟨q, hq⟩ := hc.2
    rw [Finset.mem_inter] at hp hq
    have hpB := Finset.mem_filter.mp hp.2
    have hqD := Finset.mem_sdiff.mp hq.2
    have hpheard : s ∈ x.heard p := by
      rw [hx]
      simpa [ListenerSupport, c] using hpB.1
    have hqheard : s ∈ x.heard q := by
      rw [hx]
      simpa [ListenerSupport, c] using hqD.1
    have hpval : x.view p s = x.view (r c) s := by simpa [B, c] using hpB.2
    have hqval : x.view q s ≠ x.view (r c) s := by
      simpa [B, c, hqD.1] using hqD.2
    rw [Scenario.mem_conflict]
    exact ⟨p, hp.1, q, hq.1, hpheard, hqheard,
      fun hpq => hqval (hpq.symm.trans hpval)⟩
  exact hCmin.1 (hD _ (hlocal K hKcard) C hCK)

/-- The binary scenario realizing one supported cut at every station
of `C`. -/
def cutScenario [DecidableEq R] (H : R → Finset S) (C : Finset S)
    (B : ↑C → Finset R) (v w : V) : Scenario S R V where
  heard := H
  view r s := if hs : s ∈ C then if r ∈ B ⟨s, hs⟩ then w else v else v

omit [DecidableEq V] in
theorem cutScenario_heard [DecidableEq R] (H : R → Finset S) (C : Finset S)
    (B : ↑C → Finset R) (v w : V) : (cutScenario H C B v w).heard = H := rfl

/-- A supported cut is crossed exactly when its station conflicts in
the realizing binary scenario. -/
theorem cutScenario_mem_conflict_iff [DecidableEq R] [Fintype R]
    {H : R → Finset S} {C : Finset S} {B : ↑C → Finset R}
    {v w : V} (hvw : v ≠ w) (s : ↑C)
    (hB : B s ⊆ ListenerSupport H s) (U : Finset R) :
    (s : S) ∈ (cutScenario H C B v w).conflict U ↔
      Crosses U (ListenerSupport H s) (B s) := by
  rw [Scenario.mem_conflict]
  constructor
  · rintro ⟨r, hrU, t, htU, hrH, htH, hne⟩
    have hrSupport : r ∈ ListenerSupport H s := by
      simpa [cutScenario, ListenerSupport] using hrH
    have htSupport : t ∈ ListenerSupport H s := by
      simpa [cutScenario, ListenerSupport] using htH
    by_cases hrB : r ∈ B s
    · have htB : t ∉ B s := by
        intro htB
        exact hne (by simp [cutScenario, s.property, hrB, htB])
      exact ⟨⟨r, Finset.mem_inter.mpr ⟨hrU, hrB⟩⟩,
        ⟨t, Finset.mem_inter.mpr ⟨htU, Finset.mem_sdiff.mpr ⟨htSupport, htB⟩⟩⟩⟩
    · have htB : t ∈ B s := by
        by_contra htB
        exact hne (by simp [cutScenario, s.property, hrB, htB])
      exact ⟨⟨t, Finset.mem_inter.mpr ⟨htU, htB⟩⟩,
        ⟨r, Finset.mem_inter.mpr ⟨hrU, Finset.mem_sdiff.mpr ⟨hrSupport, hrB⟩⟩⟩⟩
  · rintro ⟨hleft, hright⟩
    obtain ⟨r, hr⟩ := hleft
    obtain ⟨t, ht⟩ := hright
    rw [Finset.mem_inter] at hr ht
    have ht' := Finset.mem_sdiff.mp ht.2
    have hrH : (s : S) ∈ H r := by simpa [ListenerSupport] using hB hr.2
    have htH : (s : S) ∈ H t := by simpa [ListenerSupport] using ht'.1
    exact ⟨r, hr.1, t, ht.1, hrH, htH,
      by simp [cutScenario, s.property, hr.2, ht'.2, hvw.symm]⟩

theorem cutScenario_conflict_subset [DecidableEq R] {H : R → Finset S}
    {C : Finset S} {B : ↑C → Finset R} {v w : V} (U : Finset R) :
    (cutScenario H C B v w).conflict U ⊆ C := by
  intro s hs
  rw [Scenario.mem_conflict] at hs
  obtain ⟨r, -, t, -, -, -, hne⟩ := hs
  by_contra hsC
  exact hne (by simp [cutScenario, hsC])

/-- **Partial-delivery necessity.** Universal descent for a fixed
hearing relation forces supported cut compactness on every minimal
nonface. -/
theorem cutCompact_of_partialRowDescent [DecidableEq R] [Fintype R] [Fintype S]
    {H : R → Finset S} {k : ℕ} {𝒜 : Family S} {v w : V} (hvw : v ≠ w)
    (h : PartialRowDescent R V H k 𝒜) {C : Finset S} (hC : MinNonface 𝒜 C) :
    CutCompact H C k := by
  intro B hcut
  by_contra hK
  have hlocal : ∀ U : Finset R, U.card ≤ k →
      (cutScenario H C B v w).conflict U ∈ 𝒜 := by
    intro U hU
    apply hC.2
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨cutScenario_conflict_subset U, fun heq => ?_⟩
    apply hK
    refine ⟨U, hU, fun s => ?_⟩
    rw [← cutScenario_mem_conflict_iff hvw s (hcut s).1 U, heq]
    exact s.property
  have htotal := h (cutScenario H C B v w) rfl hlocal
  have htotal_eq : (cutScenario H C B v w).conflict Finset.univ = C := by
    apply Finset.Subset.antisymm (cutScenario_conflict_subset _)
    intro s hs
    let c : ↑C := ⟨s, hs⟩
    rw [cutScenario_mem_conflict_iff hvw c (hcut c).1 Finset.univ]
    have hc := hcut c
    exact ⟨hc.2.1.mono (by simp), hc.2.2.mono (by simp)⟩
  rw [htotal_eq] at htotal
  exact hC.1 htotal

/-- **Fixed-hearing row descent is supported cut compactness** on
the active minimal nonfaces. -/
theorem partialRowDescent_iff_cutCompact [DecidableEq R] [Fintype R] [Fintype S]
    {H : R → Finset S} {k : ℕ} {𝒜 : Family S} (hD : Downward 𝒜)
    {v w : V} (hvw : v ≠ w) :
    PartialRowDescent R V H k 𝒜 ↔
      ∀ C, MinNonface 𝒜 C → Active H C → CutCompact H C k :=
  ⟨fun h C hC _ => cutCompact_of_partialRowDescent hvw h (C := C) hC,
    partialRowDescent_of_cutCompact hD⟩

/-- **Fixed-hearing pair descent is exact listener-support shape** on
the active minimal nonfaces. -/
theorem partialRowDescent_two_iff_pairSupportShape [DecidableEq R] [Fintype R]
    [Fintype S] {H : R → Finset S} {𝒜 : Family S} (hD : Downward 𝒜)
    {v w : V} (hvw : v ≠ w) :
    PartialRowDescent R V H 2 𝒜 ↔
      ∀ C, MinNonface 𝒜 C → Active H C → PairSupportShape H C := by
  rw [partialRowDescent_iff_cutCompact hD hvw]
  constructor
  · intro h C hC hactive
    exact (cutCompact_two_iff_pairSupportShape hactive).mp (h C hC hactive)
  · intro h C hC hactive
    exact (cutCompact_two_iff_pairSupportShape hactive).mpr (h C hC hactive)

/-- The three-group scenario over a station set `C` with two named
stations: group `0` reports `w` at `a`, group `1` at `b`, group `2` at
the rest of `C`; every other entry is `v`. Delivery is complete. -/
def threeGroup [Fintype S] (group : R → Fin 3) (C : Finset S) (a b : S) (v w : V) :
    Scenario S R V where
  heard _ := Finset.univ
  view r s :=
    if s = a then (if group r = 0 then w else v)
    else if s = b then (if group r = 1 then w else v)
    else if s ∈ C then (if group r = 2 then w else v)
    else v

omit [DecidableEq V] in
theorem threeGroup_complete [Fintype S] (group : R → Fin 3) (C : Finset S) (a b : S) (v w : V) :
    (threeGroup group C a b v w).Complete := fun _ => rfl

theorem threeGroup_conflict_subset [Fintype S] {group : R → Fin 3} {C : Finset S} {a b : S}
    {v w : V} (ha : a ∈ C) (hb : b ∈ C) (U : Finset R) :
    (threeGroup group C a b v w).conflict U ⊆ C := by
  intro s hs
  rw [Scenario.mem_conflict] at hs
  obtain ⟨r, -, t, -, -, -, hne⟩ := hs
  by_contra hsC
  have hsa : s ≠ a := fun h => hsC (h ▸ ha)
  have hsb : s ≠ b := fun h => hsC (h ▸ hb)
  exact hne (by simp [threeGroup, hsa, hsb, hsC])

/-- Every coalition of at most two receivers misses one station of
`C` in its conflict set. -/
theorem threeGroup_conflict_ssubset [DecidableEq R] [Fintype S] {group : R → Fin 3}
    {C : Finset S} {a b c : S} {v w : V} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {U : Finset R} (hU : U.card ≤ 2) :
    (threeGroup group C a b v w).conflict U ⊂ C := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨threeGroup_conflict_subset ha hb U, fun heq => ?_⟩
  have key : ∃ z ∈ C, z ∉ (threeGroup group C a b v w).conflict U := by
    by_cases h0 : ∃ r ∈ U, group r = 0
    · by_cases h1 : ∃ r ∈ U, group r = 1
      · obtain ⟨r₀, hr₀, hg₀⟩ := h0
        obtain ⟨r₁, hr₁, hg₁⟩ := h1
        have hne : r₀ ≠ r₁ := fun h => by
          rw [h, hg₁] at hg₀
          exact absurd hg₀ (by decide)
        have hU' : U = {r₀, r₁} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hr₀ (Finset.singleton_subset_iff.mpr hr₁))
            (by rw [Finset.card_pair hne]; exact hU)).symm
        refine ⟨c, hc, fun hcU => ?_⟩
        rw [Scenario.mem_conflict] at hcU
        obtain ⟨r, hr, t, ht, -, -, hne'⟩ := hcU
        rw [hU'] at hr ht
        have hg : ∀ u ∈ ({r₀, r₁} : Finset R), group u ≠ 2 := by
          intro u hu
          rw [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · rw [hg₀]; decide
          · rw [hg₁]; decide
        exact hne' (by simp [threeGroup, Ne.symm hac, Ne.symm hbc, hc, hg r hr, hg t ht])
      · refine ⟨b, hb, fun hbU => ?_⟩
        rw [Scenario.mem_conflict] at hbU
        obtain ⟨r, hr, t, ht, -, -, hne'⟩ := hbU
        have hgr : group r ≠ 1 := fun h => h1 ⟨r, hr, h⟩
        have hgt : group t ≠ 1 := fun h => h1 ⟨t, ht, h⟩
        exact hne' (by simp [threeGroup, Ne.symm hab, hgr, hgt])
    · refine ⟨a, ha, fun haU => ?_⟩
      rw [Scenario.mem_conflict] at haU
      obtain ⟨r, hr, t, ht, -, -, hne'⟩ := haU
      have hgr : group r ≠ 0 := fun h => h0 ⟨r, hr, h⟩
      have hgt : group t ≠ 0 := fun h => h0 ⟨t, ht, h⟩
      exact hne' (by simp [threeGroup, hgr, hgt])
  obtain ⟨z, hz, hzU⟩ := key
  exact hzU (by rw [heq]; exact hz)

/-- With every group inhabited, the total conflict set is `C`. -/
theorem threeGroup_conflict_univ [Fintype R] [Fintype S] {group : R → Fin 3}
    (hsurj : ∀ i, ∃ r, group r = i) {C : Finset S} {a b : S} {v w : V} (ha : a ∈ C) (hb : b ∈ C)
    (hab : a ≠ b) (hvw : v ≠ w) :
    (threeGroup group C a b v w).conflict Finset.univ = C := by
  refine Finset.Subset.antisymm (threeGroup_conflict_subset ha hb _) fun s hs => ?_
  obtain ⟨r₀, hr₀⟩ := hsurj 0
  obtain ⟨r₁, hr₁⟩ := hsurj 1
  obtain ⟨r₂, hr₂⟩ := hsurj 2
  rw [Scenario.mem_conflict]
  by_cases hsa : s = a
  · subst hsa
    exact ⟨r₀, by simp, r₁, by simp, by simp [threeGroup], by simp [threeGroup],
      by simp [threeGroup, hr₀, hr₁, hvw.symm]⟩
  by_cases hsb : s = b
  · subst hsb
    exact ⟨r₁, by simp, r₀, by simp, by simp [threeGroup], by simp [threeGroup],
      by simp [threeGroup, hr₀, hr₁, hsa, hvw.symm]⟩
  exact ⟨r₂, by simp, r₀, by simp, by simp [threeGroup], by simp [threeGroup],
    by simp [threeGroup, hr₀, hr₂, hsa, hsb, hs, hvw.symm]⟩

/-- **Necessity.** Without `2`-skeleton determination, three receivers
and two values defeat pairwise row descent. -/
theorem not_rowDescent_two_of_not_skeleton [DecidableEq R] [Fintype R] [Fintype S]
    {𝒜 : Family S} (hk : ¬Skeleton 2 𝒜) (hR : 3 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) :
    ¬RowDescent R V 2 𝒜 := by
  intro h
  rw [skeleton_iff_minNonface_card_le] at hk
  simp only [not_forall, not_le] at hk
  obtain ⟨C, hC, hcard⟩ := hk
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Finset.two_lt_card (s := C)).mp hcard
  obtain ⟨r₀, r₁, r₂, h01, h02, h12⟩ := (Fintype.two_lt_card_iff (α := R)).mp (by omega)
  let group : R → Fin 3 := fun r => if r = r₀ then 0 else if r = r₁ then 1 else 2
  have hsurj : ∀ i, ∃ r, group r = i := by
    intro i
    fin_cases i
    · exact ⟨r₀, by simp [group]⟩
    · exact ⟨r₁, by simp [group, Ne.symm h01]⟩
    · exact ⟨r₂, by simp [group, Ne.symm h02, Ne.symm h12]⟩
  have htotal := h (threeGroup group C a b v w) (threeGroup_complete group C a b v w)
    fun U hU => hC.2 _ (threeGroup_conflict_ssubset ha hb hc hab hac hbc hU)
  rw [threeGroup_conflict_univ hsurj ha hb hab hvw] at htotal
  exact hC.1 htotal

/-- **Pair-row descent is `2`-skeleton determination** over any
receiver type with at least three members and any value type with two
values. -/
theorem rowDescent_two_iff_skeleton [DecidableEq R] [Fintype R] [Fintype S] {𝒜 : Family S}
    (hD : Downward 𝒜) (hR : 3 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) :
    RowDescent R V 2 𝒜 ↔ Skeleton 2 𝒜 := by
  exact rowDescent_iff_skeleton (by omega) hD hR hvw

/-- **The symmetric budget glues pairwise exactly for `f ≤ 1`.** -/
theorem rowDescent_two_symmFamily_iff [DecidableEq R] [Fintype R] {n f : ℕ} (hn : f + 1 ≤ n)
    (hR : 3 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) :
    RowDescent R V 2 (symmFamily n f) ↔ f ≤ 1 := by
  rw [rowDescent_two_iff_skeleton (symmFamily_downward n f) hR hvw, skeleton_symmFamily_iff hn]
  omega

end Rows

/-! ## Certificates

What an external detector must produce, stated over delivered values
alone: a divergent atom is two receivers that both heard one station
with unequal values; a certificate of no world is an inadmissible
station set with an atom at each station. Who attests the values is
outside the kernel. -/

section Certificates

variable {R V : Type*} [DecidableEq V]

namespace Scenario

variable (x : Scenario S R V)

/-- A divergent atom at a station. -/
structure Atom (s : S) where
  /-- One receiver. -/
  left : R
  /-- The other receiver. -/
  right : R
  heard_left : s ∈ x.heard left
  heard_right : s ∈ x.heard right
  unequal : x.view left s ≠ x.view right s

/-- A station is divergent when some atom sits at it. -/
def Divergent (s : S) : Prop :=
  ∃ r t, s ∈ x.heard r ∧ s ∈ x.heard t ∧ x.view r s ≠ x.view t s

omit [DecidableEq S] [DecidableEq V] in
theorem Atom.divergent {s : S} (a : x.Atom s) : x.Divergent s :=
  ⟨a.left, a.right, a.heard_left, a.heard_right, a.unequal⟩

theorem divergent_iff_mem_conflict [Fintype R] {s : S} :
    x.Divergent s ↔ s ∈ x.conflict Finset.univ := by
  rw [mem_conflict]
  simp [Divergent]

omit [DecidableEq V] in
/-- **A divergent station lies in every explaining set.** -/
theorem Divergent.mem_of_explains [Fintype R] {s : S} (hs : x.Divergent s) {B : Finset S}
    {h : S → V} (hE : x.ExplainsCandidate B Finset.univ h) : s ∈ B := by
  obtain ⟨r, t, hr, ht, hne⟩ := hs
  by_contra hsB
  exact hne ((hE r (Finset.mem_univ r) s hr hsB).trans (hE t (Finset.mem_univ t) s ht hsB).symm)

omit [DecidableEq V] in
/-- One atom forces its station corrupt in every world; it says
nothing about whether a world exists. -/
theorem Atom.mem_corrupt [Fintype R] {s : S} (a : x.Atom s) {B : Finset S} {h : S → V}
    (hE : x.ExplainsCandidate B Finset.univ h) : s ∈ B :=
  Divergent.mem_of_explains x a.divergent hE

/-- A certificate of no world: an inadmissible station set, divergent
at every station. -/
structure Certificate (𝒜 : Family S) where
  /-- The station set. -/
  core : Finset S
  nonface : core ∉ 𝒜
  divergent : ∀ s ∈ core, x.Divergent s

omit [DecidableEq V] in
/-- **Soundness.** Minimality of the core is not used. -/
theorem Certificate.sound [Fintype R] {𝒜 : Family S} (hD : Downward 𝒜) (c : x.Certificate 𝒜) :
    ¬x.Explained 𝒜 Finset.univ := by
  rintro ⟨h, B, hB, hE⟩
  exact c.nonface (hD B hB _ fun s hs => Divergent.mem_of_explains x (c.divergent s hs) hE)

/-- **Completeness.** When no world exists, a certificate exists whose
core is a minimal nonface inside the conflict set. -/
theorem exists_certificate [Fintype R] [Nonempty V] {𝒜 : Family S} (hD : Downward 𝒜)
    (h : ¬x.Explained 𝒜 Finset.univ) :
    ∃ c : x.Certificate 𝒜, MinNonface 𝒜 c.core ∧ c.core ⊆ x.conflict Finset.univ := by
  rw [x.explained_iff_conflict_mem hD] at h
  obtain ⟨C, hC, hmin⟩ := exists_minNonface_subset h
  exact ⟨⟨C, hmin.1, fun s hs => x.divergent_iff_mem_conflict.mpr (hC hs)⟩, hmin, hC⟩

/-! ### Reads across receivers

A coordinatewise read aggregates, station by station, the values the
receivers heard. Any aggregate that returns a lone heard value as is
mismatches only at conflict stations. -/

/-- The values heard at a station across all receivers. -/
def heardValues [Fintype R] (s : S) : Finset V :=
  (Finset.univ.filter fun r => s ∈ x.heard r).image fun r => x.view r s

/-- An aggregate is unanimity-preserving when a lone value is returned as is. -/
def Unanimous (f : S → Finset V → V) : Prop := ∀ s v, f s {v} = v

/-- The coordinatewise read under an aggregate. -/
def aggregate [Fintype R] (f : S → Finset V → V) : S → V := fun s => f s (x.heardValues s)

/-- **Coordinatewise reads mismatch only at conflict stations.** -/
theorem mismatch_aggregate_subset_conflict [Fintype R] {f : S → Finset V → V}
    (hf : Unanimous f) : x.mismatch Finset.univ (x.aggregate f) ⊆ x.conflict Finset.univ := by
  intro s hs
  rw [mem_mismatch] at hs
  obtain ⟨r, -, hsr, hne⟩ := hs
  rw [mem_conflict]
  by_contra hcon
  apply hne
  have hval : x.heardValues s = {x.view r s} := by
    ext v
    simp only [heardValues, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨t, hst, rfl⟩
      by_contra hne'
      exact hcon ⟨t, Finset.mem_univ t, r, Finset.mem_univ r, hst, hsr, hne'⟩
    · rintro rfl
      exact ⟨r, hsr, rfl⟩
  show x.view r s = f s (x.heardValues s)
  rw [hval, hf]

/-- **A coordinatewise read is a global candidate whenever a world exists.** -/
theorem aggregate_candidate [Fintype R] {𝒜 : Family S} (hD : Downward 𝒜)
    {f : S → Finset V → V} (hf : Unanimous f) (hw : x.conflict Finset.univ ∈ 𝒜) :
    x.Candidate 𝒜 Finset.univ (x.aggregate f) :=
  (x.candidate_iff_mismatch_mem hD).mpr (hD _ hw _ (x.mismatch_aggregate_subset_conflict hf))

end Scenario

omit [DecidableEq S] [DecidableEq V] in
/-- The meet of the heard values is unanimity-preserving. -/
theorem unanimous_inf [SemilatticeInf V] [OrderTop V] :
    Scenario.Unanimous (S := S) fun _ (vs : Finset V) => vs.inf id :=
  fun _ _ => Finset.inf_singleton

omit [DecidableEq S] [DecidableEq V] in
/-- The join of the heard values is unanimity-preserving. -/
theorem unanimous_sup [SemilatticeSup V] [OrderBot V] :
    Scenario.Unanimous (S := S) fun _ (vs : Finset V) => vs.sup id :=
  fun _ _ => Finset.sup_singleton

end Certificates

/-! ## Exhibits

Each carrier is decided at its own size. -/

section Exhibits

/-- The `3/2/2` adversary complex: two singletons, the third station
never corrupt. -/
def adv322 : Family (Fin 3) := {∅, {0}, {1}}

/-- The `3/2/2` views: receiver `0` hears `true` at station `0`,
receiver `1` at station `1`. -/
def carrier322 : Scenario (Fin 3) (Fin 2) Bool :=
  ⟨fun _ => Finset.univ, fun r s => decide ((r = 0 ∧ s = 0) ∨ (r = 1 ∧ s = 1))⟩

/-- **The `3/2/2` carrier.** The zero candidate is admissible over each
receiver alone and over neither together; no candidate is; `Q2`
holds. -/
theorem carrier322_row :
    Downward adv322 ∧ Q2 adv322 ∧
      carrier322.mismatch {0} (fun _ => false) ∈ adv322 ∧
      carrier322.mismatch {1} (fun _ => false) ∈ adv322 ∧
      carrier322.mismatch Finset.univ (fun _ => false) ∉ adv322 ∧
      carrier322.conflict Finset.univ ∉ adv322 := by
  decide

/-- The partial-delivery `3/3/2` views over the budget `1`: receiver
`0` hears stations `0, 1`, receiver `1` hears `0, 2`, receiver `2`
hears `1, 2`. -/
def carrier332 : Scenario (Fin 3) (Fin 3) Bool :=
  ⟨fun r => if r = 0 then {0, 1} else if r = 1 then {0, 2} else {1, 2},
    fun r s => decide (r = 2 ∨ (r = 1 ∧ s = 0))⟩

/-- **The partial-delivery `3/3/2` carrier.** The budget `1` is
determined by its `2`-skeleton and satisfies `Q2`; every receiver pair
has an admissible conflict set; the total conflict set is the roster.
Partial delivery defeats pair-row descent on a determined complex. -/
theorem carrier332_row :
    Skeleton 2 (symmFamily 3 1) ∧ Q2 (symmFamily 3 1) ∧
      (∀ p q : Fin 3, carrier332.conflict {p, q} ∈ symmFamily 3 1) ∧
      carrier332.conflict Finset.univ ∉ symmFamily 3 1 := by
  decide

/-- The partial-delivery `2/3/2` views: receivers `0` and `1` hear
both stations, while receiver `2` hears only station `0`. -/
def carrier232 : Scenario (Fin 2) (Fin 3) Bool :=
  ⟨fun r => if r = 2 then {0} else Finset.univ,
    fun r s => decide (r = 2 ∨ (r = 1 ∧ s = 1))⟩

/-- **Hearing an obstruction does not witness its cuts.** Receivers
`0` and `1` each hear both stations, every pair conflict is admissible,
and the total conflict is not. -/
theorem carrier232_row :
    Downward ({∅, {0}, {1}} : Family (Fin 2)) ∧
      Skeleton 2 ({∅, {0}, {1}} : Family (Fin 2)) ∧
      carrier232.heard 0 = Finset.univ ∧ carrier232.heard 1 = Finset.univ ∧
      (∀ p q : Fin 3, carrier232.conflict {p, q} ∈ ({∅, {0}, {1}} : Family (Fin 2))) ∧
      carrier232.conflict Finset.univ ∉ ({∅, {0}, {1}} : Family (Fin 2)) := by
  decide

/-- The complete-delivery `4/3/2` adversary complex: the subsets of
`{0, 1, 2}` of at most two stations; station `3` is never corrupt. -/
def adv432 : Family (Fin 4) :=
  Finset.univ.powerset.filter fun B : Finset (Fin 4) => B.card ≤ 2 ∧ 3 ∉ B

/-- The `4/3/2` views: rows `0000`, `1100`, `1010`. -/
def carrier432 : Scenario (Fin 4) (Fin 3) Bool :=
  ⟨fun _ => Finset.univ,
    fun r s => decide ((r = 1 ∧ (s = 0 ∨ s = 1)) ∨ (r = 2 ∧ (s = 0 ∨ s = 2)))⟩

/-- **The complete-delivery `4/3/2` carrier.** The complex is downward
closed and not determined by its `2`-skeleton; every receiver pair has
an admissible conflict set; the total conflict set is inadmissible;
the candidate `1000` is admissible over every pair and over no
triple. -/
theorem carrier432_row :
    Downward adv432 ∧ ¬Skeleton 2 adv432 ∧ (∀ B ∈ adv432, (3 : Fin 4) ∉ B) ∧
      (∀ p q : Fin 3, carrier432.conflict {p, q} ∈ adv432) ∧
      carrier432.conflict Finset.univ ∉ adv432 ∧
      (∀ p q : Fin 3, carrier432.mismatch {p, q} (fun s => decide (s = 0)) ∈ adv432) ∧
      carrier432.mismatch Finset.univ (fun s => decide (s = 0)) ∉ adv432 := by
  decide

/-- Every covering condition holds on the `4/3/2` complex: station `3`
is never corrupt. No finite `Q q` implies `2`-skeleton determination. -/
theorem carrier432_q (q : ℕ) : Q q adv432 :=
  q_of_uncorruptible carrier432_row.2.2.1 q

/-- **Determination without `Q 3`.** The budget `1` on three stations
is determined by its `2`-skeleton and three singletons cover the
roster. -/
theorem skeleton_not_q3 : Skeleton 2 (symmFamily 3 1) ∧ ¬Q 3 (symmFamily 3 1) := by
  decide

/-- **Determination without `Q 2`.** Two singletons on two stations. -/
theorem skeleton_not_q2 : Skeleton 2 ({∅, {0}, {1}} : Family (Fin 2)) ∧
    ¬Q2 ({∅, {0}, {1}} : Family (Fin 2)) := by
  decide

/-- Two complete receivers over three stations, one admissible corrupt
station: rows `110` and `111`. -/
def rowwise : Scenario (Fin 3) (Fin 2) Bool :=
  ⟨fun _ => Finset.univ, fun r s => decide (r = 1 ∨ s ≠ 2)⟩

/-- **Rowwise meets differ although a world exists.** The conflict set
is the one admissible station, and the two receivers' meets across
their own rows disagree. -/
theorem rowwise_meet_differs :
    Downward ({∅, {2}} : Family (Fin 3)) ∧
      rowwise.conflict Finset.univ ∈ ({∅, {2}} : Family (Fin 3)) ∧
      (Finset.univ.inf fun s => rowwise.view 0 s) ≠ (Finset.univ.inf fun s => rowwise.view 1 s) := by
  decide

end Exhibits

end ReceiverDescent

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.ReceiverDescent.Crosses.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Crosses.mono

/-- info: 'MinervaOrder.ReceiverDescent.validCut_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.validCut_singleton

/-- info: 'MinervaOrder.ReceiverDescent.mem_of_crosses_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.mem_of_crosses_singleton

/-- info: 'MinervaOrder.ReceiverDescent.exists_supported_crossing_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.exists_supported_crossing_pair

/-- info: 'MinervaOrder.ReceiverDescent.listenerSupport_eq_of_cutCompact_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.listenerSupport_eq_of_cutCompact_two

/-- info: 'MinervaOrder.ReceiverDescent.listenerSupport_card_eq_two_of_cutCompact_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.listenerSupport_card_eq_two_of_cutCompact_three

/-- info: 'MinervaOrder.ReceiverDescent.cutCompact_two_of_pairSupportShape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.cutCompact_two_of_pairSupportShape

/-- info: 'MinervaOrder.ReceiverDescent.cutCompact_two_iff_pairSupportShape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.cutCompact_two_iff_pairSupportShape

/-- info: 'MinervaOrder.ReceiverDescent.partialRowDescent_two_iff_pairSupportShape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.partialRowDescent_two_iff_pairSupportShape

/-- info: 'MinervaOrder.ReceiverDescent.exists_crossing_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.exists_crossing_insert

/-- info: 'MinervaOrder.ReceiverDescent.exists_crossing_superset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.exists_crossing_superset

/-- info: 'MinervaOrder.ReceiverDescent.exists_crossing_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.exists_crossing_finset

/-- info: 'MinervaOrder.ReceiverDescent.exists_small_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.exists_small_conflict

/-- info: 'MinervaOrder.ReceiverDescent.rowDescent_of_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.rowDescent_of_skeleton

/-- info: 'MinervaOrder.ReceiverDescent.singletonGroup_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.singletonGroup_complete

/-- info: 'MinervaOrder.ReceiverDescent.singletonGroup_conflict_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.singletonGroup_conflict_subset

/-- info: 'MinervaOrder.ReceiverDescent.singletonGroup_conflict_ssubset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.singletonGroup_conflict_ssubset

/-- info: 'MinervaOrder.ReceiverDescent.singletonGroup_conflict_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.singletonGroup_conflict_univ

/-- info: 'MinervaOrder.ReceiverDescent.not_rowDescent_of_not_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.not_rowDescent_of_not_skeleton

/-- info: 'MinervaOrder.ReceiverDescent.rowDescent_iff_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.rowDescent_iff_skeleton

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.active_of_subset_conflict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.active_of_subset_conflict

/-- info: 'MinervaOrder.ReceiverDescent.partialRowDescent_of_cutCompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.partialRowDescent_of_cutCompact

/-- info: 'MinervaOrder.ReceiverDescent.cutScenario_heard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.cutScenario_heard

/-- info: 'MinervaOrder.ReceiverDescent.cutScenario_mem_conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.cutScenario_mem_conflict_iff

/-- info: 'MinervaOrder.ReceiverDescent.cutScenario_conflict_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.cutScenario_conflict_subset

/-- info: 'MinervaOrder.ReceiverDescent.cutCompact_of_partialRowDescent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.cutCompact_of_partialRowDescent

/-- info: 'MinervaOrder.ReceiverDescent.partialRowDescent_iff_cutCompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.partialRowDescent_iff_cutCompact

/-- info: 'MinervaOrder.ReceiverDescent.Downward.empty_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Downward.empty_mem

/-- info: 'MinervaOrder.ReceiverDescent.exists_minNonface_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.exists_minNonface_subset

/-- info: 'MinervaOrder.ReceiverDescent.skeleton_iff_minNonface_card_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.skeleton_iff_minNonface_card_le

/-- info: 'MinervaOrder.ReceiverDescent.Skeleton.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Skeleton.mono

/-- info: 'MinervaOrder.ReceiverDescent.skeleton_card' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.skeleton_card

/-- info: 'MinervaOrder.ReceiverDescent.mem_of_skeleton_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.mem_of_skeleton_two

/-- info: 'MinervaOrder.ReceiverDescent.skeleton_two_iff_majorityClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.skeleton_two_iff_majorityClosed

/-- info: 'MinervaOrder.ReceiverDescent.q_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.q_two_iff

/-- info: 'MinervaOrder.ReceiverDescent.Q.of_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Q.of_succ

/-- info: 'MinervaOrder.ReceiverDescent.q_of_uncorruptible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.q_of_uncorruptible

/-- info: 'MinervaOrder.ReceiverDescent.symmFamily_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.symmFamily_downward

/-- info: 'MinervaOrder.ReceiverDescent.minNonface_symmFamily_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.minNonface_symmFamily_iff

/-- info: 'MinervaOrder.ReceiverDescent.skeleton_symmFamily_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.skeleton_symmFamily_iff

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.mem_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.mem_mismatch

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.mem_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.mem_conflict

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.mismatch_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.mismatch_mono

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.conflict_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.conflict_mono

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.mismatch_eq_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.mismatch_eq_biUnion

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.mismatch_biUnion_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.mismatch_biUnion_subset

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.explainsCandidate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.explainsCandidate_iff

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.candidate_iff_mismatch_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.candidate_iff_mismatch_mem

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.conflict_subset_of_explains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.conflict_subset_of_explains

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.explained_iff_conflict_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.explained_iff_conflict_mem

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.Sol.restrict_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.Sol.restrict_val

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.Sol.restrict_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.Sol.restrict_refl

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.Sol.restrict_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.Sol.restrict_trans

/-- info: 'MinervaOrder.ReceiverDescent.unionDescent_of_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.unionDescent_of_skeleton

/-- info: 'MinervaOrder.ReceiverDescent.skeleton_of_unionDescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.skeleton_of_unionDescent

/-- info: 'MinervaOrder.ReceiverDescent.unionDescent_iff_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.unionDescent_iff_skeleton

/-- info: 'MinervaOrder.ReceiverDescent.candidateDescent_of_unionDescent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.candidateDescent_of_unionDescent

/-- info: 'MinervaOrder.ReceiverDescent.unionDescent_of_candidateDescent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.unionDescent_of_candidateDescent

/-- info: 'MinervaOrder.ReceiverDescent.candidateDescent_iff_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.candidateDescent_iff_skeleton

/-- info: 'MinervaOrder.ReceiverDescent.exists_crossing_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.exists_crossing_pair

/-- info: 'MinervaOrder.ReceiverDescent.exists_pair_conflict_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.exists_pair_conflict_pair

/-- info: 'MinervaOrder.ReceiverDescent.rowDescent_two_of_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.rowDescent_two_of_skeleton

/-- info: 'MinervaOrder.ReceiverDescent.threeGroup_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.threeGroup_complete

/-- info: 'MinervaOrder.ReceiverDescent.threeGroup_conflict_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.threeGroup_conflict_subset

/-- info: 'MinervaOrder.ReceiverDescent.threeGroup_conflict_ssubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.threeGroup_conflict_ssubset

/-- info: 'MinervaOrder.ReceiverDescent.threeGroup_conflict_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.threeGroup_conflict_univ

/-- info: 'MinervaOrder.ReceiverDescent.not_rowDescent_two_of_not_skeleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.not_rowDescent_two_of_not_skeleton

/-- info: 'MinervaOrder.ReceiverDescent.rowDescent_two_iff_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.rowDescent_two_iff_skeleton

/-- info: 'MinervaOrder.ReceiverDescent.rowDescent_two_symmFamily_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.rowDescent_two_symmFamily_iff

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.Atom.divergent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.Atom.divergent

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.divergent_iff_mem_conflict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.divergent_iff_mem_conflict

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.Divergent.mem_of_explains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.Divergent.mem_of_explains

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.Atom.mem_corrupt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.Atom.mem_corrupt

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.Certificate.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.Certificate.sound

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.exists_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.exists_certificate

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.mismatch_aggregate_subset_conflict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.mismatch_aggregate_subset_conflict

/-- info: 'MinervaOrder.ReceiverDescent.Scenario.aggregate_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.Scenario.aggregate_candidate

/-- info: 'MinervaOrder.ReceiverDescent.unanimous_inf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.unanimous_inf

/-- info: 'MinervaOrder.ReceiverDescent.unanimous_sup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.unanimous_sup

/-- info: 'MinervaOrder.ReceiverDescent.carrier322_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.carrier322_row

/-- info: 'MinervaOrder.ReceiverDescent.carrier332_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.carrier332_row

/-- info: 'MinervaOrder.ReceiverDescent.carrier232_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.carrier232_row

/-- info: 'MinervaOrder.ReceiverDescent.carrier432_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.carrier432_row

/-- info: 'MinervaOrder.ReceiverDescent.carrier432_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.carrier432_q

/-- info: 'MinervaOrder.ReceiverDescent.skeleton_not_q3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.skeleton_not_q3

/-- info: 'MinervaOrder.ReceiverDescent.skeleton_not_q2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.skeleton_not_q2

/-- info: 'MinervaOrder.ReceiverDescent.rowwise_meet_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDescent.rowwise_meet_differs

end MinervaOrder
