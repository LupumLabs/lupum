import MinervaOrder.FencePosetCriterion

/-!
# Poset recognition for gate-defined antimatroids

The question. `FencePosetCriterion` proves that the reachable family of
a monotone gate is closed under intersection exactly when each live
letter has a principal effective guard (`interClosed_iff_principal`).
That criterion quantifies over the reachable sets. On a finite alphabet,
can a polynomial procedure that queries only the gate decide it? The
 report states a test (ND13) and a proof sketch. This module
mechanizes the test and proves it exact.

What the module owns:

* saturation avoiding a set `K`: rounds that add every letter outside
  `K` that the gate enables, to a fixed point within `card α` rounds
  (`enabledFresh`, `saturate`, `sat`); the result is reachable, avoids
  `K`, and holds every reachable set that avoids `K`
  (`sat_reachable`, `sat_disjoint`, `subset_sat`); so reachability is
  decidable (`reachable_iff_sat`) and liveness is membership in the
  saturation of the full gate (`live_iff_mem_sat`);
* the needs-set of a letter, read off one saturation per letter:
  `needs d` holds the letters `e` with `d ∉ sat {e}`, exactly the
  letters that every reachable set with `d` holds (`mem_needs_iff`);
* the test `posetCheck`: every live letter has a reachable needs-set;
  it holds exactly when the reachable family is closed under
  intersection (`posetCheck_iff_interClosed`), exactly when every live
  letter has a principal effective guard (`posetCheck_iff_principal`);
  under the test, the needs-set of a live letter is its reachable least
  enabler with the letter added (`needs_eq_insert_principal`);
* the cost: gate queries of the ND13 schedule, counted by a run that
  returns the saturation (`saturateCounted_fst`, `saturateCounted_snd`):
  one saturation for the live carrier, one per letter for the needs
  relation, and one per letter for the feasibility tests, at most
  `(2n + 1) · n²` and at most `3 · n³` for `n = card α`
  (`checkCost_le`, `checkCost_le_cube`);
* the decided rows: the chain gate passes; the disjunctive gate
  `orGate` fails at `2`, whose needs-set `{2}` is not reachable; the
  three-element antimatroid `three` of `CanonicalWords`, as a gate,
  fails at `1` (`chainGate_row`, `orGate_row`, `threeGate_row`).

Non-claims. The cost counts gate queries only: one query per letter
outside `K` and outside the current set, per round. Set operations and
membership tests are not counted. The Lean value `posetCheck` is the
specification of the test and recomputes the saturations; the cost
bound counts the ND13 schedule, which computes each saturation once
and stores the needs relation. The cost bound uses the round bound
`card α` and is not claimed tight. No decision procedure for gates that
are not monotone is stated. The alphabet is finite and every letter is
counted, live or dead.

Citations. The test and its sketch are the report, ND13
(intake of 4 November 2026). On a finite set of live letters, the
equivalence of intersection closure with poset antimatroids is
attributed to Björner and Ziegler, Introduction to greedoids, in White
(ed.), Matroid Applications, CUP 1992, as cited in
`FencePosetCriterion`; this module adds no claim about that source.
-/

namespace Minerva.Order.PosetRecognition

open MinervaOrder MinervaOrder.FiberConnectivity MinervaOrder.LocalPersistence
  MinervaOrder.CanonicalWords MinervaOrder.FencePosetCriterion

section Saturation

variable {α : Type*} [DecidableEq α] [Fintype α]
variable (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]

/-- One round of saturation: the letters outside `K` and `S` that the
gate enables at `S`. -/
def enabledFresh (K S : Finset α) : Finset α :=
  Finset.univ.filter fun x => x ∉ K ∧ x ∉ S ∧ G.Enabled x S

/-- Saturation avoiding `K`, with fuel: stop at a fixed point, else add
the round and continue. -/
def saturate (K : Finset α) : ℕ → Finset α → Finset α
  | 0, S => S
  | f + 1, S => if enabledFresh G K S = ∅ then S else saturate K f (S ∪ enabledFresh G K S)

/-- The saturation avoiding `K`, from the empty set, with `card α`
rounds. -/
def sat (K : Finset α) : Finset α := saturate G K (Fintype.card α) ∅

omit [Fintype α] [∀ x s, Decidable (G.Enabled x s)] in
/-- A reachable set grows by letters it enables to a reachable set. -/
theorem reachable_union_enabled {S : Finset α} (hS : Reachable G.Enabled S) :
    ∀ N : Finset α, (∀ x ∈ N, G.Enabled x S) → Reachable G.Enabled (S ∪ N) := by
  intro N
  induction N using Finset.induction_on with
  | empty => intro; simpa using hS
  | insert x N _ ih =>
    intro hN
    have h := ih fun y hy => hN y (Finset.mem_insert_of_mem hy)
    rw [Finset.union_insert]
    by_cases hm : x ∈ S ∪ N
    · rwa [Finset.insert_eq_of_mem hm]
    · exact Reachable.insert h hm
        (G.mono x S _ Finset.subset_union_left (hN x (Finset.mem_insert_self x N)))

/-- Saturation keeps a reachable set that avoids `K` reachable and
avoiding `K`. -/
theorem saturate_reachable (K : Finset α) :
    ∀ f S, Reachable G.Enabled S → Disjoint S K →
      Reachable G.Enabled (saturate G K f S) ∧ Disjoint (saturate G K f S) K := by
  intro f
  induction f with
  | zero => exact fun S hS hd => ⟨hS, hd⟩
  | succ f ih =>
    intro S hS hd
    simp only [saturate]
    split_ifs
    · exact ⟨hS, hd⟩
    · refine ih _ (reachable_union_enabled G hS _ fun x hx => ?_) ?_
      · exact (Finset.mem_filter.mp hx).2.2.2
      · refine Finset.disjoint_union_left.mpr ⟨hd, Finset.disjoint_left.mpr fun x hx hxK => ?_⟩
        exact (Finset.mem_filter.mp hx).2.1 hxK

/-- With enough fuel, saturation ends at a fixed point: each round that
does not stop adds a letter. -/
theorem saturate_fixed (K : Finset α) :
    ∀ f S, Fintype.card α ≤ S.card + f → enabledFresh G K (saturate G K f S) = ∅ := by
  intro f
  induction f with
  | zero =>
    intro S hS
    have hu : S = Finset.univ :=
      Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by simpa using hS))
    subst hu
    simp [saturate, enabledFresh]
  | succ f ih =>
    intro S hS
    simp only [saturate]
    split_ifs with h
    · exact h
    · refine ih _ ?_
      have hdis : Disjoint S (enabledFresh G K S) :=
        Finset.disjoint_left.mpr fun x hxS hx => (Finset.mem_filter.mp hx).2.2.1 hxS
      have hpos : 0 < (enabledFresh G K S).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      rw [Finset.card_union_of_disjoint hdis]
      omega

/-- At a fixed point, every reachable set that avoids `K` lies inside. -/
theorem subset_of_fixed {K R : Finset α} (h : enabledFresh G K R = ∅) :
    ∀ T, Reachable G.Enabled T → Disjoint T K → T ⊆ R := by
  intro T hT
  induction hT with
  | empty => exact fun _ => Finset.empty_subset _
  | @insert s x _ _ hen ih =>
    intro hd
    have hs : s ⊆ R := ih (Finset.disjoint_of_subset_left (Finset.subset_insert x s) hd)
    refine Finset.insert_subset ?_ hs
    by_contra hxR
    have hxK : x ∉ K := Finset.disjoint_left.mp hd (Finset.mem_insert_self x s)
    have hx : x ∈ enabledFresh G K R :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxK, hxR, G.mono x s R hs hen⟩
    rw [h] at hx
    exact Finset.notMem_empty x hx

theorem sat_reachable (K : Finset α) : Reachable G.Enabled (sat G K) :=
  (saturate_reachable G K _ ∅ Reachable.empty (Finset.disjoint_empty_left K)).1

theorem sat_disjoint (K : Finset α) : Disjoint (sat G K) K :=
  (saturate_reachable G K _ ∅ Reachable.empty (Finset.disjoint_empty_left K)).2

/-- **The saturation is the greatest reachable set avoiding `K`.** -/
theorem subset_sat (K : Finset α) {T : Finset α} (hT : Reachable G.Enabled T)
    (hd : Disjoint T K) : T ⊆ sat G K :=
  subset_of_fixed G (saturate_fixed G K _ ∅ (by simp)) T hT hd

/-- **Reachability by target-restricted saturation.** A set is reachable
exactly when the saturation avoiding its complement returns it. -/
theorem reachable_iff_sat (X : Finset α) :
    Reachable G.Enabled X ↔ sat G (Finset.univ \ X) = X := by
  constructor
  · intro hX
    refine le_antisymm (fun y hy => ?_) (subset_sat G _ hX Finset.disjoint_sdiff)
    by_contra hyX
    exact Finset.disjoint_left.mp (sat_disjoint G _) hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyX⟩)
  · intro h
    rw [← h]
    exact sat_reachable G _

/-- Reachability of a monotone gate on a finite alphabet is decidable. -/
instance decidableReachable (X : Finset α) : Decidable (Reachable G.Enabled X) :=
  decidable_of_iff _ (reachable_iff_sat G X).symm

/-- A letter is live exactly when the saturation of the full gate holds
it. -/
theorem live_iff_mem_sat (x : α) : Live G.Enabled x ↔ x ∈ sat G ∅ := by
  constructor
  · rintro ⟨S, hS, hx, hG⟩
    exact subset_sat G ∅ (Reachable.insert hS hx hG) (Finset.disjoint_empty_right _)
      (Finset.mem_insert_self x S)
  · intro hx
    obtain ⟨R, hR, -, hxR, hG⟩ := exists_enabled_before (sat_reachable G ∅) hx
    exact ⟨R, hR, hxR, hG⟩

/-- A letter misses the saturation avoiding `e` exactly when every
reachable set with it holds `e`. -/
theorem notMem_sat_singleton_iff (d e : α) :
    d ∉ sat G {e} ↔ ∀ S, Reachable G.Enabled S → d ∈ S → e ∈ S := by
  constructor
  · intro h S hS hd
    by_contra he
    exact h (subset_sat G {e} hS (Finset.disjoint_singleton_right.mpr he) hd)
  · intro h hd
    exact Finset.disjoint_singleton_right.mp (sat_disjoint G {e}) (h _ (sat_reachable G {e}) hd)

end Saturation

/-! ## The needs-sets and the test (ND13) -/

section Test

variable {α : Type*} [DecidableEq α] [Fintype α]
variable (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]

/-- **The needs-set of `d`**: the letters `e` whose
saturation avoiding `e` misses `d`. -/
def needs (d : α) : Finset α := Finset.univ.filter fun e => d ∉ sat G {e}

/-- **The needs-set is the intersection of the reachable sets with
`d`.** -/
theorem mem_needs_iff (d e : α) :
    e ∈ needs G d ↔ ∀ X, Reachable G.Enabled X → d ∈ X → e ∈ X := by
  rw [needs, Finset.mem_filter, notMem_sat_singleton_iff]
  exact and_iff_right (Finset.mem_univ e)

theorem self_mem_needs (d : α) : d ∈ needs G d :=
  (mem_needs_iff G d d).mpr fun _ _ h => h

theorem needs_subset {d : α} {X : Finset α} (hX : Reachable G.Enabled X) (hd : d ∈ X) :
    needs G d ⊆ X :=
  fun e he => (mem_needs_iff G d e).mp he X hX hd

/-- **The test.** Every letter in the saturation of the full gate has a
needs-set that its target-restricted saturation returns. -/
def posetCheck : Bool :=
  decide (∀ d, d ∈ sat G ∅ → sat G (Finset.univ \ needs G d) = needs G d)

/-- The test reads: every live letter has a reachable needs-set. -/
theorem posetCheck_eq_true_iff :
    posetCheck G = true ↔ ∀ d, Live G.Enabled d → Reachable G.Enabled (needs G d) := by
  rw [posetCheck, decide_eq_true_iff]
  simp only [← live_iff_mem_sat, ← reachable_iff_sat]

/-- A union of reachable needs-sets is reachable. -/
theorem reachable_biUnion_needs (T : Finset α) (h : ∀ d ∈ T, Reachable G.Enabled (needs G d)) :
    Reachable G.Enabled (T.biUnion (needs G)) := by
  induction T using Finset.induction_on with
  | empty => simpa using Reachable.empty
  | insert a T _ ih =>
    rw [Finset.biUnion_insert]
    exact reachable_union (monotone_locallyPersistent G) _ _
      (h a (Finset.mem_insert_self a T)) (ih fun d hd => h d (Finset.mem_insert_of_mem hd))

/-- Under intersection closure, the needs-set of a live letter is its
reachable least enabler with the letter added. -/
theorem needs_eq_insert_principal (hi : InterClosed (family (monotone_locallyPersistent G)))
    {d : α} (hd : Live G.Enabled d) :
    ∃ P, Reachable G.Enabled P ∧ d ∉ P ∧ G.Enabled d P ∧
      (∀ S, Reachable G.Enabled S → d ∉ S → (G.Enabled d S ↔ P ⊆ S)) ∧
      needs G d = insert d P := by
  obtain ⟨P, hP, hdP, hGP, hpr⟩ := exists_reachable_principal_guard G hi hd
  refine ⟨P, hP, hdP, hGP, hpr, le_antisymm
    (needs_subset G (Reachable.insert hP hdP hGP) (Finset.mem_insert_self d P))
    (Finset.insert_subset (self_mem_needs G d) fun p hp => ?_)⟩
  refine (mem_needs_iff G d p).mpr fun S hS hdS => ?_
  obtain ⟨R, hR, hRS, hdR, hGR⟩ := exists_enabled_before hS hdS
  exact hRS ((hpr R hR hdR).mp hGR hp)

/-- **ND13, the test is exact.** The test passes exactly when the
reachable family is closed under intersection. -/
theorem posetCheck_iff_interClosed :
    posetCheck G = true ↔ InterClosed (family (monotone_locallyPersistent G)) := by
  rw [posetCheck_eq_true_iff]
  constructor
  · intro h A B hA hB
    have hlive : ∀ d ∈ A ∩ B, Live G.Enabled d := fun d hd => by
      obtain ⟨R, hR, -, hdR, hG⟩ := exists_enabled_before hA (Finset.mem_inter.mp hd).1
      exact ⟨R, hR, hdR, hG⟩
    have hEq : (A ∩ B).biUnion (needs G) = A ∩ B := by
      refine le_antisymm (Finset.biUnion_subset.mpr fun d hd => ?_)
        (fun d hd => Finset.mem_biUnion.mpr ⟨d, hd, self_mem_needs G d⟩)
      rw [Finset.mem_inter] at hd
      exact Finset.subset_inter (needs_subset G hA hd.1) (needs_subset G hB hd.2)
    show Reachable G.Enabled (A ∩ B)
    rw [← hEq]
    exact reachable_biUnion_needs G _ fun d hd => h d (hlive d hd)
  · intro hi d hd
    obtain ⟨P, hP, hdP, hGP, -, hEq⟩ := needs_eq_insert_principal G hi hd
    rw [hEq]
    exact Reachable.insert hP hdP hGP

/-- The test passes exactly when every live letter has a principal
effective guard. -/
theorem posetCheck_iff_principal :
    posetCheck G = true ↔ ∀ x, Live G.Enabled x → PrincipalEffectiveGuard G.Enabled x :=
  (posetCheck_iff_interClosed G).trans (interClosed_iff_principal G)

end Test

/-! ## The cost -/

section Cost

variable {α : Type*} [DecidableEq α] [Fintype α]
variable (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]

/-- **The measure.** Gate queries of `saturate`: one query per letter
outside `K` and outside the current set, per round. The counted run
`saturateCounted` returns `saturate` and this count
(`saturateCounted_fst`, `saturateCounted_snd`). -/
def saturateCost (K : Finset α) : ℕ → Finset α → ℕ
  | 0, _ => 0
  | f + 1, S => (Finset.univ.filter fun x => x ∉ K ∧ x ∉ S).card +
      if enabledFresh G K S = ∅ then 0 else saturateCost K f (S ∪ enabledFresh G K S)

/-- The counted run of `saturate`: each round queries the gate at every
letter outside `K` and outside the current set, and adds that number
to the count. -/
def saturateCounted (K : Finset α) : ℕ → Finset α → Finset α × ℕ
  | 0, S => (S, 0)
  | f + 1, S =>
    let q := (Finset.univ.filter fun x => x ∉ K ∧ x ∉ S).card
    if enabledFresh G K S = ∅ then (S, q)
    else
      let r := saturateCounted K f (S ∪ enabledFresh G K S)
      (r.1, q + r.2)

/-- The counted run returns the saturation. -/
theorem saturateCounted_fst (K : Finset α) :
    ∀ f S, (saturateCounted G K f S).1 = saturate G K f S := by
  intro f
  induction f with
  | zero => intro; rfl
  | succ f ih =>
    intro S
    simp only [saturateCounted, saturate]
    split_ifs
    · rfl
    · exact ih _

/-- The counted run counts `saturateCost` queries. -/
theorem saturateCounted_snd (K : Finset α) :
    ∀ f S, (saturateCounted G K f S).2 = saturateCost G K f S := by
  intro f
  induction f with
  | zero => intro; rfl
  | succ f ih =>
    intro S
    simp only [saturateCounted, saturateCost]
    split_ifs
    · simp
    · simp [ih]

/-- Gate queries of `sat`. -/
def satCost (K : Finset α) : ℕ := saturateCost G K (Fintype.card α) ∅

/-- Gate queries of the ND13 schedule: the live carrier, the needs
relation (one saturation per letter), and the feasibility test of each
needs-set. It charges the feasibility test for every letter, live or
dead, so it is an upper bound on the schedule. -/
def checkCost : ℕ :=
  satCost G ∅ + ∑ e, satCost G {e} + ∑ d, satCost G (Finset.univ \ needs G d)

theorem saturateCost_le (K : Finset α) :
    ∀ f S, saturateCost G K f S ≤ f * Fintype.card α := by
  intro f
  induction f with
  | zero => intro; simp [saturateCost]
  | succ f ih =>
    intro S
    have hc := Finset.card_le_univ (Finset.univ.filter fun x => x ∉ K ∧ x ∉ S)
    simp only [saturateCost, add_mul, one_mul]
    split_ifs
    · omega
    · have := ih (S ∪ enabledFresh G K S)
      omega

theorem satCost_le (K : Finset α) : satCost G K ≤ Fintype.card α * Fintype.card α :=
  saturateCost_le G K _ _

/-- **The cost bound.** At most `(2n + 1) · n²` gate queries. -/
theorem checkCost_le :
    checkCost G ≤ (2 * Fintype.card α + 1) * (Fintype.card α * Fintype.card α) := by
  set n := Fintype.card α
  have h1 : ∑ e : α, satCost G {e} ≤ n * (n * n) := by
    calc ∑ e : α, satCost G {e} ≤ ∑ _e : α, n * n := Finset.sum_le_sum fun e _ => satCost_le G _
      _ = n * (n * n) := by simp [n]
  have h2 : ∑ d : α, satCost G (Finset.univ \ needs G d) ≤ n * (n * n) := by
    calc ∑ d : α, satCost G (Finset.univ \ needs G d) ≤ ∑ _d : α, n * n :=
          Finset.sum_le_sum fun d _ => satCost_le G _
      _ = n * (n * n) := by simp [n]
  have h0 := satCost_le G (∅ : Finset α)
  unfold checkCost
  nlinarith

/-- At most `3 · n³` gate queries. -/
theorem checkCost_le_cube : checkCost G ≤ 3 * Fintype.card α ^ 3 := by
  have h := checkCost_le G
  set n := Fintype.card α
  have : n * n ≤ n * (n * n) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · exact Nat.le_mul_of_pos_left _ h0
  nlinarith

end Cost

/-! ## Decided rows -/

section Rows

instance chainGate_decidable : ∀ x s, Decidable (chainGate.Enabled x s) := fun x s =>
  inferInstanceAs (Decidable (∀ y : Fin 3, y.val + 1 = x.val → y ∈ s))

instance orGate_decidable : ∀ x s, Decidable (orGate.Enabled x s) := fun x s =>
  inferInstanceAs (Decidable (orGateEnabled x s))

/-- **The chain passes.** The needs-set of `2` is the whole chain. -/
theorem chainGate_row :
    posetCheck chainGate = true ∧ needs chainGate 2 = Finset.univ ∧
      InterClosed (family (monotone_locallyPersistent chainGate)) :=
  have h : posetCheck chainGate = true := by decide
  ⟨h, by decide, (posetCheck_iff_interClosed chainGate).mp h⟩

/-- **The disjunction fails at `2`.** The report `2` is live, its
needs-set is `{2}`, and `{2}` is not reachable. -/
theorem orGate_row :
    posetCheck orGate = false ∧ Live orGate.Enabled 2 ∧ needs orGate 2 = {2} ∧
      ¬Reachable orGate.Enabled {2} ∧
      ¬InterClosed (family (monotone_locallyPersistent orGate)) := by
  have h : posetCheck orGate = false := by decide
  refine ⟨h, (live_iff_mem_sat orGate 2).mpr (by decide), by decide, by decide, fun hi => ?_⟩
  rw [← posetCheck_iff_interClosed, h] at hi
  exact Bool.false_ne_true hi

/-- The three-element antimatroid `three` as a gate: `0` and `2` are
free, `1` needs `0` or `2`. -/
def threeGate : MonotoneGate (Fin 3) where
  Enabled x S := x = 1 → 0 ∈ S ∨ 2 ∈ S
  mono _ _ _ hst h hx := (h hx).imp (fun h => hst h) (fun h => hst h)

instance threeGate_decidable : ∀ x s, Decidable (threeGate.Enabled x s) := fun x s =>
  inferInstanceAs (Decidable (x = 1 → 0 ∈ s ∨ 2 ∈ s))

/-- **`three` fails at `1`.** The gate reaches exactly the feasible sets
of `three`; the needs-set of `1` is `{1}`, which is not reachable. -/
theorem threeGate_row :
    (∀ S, Reachable threeGate.Enabled S ↔ three.Feasible S) ∧ posetCheck threeGate = false ∧
      needs threeGate 1 = {1} ∧ ¬Reachable threeGate.Enabled {1} ∧
      ¬InterClosed (family (monotone_locallyPersistent threeGate)) := by
  have h : posetCheck threeGate = false := by decide
  refine ⟨by decide, h, by decide, by decide, fun hi => ?_⟩
  rw [← posetCheck_iff_interClosed, h] at hi
  exact Bool.false_ne_true hi

end Rows

end Minerva.Order.PosetRecognition

/-! ## Axiom guards -/

/-- info: 'Minerva.Order.PosetRecognition.enabledFresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.enabledFresh

/-- info: 'Minerva.Order.PosetRecognition.saturate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.saturate

/-- info: 'Minerva.Order.PosetRecognition.sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.sat

/-- info: 'Minerva.Order.PosetRecognition.reachable_union_enabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.reachable_union_enabled

/-- info: 'Minerva.Order.PosetRecognition.saturate_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.saturate_reachable

/-- info: 'Minerva.Order.PosetRecognition.saturate_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.saturate_fixed

/-- info: 'Minerva.Order.PosetRecognition.subset_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.subset_of_fixed

/-- info: 'Minerva.Order.PosetRecognition.sat_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.sat_reachable

/-- info: 'Minerva.Order.PosetRecognition.sat_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.sat_disjoint

/-- info: 'Minerva.Order.PosetRecognition.subset_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.subset_sat

/-- info: 'Minerva.Order.PosetRecognition.reachable_iff_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.reachable_iff_sat

/-- info: 'Minerva.Order.PosetRecognition.decidableReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.decidableReachable

/-- info: 'Minerva.Order.PosetRecognition.live_iff_mem_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.live_iff_mem_sat

/-- info: 'Minerva.Order.PosetRecognition.notMem_sat_singleton_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.notMem_sat_singleton_iff

/-- info: 'Minerva.Order.PosetRecognition.needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.needs

/-- info: 'Minerva.Order.PosetRecognition.mem_needs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.mem_needs_iff

/-- info: 'Minerva.Order.PosetRecognition.self_mem_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.self_mem_needs

/-- info: 'Minerva.Order.PosetRecognition.needs_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.needs_subset

/-- info: 'Minerva.Order.PosetRecognition.posetCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.posetCheck

/-- info: 'Minerva.Order.PosetRecognition.posetCheck_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.posetCheck_eq_true_iff

/-- info: 'Minerva.Order.PosetRecognition.reachable_biUnion_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.reachable_biUnion_needs

/-- info: 'Minerva.Order.PosetRecognition.needs_eq_insert_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.needs_eq_insert_principal

/-- info: 'Minerva.Order.PosetRecognition.posetCheck_iff_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.posetCheck_iff_interClosed

/-- info: 'Minerva.Order.PosetRecognition.posetCheck_iff_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.posetCheck_iff_principal

/-- info: 'Minerva.Order.PosetRecognition.saturateCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.saturateCost

/-- info: 'Minerva.Order.PosetRecognition.saturateCounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.saturateCounted

/-- info: 'Minerva.Order.PosetRecognition.saturateCounted_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.saturateCounted_fst

/-- info: 'Minerva.Order.PosetRecognition.saturateCounted_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.saturateCounted_snd

/-- info: 'Minerva.Order.PosetRecognition.satCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.satCost

/-- info: 'Minerva.Order.PosetRecognition.checkCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.checkCost

/-- info: 'Minerva.Order.PosetRecognition.saturateCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.saturateCost_le

/-- info: 'Minerva.Order.PosetRecognition.satCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.satCost_le

/-- info: 'Minerva.Order.PosetRecognition.checkCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.checkCost_le

/-- info: 'Minerva.Order.PosetRecognition.checkCost_le_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.checkCost_le_cube

/-- info: 'Minerva.Order.PosetRecognition.chainGate_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.chainGate_decidable

/-- info: 'Minerva.Order.PosetRecognition.orGate_decidable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.orGate_decidable

/-- info: 'Minerva.Order.PosetRecognition.chainGate_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.chainGate_row

/-- info: 'Minerva.Order.PosetRecognition.orGate_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.orGate_row

/-- info: 'Minerva.Order.PosetRecognition.threeGate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.threeGate

/-- info: 'Minerva.Order.PosetRecognition.threeGate_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.threeGate_decidable

/-- info: 'Minerva.Order.PosetRecognition.threeGate_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognition.threeGate_row
