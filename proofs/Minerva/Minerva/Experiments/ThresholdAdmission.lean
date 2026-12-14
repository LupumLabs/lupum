import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Local admission probes and accepted context-only covers on an absent
payload. The exact quotient and complete handoff criterion use feasible
thresholds. The checked step is total for every threshold. -/

namespace Minerva.Experiments.ThresholdAdmission

universe u v
variable {Peer : Type u} {Dot : Type v} [DecidableEq Dot]

structure Readout (Dot : Type v) where
  watched : Finset Dot
  threshold : Nat
  deriving DecidableEq

structure Scope (Peer : Type u) (Dot : Type v) where
  peer : Peer
  epoch : Nat
  readout : Readout Dot
  deriving DecidableEq

inductive Request (Peer : Type u) (Dot : Type v) where
  | cover (scope : Scope Peer Dot) (context : Finset Dot)
  | probe (scope : Scope Peer Dot)

inductive Status where
  | covered | admitted | deferred | rejectedScope
  deriving DecidableEq, Repr

inductive Summary (scope : Scope Peer Dot) where
  | below (seen : Finset Dot)
  | reached
  deriving DecidableEq

def Summary.Valid {g : Scope Peer Dot} : Summary g → Prop
  | .below a => a ⊆ g.readout.watched ∧ a.card < g.readout.threshold
  | .reached => g.readout.threshold ≤ g.readout.watched.card

instance {g : Scope Peer Dot} (q : Summary g) : Decidable q.Valid := by
  cases q <;> unfold Summary.Valid <;> infer_instance

abbrev CheckedSummary (g : Scope Peer Dot) := {q : Summary g // q.Valid}

def encode (g : Scope Peer Dot) (s : Finset Dot) : Summary g :=
  let a := s ∩ g.readout.watched
  if g.readout.threshold ≤ a.card then .reached else .below a

theorem encode_eq_iff (g : Scope Peer Dot) (s t : Finset Dot) :
    encode g s = encode g t ↔
      s ∩ g.readout.watched = t ∩ g.readout.watched ∨
      (g.readout.threshold ≤ (s ∩ g.readout.watched).card ∧
       g.readout.threshold ≤ (t ∩ g.readout.watched).card) := by
  unfold encode
  dsimp only
  split <;> split <;> simp_all
  all_goals
    intro eq
    have h := congrArg Finset.card eq
    omega

def Raw.summarizeCover (g : Scope Peer Dot) (q : Summary g) (c : Finset Dot) : Summary g :=
  match q with
  | .reached => .reached
  | .below a => encode g (a ∪ c)

theorem encode_cover (g : Scope Peer Dot) (s c : Finset Dot) :
    Raw.summarizeCover g (encode g s) c = encode g (s ∪ c) := by
  by_cases h : g.readout.threshold ≤ (s ∩ g.readout.watched).card
  · have next : g.readout.threshold ≤ ((s ∪ c) ∩ g.readout.watched).card :=
      h.trans <| Finset.card_le_card <| Finset.inter_subset_inter_right <| Finset.subset_union_left
    simp [encode, h, next, Raw.summarizeCover]
  · have same : (s ∩ g.readout.watched ∪ c) ∩ g.readout.watched =
        (s ∪ c) ∩ g.readout.watched := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right]
      simp
    simp only [encode, h, if_false, Raw.summarizeCover, same]

variable [DecidableEq Peer]

/-- All encoded states are reachable by a single matching cover from the empty history. -/
def reachableCodes (g : Scope Peer Dot) : Finset (Summary g) :=
  g.readout.watched.powerset.image (encode g)

theorem mem_reachableCodes (g : Scope Peer Dot) (s : Finset Dot) :
    encode g s ∈ reachableCodes g := by
  apply Finset.mem_image.mpr
  refine ⟨s ∩ g.readout.watched, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
  apply (encode_eq_iff g _ _).mpr
  exact Or.inl (Finset.inter_eq_left.mpr Finset.inter_subset_right)

private theorem card_below (A : Finset Dot) (k : Nat) :
    (A.powerset.filter (fun s => s.card < k)).card =
      ∑ i ∈ Finset.range k, A.card.choose i := by
  have partition : A.powerset.filter (fun s => s.card < k) =
      (Finset.range k).biUnion (fun i => A.powersetCard i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨sub, below⟩
      exact ⟨t.card, below, sub, rfl⟩
    · rintro ⟨i, below, sub, eq⟩
      exact ⟨sub, eq.symm ▸ below⟩
  rw [partition, Finset.card_biUnion]
  · simp
  · intro i _ j _ diff
    apply Finset.disjoint_left.mpr
    intro t hi hj
    exact diff ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

theorem reachableCodes_card (g : Scope Peer Dot)
    (feasible : g.readout.threshold ≤ g.readout.watched.card) :
    (reachableCodes g).card =
      (∑ i ∈ Finset.range g.readout.threshold, g.readout.watched.card.choose i) + 1 := by
  let small := g.readout.watched.powerset.filter (fun s => s.card < g.readout.threshold)
  have form : reachableCodes g = insert .reached (small.image (Summary.below (scope := g))) := by
    ext q
    cases q with
    | reached =>
        simp only [Finset.mem_insert, true_or, iff_true]
        apply Finset.mem_image.mpr
        exact ⟨g.readout.watched, Finset.mem_powerset.mpr (fun _ h => h),
          by simp [encode, feasible]⟩
    | below a =>
        simp only [reachableCodes, Finset.mem_image, Finset.mem_powerset, Finset.mem_insert,
          reduceCtorEq, false_or, Summary.below.injEq, exists_eq_right, small, Finset.mem_filter]
        constructor
        · rintro ⟨s, hs, eq⟩
          simp only [encode, Finset.inter_eq_left.mpr hs] at eq
          split at eq
          · contradiction
          · cases eq
            exact ⟨hs, by omega⟩
        · rintro ⟨ha, below⟩
          exact ⟨a, ha, by simp [encode, Finset.inter_eq_left.mpr ha, Nat.not_le.mpr below]⟩
  have fresh : Summary.reached (scope := g) ∉ small.image Summary.below := by simp
  rw [form, Finset.card_insert_of_notMem fresh, Finset.card_image_of_injective]
  · exact congrArg (· + 1) (card_below _ _)
  · exact fun _ _ eq => Summary.below.inj eq

def fullStep (g : Scope Peer Dot) (s : Finset Dot) : Request Peer Dot → Status × Finset Dot
  | .cover supplied c => if supplied = g then (.covered, s ∪ c) else (.rejectedScope, s)
  | .probe supplied =>
      if supplied = g then
        (if g.readout.threshold ≤ (s ∩ g.readout.watched).card then .admitted else .deferred, s)
      else (.rejectedScope, s)

theorem reachable_from_empty (g : Scope Peer Dot) (s : Finset Dot) :
    fullStep g ∅ (.cover g s) = (.covered, s) := by simp [fullStep]

/-- Raw code transition used in the quotient. Protocol calls use `CheckedSummary.step`. -/
def Raw.compactStep (g : Scope Peer Dot) (q : Summary g) : Request Peer Dot → Status × Summary g
  | .cover supplied c =>
      if supplied = g then (.covered, Raw.summarizeCover g q c) else (.rejectedScope, q)
  | .probe supplied =>
      if supplied = g then
        (match q with | .reached => .admitted | .below _ => .deferred, q)
      else (.rejectedScope, q)

theorem compactStep_exact (g : Scope Peer Dot) (s : Finset Dot) (i : Request Peer Dot) :
    Raw.compactStep g (encode g s) i = (fullStep g s i).map id (encode g) := by
  cases i with
  | cover supplied c =>
      by_cases same : supplied = g <;> simp [fullStep, Raw.compactStep, same, encode_cover]
  | probe supplied =>
      by_cases same : supplied = g
      · by_cases passed : g.readout.threshold ≤ (s ∩ g.readout.watched).card <;>
          simp [fullStep, Raw.compactStep, encode, same, passed]
      · simp [fullStep, Raw.compactStep, same]

def trace {State Input : Type*} (step : State → Input → Status × State)
    (s : State) : List Input → List Status
  | [] => []
  | i :: rest =>
      let (o, t) := step s i
      o :: trace step t rest

def Equivalent (g : Scope Peer Dot) (s t : Finset Dot) : Prop :=
  ∀ word, trace (fullStep g) s word = trace (fullStep g) t word

theorem compactTrace_exact (g : Scope Peer Dot) (s : Finset Dot) (word : List (Request Peer Dot)) :
    trace (Raw.compactStep g) (encode g s) word = trace (fullStep g) s word := by
  induction word generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp only [trace, compactStep_exact, Prod.map_fst, Prod.map_snd, id_eq, ih]

theorem equivalent_of_encode_eq {g : Scope Peer Dot} {s t : Finset Dot}
    (same : encode g s = encode g t) : Equivalent g s t := by
  intro word
  rw [← compactTrace_exact, ← compactTrace_exact g t, same]

private theorem same_decision {g : Scope Peer Dot} {s t : Finset Dot}
    (heq : Equivalent g s t) (c : Finset Dot) :
    (g.readout.threshold ≤ ((s ∪ c) ∩ g.readout.watched).card) ↔
      g.readout.threshold ≤ ((t ∪ c) ∩ g.readout.watched).card := by
  have h := heq [.cover g c, .probe g]
  by_cases hs : g.readout.threshold ≤ ((s ∪ c) ∩ g.readout.watched).card <;>
    by_cases ht : g.readout.threshold ≤ ((t ∪ c) ∩ g.readout.watched).card <;>
    simp_all [trace, fullStep]
  omega

private theorem cover_separates {A x y : Finset Dot} {d : Dot} {k : Nat}
    (xA : x ⊆ A) (yA : y ⊆ A) (dx : d ∈ x) (dy : d ∉ y)
    (hy : y.card < k) (hk : k ≤ A.card) :
    ∃ c ⊆ A, k ≤ (x ∪ c).card ∧ (y ∪ c).card < k := by
  have dA := xA dx
  have yErase : y ⊆ A.erase d := by
    intro e he
    exact Finset.mem_erase.mpr ⟨fun eq => dy (eq ▸ he), yA he⟩
  obtain ⟨c, yc, cErase, hc⟩ := Finset.exists_subsuperset_card_eq (n := k - 1) yErase
    (by omega) (by rw [Finset.card_erase_of_mem dA]; omega)
  have dc : d ∉ c := fun h => Finset.notMem_erase _ _ (cErase h)
  have growth : (insert d c).card ≤ (x ∪ c).card :=
    Finset.card_le_card <| Finset.insert_subset (Finset.mem_union_left _ dx) Finset.subset_union_right
  rw [Finset.card_insert_of_notMem dc, hc] at growth
  refine ⟨c, cErase.trans (Finset.erase_subset _ _), by omega, ?_⟩
  rw [Finset.union_eq_right.mpr yc, hc]
  omega

private theorem below_subset {g : Scope Peer Dot} {s t : Finset Dot}
    (feasible : g.readout.threshold ≤ g.readout.watched.card)
    (same : Equivalent g s t) (below : (t ∩ g.readout.watched).card < g.readout.threshold) :
    s ∩ g.readout.watched ⊆ t ∩ g.readout.watched := by
  intro d ds
  by_contra dt
  obtain ⟨c, cA, positive, negative⟩ := cover_separates
    Finset.inter_subset_right Finset.inter_subset_right ds dt below feasible
  have test := same_decision same c
  rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
    Finset.inter_eq_left.mpr cA] at test
  exact (Nat.not_le_of_gt negative) (test.mp positive)

/-- Equality of the compact states is exactly equality of every future status word. -/
theorem equivalent_iff_encode_eq {g : Scope Peer Dot} {s t : Finset Dot}
    (feasible : g.readout.threshold ≤ g.readout.watched.card) :
    Equivalent g s t ↔ encode g s = encode g t := by
  refine ⟨fun same => ?_, equivalent_of_encode_eq⟩
  apply (encode_eq_iff g s t).mpr
  have current := same_decision same ∅
  simp only [Finset.union_empty] at current
  by_cases sat : g.readout.threshold ≤ (s ∩ g.readout.watched).card
  · exact Or.inr ⟨sat, current.mp sat⟩
  · have belowS := Nat.lt_of_not_ge sat
    have belowT := Nat.lt_of_not_ge (fun h => sat (current.mpr h))
    exact Or.inl (Finset.Subset.antisymm (below_subset feasible same belowT)
      (below_subset feasible (fun w => (same w).symm) belowS))

private def representative (g : Scope Peer Dot) : Summary g → Finset Dot
  | .reached => g.readout.watched
  | .below a => a

private theorem representative_valid (g : Scope Peer Dot) {q : Summary g} (hq : q ∈ reachableCodes g) :
    representative g q ⊆ g.readout.watched ∧ encode g (representative g q) = q := by
  obtain ⟨s, member, rfl⟩ := Finset.mem_image.mp hq
  have sub := Finset.mem_powerset.mp member
  by_cases reached : g.readout.threshold ≤ s.card
  · have feasible := reached.trans (Finset.card_le_card sub)
    simp [encode, Finset.inter_eq_left.mpr sub, reached, feasible, representative]
  · simp [encode, Finset.inter_eq_left.mpr sub, reached, representative, sub]

/-- Every status-faithful representation takes at least this many reachable values. -/
theorem minimum_states {Code : Type*} [DecidableEq Code] (g : Scope Peer Dot)
    (feasible : g.readout.threshold ≤ g.readout.watched.card) (other : Finset Dot → Code)
    (faithful : ∀ s ⊆ g.readout.watched, ∀ t ⊆ g.readout.watched,
      other s = other t → Equivalent g s t) :
    (∑ i ∈ Finset.range g.readout.threshold, g.readout.watched.card.choose i) + 1 ≤
      (g.readout.watched.powerset.image other).card := by
  rw [← reachableCodes_card g feasible]
  apply Finset.card_le_card_of_injOn (fun q => other (representative g q))
  · intro q hq
    exact Finset.mem_image.mpr ⟨_, Finset.mem_powerset.mpr (representative_valid g hq).1, rfl⟩
  · intro q hq r hr eq
    obtain ⟨subQ, exactQ⟩ := representative_valid g hq
    obtain ⟨subR, exactR⟩ := representative_valid g hr
    have same := (equivalent_iff_encode_eq feasible).mp (faithful _ subQ _ subR eq)
    exact exactQ.symm.trans (same.trans exactR)

/-! A common cover takes effect before any probe in the successor scope. -/

def Transport (old next : Scope Peer Dot) (cover : Finset Dot) : Prop :=
  ∀ s t, encode old s = encode old t →
    Equivalent next (s ∪ cover) (t ∪ cover)

def coveredCount (B c : Finset Dot) : Nat := (c ∩ B).card

/-- Lower bound on the successor count for histories that reach the old threshold.
It is attained when `k ≤ A.card`. -/
def guaranteedCount (A B c : Finset Dot) (k : Nat) : Nat :=
  coveredCount B c + (k - (A \ (B \ c)).card)

def HandoffCheck (old next : Scope Peer Dot) (c : Finset Dot) : Prop :=
  (next.readout.threshold ≤ coveredCount next.readout.watched c ∨
    next.readout.watched \ c ⊆ old.readout.watched) ∧
  next.readout.threshold ≤
    guaranteedCount old.readout.watched next.readout.watched c old.readout.threshold

instance (old next : Scope Peer Dot) (c : Finset Dot) : Decidable (HandoffCheck old next c) := by
  unfold HandoffCheck
  infer_instance

private theorem postCover (s B c : Finset Dot) :
    (s ∪ c) ∩ B = (c ∩ B) ∪ (s ∩ (B \ c)) := by
  ext d
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  grind

private theorem postCover_card (s B c : Finset Dot) :
    ((s ∪ c) ∩ B).card = coveredCount B c + (s ∩ (B \ c)).card := by
  rw [postCover, Finset.card_union_of_disjoint]
  · rfl
  · apply Finset.disjoint_left.mpr
    intro d hc hs
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hs).2).2 (Finset.mem_inter.mp hc).1

private theorem guaranteed_le {A B c s : Finset Dot} {k : Nat}
    (sat : k ≤ (s ∩ A).card) :
    guaranteedCount A B c k ≤ ((s ∪ c) ∩ B).card := by
  let U := B \ c
  have part := Finset.card_sdiff_add_card_inter (s ∩ A) U
  have outside : ((s ∩ A) \ U).card ≤ (A \ U).card :=
    Finset.card_le_card <| by
      intro d hd
      obtain ⟨sa, nu⟩ := Finset.mem_sdiff.mp hd
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp sa).2, nu⟩
  have inside : ((s ∩ A) ∩ U).card ≤ (s ∩ U).card :=
    Finset.card_le_card <| Finset.inter_subset_inter_right Finset.inter_subset_left
  rw [postCover_card]
  change coveredCount B c + (k - (A \ U).card) ≤ coveredCount B c + (s ∩ U).card
  omega

private theorem guaranteed_attained (A B c : Finset Dot) (k : Nat) (hk : k ≤ A.card) :
    ∃ s, k ≤ (s ∩ A).card ∧ ((s ∪ c) ∩ B).card = guaranteedCount A B c k := by
  let U := B \ c
  let outside := A \ U
  have part : outside.card + (A ∩ U).card = A.card := Finset.card_sdiff_add_card_inter A U
  obtain ⟨t, ht, size⟩ := Finset.exists_subset_card_eq (s := A ∩ U) (n := k - outside.card)
    (by omega)
  have oldSub : outside ∪ t ⊆ A := Finset.union_subset Finset.sdiff_subset
    (ht.trans Finset.inter_subset_left)
  have free : Disjoint outside t := by
    apply Finset.disjoint_left.mpr
    intro d he ht'
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp (ht ht')).2
  have remaining : (outside ∪ t) ∩ U = t := by
    ext d
    constructor
    · intro h
      obtain ⟨both, du⟩ := Finset.mem_inter.mp h
      rcases Finset.mem_union.mp both with ho | h'
      · exact False.elim ((Finset.mem_sdiff.mp ho).2 du)
      · exact h'
    · intro h
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h, (Finset.mem_inter.mp (ht h)).2⟩
  refine ⟨outside ∪ t, ?_, ?_⟩
  · rw [Finset.inter_eq_left.mpr oldSub, Finset.card_union_of_disjoint free, size]
    omega
  · rw [postCover_card]
    change coveredCount B c + ((outside ∪ t) ∩ U).card = coveredCount B c + (k - outside.card)
    rw [remaining, size]

omit [DecidableEq Peer] in
private theorem all_reached (g : Scope Peer Dot) (s : Finset Dot) :
    encode g s = .reached ↔ g.readout.threshold ≤ (s ∩ g.readout.watched).card := by
  unfold encode
  dsimp only
  split <;> simp_all

private theorem transfer_of_check {old next : Scope Peer Dot} {c : Finset Dot}
    (check : HandoffCheck old next c) : Transport old next c := by
  intro s t same
  apply equivalent_of_encode_eq
  apply (encode_eq_iff next _ _).mpr
  rcases check with ⟨high | available, enough⟩
  · right
    rw [postCover_card, postCover_card]
    omega
  · rcases (encode_eq_iff old s t).mp same with exactOld | ⟨hs, ht⟩
    · left
      rw [postCover, postCover]
      congr 1
      ext d
      simp only [Finset.mem_inter]
      constructor <;> rintro ⟨h, rem⟩
      · have seen : d ∈ t ∩ old.readout.watched :=
          exactOld ▸ (Finset.mem_inter.mpr ⟨h, available rem⟩)
        exact ⟨(Finset.mem_inter.mp seen).1, rem⟩
      · have seen : d ∈ s ∩ old.readout.watched :=
          exactOld.symm ▸ (Finset.mem_inter.mpr ⟨h, available rem⟩)
        exact ⟨(Finset.mem_inter.mp seen).1, rem⟩
    · exact Or.inr ⟨enough.trans (guaranteed_le hs), enough.trans (guaranteed_le ht)⟩

/-- Necessary and sufficient for transporting all histories represented by a scoped summary. -/
theorem transport_iff_check {old next : Scope Peer Dot} {c : Finset Dot}
    (oldFeasible : old.readout.threshold ≤ old.readout.watched.card)
    (newFeasible : next.readout.threshold ≤ next.readout.watched.card) :
    Transport old next c ↔ HandoffCheck old next c := by
  refine ⟨fun transport => ?_, transfer_of_check⟩
  have agree (s t : Finset Dot) (same : encode old s = encode old t) :
      encode next (s ∪ c) = encode next (t ∪ c) :=
    (equivalent_iff_encode_eq newFeasible).mp (transport s t same)
  constructor
  · by_cases high : next.readout.threshold ≤ coveredCount next.readout.watched c
    · exact Or.inl high
    · right
      intro d rem
      by_contra omitted
      have same : encode old ∅ = encode old {d} := by
        apply (encode_eq_iff old _ _).mpr
        left
        ext e
        simp
        grind
      have eq := (encode_eq_iff next _ _).mp (agree ∅ {d} same)
      simp only [Finset.empty_union] at eq
      rcases eq with eq | ⟨reached, _⟩
      · have inRight : d ∈ ({d} ∪ c) ∩ next.readout.watched :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self _),
            (Finset.mem_sdiff.mp rem).1⟩
        exact (Finset.mem_sdiff.mp rem).2 (Finset.mem_inter.mp (eq.symm ▸ inRight)).1
      · exact high reached
  · let all := old.readout.watched ∪ next.readout.watched
    have fullOld : old.readout.threshold ≤ (all ∩ old.readout.watched).card := by
      rwa [Finset.inter_eq_right.mpr Finset.subset_union_left]
    have fullNew : next.readout.threshold ≤ ((all ∪ c) ∩ next.readout.watched).card := by
      rwa [Finset.inter_eq_right.mpr ((Finset.subset_union_right (s₂ := next.readout.watched)
        (s₁ := old.readout.watched)).trans Finset.subset_union_left)]
    obtain ⟨s, sat, hit⟩ := guaranteed_attained old.readout.watched next.readout.watched c
      old.readout.threshold oldFeasible
    have eq := agree s all ((encode_eq_iff old _ _).mpr (Or.inr ⟨sat, fullOld⟩))
    have ready := (all_reached next _).mp (eq.trans ((all_reached next _).mpr fullNew))
    rwa [hit] at ready

/-- Raw code transport used in the existence theorem. Protocol calls use `CheckedSummary.handoff`. -/
def Raw.reindex (old next : Scope Peer Dot) (c : Finset Dot)
    (_ : HandoffCheck old next c) : Summary old → Summary next
  | .below a => encode next (a ∪ c)
  | .reached => .reached

omit [DecidableEq Peer] in
theorem reindex_exact {old next : Scope Peer Dot} {c : Finset Dot}
    (check : HandoffCheck old next c) (s : Finset Dot) :
    Raw.reindex old next c check (encode old s) = encode next (s ∪ c) := by
  by_cases reached : old.readout.threshold ≤ (s ∩ old.readout.watched).card
  · have ready := check.2.trans (guaranteed_le (B := next.readout.watched) (c := c) reached)
    rw [(all_reached old s).mpr reached, (all_reached next _).mpr ready]
    rfl
  · have small : encode old s = .below (s ∩ old.readout.watched) := by simp [encode, reached]
    rw [small]
    change encode next (s ∩ old.readout.watched ∪ c) = encode next (s ∪ c)
    apply (encode_eq_iff next _ _).mpr
    rcases check.1 with high | available
    · right
      rw [postCover_card, postCover_card]
      omega
    · left
      rw [postCover, postCover]
      congr 1
      ext d
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, available h.2⟩, h.2⟩⟩

/-- Failure of the check excludes every deterministic reindexer with this input. -/
theorem updater_exists_iff_check {old next : Scope Peer Dot} {c : Finset Dot}
    (oldFeasible : old.readout.threshold ≤ old.readout.watched.card)
    (newFeasible : next.readout.threshold ≤ next.readout.watched.card) :
    (∃ update : Summary old → Summary next, ∀ s, update (encode old s) = encode next (s ∪ c))
      ↔ HandoffCheck old next c := by
  constructor
  · rintro ⟨update, exactUpdate⟩
    apply (transport_iff_check oldFeasible newFeasible).mp
    intro s t same
    exact equivalent_of_encode_eq ((exactUpdate s).symm.trans ((congrArg update same).trans
      (exactUpdate t)))
  · intro check
    exact ⟨Raw.reindex old next c check, reindex_exact check⟩

theorem transport_comp {a b d : Scope Peer Dot} {c e : Finset Dot}
    (middleFeasible : b.readout.threshold ≤ b.readout.watched.card)
    (first : Transport a b c) (second : Transport b d e) :
    Transport a d (c ∪ e) := by
  intro s t same
  have mid := (equivalent_iff_encode_eq middleFeasible).mp (first s t same)
  simpa only [Finset.union_assoc] using second _ _ mid

theorem same_watched_iff {old next : Scope Peer Dot} {c : Finset Dot}
    (same : old.readout.watched = next.readout.watched)
    (oldFeasible : old.readout.threshold ≤ old.readout.watched.card)
    (newFeasible : next.readout.threshold ≤ next.readout.watched.card) :
    Transport old next c ↔
      next.readout.threshold ≤ max old.readout.threshold (coveredCount next.readout.watched c) := by
  rw [transport_iff_check oldFeasible newFeasible]
  have domain (B : Finset Dot) : B \ (B \ c) = c ∩ B := by
    ext d
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    grind
  simp only [HandoffCheck, guaranteedCount, same, Finset.sdiff_subset, or_true, true_and,
    domain, coveredCount]
  omega

namespace CheckedSummary

omit [DecidableEq Peer] in
private theorem encode_valid (g : Scope Peer Dot) (s : Finset Dot) : (encode g s).Valid := by
  by_cases reached : g.readout.threshold ≤ (s ∩ g.readout.watched).card
  · have feasible := reached.trans (Finset.card_le_card (Finset.inter_subset_right (s₁ := s)))
    simpa only [encode, reached, if_true, Summary.Valid] using feasible
  · simp only [encode, reached, if_false, Summary.Valid]
    exact ⟨Finset.inter_subset_right, Nat.lt_of_not_ge reached⟩

omit [DecidableEq Peer] in
private theorem encode_representative {g : Scope Peer Dot} (q : CheckedSummary g) :
    encode g (representative g q.val) = q.val := by
  obtain ⟨q, valid⟩ := q
  cases q with
  | below a =>
      obtain ⟨sub, lt⟩ := valid
      simp [representative, encode, Finset.inter_eq_left.mpr sub, Nat.not_le.mpr lt]
  | reached =>
      change g.readout.threshold ≤ g.readout.watched.card at valid
      simp [representative, encode, valid]

def ofHistory (g : Scope Peer Dot) (s : Finset Dot) : CheckedSummary g :=
  ⟨encode g s, encode_valid g s⟩

/-- The validator uses only subset and cardinality checks. -/
def ofRaw? (g : Scope Peer Dot) (q : Summary g) : Option (CheckedSummary g) :=
  if h : q.Valid then some ⟨q, h⟩ else none

theorem ofRaw_exact (g : Scope Peer Dot) (q : Summary g) :
    (ofRaw? g q).map Subtype.val = if q ∈ reachableCodes g then some q else none := by
  have iff : q.Valid ↔ q ∈ reachableCodes g := by
    constructor
    · intro h
      have eq : encode g (representative g q) = q :=
        encode_representative (⟨q, h⟩ : CheckedSummary g)
      rw [← eq]
      exact mem_reachableCodes g (representative g q)
    · intro member
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp member
      exact encode_valid g s
  by_cases valid : q.Valid
  · simp [ofRaw?, valid, iff.mp valid]
  · have missing : q ∉ reachableCodes g := fun member => valid (iff.mpr member)
    simp [ofRaw?, valid, missing]

def step (g : Scope Peer Dot) (q : CheckedSummary g) (i : Request Peer Dot) :
    Status × CheckedSummary g :=
  let res := Raw.compactStep g q.val i
  (res.1, ⟨res.2, by
    change (Raw.compactStep g q.val i).2.Valid
    rw [← encode_representative q, compactStep_exact]
    exact encode_valid _ _⟩)

theorem step_exact (g : Scope Peer Dot) (s : Finset Dot) (i : Request Peer Dot) :
    step g (ofHistory g s) i = (fullStep g s i).map id (ofHistory g) := by
  apply Prod.ext
  · exact congrArg (fun p : Status × Summary g => p.1) (compactStep_exact g s i)
  · exact Subtype.ext (congrArg Prod.snd (compactStep_exact g s i))

theorem trace_exact (g : Scope Peer Dot) (s : Finset Dot) (word : List (Request Peer Dot)) :
    trace (step g) (ofHistory g s) word = trace (fullStep g) s word := by
  induction word generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp only [trace, step_exact, Prod.map_fst, Prod.map_snd, id_eq, ih]

def handoff (old next : Scope Peer Dot) (c : Finset Dot) (check : HandoffCheck old next c)
    (q : CheckedSummary old) : CheckedSummary next :=
  ⟨Raw.reindex old next c check q.val, by
    rw [← encode_representative q, reindex_exact]
    exact encode_valid _ _⟩

omit [DecidableEq Peer] in
theorem handoff_exact (old next : Scope Peer Dot) (c : Finset Dot) (check : HandoffCheck old next c)
    (s : Finset Dot) : handoff old next c check (ofHistory old s) = ofHistory next (s ∪ c) :=
  Subtype.ext (reindex_exact check s)

end CheckedSummary

namespace Controls

inductive Name where
  | a | b | c | d
  deriving DecidableEq

open Name

def old (k : Nat) : Scope Unit Name := ⟨(), 7, ⟨{a, b, c}, k⟩⟩
def next (l : Nat) : Scope Unit Name := ⟨(), 8, ⟨{b, c, d}, l⟩⟩

def coverProbe (g : Scope Unit Name) (c : Finset Name) : List (Request Unit Name) :=
  [.cover g c, .probe g]

theorem count_loses_identity :
    ({a} : Finset Name).card = ({b} : Finset Name).card ∧
    trace (fullStep (old 2)) {a} (coverProbe (old 2) {a}) = [.covered, .deferred] ∧
    trace (fullStep (old 2)) {b} (coverProbe (old 2) {a}) = [.covered, .admitted] := by decide

theorem newly_watched_bit :
    encode (old 3) ∅ = encode (old 3) {d} ∧
    2 ≤ guaranteedCount (old 3).readout.watched (next 2).readout.watched {b} 3 ∧
    ¬ HandoffCheck (old 3) (next 2) {b} ∧
    trace (fullStep (next 2)) ∅ (coverProbe (next 2) {b}) = [.covered, .deferred] ∧
    trace (fullStep (next 2)) {d} (coverProbe (next 2) {b}) = [.covered, .admitted] := by decide

theorem saturated_quorum_loses_identity :
    encode (old 2) {a, b} = encode (old 2) {b, c} ∧
    (next 3).readout.watched \ {d} ⊆ (old 2).readout.watched ∧
    ¬ HandoffCheck (old 2) (next 3) {d} ∧
    trace (fullStep (next 3)) {a, b} (coverProbe (next 3) {d}) = [.covered, .deferred] ∧
    trace (fullStep (next 3)) {b, c} (coverProbe (next 3) {d}) = [.covered, .admitted] := by decide

theorem mixed_handoff :
    coveredCount (next 2).readout.watched {d} < (next 2).readout.threshold ∧
    ¬ (next 2).readout.watched ⊆ (old 2).readout.watched ∧
    Transport (old 2) (next 2) {d} := by
  exact ⟨by decide, by decide, transfer_of_check (by decide)⟩

theorem stale_epoch_and_wrong_readout :
    let g := old 2
    let stale := { g with epoch := 6 }
    let changed := { g with readout := (next 2).readout }
    fullStep g {a} (.cover stale {b}) = (.rejectedScope, {a}) ∧
    fullStep g {a} (.cover changed {b}) = (.rejectedScope, {a}) ∧
    fullStep g {a} (.probe g) = (.deferred, {a}) := by decide

theorem malformed_codes :
    (CheckedSummary.ofRaw? (old 2) (.below {d})).isNone ∧
    (CheckedSummary.ofRaw? (old 2) (.below {a, b})).isNone ∧
    (CheckedSummary.ofRaw? (old 4) .reached).isNone ∧
    (CheckedSummary.ofRaw? (old 2) (.below {a})).isSome ∧
    (CheckedSummary.ofRaw? (old 2) .reached).isSome := by decide

theorem checked_handoff_probe :
    let g := old 2
    let n := next 2
    let q := CheckedSummary.handoff g n {d} (by decide) (CheckedSummary.ofHistory g {a, b})
    q.val = .reached ∧
    (CheckedSummary.step n q (.probe g)).1 = .rejectedScope ∧
    (CheckedSummary.step n q (.probe n)).1 = .admitted := by decide

theorem wrong_peer_cannot_cover_or_probe :
    let active : Scope Bool Name := ⟨false, 7, ⟨{a, b, c}, 2⟩⟩
    let other := { active with peer := true }
    let q := CheckedSummary.ofHistory active {a}
    let covered := CheckedSummary.step active q (.cover active {b})
    CheckedSummary.step active q (.cover other {b}) = (.rejectedScope, q) ∧
      CheckedSummary.step active q (.probe other) = (.rejectedScope, q) ∧
      covered.1 = .covered ∧
      (CheckedSummary.step active covered.2 (.probe active)).1 = .admitted := by decide

private theorem impossible_probe (s : Finset Name) :
    ¬ (old 4).readout.threshold ≤ (s ∩ (old 4).readout.watched).card := by
  intro ready
  have bound : (s ∩ (old 4).readout.watched).card ≤ (old 4).readout.watched.card :=
    Finset.card_le_card Finset.inter_subset_right
  exact (by decide : ¬ (old 4).readout.threshold ≤ (old 4).readout.watched.card) (ready.trans bound)

/-- An unattainable threshold observes no distinctions between histories. -/
theorem infeasible_quotient_collapses :
    Equivalent (old 4) ∅ {a} ∧ encode (old 4) ∅ ≠ encode (old 4) {a} := by
  constructor
  · have same (word : List (Request Unit Name)) (s t : Finset Name) :
        trace (fullStep (old 4)) s word = trace (fullStep (old 4)) t word := by
      induction word generalizing s t with
      | nil => rfl
      | cons i rest ih =>
          cases i with
          | cover supplied c =>
              by_cases matched : supplied = old 4
              · simpa [trace, fullStep, matched] using ih (s ∪ c) (t ∪ c)
              · simpa [trace, fullStep, matched] using ih s t
          | probe supplied =>
              by_cases matched : supplied = old 4 <;>
                simpa [trace, fullStep, matched, impossible_probe] using ih s t
    exact fun word => same word ∅ {a}
  · decide

end Controls

end Minerva.Experiments.ThresholdAdmission

/-- info: 'Minerva.Experiments.ThresholdAdmission.encode_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.encode_eq_iff
/-- info: 'Minerva.Experiments.ThresholdAdmission.encode_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.encode_cover
/-- info: 'Minerva.Experiments.ThresholdAdmission.mem_reachableCodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.mem_reachableCodes
/-- info: 'Minerva.Experiments.ThresholdAdmission.reachableCodes_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.reachableCodes_card
/-- info: 'Minerva.Experiments.ThresholdAdmission.reachable_from_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.reachable_from_empty
/-- info: 'Minerva.Experiments.ThresholdAdmission.compactStep_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.compactStep_exact
/-- info: 'Minerva.Experiments.ThresholdAdmission.compactTrace_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.compactTrace_exact
/-- info: 'Minerva.Experiments.ThresholdAdmission.equivalent_of_encode_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.equivalent_of_encode_eq
/-- info: 'Minerva.Experiments.ThresholdAdmission.equivalent_iff_encode_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.equivalent_iff_encode_eq
/-- info: 'Minerva.Experiments.ThresholdAdmission.minimum_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.minimum_states
/-- info: 'Minerva.Experiments.ThresholdAdmission.transport_iff_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.transport_iff_check
/-- info: 'Minerva.Experiments.ThresholdAdmission.reindex_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.reindex_exact
/-- info: 'Minerva.Experiments.ThresholdAdmission.updater_exists_iff_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.updater_exists_iff_check
/-- info: 'Minerva.Experiments.ThresholdAdmission.transport_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.transport_comp
/-- info: 'Minerva.Experiments.ThresholdAdmission.same_watched_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.same_watched_iff
/-- info: 'Minerva.Experiments.ThresholdAdmission.Controls.count_loses_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.Controls.count_loses_identity
/-- info: 'Minerva.Experiments.ThresholdAdmission.Controls.newly_watched_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.Controls.newly_watched_bit
/-- info: 'Minerva.Experiments.ThresholdAdmission.Controls.saturated_quorum_loses_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.Controls.saturated_quorum_loses_identity
/-- info: 'Minerva.Experiments.ThresholdAdmission.Controls.mixed_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.Controls.mixed_handoff
/-- info: 'Minerva.Experiments.ThresholdAdmission.Controls.stale_epoch_and_wrong_readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.Controls.stale_epoch_and_wrong_readout
/-- info: 'Minerva.Experiments.ThresholdAdmission.CheckedSummary.ofRaw_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.CheckedSummary.ofRaw_exact
/-- info: 'Minerva.Experiments.ThresholdAdmission.CheckedSummary.step_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.CheckedSummary.step_exact
/-- info: 'Minerva.Experiments.ThresholdAdmission.CheckedSummary.trace_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.CheckedSummary.trace_exact
/-- info: 'Minerva.Experiments.ThresholdAdmission.CheckedSummary.handoff_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.CheckedSummary.handoff_exact
/-- info: 'Minerva.Experiments.ThresholdAdmission.Controls.malformed_codes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.Controls.malformed_codes
/-- info: 'Minerva.Experiments.ThresholdAdmission.Controls.checked_handoff_probe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.Controls.checked_handoff_probe

/-- info: 'Minerva.Experiments.ThresholdAdmission.Controls.wrong_peer_cannot_cover_or_probe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.Controls.wrong_peer_cannot_cover_or_probe

/-- info: 'Minerva.Experiments.ThresholdAdmission.Controls.infeasible_quotient_collapses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ThresholdAdmission.Controls.infeasible_quotient_collapses
