import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Reusable summaries under a legality promise

, H1. Raw values can correlate all votes at one tag. Different tags choose
their values independently. A merger must return the encoded union for every
legal union, including overlaps. We count its reachable singleton states at
each public tag and place no bound on the size of intermediate summaries.
-/

namespace Lupum.Order.LegalMerge

/-- Refining a code cannot decrease the number of labels it uses. -/
theorem card_range_le_of_refines {A B C : Type} [Finite A] {f : A → B} {g : A → C}
    (h : ∀ x y, f x = f y → g x = g y) :
    Nat.card (Set.range g) ≤ Nat.card (Set.range f) := by
  choose rep hrep using fun z : Set.range g => z.property
  apply Nat.card_le_card_of_injective (fun z => Set.rangeFactorization f (rep z))
  intro x y eq
  exact Subtype.ext ((hrep x).symm.trans ((h _ _ (congrArg Subtype.val eq)).trans (hrep y)))

/-- The vote table is padded arbitrarily outside each tag's incidences.
Distinct raw values may have identical rows. -/
structure Table (V E : Type) (X : V → Type) where
  roster : E → Finset V
  nonempty : ∀ e, (roster e).Nonempty
  antichain : ∀ {d e}, roster d ⊆ roster e → d = e
  vote : ∀ v, X v → E → Bool

variable {V E : Type} {X L : V → Type}

/-- Raw records retain their tags and full private values. -/
abbrev Panel (X : V → Type) := Set (Sigma X)

def tags (P : Panel X) : Set V := Sigma.fst '' P

namespace Table

variable (T : Table V E X)

/-- The tuple of votes on the selected columns. -/
def projection (v : V) (s : Finset E) (x : X v) : s → Bool :=
  fun e => T.vote v x e.val

/-- Only tuples attained by some row are charged. -/
noncomputable def projectionSize (v : V) (s : Finset E) : ℕ :=
  Nat.card (Set.range (T.projection v s))

theorem projectionSize_empty (v : V) [Nonempty (X v)] : T.projectionSize v ∅ = 1 := by
  exact Nat.card_unique

theorem projectionSize_mono (v : V) [Finite (X v)] : Monotone (T.projectionSize v) := by
  intro s t sub
  apply card_range_le_of_refines
  intro x y h
  funext e
  exact congrFun h ⟨e, sub e.property⟩

def Unanimous (P : Panel X) (e : E) (b : Bool) : Prop :=
  ∀ r ∈ P, T.vote r.1 r.2 e = b

/-- A legal panel contains at most one record per tag. The subsingleton case
allows isolated tags. Completing a roster requires agreement. -/
structure Legal (P : Panel X) : Prop where
  unique : Set.InjOn Sigma.fst P
  shape : (tags P).Subsingleton ∨ ∃ e, tags P ⊆ T.roster e
  complete : ∀ e, ↑(T.roster e) ⊆ tags P →
    tags P = ↑(T.roster e) ∧ ∃ b, T.Unanimous P e b

/-- The positive observation requires a complete roster, even for a singleton. -/
def Accepts (P : Panel X) : Prop :=
  ∃ e, tags P = ↑(T.roster e) ∧ T.Unanimous P e true

/-- Both operations are total. Their laws constrain only legal observations
and legal unions. Values of the encoder on illegal panels are immaterial. -/
structure Merger where
  State : Type
  encode : Panel X → State
  merge : State → State → State
  readout : State → Bool
  correct : ∀ P, T.Legal P → (readout (encode P) = true ↔ T.Accepts P)
  combine : ∀ P R, T.Legal (P ∪ R) → merge (encode P) (encode R) = encode (P ∪ R)

variable {T}

def Merger.singleton (M : T.Merger) (v : V) (x : X v) : M.State :=
  M.encode {⟨v, x⟩}

variable (T)

/-- Alphabet bounds for finite private domains. The state type is unrestricted. -/
def Feasible [∀ v, Finite (X v)] (m : V → ℕ) : Prop :=
  ∃ M : T.Merger, ∀ v, Nat.card (Set.range (M.singleton v)) ≤ m v

/-- The encoder may forget further distinctions made by a prescribed code. -/
def Usable (f : ∀ v, X v → L v) : Prop :=
  ∃ M : T.Merger, ∀ v x y, f v x = f v y → M.singleton v x = M.singleton v y

def Reveals (f : ∀ v, X v → L v) (v : V) (e : E) : Prop :=
  ∀ x y, f v x = f v y → T.vote v x e = T.vote v y e

def Covers (f : ∀ v, X v → L v) : Prop :=
  ∀ e, ∃ v ∈ T.roster e, T.Reveals f v e

variable {T}

theorem Legal.mono {P R : Panel X} (h : T.Legal P) (sub : R ⊆ P) : T.Legal R := by
  have ht : tags R ⊆ tags P := Set.image_mono sub
  refine ⟨h.unique.mono sub, ?_, ?_⟩
  · rcases h.shape with hs | ⟨e, hs⟩
    · exact Or.inl (fun _ hu _ hv => hs (ht hu) (ht hv))
    · exact Or.inr ⟨e, ht.trans hs⟩
  · intro e he
    obtain ⟨eq, b, hb⟩ := h.complete e (he.trans ht)
    exact ⟨Set.Subset.antisymm (ht.trans eq.subset) he, b, fun r hr => hb r (sub hr)⟩

theorem legal_singleton (T : Table V E X) (r : Sigma X) : T.Legal {r} := by
  refine ⟨fun _ hx _ hy _ => Set.subsingleton_singleton hx hy,
    Or.inl (by simp [tags]), ?_⟩
  intro e he
  obtain ⟨v, hv⟩ := T.nonempty e
  have hs : (tags ({r} : Panel X)).Subsingleton := by simp [tags]
  refine ⟨Set.Subset.antisymm (fun w hw => (hs (he hv) hw) ▸ hv) he,
    T.vote r.1 r.2 e, ?_⟩
  rintro _ (rfl : _ = r)
  rfl

/-- Independent choices assemble a panel on any subset of tags. -/
def assemble (s : Finset V) (x : ∀ v, X v) : Panel X :=
  (fun v => (⟨v, x v⟩ : Sigma X)) '' (s : Set V)

theorem tags_assemble (s : Finset V) (x : ∀ v, X v) : tags (assemble s x) = ↑s := by
  simp [tags, assemble, Set.image_image]

/-- An arbitrary tuple of local witnesses for one outcome is a legal roster. -/
theorem legal_assemble (e : E) (x : ∀ v, X v) (b : Bool)
    (h : ∀ v ∈ T.roster e, T.vote v (x v) e = b) :
    T.Legal (assemble (T.roster e) x) := by
  refine ⟨?_, Or.inr ⟨e, (tags_assemble _ _).subset⟩, ?_⟩
  · rintro _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩ (eq : u = v)
    rw [eq]
  · intro d hd
    rw [tags_assemble] at hd
    obtain rfl := T.antichain (Finset.coe_subset.mp hd)
    refine ⟨tags_assemble _ _, b, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv

theorem accepts_assemble (e : E) (x : ∀ v, X v) (b : Bool)
    (h : ∀ v ∈ T.roster e, T.vote v (x v) e = b) :
    T.Accepts (assemble (T.roster e) x) ↔ b = true := by
  constructor
  · rintro ⟨d, eq, pos⟩
    rw [tags_assemble] at eq
    obtain rfl := T.antichain (Finset.coe_subset.mp eq.subset)
    obtain ⟨v, hv⟩ := T.nonempty e
    exact (h v hv).symm.trans (pos _ ⟨v, hv, rfl⟩)
  · rintro rfl
    refine ⟨e, tags_assemble _ _, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv

/-- Compare only the two given legal executions. No crossed union is needed. -/
theorem Merger.assemble_eq (M : T.Merger) (s : Finset V) (x y : ∀ v, X v)
    (hx : T.Legal (assemble s x)) (hy : T.Legal (assemble s y))
    (same : ∀ v ∈ s, M.singleton v (x v) = M.singleton v (y v)) :
    M.encode (assemble s x) = M.encode (assemble s y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [assemble]
  | @insert v s _ ih =>
    have add (z : ∀ v, X v) :
        assemble (insert v s) z = assemble s z ∪ {⟨v, z v⟩} := by
      rw [Set.union_singleton, assemble, Finset.coe_insert, Set.image_insert_eq]
      rfl
    rw [add] at hx hy
    rw [add x, add y, ← M.combine _ _ hx, ← M.combine _ _ hy]
    exact congrArg₂ M.merge
      (ih (hx.mono Set.subset_union_left) (hy.mono Set.subset_union_left)
        (fun w hw => same w (Finset.mem_insert_of_mem hw)))
      (same v (Finset.mem_insert_self _ _))

private theorem collision {f : ∀ v, X v → L v} {v : V} {e : E}
    (h : ¬ T.Reveals f v e) :
    ∃ x y, f v x = f v y ∧ T.vote v x e = false ∧ T.vote v y e = true := by
  simp only [Reveals, not_forall] at h
  obtain ⟨x, y, eq, ne⟩ := h
  cases hx : T.vote v x e <;> cases hy : T.vote v y e
  · exact (ne (hx.trans hy.symm)).elim
  · exact ⟨x, y, eq, hx, hy⟩
  · exact ⟨y, x, eq.symm, hy, hx⟩
  · exact (ne (hx.trans hy.symm)).elim

/-- If every member has a local collision, independent choices give both
unanimous outcomes with the same final state, contradicting readout. -/
theorem Merger.covers [∀ v, Nonempty (X v)] (M : T.Merger) :
    T.Covers M.singleton := by
  intro e
  by_contra missing
  have pairs (v : V) : ∃ x y, v ∈ T.roster e →
      M.singleton v x = M.singleton v y ∧
        T.vote v x e = false ∧ T.vote v y e = true := by
    by_cases hv : v ∈ T.roster e
    · obtain ⟨x, y, h⟩ := collision (show ¬ T.Reveals M.singleton v e from
        fun reveal => missing ⟨v, hv, reveal⟩)
      exact ⟨x, y, fun _ => h⟩
    · obtain ⟨x⟩ := (inferInstance : Nonempty (X v))
      exact ⟨x, x, fun h => (hv h).elim⟩
  choose x y hp using pairs
  have hx := fun v hv => (hp v hv).2.1
  have hy := fun v hv => (hp v hv).2.2
  have lx := legal_assemble e x false hx
  have ly := legal_assemble e y true hy
  have eq := M.assemble_eq _ x y lx ly (fun v hv => (hp v hv).1)
  have pos := (M.correct _ ly).mpr ((accepts_assemble e y true hy).mpr rfl)
  rw [← eq] at pos
  exact Bool.false_ne_true ((accepts_assemble e x false hx).mp ((M.correct _ lx).mp pos))

/-- Keep the tagged messages as a set. This absorbs duplicates and preserves
unions on the entire panel space. -/
def messages (f : ∀ v, X v → L v) (P : Panel X) : Panel L :=
  (fun r : Sigma X => (⟨r.1, f r.1 r.2⟩ : Sigma L)) '' P

theorem tags_messages (f : ∀ v, X v → L v) (P : Panel X) :
    tags (messages f P) = tags P := by
  simp [tags, messages, Set.image_image]

theorem mem_messages (f : ∀ v, X v → L v) (P : Panel X) (v : V) (z : L v) :
    (⟨v, z⟩ : Sigma L) ∈ messages f P ↔ ∃ x, (⟨v, x⟩ : Sigma X) ∈ P ∧ f v x = z := by
  constructor
  · rintro ⟨⟨w, x⟩, hx, eq⟩
    obtain rfl : w = v := congrArg Sigma.fst eq
    exact ⟨x, hx, eq_of_heq (Sigma.mk.inj eq).2⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨v, x⟩, hx, rfl⟩

/-- Test for a complete roster and a member whose stored label forces a yes.
Partial panels, including the empty panel, fail the roster test. -/
def ReadsYes (T : Table V E X) (f : ∀ v, X v → L v) (S : Panel L) : Prop :=
  ∃ e, tags S = ↑(T.roster e) ∧ ∃ v ∈ T.roster e,
    ∀ x, (⟨v, f v x⟩ : Sigma L) ∈ S → T.vote v x e = true

theorem readsYes_iff {f : ∀ v, X v → L v} (cover : T.Covers f)
    {P : Panel X} (legal : T.Legal P) : T.ReadsYes f (messages f P) ↔ T.Accepts P := by
  unfold ReadsYes
  rw [tags_messages]
  constructor
  · rintro ⟨e, eq, v, hv, yes⟩
    obtain ⟨_, b, hb⟩ := legal.complete e eq.symm.subset
    obtain ⟨⟨w, x⟩, hx, rfl⟩ := eq.symm.subset hv
    have pos := yes x ((mem_messages f P w _).mpr ⟨x, hx, rfl⟩)
    exact ⟨e, eq, fun r hr => (hb r hr).trans ((hb ⟨w, x⟩ hx).symm.trans pos)⟩
  · rintro ⟨e, eq, yes⟩
    obtain ⟨v, hv, reveal⟩ := cover e
    refine ⟨e, eq, v, hv, ?_⟩
    intro x hx
    obtain ⟨y, hy, same⟩ := (mem_messages f P v _).mp hx
    exact (reveal y x same).symm.trans (yes ⟨v, y⟩ hy)

/-- A total set-union merger. Its operation is associative, commutative and
idempotent even outside the promise. -/
noncomputable def unionMerger {f : ∀ v, X v → L v} (cover : T.Covers f) : T.Merger := by
  classical
  exact {
    State := Panel L
    encode := messages f
    merge := (· ∪ ·)
    readout := fun S => decide (T.ReadsYes f S)
    correct := fun _ legal => decide_eq_true_iff.trans (readsYes_iff cover legal)
    combine := fun P R _ => (Set.image_union _ P R).symm
  }

theorem unionMerger_singleton {f : ∀ v, X v → L v} (cover : T.Covers f)
    (v : V) (x y : X v) :
    (unionMerger cover).singleton v x = (unionMerger cover).singleton v y ↔ f v x = f v y := by
  change messages f {⟨v, x⟩} = messages f {⟨v, y⟩} ↔ _
  simp [messages]

/-- An arbitrary local code is usable exactly when its revealing incidences
cover the tests. The necessity direction allows further forgetting. -/
theorem usable_iff_cover (T : Table V E X) [∀ v, Nonempty (X v)] (f : ∀ v, X v → L v) :
    T.Usable f ↔ T.Covers f := by
  constructor
  · rintro ⟨M, h⟩ e
    obtain ⟨v, hv, reveal⟩ := M.covers e
    exact ⟨v, hv, fun x y eq => reveal x y (h v x y eq)⟩
  · exact fun cover => ⟨unionMerger cover, fun v x y => (unionMerger_singleton cover v x y).mpr⟩

/-- Public tags do not add to a fixed tag's singleton alphabet. -/
theorem unionMerger_card [∀ v, Finite (X v)] {f : ∀ v, X v → L v} (cover : T.Covers f)
    (v : V) : Nat.card (Set.range ((unionMerger cover).singleton v)) =
      Nat.card (Set.range (f v)) := by
  exact le_antisymm
    (card_range_le_of_refines fun x y => (unionMerger_singleton cover v x y).mpr)
    (card_range_le_of_refines fun x y => (unionMerger_singleton cover v x y).mp)

/-- The intermediate formulation uses arbitrary messages with a revealing
member at each test. -/
theorem feasible_iff_cover [∀ v, Nonempty (X v)] [∀ v, Finite (X v)] (T : Table V E X)
    (m : V → ℕ) : T.Feasible m ↔
      ∃ (L : V → Type) (f : ∀ v, X v → L v),
        T.Covers f ∧ ∀ v, Nat.card (Set.range (f v)) ≤ m v := by
  constructor
  · rintro ⟨M, hm⟩
    exact ⟨fun _ => M.State, M.singleton, M.covers, hm⟩
  · rintro ⟨_, f, cover, hm⟩
    exact ⟨unionMerger cover, fun v => (unionMerger_card cover v).trans_le (hm v)⟩

/-- Determining each column separately determines the whole tuple. -/
theorem projectionSize_le [∀ v, Finite (X v)] {f : ∀ v, X v → L v} {v : V} {s : Finset E}
    (h : ∀ e ∈ s, T.Reveals f v e) :
    T.projectionSize v s ≤ Nat.card (Set.range (f v)) := by
  apply card_range_le_of_refines
  intro x y eq
  funext e
  exact h e e.property x y eq

variable [Fintype E] [DecidableEq V]

/-- An owner can read the test directly from the tuple on its assigned columns. -/
theorem assignment_cover {a : E → V} (ha : ∀ e, a e ∈ T.roster e) :
    T.Covers (fun v => T.projection v (Finset.univ.filter fun e => a e = v)) := by
  intro e
  refine ⟨a e, ha e, fun x y eq => ?_⟩
  exact congrFun eq ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩

/--, Theorem 1. Feasibility for arbitrary deterministic summaries equals
assignment of every test to a member, charging the exact number of attained
vote tuples on that member's assigned tests. No assumptions on the correlations
within a row or on the existence of unanimous completions are required. -/
theorem feasible_iff_assignment [∀ v, Nonempty (X v)] [∀ v, Finite (X v)]
    (T : Table V E X) (m : V → ℕ) :
    T.Feasible m ↔ ∃ a : E → V, (∀ e, a e ∈ T.roster e) ∧
      ∀ v, T.projectionSize v (Finset.univ.filter fun e => a e = v) ≤ m v := by
  rw [feasible_iff_cover]
  constructor
  · rintro ⟨_, f, cover, bound⟩
    choose a ha reveal using cover
    refine ⟨a, ha, fun v => le_trans (projectionSize_le (f := f) ?_) (bound v)⟩
    intro e he
    exact (Finset.mem_filter.mp he).2 ▸ reveal e
  · rintro ⟨a, ha, bound⟩
    let s (v : V) := Finset.univ.filter fun e => a e = v
    exact ⟨fun v => ↥(s v) → Bool, fun v => T.projection v (s v), assignment_cover ha, bound⟩

/-- For finite public tags a feasible budget has a finite-state witness,
even if the original merger used an infinite state type. -/
theorem Feasible.finite_merger [Finite V] [∀ v, Nonempty (X v)] [∀ v, Finite (X v)]
    {m : V → ℕ} (h : T.Feasible m) :
    ∃ M : T.Merger, Finite M.State ∧ ∀ v, Nat.card (Set.range (M.singleton v)) ≤ m v := by
  obtain ⟨a, ha, bound⟩ := (T.feasible_iff_assignment m).mp h
  refine ⟨unionMerger (assignment_cover ha), ?_, fun v =>
    (unionMerger_card (assignment_cover ha) v).trans_le (bound v)⟩
  change Finite (Panel (fun v => ↥(Finset.univ.filter fun e => a e = v) → Bool))
  infer_instance

end Table

end Lupum.Order.LegalMerge

/-- info: 'Lupum.Order.LegalMerge.card_range_le_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.card_range_le_of_refines

/-- info: 'Lupum.Order.LegalMerge.Table.projectionSize_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.projectionSize_empty

/-- info: 'Lupum.Order.LegalMerge.Table.projectionSize_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.projectionSize_mono

/-- info: 'Lupum.Order.LegalMerge.Table.Legal.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.Legal.mono

/-- info: 'Lupum.Order.LegalMerge.Table.legal_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.legal_singleton

/-- info: 'Lupum.Order.LegalMerge.Table.tags_assemble' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.tags_assemble

/-- info: 'Lupum.Order.LegalMerge.Table.legal_assemble' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.legal_assemble

/-- info: 'Lupum.Order.LegalMerge.Table.accepts_assemble' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.accepts_assemble

/-- info: 'Lupum.Order.LegalMerge.Table.Merger.assemble_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.Merger.assemble_eq

/-- info: 'Lupum.Order.LegalMerge.Table.Merger.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.Merger.covers

/-- info: 'Lupum.Order.LegalMerge.Table.tags_messages' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.tags_messages

/-- info: 'Lupum.Order.LegalMerge.Table.mem_messages' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.mem_messages

/-- info: 'Lupum.Order.LegalMerge.Table.readsYes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.readsYes_iff

/-- info: 'Lupum.Order.LegalMerge.Table.unionMerger_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.unionMerger_singleton

/-- info: 'Lupum.Order.LegalMerge.Table.usable_iff_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.usable_iff_cover

/-- info: 'Lupum.Order.LegalMerge.Table.unionMerger_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.unionMerger_card

/-- info: 'Lupum.Order.LegalMerge.Table.feasible_iff_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.feasible_iff_cover

/-- info: 'Lupum.Order.LegalMerge.Table.projectionSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.projectionSize_le

/-- info: 'Lupum.Order.LegalMerge.Table.assignment_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.assignment_cover

/-- info: 'Lupum.Order.LegalMerge.Table.feasible_iff_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.feasible_iff_assignment

/-- info: 'Lupum.Order.LegalMerge.Table.Feasible.finite_merger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.Feasible.finite_merger

/-- info: 'Lupum.Order.LegalMerge.Table.Feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.Feasible
