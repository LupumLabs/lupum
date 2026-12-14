/-
The amortization ledger (S482 intake, R-167).

R-163 fixed the accounting vocabulary: the excess is the Tarjan
potential, the floor is not, and amortization stays a separate layer
above transport and exchange. This file is that layer. The brief
recommended inequality certificates in the Tarjan and Nipkow-Brinkop
shape; the ruling adopts the discipline and sharpens the local form to
an exact ledger, because every operation of this lane balances
exactly. Each step satisfies

  work + potential' + release = potential + charge

with all four quantities in `Nat`. The inequality form of the brief
is a corollary, never the primitive.

The trace state is one support: the single replica's have-set shadow.
Incoming values enter as charges, never as live accounted objects.
The rebate for redundant traffic is the release stream, funded by the
charge the wire already metered at decode. No collection of accounted
objects, no object identity, and no split shape appear; R-167 records
that refusal.

Contents, by section:
* The trace ledger: `spend`, `final`, append laws, and the
  conservation theorem over any state type, any potential, and any
  step alphabet whose steps certify the exact ledger equation. The
  certificate record is the hypothesis of one theorem, not an
  interface.
* Prefix advance and the merge certificate: `advance` names the
  absorption work of a union; the exchange balance of `FiniteSupport`
  becomes the exact merge ledger with the intersection excess as the
  release.
* Removal and the funding law: removing a prefix dot parks the dots
  above it as exceptions; the charge is the parked count
  `floor - d`, exact in every case. Removing a member outside the
  prefix releases one unit. The plan's removal counterexample is
  kernel-checked as `remove_parks_prefix`.
* Charged shapes: the excess of singletons and runs. A run riding
  above the floor charges exactly its expanded dot count; a
  prefix-shaped run charges nothing. This derives the insert
  charging convention instead of postulating it.
* The session alphabet: `Step` is merge or remove. Insert and
  insert-run are merge instances at singleton and interval supports.
  The session ledger is the conservation instance; the work bound,
  the release bound, and the potential bound are corollaries. The
  merge-only session identity of the assurance plan follows, and the
  floor fails the sign test by witness.
* Schedule invariance: over merge-only sessions, work plus release
  is invariant under every delivery order (`session_invariant`) and
  under every merge tree (`MergeTree.invariant`), while work alone
  depends on the schedule (`work_depends_on_schedule`). The split of
  the invariant total into absorption and redundancy is delivery
  policy; the total is not. This refines the R-163 pin that pairwise
  surplus sums are merge-tree-dependent.
* The release structure: a step is release-free
  exactly when its overlap is the shared prefix
  (`release_free_iff`); a disjoint arrival is release-free and the
  converse fails by witness, so charged redundancy is strictly
  coarser than semantic redundancy. The overlap-cardinality stream
  is order-invariant (`overlapSum_invariant`, the cardinality
  instance of the ledger), and the release stream balances against
  that constant: release plus the frame floors equals the overlap
  constant plus the failed-level count (`release_normal_form`).
  All schedule dependence is one unit per prefix level, decided at
  the level's first blocker. Comparing two
  orders compares their failed-level counts
  (`release_le_iff_failCount_le`). Prefix-shaped state and frames
  release nothing in any order; the frame hypothesis alone is not
  enough, by witness. Floor-free frames release the whole overlap
  constant in every order.
* The conversation ledger: the frame trace spends an
  allowance under the same conservation theorem. Numeric equality
  of frame spend and session charge composes the ledgers without an
  external charge term.
* The failed-level extremals: `Forced` combines helper
  insufficiency with blocker eligibility. Floor sorting minimizes
  the failure count across every permutation, max-first realizes the
  universal bound, and adjacent-swap influence is unbounded.

Work is a semantic count: prefix advance, never runtime merge work.
The charge currency is presented exception traffic, the unit the
shipped decode budget already meters. No theorem here binds an
implementation clock.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import MinervaOrder.VectorShell

namespace MinervaOrder

namespace Amortization

open FiniteSupport GradeAbstraction VectorShell

/-! ## The trace ledger

The generic half is three definitions and one theorem. A trace is a
list of steps over an arbitrary state type; `spend` accumulates any
per-step quantity along the trace, and `final` is the end state. When
every step certifies the exact ledger equation, the whole trace
conserves: total work plus final potential plus total release equals
initial potential plus total charge. -/

section Ledger

variable {σ α : Type*}

/-- The accumulated per-step quantity along a trace. -/
def spend (apply : α → σ → σ) (q : α → σ → ℕ) : List α → σ → ℕ
  | [], _ => 0
  | a :: rest, s => q a s + spend apply q rest (apply a s)

/-- The state at the end of a trace. -/
def final (apply : α → σ → σ) : List α → σ → σ
  | [], s => s
  | a :: rest, s => final apply rest (apply a s)

/-- The end state of a concatenation is the end state of the second
trace from the end state of the first. -/
theorem final_append (apply : α → σ → σ) (l₁ l₂ : List α) (s : σ) :
    final apply (l₁ ++ l₂) s = final apply l₂ (final apply l₁ s) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, final, ih]

/-- Spend is additive over trace concatenation. -/
theorem spend_append (apply : α → σ → σ) (q : α → σ → ℕ)
    (l₁ l₂ : List α) (s : σ) :
    spend apply q (l₁ ++ l₂) s
      = spend apply q l₁ s + spend apply q l₂ (final apply l₁ s) := by
  induction l₁ generalizing s with
  | nil => simp [spend, final]
  | cons a rest ih =>
    simp only [List.cons_append, spend, final, ih]
    omega

/-- The conservation theorem: when every step balances exactly, the
trace balances exactly. The certificate is the hypothesis; no
structure carries it. -/
theorem conservation (apply : α → σ → σ) (Φ : σ → ℕ)
    (work charge release : α → σ → ℕ)
    (cert : ∀ a s,
      work a s + Φ (apply a s) + release a s = Φ s + charge a s)
    (steps : List α) (s : σ) :
    spend apply work steps s + Φ (final apply steps s)
        + spend apply release steps s
      = Φ s + spend apply charge steps s := by
  induction steps generalizing s with
  | nil => simp [spend, final]
  | cons a rest ih =>
    have h := cert a s
    have h2 := ih (apply a s)
    simp only [spend, final]
    omega

end Ledger

/-! ## Prefix advance and the merge certificate

The advance of a union is the floor gained past the deeper input: the
absorption work of the merge. The exchange balance then reads as an
exact ledger: the incoming excess funds the advance, the surviving
potential, and the redundant overlap. -/

/-- The prefix advance: the union floor past the deeper input floor. -/
def advance (A B : Supp) : ℕ :=
  floor (A ∪ B) - max (floor A) (floor B)

/-- The advance closes the gap exactly. -/
theorem advance_add (A B : Supp) :
    max (floor A) (floor B) + advance A B = floor (A ∪ B) :=
  Nat.add_sub_cancel' (max_floor_le_floor_union A B)

/-- The merge certificate: advance plus surviving excess plus the
overlap excess equals the input excesses. This is the exchange
balance of R-163 read as an exact ledger; the intersection excess is
the release. -/
theorem merge_cert (A B : Supp) :
    advance A B + excess (A ∪ B) + excess (A ∩ B)
      = excess A + excess B := by
  have hb := exchange_balance A B
  have hu := max_floor_le_floor_union A B
  simp only [advance]
  omega

/-! ## Removal and the funding law

Removing a dot from the prefix retracts the floor to just below it
and parks every dot above as an exception. The parked count is the
potential the removal creates, and the physicist convention makes it
the charge. Removing a member outside the prefix destroys one
exception and releases one unit. Both cases balance exactly. -/

/-- Erasing a prefix dot retracts the floor to just below it. -/
theorem floor_erase_prefix {S : Supp} {d : ℕ}
    (h : d ∈ Finset.Icc 1 (floor S)) :
    floor (S.erase d) = d - 1 := by
  rw [Finset.mem_Icc] at h
  refine le_antisymm ?_ (le_floor ?_)
  · by_contra hlt
    rw [not_le] at hlt
    have hd : d ∈ S.erase d :=
      floor_subset _ (Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
    exact Finset.notMem_erase d S hd
  · intro x hx
    rw [Finset.mem_Icc] at hx
    exact Finset.mem_erase.mpr
      ⟨by omega, floor_subset S (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)⟩

/-- Erasing outside the prefix leaves the floor unchanged. -/
theorem floor_erase_outside {S : Supp} {d : ℕ}
    (h : d ∉ Finset.Icc 1 (floor S)) :
    floor (S.erase d) = floor S := by
  refine le_antisymm (floor_mono (Finset.erase_subset d S)) (le_floor ?_)
  intro x hx
  refine Finset.mem_erase.mpr ⟨?_, floor_subset S hx⟩
  rintro rfl
  exact h hx

/-- The removal certificate: the funding law. A prefix removal is
charged the parked count `floor S - d` and releases nothing; a
removal outside the prefix is charged nothing and releases one unit
when it destroys a member; an absent dot moves nothing. Exact in
every case. -/
theorem remove_cert (S : Supp) (d : ℕ) :
    excess (S.erase d)
        + (if d ∈ S ∧ d ∉ Finset.Icc 1 (floor S) then 1 else 0)
      = excess S
        + (if d ∈ Finset.Icc 1 (floor S) then floor S - d else 0) := by
  by_cases hp : d ∈ Finset.Icc 1 (floor S)
  · have hdS : d ∈ S := floor_subset S hp
    have hf := floor_erase_prefix hp
    have hcard : (S.erase d).card = S.card - 1 :=
      Finset.card_erase_of_mem hdS
    have hfc := floor_le_card S
    rw [Finset.mem_Icc] at hp
    rw [if_neg (fun hc => hc.2 (Finset.mem_Icc.mpr hp)),
      if_pos (Finset.mem_Icc.mpr hp)]
    simp only [excess, hf, hcard]
    omega
  · have hf := floor_erase_outside hp
    by_cases hdS : d ∈ S
    · have hcard : (S.erase d).card = S.card - 1 :=
        Finset.card_erase_of_mem hdS
      have hfc := floor_le_card (S.erase d)
      rw [hf, hcard] at hfc
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨d, hdS⟩
      rw [if_pos ⟨hdS, hp⟩, if_neg hp]
      simp only [excess, hf, hcard]
      omega
    · rw [Finset.erase_eq_of_notMem hdS, if_neg (fun hc => hdS hc.1),
        if_neg hp]

/-- The plan's removal counterexample, kernel-checked: removing dot
`1` from a full prefix of length `n` parks the remaining `n - 1` dots
as exceptions. The removal charge is unbounded in the trace length;
only the funding law prices it. -/
theorem remove_parks_prefix (n : ℕ) (hn : 1 ≤ n) :
    excess ((Finset.Icc 1 n).erase 1) = n - 1 := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 (floor (Finset.Icc 1 n)) := by
    rw [floor_Icc]
    exact Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩
  have hf := floor_erase_prefix h1
  have hcard : ((Finset.Icc 1 n).erase 1).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩),
      Nat.card_Icc]
    omega
  simp only [excess, hf, hcard]
  omega

/-! ## Charged shapes

The charge of a merge is the excess of the incoming support. The
excess of the standard shapes makes the insert charging convention a
theorem: a dot or run riding above the floor charges its expanded
count; a prefix-shaped arrival charges nothing, because the wire
carries it as a floor word, not as dots. -/

/-- A singleton above the first station has no floor. -/
theorem floor_singleton {d : ℕ} (hd : 2 ≤ d) :
    floor ({d} : Supp) = 0 := by
  by_contra h
  have h1 : 1 ∈ ({d} : Supp) :=
    floor_subset _ (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
  rw [Finset.mem_singleton] at h1
  omega

/-- A dot above the first station charges one unit. -/
theorem excess_singleton {d : ℕ} (hd : 2 ≤ d) :
    excess ({d} : Supp) = 1 := by
  simp [excess, floor_singleton hd]

/-- The first dot charges nothing: it is prefix-shaped. -/
theorem excess_singleton_one : excess ({1} : Supp) = 0 := by decide

/-- A run starting above the first station has no floor. -/
theorem floor_Icc_of_two_le {a b : ℕ} (ha : 2 ≤ a) :
    floor (Finset.Icc a b) = 0 := by
  by_contra h
  have h1 : 1 ∈ Finset.Icc a b :=
    floor_subset _ (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
  rw [Finset.mem_Icc] at h1
  omega

/-- A run above the first station charges exactly its expanded dot
count: the unit the decode budget meters. -/
theorem excess_Icc_of_two_le {a b : ℕ} (ha : 2 ≤ a) :
    excess (Finset.Icc a b) = b + 1 - a := by
  simp [excess, floor_Icc_of_two_le ha, Nat.card_Icc]

/-- A prefix-shaped run charges nothing. -/
theorem excess_Icc_one (n : ℕ) : excess (Finset.Icc 1 n) = 0 := by
  simp [excess, floor_Icc, Nat.card_Icc]

/-! ## The session alphabet

A session step merges an incoming support or removes one dot. Insert
and insert-run are merge instances at singleton and interval
supports, so the alphabet is complete for the shipped operation set
minus intersection, which starts no potential story. The session
ledger instantiates the conservation theorem at the excess. -/

/-- A session step: absorb an incoming support, or remove one dot. -/
inductive Step : Type
  | merge (B : Supp)
  | remove (d : ℕ)

/-- The step semantics over the single replica support. -/
def Step.apply : Step → Supp → Supp
  | .merge B, S => S ∪ B
  | .remove d, S => S.erase d

/-- The semantic work of a step: prefix advance. Removal absorbs
nothing. This is a model count, never runtime merge work. -/
def Step.work : Step → Supp → ℕ
  | .merge B, S => advance S B
  | .remove _, _ => 0

/-- The charge of a step: the incoming excess for a merge, the parked
count for a prefix removal. -/
def Step.charge : Step → Supp → ℕ
  | .merge B, _ => excess B
  | .remove d, S =>
      if d ∈ Finset.Icc 1 (floor S) then floor S - d else 0

/-- The release of a step: the overlap excess for a merge, one unit
for a destroyed exception. -/
def Step.release : Step → Supp → ℕ
  | .merge B, S => excess (S ∩ B)
  | .remove d, S =>
      if d ∈ S ∧ d ∉ Finset.Icc 1 (floor S) then 1 else 0

/-- Every session step balances exactly. -/
theorem step_cert (a : Step) (S : Supp) :
    a.work S + excess (a.apply S) + a.release S
      = excess S + a.charge S := by
  cases a with
  | merge B =>
    simpa only [Step.work, Step.apply, Step.release, Step.charge]
      using merge_cert S B
  | remove d =>
    have h := remove_cert S d
    simp only [Step.work, Step.apply, Step.release, Step.charge]
    omega

/-- The session ledger: over any finite step sequence, total advance
plus final potential plus total release equals initial potential plus
total charge. -/
theorem session_ledger (steps : List Step) (S : Supp) :
    spend Step.apply Step.work steps S
        + excess (final Step.apply steps S)
        + spend Step.apply Step.release steps S
      = excess S + spend Step.apply Step.charge steps S :=
  conservation Step.apply excess Step.work Step.charge Step.release
    step_cert steps S

/-- The work bound: total absorption work never exceeds initial
potential plus charged traffic. -/
theorem session_work_le (steps : List Step) (S : Supp) :
    spend Step.apply Step.work steps S
      ≤ excess S + spend Step.apply Step.charge steps S := by
  have h := session_ledger steps S
  omega

/-- The release bound: total redundant traffic never exceeds initial
potential plus charged traffic. -/
theorem session_release_le (steps : List Step) (S : Supp) :
    spend Step.apply Step.release steps S
      ≤ excess S + spend Step.apply Step.charge steps S := by
  have h := session_ledger steps S
  omega

/-- The potential bound: the final excess never exceeds initial
potential plus charged traffic. No state is unfunded. -/
theorem session_potential_le (steps : List Step) (S : Supp) :
    excess (final Step.apply steps S)
      ≤ excess S + spend Step.apply Step.charge steps S := by
  have h := session_ledger steps S
  omega

/-- Over a merge-only session the charge stream is the incoming
excess list. -/
theorem spend_charge_merges (Bs : List Supp) (S : Supp) :
    spend Step.apply Step.charge (Bs.map Step.merge) S
      = (Bs.map excess).sum := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    simp only [List.map_cons, spend, List.sum_cons, Step.charge,
      Step.apply]
    rw [ih]

/-- The merge-only session identity of the assurance plan: total
advance plus final excess plus total overlap equals initial excess
plus the incoming excess sum. -/
theorem merge_session (Bs : List Supp) (S : Supp) :
    spend Step.apply Step.work (Bs.map Step.merge) S
        + excess (final Step.apply (Bs.map Step.merge) S)
        + spend Step.apply Step.release (Bs.map Step.merge) S
      = excess S + (Bs.map excess).sum := by
  rw [← spend_charge_merges Bs S]
  exact session_ledger (Bs.map Step.merge) S

/-! ## Schedule invariance

The per-step ledger telescopes, so work plus release over a
merge-only session is the charge total minus the potential moved:
invariant under every delivery order and every merge tree. The split
into absorption work and redundant release is delivery policy. -/

/-- A merge-only session is a fold of unions. -/
theorem final_merges (Bs : List Supp) (S : Supp) :
    final Step.apply (Bs.map Step.merge) S = Bs.foldl (· ∪ ·) S := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    simp only [List.map_cons, final, List.foldl_cons, Step.apply, ih]

/-- A fold of unions is invariant under permutation of the list. -/
theorem foldl_union_perm {Bs₁ Bs₂ : List Supp} (h : Bs₁.Perm Bs₂)
    (S : Supp) :
    Bs₁.foldl (· ∪ ·) S = Bs₂.foldl (· ∪ ·) S := by
  induction h generalizing S with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons]
    exact ih (S ∪ x)
  | swap x y l =>
    simp only [List.foldl_cons, Finset.union_right_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ S).trans (ih₂ S)

/-- Work plus release is a schedule invariant: every delivery order
of the same frames from the same state spends the same total. -/
theorem session_invariant {Bs₁ Bs₂ : List Supp} (h : Bs₁.Perm Bs₂)
    (S : Supp) :
    spend Step.apply Step.work (Bs₁.map Step.merge) S
        + spend Step.apply Step.release (Bs₁.map Step.merge) S
      = spend Step.apply Step.work (Bs₂.map Step.merge) S
        + spend Step.apply Step.release (Bs₂.map Step.merge) S := by
  have h₁ := merge_session Bs₁ S
  have h₂ := merge_session Bs₂ S
  have hsum : (Bs₁.map excess).sum = (Bs₂.map excess).sum :=
    (h.map excess).sum_eq
  have hfin : final Step.apply (Bs₁.map Step.merge) S
      = final Step.apply (Bs₂.map Step.merge) S := by
    rw [final_merges, final_merges]
    exact foldl_union_perm h S
  rw [hfin] at h₁
  omega

/-- Work alone is not schedule-invariant: delivering the deep frame
last buys absorption work that delivering it first converts into
release. The invariant total trades between the two. -/
theorem work_depends_on_schedule :
    ∃ Bs₁ Bs₂ : List Supp,
      Bs₁.Perm Bs₂ ∧
        spend Step.apply Step.work (Bs₁.map Step.merge) ∅
          ≠ spend Step.apply Step.work (Bs₂.map Step.merge) ∅ := by
  refine ⟨[{1}, {2}, {1, 2, 3, 4}], [{1, 2, 3, 4}, {1}, {2}], ?_, ?_⟩
  · decide
  · decide

/-- A merge tree: leaves carry incoming supports, nodes merge. -/
inductive MergeTree : Type
  | leaf (B : Supp)
  | node (l r : MergeTree)

/-- The merged support of a tree. -/
def MergeTree.eval : MergeTree → Supp
  | .leaf B => B
  | .node l r => l.eval ∪ r.eval

/-- The leaves of a tree, in order. -/
def MergeTree.leaves : MergeTree → List Supp
  | .leaf B => [B]
  | .node l r => l.leaves ++ r.leaves

/-- Total absorption work over a tree. -/
def MergeTree.workSum : MergeTree → ℕ
  | .leaf _ => 0
  | .node l r => l.workSum + r.workSum + advance l.eval r.eval

/-- Total release over a tree. -/
def MergeTree.releaseSum : MergeTree → ℕ
  | .leaf _ => 0
  | .node l r => l.releaseSum + r.releaseSum + excess (l.eval ∩ r.eval)

/-- A fold of unions from a seeded state factors the seed out. -/
theorem foldl_union_start (l : List Supp) (a : Supp) :
    l.foldl (· ∪ ·) a = a ∪ l.foldl (· ∪ ·) ∅ := by
  suffices h : ∀ b : Supp, l.foldl (· ∪ ·) (a ∪ b) = a ∪ l.foldl (· ∪ ·) b by
    have := h ∅
    rwa [Finset.union_empty] at this
  induction l generalizing a with
  | nil => intro b; rfl
  | cons c cs ih =>
    intro b
    simp only [List.foldl_cons]
    rw [Finset.union_assoc, ih]

/-- The merged support is the union of the leaves. -/
theorem MergeTree.eval_eq (t : MergeTree) :
    t.eval = t.leaves.foldl (· ∪ ·) ∅ := by
  induction t with
  | leaf B => simp [eval, leaves]
  | node l r ihl ihr =>
    simp only [eval, leaves, List.foldl_append]
    rw [foldl_union_start r.leaves, ← ihl, ← ihr]

/-- The tree ledger: over every association and order, work plus
release plus the root excess equals the leaf excess sum. -/
theorem MergeTree.ledger (t : MergeTree) :
    t.workSum + t.releaseSum + excess t.eval
      = (t.leaves.map excess).sum := by
  induction t with
  | leaf B => simp [workSum, releaseSum, eval, leaves]
  | node l r ihl ihr =>
    have h := merge_cert l.eval r.eval
    simp only [workSum, releaseSum, eval, leaves, List.map_append,
      List.sum_append]
    omega

/-- Work plus release is a tree invariant: any two merge trees over
the same frames spend the same total, though R-163's pin stands and
the split between the two is tree-dependent. -/
theorem MergeTree.invariant {t₁ t₂ : MergeTree}
    (h : t₁.leaves.Perm t₂.leaves) :
    t₁.workSum + t₁.releaseSum = t₂.workSum + t₂.releaseSum := by
  have h₁ := t₁.ledger
  have h₂ := t₂.ledger
  have hsum : (t₁.leaves.map excess).sum = (t₂.leaves.map excess).sum :=
    (h.map excess).sum_eq
  have heval : t₁.eval = t₂.eval := by
    rw [t₁.eval_eq, t₂.eval_eq]
    exact foldl_union_perm h ∅
  rw [heval] at h₁
  omega

/-- The floor fails the sign test by witness: with the same charge
currency, one merge already spends more advance plus floor than the
input floor plus charge covers. The excess is the only potential of
this lane. -/
theorem floor_fails_sign_test :
    ∃ A B : Supp,
      excess B + floor A < advance A B + floor (A ∪ B) := by
  refine ⟨{2}, {1}, ?_⟩
  decide

/-! ## The release structure

A merge step is release-free exactly when its overlap is the shared
prefix, so charged redundancy is strictly coarser than semantic
redundancy: a disjoint arrival is release-free, and the converse
fails by witness. The release stream then normalizes: its
overlap-cardinality part is order-invariant (the cardinality
instance of the ledger), and the schedule controls only the
accumulated floors of overlaps, one unit per prefix level, decided
when the level's first blocker arrives. All statements here are
merge-only; removal retracts floors and sits outside this
decomposition. -/

/-- A support has no excess exactly when it is its own prefix. -/
theorem excess_eq_zero_iff (S : Supp) :
    excess S = 0 ↔ S = Finset.Icc 1 (floor S) := by
  constructor
  · intro h
    have hle := floor_le_card S
    have hcard : S.card = floor S := by
      simp only [excess] at h
      omega
    have hIcc : (Finset.Icc 1 (floor S)).card = floor S := by
      rw [Nat.card_Icc]
      omega
    exact (Finset.eq_of_subset_of_card_le (floor_subset S) (by omega)).symm
  · intro h
    rw [h]
    exact excess_Icc_one (floor S)

/-- Release-free means the overlap is the shared prefix. -/
theorem release_free_iff (S B : Supp) :
    excess (S ∩ B) = 0
      ↔ S ∩ B = Finset.Icc 1 (min (floor S) (floor B)) := by
  rw [excess_eq_zero_iff, floor_inter]

/-- A disjoint arrival is release-free: the receiver-relative
minimum delta of the join-decomposition literature implies zero
release. -/
theorem release_free_of_disjoint {S B : Supp} (h : Disjoint S B) :
    excess (S ∩ B) = 0 := by
  rw [Finset.disjoint_iff_inter_eq_empty] at h
  rw [h]
  decide

/-- The converse fails: a step can be release-free while the overlap
is inhabited, because the charge currency quotients out
prefix-covered re-delivery that the lattice order still counts as
redundant. -/
theorem release_free_overlap_witness :
    ∃ S B : Supp, excess (S ∩ B) = 0 ∧ (S ∩ B).Nonempty :=
  ⟨{1, 2}, {1, 2, 3}, by decide, by decide⟩

/-- The overlap-cardinality stream of a merge-only session. -/
def overlapSum : List Supp → Supp → ℕ
  | [], _ => 0
  | B :: rest, S => (S ∩ B).card + overlapSum rest (S ∪ B)

/-- The overlap-floor credit stream of a merge-only session. -/
def creditSum : List Supp → Supp → ℕ
  | [], _ => 0
  | B :: rest, S => min (floor S) (floor B) + creditSum rest (S ∪ B)

/-- The release stream of a merge-only session. -/
def releaseSum : List Supp → Supp → ℕ
  | [], _ => 0
  | B :: rest, S => excess (S ∩ B) + releaseSum rest (S ∪ B)

/-- The list release stream is the session release spend. -/
theorem releaseSum_eq_spend (Bs : List Supp) (S : Supp) :
    releaseSum Bs S
      = spend Step.apply Step.release (Bs.map Step.merge) S := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    simp only [releaseSum, List.map_cons, spend, Step.release,
      Step.apply, ih]

/-- One step's release plus its floor credit is its overlap size. -/
theorem excess_inter_add_min (S B : Supp) :
    excess (S ∩ B) + min (floor S) (floor B) = (S ∩ B).card := by
  have h1 := floor_inter S B
  have h2 := floor_le_card (S ∩ B)
  simp only [excess]
  omega

/-- The release stream plus the credit stream is the overlap
stream. -/
theorem releaseSum_add_creditSum (Bs : List Supp) (S : Supp) :
    releaseSum Bs S + creditSum Bs S = overlapSum Bs S := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    have h := excess_inter_add_min S B
    have h2 := ih (S ∪ B)
    simp only [releaseSum, creditSum, overlapSum]
    omega

/-- The cardinality instance of the ledger: overlap spend plus final
size equals initial size plus presented sizes. -/
theorem overlapSum_ledger (Bs : List Supp) (S : Supp) :
    overlapSum Bs S + (Bs.foldl (· ∪ ·) S).card
      = S.card + (Bs.map Finset.card).sum := by
  induction Bs generalizing S with
  | nil => simp [overlapSum]
  | cons B rest ih =>
    have h := Finset.card_union_add_card_inter S B
    have h2 := ih (S ∪ B)
    simp only [overlapSum, List.foldl_cons, List.map_cons,
      List.sum_cons]
    omega

/-- The overlap stream is order-invariant: every delivery order of
the same frames meets the same overlap mass. -/
theorem overlapSum_invariant {Bs₁ Bs₂ : List Supp}
    (h : Bs₁.Perm Bs₂) (S : Supp) :
    overlapSum Bs₁ S = overlapSum Bs₂ S := by
  have h₁ := overlapSum_ledger Bs₁ S
  have h₂ := overlapSum_ledger Bs₂ S
  have hf := foldl_union_perm h S
  have hs : (Bs₁.map Finset.card).sum = (Bs₂.map Finset.card).sum :=
    (h.map Finset.card).sum_eq
  rw [hf] at h₁
  omega

/-- Per-level credit: the blocker steps arriving after the
accumulated floor already reached the level. -/
def creditAt (j : ℕ) : List Supp → Supp → ℕ
  | [], _ => 0
  | B :: rest, S =>
    (if j ≤ min (floor S) (floor B) then 1 else 0)
      + creditAt j rest (S ∪ B)

/-- Per-level blocker count: the frames whose own floor reaches the
level. -/
def blockers (j : ℕ) : List Supp → ℕ
  | [] => 0
  | B :: rest => (if j ≤ floor B then 1 else 0) + blockers j rest

/-- One when the level's first blocker arrives before the
accumulated floor reaches it, zero otherwise. -/
def failedAt (j : ℕ) : List Supp → Supp → ℕ
  | [], _ => 0
  | B :: rest, S =>
    if j ≤ floor B then (if floor S < j then 1 else 0)
    else failedAt j rest (S ∪ B)

/-- Once the accumulated floor reaches a level, every remaining
blocker step credits it. -/
theorem creditAt_of_floor_ge {j : ℕ} (Bs : List Supp) {S : Supp}
    (h : j ≤ floor S) : creditAt j Bs S = blockers j Bs := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    have hS : j ≤ floor (S ∪ B) :=
      h.trans (floor_mono Finset.subset_union_left)
    have h2 := ih hS
    by_cases hB : j ≤ floor B
    · simp only [creditAt, blockers]
      rw [if_pos (le_min h hB), if_pos hB, h2]
    · simp only [creditAt, blockers]
      rw [if_neg (fun hc => hB (hc.trans (min_le_right _ _))),
        if_neg hB, h2]

/-- The per-level dichotomy: a level's credit misses its blocker
count by exactly its failure bit. -/
theorem creditAt_add_failedAt (j : ℕ) (Bs : List Supp) (S : Supp) :
    creditAt j Bs S + failedAt j Bs S = blockers j Bs := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    by_cases hB : j ≤ floor B
    · by_cases hS : j ≤ floor S
      · have hCred : creditAt j rest (S ∪ B) = blockers j rest :=
          creditAt_of_floor_ge rest
            (hS.trans (floor_mono Finset.subset_union_left))
        simp only [creditAt, failedAt, blockers]
        rw [if_pos (le_min hS hB), if_pos hB, if_pos hB,
          if_neg (not_lt.mpr hS), hCred]
        omega
      · have hCred : creditAt j rest (S ∪ B) = blockers j rest :=
          creditAt_of_floor_ge rest
            (hB.trans (floor_mono Finset.subset_union_right))
        simp only [creditAt, failedAt, blockers]
        rw [if_neg (fun hc => hS (hc.trans (min_le_left _ _))),
          if_pos hB, if_pos hB, if_pos (not_le.mp hS), hCred]
        omega
    · have h2 := ih (S := S ∪ B)
      simp only [creditAt, failedAt, blockers]
      rw [if_neg (fun hc => hB (hc.trans (min_le_right _ _))),
        if_neg hB, if_neg hB]
      omega

/-- Counting below a bound: the indicator sum recovers the number. -/
theorem count_le {m N : ℕ} (h : m ≤ N) :
    (∑ j ∈ Finset.Icc 1 N, if j ≤ m then 1 else 0) = m := by
  have hfilter :
      (Finset.Icc 1 N).filter (fun j => j ≤ m) = Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.card_filter, hfilter, Nat.card_Icc]
  omega

/-- The credit stream decomposes over prefix levels. -/
theorem creditSum_levels {N : ℕ} (Bs : List Supp) (S : Supp)
    (hN : ∀ B ∈ Bs, floor B ≤ N) :
    creditSum Bs S = ∑ j ∈ Finset.Icc 1 N, creditAt j Bs S := by
  induction Bs generalizing S with
  | nil => simp [creditSum, creditAt]
  | cons B rest ih =>
    have hB : floor B ≤ N := hN B (by simp)
    have hmin : min (floor S) (floor B) ≤ N :=
      (min_le_right _ _).trans hB
    simp only [creditSum, creditAt]
    rw [Finset.sum_add_distrib,
      ih (S ∪ B) (fun B hB => hN B (by simp [hB])), count_le hmin]

/-- The blocker counts decompose over prefix levels into the frame
floors. -/
theorem blockers_levels {N : ℕ} (Bs : List Supp)
    (hN : ∀ B ∈ Bs, floor B ≤ N) :
    (∑ j ∈ Finset.Icc 1 N, blockers j Bs) = (Bs.map floor).sum := by
  induction Bs with
  | nil => simp [blockers]
  | cons B rest ih =>
    simp only [blockers, List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, count_le (hN B (by simp)),
      ih (fun B hB => hN B (by simp [hB]))]

/-- The failed-level count of a merge-only session. -/
def failCount (N : ℕ) (Bs : List Supp) (S : Supp) : ℕ :=
  ∑ j ∈ Finset.Icc 1 N, failedAt j Bs S

/-- The credit stream misses the frame-floor total by exactly the
failed-level count. -/
theorem creditSum_add_failCount {N : ℕ} (Bs : List Supp) (S : Supp)
    (hN : ∀ B ∈ Bs, floor B ≤ N) :
    creditSum Bs S + failCount N Bs S = (Bs.map floor).sum := by
  rw [creditSum_levels Bs S hN, failCount, ← Finset.sum_add_distrib,
    ← blockers_levels Bs hN]
  exact Finset.sum_congr rfl fun j _ => creditAt_add_failedAt j Bs S

/-- The normal form of the release stream: release plus the frame
floors equals the invariant overlap mass plus the failed-level
count. All schedule dependence is the failure count, one unit per
prefix level. -/
theorem release_normal_form {N : ℕ} (Bs : List Supp) (S : Supp)
    (hN : ∀ B ∈ Bs, floor B ≤ N) :
    releaseSum Bs S + (Bs.map floor).sum
      = overlapSum Bs S + failCount N Bs S := by
  have h1 := releaseSum_add_creditSum Bs S
  have h2 := creditSum_add_failCount Bs S hN
  omega

/-- Comparing two delivery orders compares their failed-level
counts. -/
theorem release_le_iff_failCount_le {N : ℕ} {Bs₁ Bs₂ : List Supp}
    (h : Bs₁.Perm Bs₂) (S : Supp)
    (hN : ∀ B ∈ Bs₁, floor B ≤ N) :
    releaseSum Bs₁ S ≤ releaseSum Bs₂ S
      ↔ failCount N Bs₁ S ≤ failCount N Bs₂ S := by
  have hN₂ : ∀ B ∈ Bs₂, floor B ≤ N := fun B hB =>
    hN B (h.mem_iff.mpr hB)
  have h₁ := release_normal_form Bs₁ S hN
  have h₂ := release_normal_form Bs₂ S hN₂
  have hK := overlapSum_invariant h S
  have hf : (Bs₁.map floor).sum = (Bs₂.map floor).sum :=
    (h.map floor).sum_eq
  omega

/-- Two prefixes intersect in the shorter prefix. -/
theorem Icc_one_inter (a b : ℕ) :
    Finset.Icc 1 a ∩ Finset.Icc 1 b = Finset.Icc 1 (min a b) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_Icc]
  omega

/-- Two prefixes join into the longer prefix. -/
theorem Icc_one_union (a b : ℕ) :
    Finset.Icc 1 a ∪ Finset.Icc 1 b = Finset.Icc 1 (max a b) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

/-- A prefix-shaped state absorbing prefix-shaped frames releases
nothing, in every order. -/
theorem releaseSum_eq_zero_of_prefixes (Bs : List Supp) (S : Supp)
    (hS : excess S = 0) (hBs : ∀ B ∈ Bs, excess B = 0) :
    releaseSum Bs S = 0 := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    have hB : excess B = 0 := hBs B (by simp)
    have hSeq := excess_eq_zero_iff S |>.mp hS
    have hBeq := excess_eq_zero_iff B |>.mp hB
    have hstep : excess (S ∩ B) = 0 := by
      rw [hSeq, hBeq, Icc_one_inter]
      exact excess_Icc_one _
    have hun : excess (S ∪ B) = 0 := by
      rw [hSeq, hBeq, Icc_one_union]
      exact excess_Icc_one _
    simp only [releaseSum]
    rw [hstep, ih (S ∪ B) hun (fun B hB => hBs B (by simp [hB]))]

/-- The frame hypothesis alone is not enough: an initial exception
overlapping a deeper frame releases. This corrects the brief's
prefix-only row. -/
theorem prefix_frames_need_prefix_start :
    ∃ (S : Supp) (Bs : List Supp),
      (∀ B ∈ Bs, excess B = 0) ∧ releaseSum Bs S ≠ 0 :=
  ⟨{2}, [{1, 2}], by decide, by decide⟩

/-- Floor-free frames earn no credit anywhere. -/
theorem creditSum_eq_zero_of_flat (Bs : List Supp) (S : Supp)
    (h : ∀ B ∈ Bs, floor B = 0) : creditSum Bs S = 0 := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    have hB : floor B = 0 := h B (by simp)
    simp only [creditSum, hB, Nat.min_zero, Nat.zero_add]
    exact ih (S ∪ B) (fun B hB => h B (by simp [hB]))

/-- Floor-free frames release the whole invariant overlap mass, in
every order. -/
theorem releaseSum_eq_overlapSum_of_flat (Bs : List Supp) (S : Supp)
    (h : ∀ B ∈ Bs, floor B = 0) :
    releaseSum Bs S = overlapSum Bs S := by
  have h1 := releaseSum_add_creditSum Bs S
  have h2 := creditSum_eq_zero_of_flat Bs S h
  omega

/-! ## The conversation ledger

The frame layer is an instance of the same generic conservation
theorem: the allowance is the potential, the decode cost is the
work, and nothing is charged or released; each decode spends only
what it is handed. Substituting the frame spend for the session
charge composes the two ledgers into one whole-conversation law
with NO external charge term: whatever the session charges was paid
out of the initial allowance, so the composite conserves against
the composite potential, session excess plus remaining allowance.
The interface fact is a proved numeric equality, never a
definitional identity, so the open canonical-cost naming does not
block composition. The frame side quantifies over any run whose
steps certify the exact frame law; the shipped codec instance stays
an explicit premise owed by the extraction lane. -/

section Conversation

variable {σ α β τ : Type*}

/-- Spending a constant zero spends nothing. -/
theorem spend_zero (apply : α → σ → σ) (steps : List α) (s : σ) :
    spend apply (fun _ _ => 0) steps s = 0 := by
  induction steps generalizing s with
  | nil => rfl
  | cons a rest ih => simp [spend, ih]

/-- The frame trace law: when every decode certifies
`cost + next allowance = allowance`, the run telescopes. Total
cost plus the final allowance is the initial allowance. This is the
generic conservation theorem with the allowance as its own
potential and nothing charged or released. -/
theorem frame_trace (applyF : α → ℕ → ℕ) (cost : α → ℕ → ℕ)
    (certF : ∀ a s, cost a s + applyF a s = s)
    (frames : List α) (a : ℕ) :
    spend applyF cost frames a + final applyF frames a = a := by
  have h := conservation applyF id cost (fun _ _ => 0) (fun _ _ => 0)
    (fun x s => by simpa using certF x s) frames a
  simpa [spend_zero] using h

/-- The conversation law: a session ledger over any state and
alphabet, a frame run whose steps certify the exact frame law, and
the interface equality, where the session's charge stream is the frame
run's spend, compose into one conservation equation with no
external charge term. -/
theorem conversation_ledger
    (applyS : β → τ → τ) (Φ : τ → ℕ)
    (work charge release : β → τ → ℕ)
    (certS : ∀ b t, work b t + Φ (applyS b t) + release b t
      = Φ t + charge b t)
    (applyF : α → ℕ → ℕ) (cost : α → ℕ → ℕ)
    (certF : ∀ x s, cost x s + applyF x s = s)
    (session : List β) (t : τ) (frames : List α) (a : ℕ)
    (interface : spend applyS charge session t
      = spend applyF cost frames a) :
    spend applyS work session t + Φ (final applyS session t)
        + spend applyS release session t
        + final applyF frames a
      = Φ t + a := by
  have hS := conservation applyS Φ work charge release certS session t
  have hF := frame_trace applyF cost certF frames a
  omega

/-- The conversation work bound: total semantic advance never
exceeds initial session potential plus initial allowance. The
conversation-level Tarjan bound, with no charge term to carry. -/
theorem conversation_work_le
    (applyS : β → τ → τ) (Φ : τ → ℕ)
    (work charge release : β → τ → ℕ)
    (certS : ∀ b t, work b t + Φ (applyS b t) + release b t
      = Φ t + charge b t)
    (applyF : α → ℕ → ℕ) (cost : α → ℕ → ℕ)
    (certF : ∀ x s, cost x s + applyF x s = s)
    (session : List β) (t : τ) (frames : List α) (a : ℕ)
    (interface : spend applyS charge session t
      = spend applyF cost frames a) :
    spend applyS work session t ≤ Φ t + a := by
  have h := conversation_ledger applyS Φ work charge release certS
    applyF cost certF session t frames a interface
  omega

/-- The conversation release bound: total redundant traffic never
exceeds initial session potential plus initial allowance. -/
theorem conversation_release_le
    (applyS : β → τ → τ) (Φ : τ → ℕ)
    (work charge release : β → τ → ℕ)
    (certS : ∀ b t, work b t + Φ (applyS b t) + release b t
      = Φ t + charge b t)
    (applyF : α → ℕ → ℕ) (cost : α → ℕ → ℕ)
    (certF : ∀ x s, cost x s + applyF x s = s)
    (session : List β) (t : τ) (frames : List α) (a : ℕ)
    (interface : spend applyS charge session t
      = spend applyF cost frames a) :
    spend applyS release session t ≤ Φ t + a := by
  have h := conversation_ledger applyS Φ work charge release certS
    applyF cost certF session t frames a interface
  omega

/-- The instantiated conversation: the shipped session alphabet over
one replica support, against any frame run funding its charges. The
upper operand is the proved session ledger; only the frame run and
the interface equality remain hypotheses. -/
theorem session_conversation (steps : List Step) (S : Supp)
    (applyF : α → ℕ → ℕ) (cost : α → ℕ → ℕ)
    (certF : ∀ x s, cost x s + applyF x s = s)
    (frames : List α) (a : ℕ)
    (interface : spend Step.apply Step.charge steps S
      = spend applyF cost frames a) :
    spend Step.apply Step.work steps S
        + excess (final Step.apply steps S)
        + spend Step.apply Step.release steps S
        + final applyF frames a
      = excess S + a :=
  conversation_ledger Step.apply excess Step.work Step.charge
    Step.release step_cert applyF cost certF steps S frames a
    interface

/-- Per-item budgets sum specifications; they do not thread. When
each item carries its own budget `b` with cost `c` and remainder
`r`, the composed equation is the SUM of repeated specifications,
never conservation of one shared stock: no remainder funds the next
item, and the equation must not be read as a global ledger. -/
theorem repeated_spec
    (applyS : β → τ → τ) (Φ : τ → ℕ)
    (work charge release : β → τ → ℕ)
    (certS : ∀ b t, work b t + Φ (applyS b t) + release b t
      = Φ t + charge b t)
    (session : List β) (t : τ)
    (items : List (ℕ × ℕ × ℕ))
    (certI : ∀ x ∈ items, x.1 + x.2.1 = x.2.2)
    (interface : spend applyS charge session t
      = (items.map fun x => x.1).sum) :
    spend applyS work session t + Φ (final applyS session t)
        + spend applyS release session t
        + (items.map fun x => x.2.1).sum
      = Φ t + (items.map fun x => x.2.2).sum := by
  have hS := conservation applyS Φ work charge release certS session t
  have sums : ∀ l : List (ℕ × ℕ × ℕ),
      (∀ x ∈ l, x.1 + x.2.1 = x.2.2) →
      (l.map fun x => x.1).sum + (l.map fun x => x.2.1).sum
        = (l.map fun x => x.2.2).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro cert
      have hx := cert x List.mem_cons_self
      have hrest := ih fun y hy => cert y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.sum_cons]
      omega
  have hI := sums items certI
  omega

end Conversation

/-! ## The schedule's bit is a race

Which levels must fail is delivery-independent data. A level is
forced when its sub-level frames cannot cover it and some frame can
block it; it then fails under every order. The floor-sorted order
fails at exactly those levels, avoiding every avoidable bit at once
with no exchange argument. The maximum is dual:
one maximal-floor frame delivered first realizes every reachable
failure simultaneously. The identification of the bit as a
first-blocker-versus-coverage race, and the exact uniform-order
distribution, stay owed to the counting slice; the refuted
adjacent-swap bound is pinned here by witness. -/

section Race

/-- Everything the level's sub-level frames can contribute, joined
with the start: the helper union, independent of delivery order. -/
def lowUnion (j : ℕ) (Bs : List Supp) (S : Supp) : Supp :=
  Bs.foldr (fun B acc => if floor B < j then B ∪ acc else acc) S

/-- A level is forced when its helpers cannot cover it and some
frame can block it. -/
def Forced (j : ℕ) (Bs : List Supp) (S : Supp) : Prop :=
  floor (lowUnion j Bs S) < j ∧ ∃ B ∈ Bs, j ≤ floor B

instance (j : ℕ) (Bs : List Supp) (S : Supp) :
    Decidable (Forced j Bs S) := by
  unfold Forced; infer_instance

/-- The helper union is delivery-order invariant. -/
theorem lowUnion_perm {Bs Cs : List Supp} (h : Bs.Perm Cs)
    (j : ℕ) (S : Supp) : lowUnion j Bs S = lowUnion j Cs S := by
  unfold lowUnion
  induction h with
  | nil => rfl
  | cons B _ ih => simp only [List.foldr_cons, ih]
  | swap A B rest =>
    simp only [List.foldr_cons]
    by_cases hA : floor A < j <;> by_cases hB : floor B < j <;>
      simp [hA, hB, Finset.union_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The start rides inside the helper union. -/
theorem subset_lowUnion (j : ℕ) (Bs : List Supp) (S : Supp) :
    S ⊆ lowUnion j Bs S := by
  induction Bs with
  | nil => exact fun a ha => ha
  | cons B rest ih =>
    unfold lowUnion at ih ⊢
    simp only [List.foldr_cons]
    by_cases hB : floor B < j
    · exact ih.trans (by simp [hB, Finset.subset_union_right])
    · simpa [hB] using ih

/-- Accumulating one sub-level frame steps the helper union. -/
theorem lowUnion_cons_low {j : ℕ} {B : Supp} (Bs : List Supp)
    (S : Supp) (hB : floor B < j) :
    lowUnion j (B :: Bs) S = lowUnion j Bs (S ∪ B) := by
  unfold lowUnion
  simp only [List.foldr_cons, if_pos hB]
  induction Bs generalizing S with
  | nil => simp [Finset.union_comm]
  | cons C rest ih =>
    simp only [List.foldr_cons]
    by_cases hC : floor C < j
    · simp only [if_pos hC]
      rw [Finset.union_left_comm, ih]
    · simp only [if_neg hC]
      exact ih S

/-- A level the state already covers never fails. -/
theorem failedAt_eq_zero_of_floor_ge {j : ℕ} (Bs : List Supp)
    {S : Supp} (h : j ≤ floor S) : failedAt j Bs S = 0 := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    unfold failedAt
    by_cases hB : j ≤ floor B
    · simp [hB, Nat.not_lt.mpr h]
    · simpa [hB] using
        ih (h.trans (floor_mono Finset.subset_union_left))

/-- A level with no blocker anywhere never fails. -/
theorem failedAt_eq_zero_of_all_low {j : ℕ} {Bs : List Supp}
    (S : Supp) (h : ∀ B ∈ Bs, floor B < j) : failedAt j Bs S = 0 := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    unfold failedAt
    rw [if_neg (Nat.not_le.mpr (h B (by simp)))]
    exact ih _ fun C hC => h C (by simp [hC])

/-- The failure bit is a bit. -/
theorem failedAt_le_one (j : ℕ) (Bs : List Supp) (S : Supp) :
    failedAt j Bs S ≤ 1 := by
  induction Bs generalizing S with
  | nil => simp [failedAt]
  | cons B rest ih =>
    unfold failedAt
    split
    · split <;> omega
    · exact ih (S ∪ B)

/-- A forced level fails in every delivery order:
whatever precedes the first blocker is a sub-level frame, and even
all of them together cannot cover the level. -/
theorem failedAt_of_forced {j : ℕ} {Bs : List Supp} {S : Supp}
    (hf : Forced j Bs S) : failedAt j Bs S = 1 := by
  induction Bs generalizing S with
  | nil => simp [Forced] at hf
  | cons B rest ih =>
    obtain ⟨hmiss, hb⟩ := hf
    unfold failedAt
    by_cases hB : j ≤ floor B
    · have hS : floor S < j :=
        lt_of_le_of_lt
          (floor_mono (subset_lowUnion j (B :: rest) S)) hmiss
      simp [hB, hS]
    · have hlow : floor B < j := Nat.not_le.mp hB
      have hb' : ∃ C ∈ rest, j ≤ floor C := by
        obtain ⟨C, hC, hjC⟩ := hb
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact absurd hjC hB
        · exact ⟨C, hC', hjC⟩
      have hmiss' : floor (lowUnion j rest (S ∪ B)) < j := by
        rw [← lowUnion_cons_low rest S hlow]
        exact hmiss
      simpa [hB] using ih ⟨hmiss', hb'⟩

/-- A list with no sub-level frame leaves the helper union at the
start. -/
theorem lowUnion_eq_self {j : ℕ} {Bs : List Supp} (S : Supp)
    (h : ∀ B ∈ Bs, ¬ floor B < j) : lowUnion j Bs S = S := by
  induction Bs with
  | nil => rfl
  | cons B rest ih =>
    unfold lowUnion at ih ⊢
    rw [List.foldr_cons, if_neg (h B (by simp))]
    exact ih fun C hC => h C (by simp [hC])

/-- Forcedness is delivery-order invariant. -/
theorem Forced_perm {Bs Cs : List Supp} (h : Bs.Perm Cs) (j : ℕ)
    (S : Supp) : Forced j Bs S ↔ Forced j Cs S := by
  unfold Forced
  rw [lowUnion_perm h]
  constructor
  · rintro ⟨hmiss, B, hB, hjB⟩
    exact ⟨hmiss, B, h.mem_iff.mp hB, hjB⟩
  · rintro ⟨hmiss, B, hB, hjB⟩
    exact ⟨hmiss, B, h.mem_iff.mpr hB, hjB⟩

/-- Frames ordered by floor. -/
abbrev FloorLE (A B : Supp) : Prop := floor A ≤ floor B

instance : DecidableRel FloorLE := fun _ _ => Nat.decLe _ _

instance : Std.Total FloorLE := ⟨fun _ _ => Nat.le_total _ _⟩

instance : IsTrans Supp FloorLE := ⟨fun _ _ _ => Nat.le_trans⟩

/-- The floor-sorted delivery order. -/
def byFloor (Bs : List Supp) : List Supp := Bs.insertionSort FloorLE

theorem byFloor_perm (Bs : List Supp) : (byFloor Bs).Perm Bs :=
  List.perm_insertionSort FloorLE Bs

theorem byFloor_pairwise (Bs : List Supp) :
    (byFloor Bs).Pairwise FloorLE :=
  List.pairwise_insertionSort FloorLE Bs

/-- On a floor-sorted delivery, a helper-covered level never fails:
every sub-level frame precedes the first blocker, so the state at
that blocker is the whole helper union. Direct threshold
monotonicity; no exchange argument. -/
theorem failedAt_eq_zero_of_sorted {j : ℕ} {Bs : List Supp}
    {S : Supp} (hs : Bs.Pairwise FloorLE)
    (hcover : j ≤ floor (lowUnion j Bs S)) : failedAt j Bs S = 0 := by
  induction Bs generalizing S with
  | nil => rfl
  | cons B rest ih =>
    obtain ⟨hB_le, hrest⟩ := List.pairwise_cons.mp hs
    unfold failedAt
    by_cases hB : j ≤ floor B
    · have hall : ∀ C ∈ B :: rest, ¬ floor C < j := by
        intro C hC
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact Nat.not_lt.mpr hB
        · exact Nat.not_lt.mpr (hB.trans (hB_le C hC'))
      have hS : j ≤ floor S := by
        rwa [lowUnion_eq_self S hall] at hcover
      simp [hB, Nat.not_lt.mpr hS]
    · have hcover' : j ≤ floor (lowUnion j rest (S ∪ B)) := by
        rw [← lowUnion_cons_low rest S (Nat.not_le.mp hB)]
        exact hcover
      simpa [hB] using ih hrest hcover'

/-- On the floor-sorted order the failure bit is exactly
forcedness, stated against the original list's
delivery-independent data. -/
theorem failedAt_byFloor (j : ℕ) (Bs : List Supp) (S : Supp) :
    failedAt j (byFloor Bs) S
      = if Forced j Bs S then 1 else 0 := by
  have hperm := byFloor_perm Bs
  by_cases hf : Forced j Bs S
  · rw [if_pos hf]
    exact failedAt_of_forced ((Forced_perm hperm j S).mpr hf)
  · rw [if_neg hf]
    unfold Forced at hf
    rcases Decidable.not_and_iff_or_not.mp hf with hcover | hnb
    · apply failedAt_eq_zero_of_sorted (byFloor_pairwise Bs)
      rw [lowUnion_perm hperm]
      exact Nat.not_lt.mp hcover
    · exact failedAt_eq_zero_of_all_low S fun B hB =>
        Nat.not_le.mp fun hj => hnb ⟨B, hperm.mem_iff.mp hB, hj⟩

/-- The forced levels of a session: delivery-independent data. -/
def forcedLevels (N : ℕ) (Bs : List Supp) (S : Supp) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun j => Forced j Bs S

/-- The minimum, achieved: the floor-sorted order fails exactly the
forced levels, avoiding every avoidable level simultaneously. -/
theorem failCount_byFloor (N : ℕ) (Bs : List Supp) (S : Supp) :
    failCount N (byFloor Bs) S = (forcedLevels N Bs S).card := by
  unfold failCount forcedLevels
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => failedAt_byFloor j Bs S

/-- The minimum, bound: every delivery order fails at least the
forced levels. -/
theorem forcedLevels_card_le (N : ℕ) (Bs : List Supp) (S : Supp) :
    (forcedLevels N Bs S).card ≤ failCount N Bs S := by
  unfold failCount forcedLevels
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hf : Forced j Bs S
  · rw [if_pos hf, failedAt_of_forced hf]
  · simp [if_neg hf]

/-- The forced set is delivery-order invariant, so the minimum bound
reads across every permutation of the frames. -/
theorem forcedLevels_perm {Bs Cs : List Supp} (h : Bs.Perm Cs)
    (N : ℕ) (S : Supp) :
    forcedLevels N Bs S = forcedLevels N Cs S := by
  unfold forcedLevels
  refine Finset.filter_congr fun j _ => ?_
  exact Forced_perm h j S

/-- Floor sorting minimizes the failure count across every delivery
order with the same frame occurrences. -/
theorem failCount_byFloor_le_of_perm {Bs Cs : List Supp}
    (h : Cs.Perm Bs) (N : ℕ) (S : Supp) :
    failCount N (byFloor Bs) S ≤ failCount N Cs S := by
  rw [failCount_byFloor, ← forcedLevels_perm h N S]
  exact forcedLevels_card_le N Cs S

/-- The maximum, bound: no order fails a level the start covers or a
level no blocker reaches. -/
theorem failCount_le (N : ℕ) (Bs : List Supp) (S : Supp) :
    failCount N Bs S
      ≤ ((Finset.Icc 1 N).filter fun j =>
          floor S < j ∧ ∃ B ∈ Bs, j ≤ floor B).card := by
  unfold failCount
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hcov : j ≤ floor S
  · rw [failedAt_eq_zero_of_floor_ge Bs hcov]
    exact Nat.zero_le _
  · by_cases hb : ∃ B ∈ Bs, j ≤ floor B
    · rw [if_pos ⟨Nat.not_le.mp hcov, hb⟩]
      exact failedAt_le_one j Bs S
    · rw [failedAt_eq_zero_of_all_low S fun B hB =>
        Nat.not_le.mp fun hj => hb ⟨B, hB, hj⟩]
      exact Nat.zero_le _

/-- With a maximal-floor frame first, a level fails exactly when the
start misses it and the first frame reaches it. -/
theorem failedAt_max_first {j : ℕ} {B : Supp} {rest : List Supp}
    (S : Supp) (hmax : ∀ C ∈ rest, floor C ≤ floor B) :
    failedAt j (B :: rest) S
      = if floor S < j ∧ j ≤ floor B then 1 else 0 := by
  unfold failedAt
  by_cases hB : j ≤ floor B
  · by_cases hS : floor S < j <;> simp [hB, hS]
  · have hall : ∀ C ∈ rest, floor C < j := fun C hC =>
      lt_of_le_of_lt (hmax C hC) (Nat.not_le.mp hB)
    rw [if_neg hB, failedAt_eq_zero_of_all_low _ hall,
      if_neg fun h => hB h.2]

/-- The maximum, achieved: one maximal-floor frame delivered first
realizes every reachable failure simultaneously, and its count is
exactly the maximum bound's. -/
theorem failCount_max_first (N : ℕ) {B : Supp} {rest : List Supp}
    (S : Supp) (hmax : ∀ C ∈ rest, floor C ≤ floor B) :
    failCount N (B :: rest) S
      = ((Finset.Icc 1 N).filter fun j =>
          floor S < j ∧ ∃ C ∈ B :: rest, j ≤ floor C).card := by
  unfold failCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [failedAt_max_first S hmax]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨hS, hj⟩
    exact ⟨hS, B, by simp, hj⟩
  · rintro ⟨hS, C, hC, hj⟩
    rcases List.mem_cons.mp hC with rfl | hC'
    · exact ⟨hS, hj⟩
    · exact ⟨hS, hj.trans (hmax C hC')⟩

/-- One adjacent transposition moves the failure count by `N - 1`.
No level-independent constant bounds swap influence. -/
theorem swap_moves_failCount_beyond_one (N : ℕ) (hN : 3 ≤ N) :
    let almost := (Finset.Icc 1 N).erase 2
    let full := Finset.Icc 1 N
    failCount N [almost, full, {2}] ∅ = N
      ∧ failCount N [almost, {2}, full] ∅ = 1 := by
  dsimp only
  have hempty : floor ∅ = 0 := by
    exact Nat.le_zero.mp (by simpa using floor_le_card (∅ : Supp))
  have halmost : floor ((Finset.Icc 1 N).erase 2) = 1 := by
    have hmem : 2 ∈ Finset.Icc 1 (floor (Finset.Icc 1 N)) := by
      rw [Finset.mem_Icc, floor_Icc]
      omega
    simpa using floor_erase_prefix hmem
  have hunion : (Finset.Icc 1 N).erase 2 ∪ {2} = Finset.Icc 1 N := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase,
      Finset.mem_singleton, Finset.mem_Icc]
    omega
  constructor
  · unfold failCount
    calc
      (∑ j ∈ Finset.Icc 1 N,
          failedAt j [(Finset.Icc 1 N).erase 2,
            Finset.Icc 1 N, {2}] ∅) =
          ∑ _j ∈ Finset.Icc 1 N, 1 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            obtain ⟨hjpos, hjN⟩ := Finset.mem_Icc.mp hj
            by_cases hj1 : j ≤ 1
            · have : j = 1 := by omega
              subst j
              simp [failedAt, halmost, hempty]
            · have hgt : 1 < j := by omega
              simp [failedAt, halmost, floor_Icc, hj1,
                hjN, hgt]
      _ = N := by simp [Nat.card_Icc]
  · unfold failCount
    calc
      (∑ j ∈ Finset.Icc 1 N,
          failedAt j [(Finset.Icc 1 N).erase 2, {2},
            Finset.Icc 1 N] ∅) =
          ∑ j ∈ Finset.Icc 1 N, if j ≤ 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            obtain ⟨hjpos, hjN⟩ := Finset.mem_Icc.mp hj
            by_cases hj1 : j ≤ 1
            · have : j = 1 := by omega
              subst j
              simp [failedAt, halmost, hempty]
            · have hj0 : j ≠ 0 := by omega
              have hjle : ¬ N < j := by omega
              simp [failedAt, halmost,
                floor_singleton (d := 2) (by omega), hunion,
                floor_Icc, hj1, hjN, hj0, hjle]
      _ = 1 := count_le (by omega)

end Race

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.Amortization.final_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.final_append

/-- info: 'MinervaOrder.Amortization.spend_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.spend_append

/-- info: 'MinervaOrder.Amortization.conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.conservation

/-- info: 'MinervaOrder.Amortization.advance_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.advance_add

/-- info: 'MinervaOrder.Amortization.merge_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.merge_cert

/-- info: 'MinervaOrder.Amortization.floor_erase_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.floor_erase_prefix

/-- info: 'MinervaOrder.Amortization.floor_erase_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.floor_erase_outside

/-- info: 'MinervaOrder.Amortization.remove_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.remove_cert

/-- info: 'MinervaOrder.Amortization.remove_parks_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.remove_parks_prefix

/-- info: 'MinervaOrder.Amortization.floor_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.floor_singleton

/-- info: 'MinervaOrder.Amortization.excess_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.excess_singleton

/-- info: 'MinervaOrder.Amortization.excess_singleton_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.excess_singleton_one

/-- info: 'MinervaOrder.Amortization.floor_Icc_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.floor_Icc_of_two_le

/-- info: 'MinervaOrder.Amortization.excess_Icc_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.excess_Icc_of_two_le

/-- info: 'MinervaOrder.Amortization.excess_Icc_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.excess_Icc_one

/-- info: 'MinervaOrder.Amortization.step_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.step_cert

/-- info: 'MinervaOrder.Amortization.session_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.session_ledger

/-- info: 'MinervaOrder.Amortization.session_work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.session_work_le

/-- info: 'MinervaOrder.Amortization.session_release_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.session_release_le

/-- info: 'MinervaOrder.Amortization.session_potential_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.session_potential_le

/-- info: 'MinervaOrder.Amortization.spend_charge_merges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.spend_charge_merges

/-- info: 'MinervaOrder.Amortization.merge_session' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.merge_session

/-- info: 'MinervaOrder.Amortization.floor_fails_sign_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.floor_fails_sign_test

/-- info: 'MinervaOrder.Amortization.final_merges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.final_merges

/-- info: 'MinervaOrder.Amortization.foldl_union_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.foldl_union_perm

/-- info: 'MinervaOrder.Amortization.session_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.session_invariant

/-- info: 'MinervaOrder.Amortization.work_depends_on_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.work_depends_on_schedule

/-- info: 'MinervaOrder.Amortization.foldl_union_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.foldl_union_start

/-- info: 'MinervaOrder.Amortization.MergeTree.eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.MergeTree.eval_eq

/-- info: 'MinervaOrder.Amortization.MergeTree.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.MergeTree.ledger

/-- info: 'MinervaOrder.Amortization.MergeTree.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.MergeTree.invariant

/-- info: 'MinervaOrder.Amortization.excess_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.excess_eq_zero_iff

/-- info: 'MinervaOrder.Amortization.release_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.release_free_iff

/-- info: 'MinervaOrder.Amortization.release_free_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.release_free_of_disjoint

/-- info: 'MinervaOrder.Amortization.release_free_overlap_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.release_free_overlap_witness

/-- info: 'MinervaOrder.Amortization.releaseSum_eq_spend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.releaseSum_eq_spend

/-- info: 'MinervaOrder.Amortization.excess_inter_add_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.excess_inter_add_min

/-- info: 'MinervaOrder.Amortization.releaseSum_add_creditSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.releaseSum_add_creditSum

/-- info: 'MinervaOrder.Amortization.overlapSum_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.overlapSum_ledger

/-- info: 'MinervaOrder.Amortization.overlapSum_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.overlapSum_invariant

/-- info: 'MinervaOrder.Amortization.creditAt_of_floor_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.creditAt_of_floor_ge

/-- info: 'MinervaOrder.Amortization.creditAt_add_failedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.creditAt_add_failedAt

/-- info: 'MinervaOrder.Amortization.count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.count_le

/-- info: 'MinervaOrder.Amortization.creditSum_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.creditSum_levels

/-- info: 'MinervaOrder.Amortization.blockers_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.blockers_levels

/-- info: 'MinervaOrder.Amortization.creditSum_add_failCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.creditSum_add_failCount

/-- info: 'MinervaOrder.Amortization.release_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.release_normal_form

/-- info: 'MinervaOrder.Amortization.release_le_iff_failCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.release_le_iff_failCount_le

/-- info: 'MinervaOrder.Amortization.Icc_one_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Icc_one_inter

/-- info: 'MinervaOrder.Amortization.Icc_one_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Icc_one_union

/-- info: 'MinervaOrder.Amortization.releaseSum_eq_zero_of_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.releaseSum_eq_zero_of_prefixes

/-- info: 'MinervaOrder.Amortization.prefix_frames_need_prefix_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.prefix_frames_need_prefix_start

/-- info: 'MinervaOrder.Amortization.creditSum_eq_zero_of_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.creditSum_eq_zero_of_flat

/-- info: 'MinervaOrder.Amortization.releaseSum_eq_overlapSum_of_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.releaseSum_eq_overlapSum_of_flat

/-- info: 'MinervaOrder.Amortization.spend_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.spend_zero

/-- info: 'MinervaOrder.Amortization.frame_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.frame_trace

/-- info: 'MinervaOrder.Amortization.conversation_ledger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.conversation_ledger

/-- info: 'MinervaOrder.Amortization.conversation_work_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.conversation_work_le

/-- info: 'MinervaOrder.Amortization.conversation_release_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.conversation_release_le

/-- info: 'MinervaOrder.Amortization.session_conversation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.session_conversation

/-- info: 'MinervaOrder.Amortization.repeated_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.repeated_spec

/-- info: 'MinervaOrder.Amortization.lowUnion_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.lowUnion_perm

/-- info: 'MinervaOrder.Amortization.subset_lowUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.subset_lowUnion

/-- info: 'MinervaOrder.Amortization.lowUnion_cons_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.lowUnion_cons_low

/-- info: 'MinervaOrder.Amortization.lowUnion_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.lowUnion_eq_self

/-- info: 'MinervaOrder.Amortization.Forced_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Forced_perm

/-- info: 'MinervaOrder.Amortization.failedAt_eq_zero_of_floor_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failedAt_eq_zero_of_floor_ge

/-- info: 'MinervaOrder.Amortization.failedAt_eq_zero_of_all_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failedAt_eq_zero_of_all_low

/-- info: 'MinervaOrder.Amortization.failedAt_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failedAt_le_one

/-- info: 'MinervaOrder.Amortization.failedAt_of_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failedAt_of_forced

/-- info: 'MinervaOrder.Amortization.byFloor_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.byFloor_perm

/-- info: 'MinervaOrder.Amortization.byFloor_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.byFloor_pairwise

/-- info: 'MinervaOrder.Amortization.failedAt_eq_zero_of_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failedAt_eq_zero_of_sorted

/-- info: 'MinervaOrder.Amortization.failedAt_byFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failedAt_byFloor

/-- info: 'MinervaOrder.Amortization.failCount_byFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failCount_byFloor

/-- info: 'MinervaOrder.Amortization.forcedLevels_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.forcedLevels_card_le

/-- info: 'MinervaOrder.Amortization.forcedLevels_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.forcedLevels_perm

/-- info: 'MinervaOrder.Amortization.failCount_byFloor_le_of_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failCount_byFloor_le_of_perm

/-- info: 'MinervaOrder.Amortization.failCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failCount_le

/-- info: 'MinervaOrder.Amortization.failedAt_max_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failedAt_max_first

/-- info: 'MinervaOrder.Amortization.failCount_max_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.failCount_max_first

/-- info: 'MinervaOrder.Amortization.swap_moves_failCount_beyond_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.swap_moves_failCount_beyond_one

end Amortization

end MinervaOrder
