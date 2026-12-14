import Minerva.Affect.TrajectoryMint

/-!
# Supply grades: an owned counter per namespace

This module puts the name supply of `Minerva.Affect.TrajectoryMint` into the grade. Labels are
pairs `(s, i)` of a namespace and an index.

* `Grade` has owners `Finset (σ × ℕ)` and a supply `σ → Option ℕ`. `Grade.Valid`: every owner of a
  namespace with a counter lies below the counter. `Grade.tail` is the set of indices at or above
  a counter. `Grade.expose` is owners together with the tail.
* `Grade.Compat` is a finite check: disjoint owners, no namespace with two supplies, and the
  owners of each side below the counters of the other side. `compat_iff_disjoint`: it is the
  disjointness of the two exposures. `Grade.comp` is the partial composition. It is commutative
  and cancellative under `Compat`, associative, has the unit `Grade.unit`, and keeps validity.
* `SupSig S` is a minting signature over a base `Sig`: the base actions and `alloc s n`. The
  action `alloc s n` needs the counter `s ↦ n`, mints `(s, n)` and moves the counter to `n + 1`.
  So every minting action names its supply. `SupSig.srun` is the step rule on grades.
* Freshness is a theorem of validity. `srun_valid`, `srun_minted_tail` (minted labels come from
  the tail of the start supply), `srun_minted_frame` (so no compatible frame owns one),
  `srun_mint_once` (no label is minted twice along a path).
* Accounting. `srun_partition` (from the landed `MintSig.mint_partition`) and
  `srun_prefix_partition` (its own induction): `H₀ ⊎ Mint(p) = Hⱼ ⊎ Trans(p) ⊎ Cons(p)`.
* Frame. `srun_frame`: a frame compatible with the start grade lifts the run with the same word,
  the result is the composition with the frame, and the frame stays compatible. There is no
  additional run-dependent freshness premise.
* Bridge. `srun_mrun`: a supply run is a run of `MintSig.mrun`. `srun_mrun_frame` instantiates the
  landed `MintSig.mrun_frame` at `SupSig S` and discharges its hypothesis
  `Disjoint (mintedOf w) F` from `Compat`.
* Exposure. `step_expose`: on exposures a step removes the dropped labels and adds nothing.

`Compat` is an `abbrev` of bounded checks. For a finite `σ` it is decidable, and `decide` runs
it.

Pins. `at_counter_incompatible` (the situation of `mint_frame_fails`), `same_space_not_compat`
and `one_space_pin`, `below_counter_frame`, `tail_necessary` (S2: a frame owner at or above the
counter is minted by a run of allocations, so the framed seen-set run fails),
`live_only_bind_not_closed` (N2).

Register Q112. `alloc_same_exposure`: an allocation changes the owners and keeps the exposure.
So exposure forgets whether a label is reserved or live.

Non-claims. No answer object over supply grades. No interval supply. No transport of a supply.
-/

namespace Minerva.Affect.Trajectory

universe u

variable {σ : Type u} [DecidableEq σ]

/-! ## Grades and compatibility -/

/-- A supply grade: owners and an optional counter per namespace. -/
@[ext]
structure Grade (σ : Type u) : Type u where
  /-- The live owners. -/
  owners : Finset (σ × ℕ)
  /-- The counter of each namespace, if the grade holds its supply. -/
  supply : σ → Option ℕ

namespace Grade

/-- The index `i` lies below the counter `c`. No counter bounds nothing. -/
abbrev Below (c : Option ℕ) (i : ℕ) : Prop := ∀ n ∈ c, i < n

/-- Every owner of a namespace with a counter lies below the counter. -/
abbrev Valid (g : Grade σ) : Prop := ∀ l ∈ g.owners, Below (g.supply l.1) l.2

/-- The labels at or above a counter: the labels that the supply can issue. -/
def tail (c : σ → Option ℕ) : Set (σ × ℕ) := {l | ∃ n ∈ c l.1, n ≤ l.2}

/-- The exposure of a grade: its owners and the tail of its supply. -/
def expose (g : Grade σ) : Set (σ × ℕ) := ↑g.owners ∪ tail g.supply

/-- Finite compatibility: disjoint owners, no namespace with two supplies, and the owners of each
side below the counters of the other side. -/
abbrev Compat (g f : Grade σ) : Prop :=
  Disjoint g.owners f.owners ∧ (∀ s, g.supply s = none ∨ f.supply s = none) ∧
    (∀ l ∈ f.owners, Below (g.supply l.1) l.2) ∧ (∀ l ∈ g.owners, Below (f.supply l.1) l.2)

/-- The composition: union of owners and of supplies. It is meaningful under `Compat`. -/
def comp (g f : Grade σ) : Grade σ := ⟨g.owners ∪ f.owners, fun s => (g.supply s).or (f.supply s)⟩

/-- The unit: no owner and no supply. -/
def unit : Grade σ := ⟨∅, fun _ => none⟩

omit [DecidableEq σ] in
theorem mem_tail {c : σ → Option ℕ} {l : σ × ℕ} : l ∈ tail c ↔ ∃ n ∈ c l.1, n ≤ l.2 := Iff.rfl

omit [DecidableEq σ] in
theorem mem_expose {g : Grade σ} {l : σ × ℕ} :
    l ∈ expose g ↔ l ∈ g.owners ∨ ∃ n ∈ g.supply l.1, n ≤ l.2 := Iff.rfl

omit [DecidableEq σ] in
theorem below_iff_not_tail {c : σ → Option ℕ} {l : σ × ℕ} : Below (c l.1) l.2 ↔ l ∉ tail c := by
  simp only [Below, mem_tail, not_exists, not_and, not_le]

omit [DecidableEq σ] in
/-- A valid grade owns no label of its tail. -/
theorem Valid.disjoint_tail {g : Grade σ} (hg : g.Valid) : Disjoint (↑g.owners) (tail g.supply) :=
  Set.disjoint_left.mpr fun l hl => below_iff_not_tail.mp (hg l hl)

omit [DecidableEq σ] in
/-- `Compat` is the disjointness of the exposures. -/
theorem compat_iff_disjoint {g f : Grade σ} : Compat g f ↔ Disjoint (expose g) (expose f) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine Set.disjoint_left.mpr fun l hg hf => ?_
    rcases mem_expose.mp hg with hg | ⟨n, hn, hnl⟩ <;>
      rcases mem_expose.mp hf with hf | ⟨m, hm, hml⟩
    · exact Finset.disjoint_left.mp h1 hg hf
    · exact absurd (h4 l hg m hm) (Nat.not_lt.mpr hml)
    · exact absurd (h3 l hf n hn) (Nat.not_lt.mpr hnl)
    · rcases h2 l.1 with h | h
      · simp [h] at hn
      · simp [h] at hm
  · intro h
    have hx : ∀ l, l ∈ expose g → l ∉ expose f := fun l hl => Set.disjoint_left.mp h hl
    refine ⟨Finset.disjoint_left.mpr fun l hg hf => hx l (Or.inl hg) (Or.inl hf), fun s => ?_,
      fun l hl n hn => ?_, fun l hl n hn => ?_⟩
    · cases hgs : g.supply s with
      | none => exact Or.inl rfl
      | some n =>
        cases hfs : f.supply s with
        | none => exact Or.inr rfl
        | some m =>
          exact absurd (Or.inr ⟨m, hfs, Nat.le_add_left m n⟩ : (s, n + m) ∈ expose f)
            (hx (s, n + m) (Or.inr ⟨n, hgs, Nat.le_add_right n m⟩))
    · by_contra hc
      exact hx l (Or.inr ⟨n, hn, Nat.not_lt.mp hc⟩) (Or.inl hl)
    · by_contra hc
      exact hx l (Or.inl hl) (Or.inr ⟨n, hn, Nat.not_lt.mp hc⟩)

omit [DecidableEq σ] in
theorem compat_symm {g f : Grade σ} (h : Compat g f) : Compat f g :=
  ⟨h.1.symm, fun s => (h.2.1 s).symm, h.2.2.2, h.2.2.1⟩

omit [DecidableEq σ] in
theorem compat_unit (g : Grade σ) : Compat g unit :=
  ⟨Finset.disjoint_empty_right _, fun _ => Or.inr rfl, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ _ _ h => by simp [unit] at h⟩

theorem comp_unit (g : Grade σ) : comp g unit = g := by
  ext <;> simp [comp, unit]

theorem unit_comp (g : Grade σ) : comp unit g = g := by
  ext <;> simp [comp, unit]

/-- Composition is commutative under `Compat`. -/
theorem comp_comm {g f : Grade σ} (h : Compat g f) : comp g f = comp f g := by
  ext1
  · exact Finset.union_comm _ _
  · funext s
    simp only [comp]
    rcases h.2.1 s with h' | h' <;> simp [h']

/-- Composition is associative. -/
theorem comp_assoc (g f k : Grade σ) : comp (comp g f) k = comp g (comp f k) := by
  ext1
  · exact Finset.union_assoc _ _ _
  · funext s
    exact Option.or_assoc

/-- Under `Compat` the exposure of a composition is the union of the exposures. -/
theorem expose_comp {g f : Grade σ} (h : Compat g f) : expose (comp g f) = expose g ∪ expose f := by
  ext l
  simp only [mem_expose, Set.mem_union, comp, Finset.mem_union]
  rcases h.2.1 l.1 with h' | h'
  · simp only [h', Option.none_or, Option.mem_def, reduceCtorEq, false_and, exists_false,
      or_false]
    grind
  · simp only [h', Option.or_none, Option.mem_def, reduceCtorEq, false_and, exists_false,
      or_false]
    grind

/-- Partial associativity: both bracketings are defined together. -/
theorem compat_assoc {g f k : Grade σ} :
    Compat g f ∧ Compat (comp g f) k ↔ Compat f k ∧ Compat g (comp f k) := by
  simp only [compat_iff_disjoint]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← compat_iff_disjoint] at h1
    rw [expose_comp h1, Set.disjoint_union_left] at h2
    have h3 : Compat f k := compat_iff_disjoint.mpr h2.2
    refine ⟨h2.2, ?_⟩
    rw [expose_comp h3, Set.disjoint_union_right]
    exact ⟨compat_iff_disjoint.mp h1, h2.1⟩
  · rintro ⟨h1, h2⟩
    rw [← compat_iff_disjoint] at h1
    rw [expose_comp h1, Set.disjoint_union_right] at h2
    have h3 : Compat g f := compat_iff_disjoint.mpr h2.1
    refine ⟨h2.1, ?_⟩
    rw [expose_comp h3, Set.disjoint_union_left]
    exact ⟨h2.2, compat_iff_disjoint.mp h1⟩

/-- Cancellation: a compatible composition determines its second factor. -/
theorem comp_cancel {g f f' : Grade σ} (h : Compat g f) (h' : Compat g f')
    (he : comp g f = comp g f') : f = f' := by
  have ho := congrArg Grade.owners he
  have hs := congrArg Grade.supply he
  simp only [comp] at ho hs
  ext1
  · ext l
    have hl := congrArg (l ∈ ·) ho
    have d1 : l ∈ g.owners → l ∉ f.owners := fun hl => Finset.disjoint_left.mp h.1 hl
    have d2 : l ∈ g.owners → l ∉ f'.owners := fun hl => Finset.disjoint_left.mp h'.1 hl
    simp only [Finset.mem_union, eq_iff_iff] at hl
    tauto
  · funext s
    have hs' := congrFun hs s
    cases hg : g.supply s with
    | none => simpa [hg] using hs'
    | some n =>
      rcases h.2.1 s with h1 | h1
      · simp [hg] at h1
      rcases h'.2.1 s with h2 | h2
      · simp [hg] at h2
      rw [h1, h2]

omit [DecidableEq σ] in
/-- The unit is valid. -/
theorem valid_unit : (unit : Grade σ).Valid := fun _ h => absurd h (Finset.notMem_empty _)

/-- Composition keeps validity. -/
theorem valid_comp {g f : Grade σ} (hg : g.Valid) (hf : f.Valid) (h : Compat g f) :
    (comp g f).Valid := by
  intro l hl n hn
  simp only [comp, Finset.mem_union] at hl hn
  rcases hl with hl | hl
  · cases hgs : g.supply l.1 with
    | none =>
      rw [hgs, Option.none_or] at hn
      exact h.2.2.2 l hl n hn
    | some m =>
      rw [hgs, Option.some_or] at hn
      exact hg l hl n (hgs.trans hn)
  · cases hgs : g.supply l.1 with
    | none =>
      rw [hgs, Option.none_or] at hn
      exact hf l hl n hn
    | some m =>
      rw [hgs, Option.some_or] at hn
      exact h.2.2.1 l hl n (hgs.trans hn)

omit [DecidableEq σ] in
/-- Two supplies of one namespace never compose. -/
theorem same_space_not_compat {g f : Grade σ} {s : σ} {n m : ℕ} (hg : g.supply s = some n)
    (hf : f.supply s = some m) : ¬ Compat g f := fun h => by
  rcases h.2.1 s with h' | h'
  · simp [hg] at h'
  · simp [hf] at h'

end Grade


/-! ## The ledger step with minting -/

omit [DecidableEq σ] in
/-- One enabled minting step keeps the ledger a partition when its mint is fresh. -/
theorem Partition3.mint_step {L : Type u} [DecidableEq L] {M : MintSig L} {V K X D : Finset L}
    {a : M.Act} (hP : Partition3 V K X D) (ha : M.req a ⊆ K) (hm : Disjoint (M.mint a) V) :
    Partition3 (V ∪ M.mint a) ((K \ M.drop a) ∪ M.mint a) (X ∪ M.transfer a)
      (D ∪ M.consume a) := by
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩ <;>
  · have h1 := hP.cover l
    have h2 := hP.ab l
    have h3 := hP.ac l
    have h4 := hP.bc l
    have h5 : l ∈ M.consume a → l ∈ K := fun h => ha (M.consume_sub a h)
    have h6 : l ∈ M.transfer a → l ∈ K := fun h => ha (M.transfer_sub a h)
    have h7 : l ∈ M.consume a → l ∉ M.transfer a := fun h =>
      Finset.disjoint_left.mp (M.disjoint a) h
    have h8 : l ∈ M.mint a → l ∉ V := fun h => Finset.disjoint_left.mp hm h
    simp only [Sig.drop, Finset.mem_sdiff, Finset.mem_union] at h1 ⊢
    grind

/-! ## The supply signature and its step rule -/

/-- The actions of a supply signature: the base actions, and `alloc s n`, which takes index `n`
from the supply of namespace `s`. -/
inductive SupAct (A : Type u) (σ : Type u) : Type u
  | base (a : A)
  | alloc (s : σ) (n : ℕ)

/-- The supply signature over a base signature `S`. Base actions mint nothing. `alloc s n` needs
nothing live and mints `(s, n)`. -/
def SupSig (S : Sig (σ × ℕ)) : MintSig (σ × ℕ) where
  Act := SupAct S.Act σ
  req a := match a with
    | .base b => S.req b
    | .alloc _ _ => ∅
  consume a := match a with
    | .base b => S.consume b
    | .alloc _ _ => ∅
  transfer a := match a with
    | .base b => S.transfer b
    | .alloc _ _ => ∅
  disjoint a := match a with
    | .base b => S.disjoint b
    | .alloc _ _ => Finset.disjoint_empty_left _
  consume_sub a := match a with
    | .base b => S.consume_sub b
    | .alloc _ _ => Finset.empty_subset _
  transfer_sub a := match a with
    | .base b => S.transfer_sub b
    | .alloc _ _ => Finset.empty_subset _
  mint a := match a with
    | .base _ => ∅
    | .alloc s n => {(s, n)}

namespace SupSig

open Grade

variable (S : Sig (σ × ℕ))

/-- One step on grades. A base action runs when its support is live and removes what it drops.
`alloc s n` runs when the counter of `s` is `n`. It adds `(s, n)` and moves the counter to
`n + 1`. There is no freshness check: freshness is a theorem of validity. -/
def step (g : Grade σ) : (SupSig S).Act → Option (Grade σ)
  | .base b => if S.req b ⊆ g.owners then some ⟨g.owners \ S.drop b, g.supply⟩ else none
  | .alloc s n =>
    if g.supply s = some n then
      some ⟨g.owners ∪ {(s, n)}, Function.update g.supply s (some (n + 1))⟩
    else none

/-- The step rule on words. -/
def srun : Grade σ → List (SupSig S).Act → Option (Grade σ)
  | g, [] => some g
  | g, a :: w => (step S g a).bind fun g' => srun g' w

/-- A supply path from `g` to `g'`. -/
abbrev SPath (g g' : Grade σ) : Type u := {w : List (SupSig S).Act // srun S g w = some g'}

variable {S}

theorem srun_cons {g g' : Grade σ} {a : (SupSig S).Act} {w : List (SupSig S).Act} :
    srun S g (a :: w) = some g' ↔ ∃ g₁, step S g a = some g₁ ∧ srun S g₁ w = some g' := by
  simp only [srun, Option.bind_eq_some_iff]

theorem srun_append (g : Grade σ) (w v : List (SupSig S).Act) :
    srun S g (w ++ v) = (srun S g w).bind fun g' => srun S g' v := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    simp only [List.cons_append, srun, ih, Option.bind_assoc]

/-- The step is the step of the landed minting signature on owners. -/
theorem step_owners {g g₁ : Grade σ} {a : (SupSig S).Act} (h : step S g a = some g₁) :
    (SupSig S).req a ⊆ g.owners ∧
      g₁.owners = (g.owners \ (SupSig S).drop a) ∪ (SupSig S).mint a := by
  cases a with
  | base b =>
    simp only [step] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨hr, ?_⟩
    change g.owners \ S.drop b = (g.owners \ (S.consume b ∪ S.transfer b)) ∪ ∅
    rw [Finset.union_empty]
    rfl
  | alloc s n =>
    simp only [step] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨Finset.empty_subset _, ?_⟩
    change g.owners ∪ {(s, n)} = (g.owners \ (∅ ∪ ∅)) ∪ {(s, n)}
    simp

/-- A step keeps every counter or moves one counter up. -/
theorem step_tail_sub {g g₁ : Grade σ} {a : (SupSig S).Act} (h : step S g a = some g₁) :
    tail g₁.supply ⊆ tail g.supply := by
  cases a with
  | base b =>
    simp only [step] at h
    split_ifs at h
    simp only [Option.some.injEq] at h
    subst h
    exact subset_rfl
  | alloc s n =>
    simp only [step] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst h
    rintro ⟨t, i⟩ ⟨m, hm, hmi⟩
    by_cases ht : t = s
    · subst ht
      simp only [Function.update_self, Option.mem_def, Option.some.injEq] at hm
      exact ⟨n, hr, by simp only at hmi ⊢; omega⟩
    · simp only [Function.update_of_ne ht] at hm
      exact ⟨m, hm, hmi⟩

/-- The label that a step mints lies in the tail of the old supply and outside the tail of the
new supply. -/
theorem step_mint_tail {g g₁ : Grade σ} {a : (SupSig S).Act} (h : step S g a = some g₁) :
    ↑((SupSig S).mint a) ⊆ tail g.supply ∧ Disjoint (↑((SupSig S).mint a)) (tail g₁.supply) := by
  cases a with
  | base b =>
    rw [show (SupSig S).mint (.base b) = ∅ from rfl]
    simp
  | alloc s n =>
    simp only [step] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst h
    rw [show (SupSig S).mint (.alloc s n) = {(s, n)} from rfl]
    simp only [Finset.coe_singleton, Set.singleton_subset_iff, Set.disjoint_singleton_left]
    refine ⟨⟨n, hr, le_rfl⟩, ?_⟩
    rintro ⟨m, hm, hmn⟩
    simp only [Function.update_self, Option.mem_def, Option.some.injEq] at hm
    simp only at hmn
    omega

/-- A step keeps validity. -/
theorem step_valid {g g₁ : Grade σ} {a : (SupSig S).Act} (hg : g.Valid)
    (h : step S g a = some g₁) : g₁.Valid := by
  cases a with
  | base b =>
    simp only [step] at h
    split_ifs at h
    simp only [Option.some.injEq] at h
    subst h
    exact fun l hl => hg l (Finset.mem_sdiff.mp hl).1
  | alloc s n =>
    simp only [step] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst h
    rintro ⟨t, i⟩ hl m hm
    simp only [Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq] at hl
    by_cases ht : t = s
    · subst ht
      simp only [Function.update_self, Option.mem_def, Option.some.injEq] at hm
      subst hm
      rcases hl with hl | ⟨_, rfl⟩
      · have := hg _ hl n hr
        simp only at this ⊢
        omega
      · simp
    · simp only [Function.update_of_ne ht] at hm
      rcases hl with hl | ⟨h1, _⟩
      · exact hg _ hl m hm
      · exact absurd h1 ht

/-- L1 on exposures: a step removes the dropped labels and adds nothing. -/
theorem step_expose {g g₁ : Grade σ} {a : (SupSig S).Act} (hg : g.Valid)
    (h : step S g a = some g₁) : expose g₁ = expose g \ ↑((SupSig S).drop a) := by
  cases a with
  | base b =>
    simp only [step] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst h
    have hd := Set.disjoint_left.mp hg.disjoint_tail
    ext l
    have h1 : l ∈ S.drop b → l ∈ g.owners := fun hl => hr (S.drop_sub b hl)
    have h2 := hd (a := l)
    change l ∈ (↑(g.owners \ S.drop b) ∪ tail g.supply : Set (σ × ℕ)) ↔
      l ∈ (↑g.owners ∪ tail g.supply : Set (σ × ℕ)) \ ↑(S.consume b ∪ S.transfer b)
    simp only [Set.mem_union, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at h2 ⊢
    simp only [Sig.drop] at h1
    tauto
  | alloc s n =>
    simp only [step] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst h
    change (↑(g.owners ∪ {(s, n)}) ∪ tail _ : Set (σ × ℕ)) =
      (↑g.owners ∪ tail g.supply) \ ↑((∅ : Finset (σ × ℕ)) ∪ ∅)
    ext ⟨t, i⟩
    simp only [Finset.union_empty, Finset.coe_empty, Set.sdiff_empty, Set.mem_union,
      Finset.coe_union, Finset.coe_singleton, Set.mem_singleton_iff, Finset.mem_coe, mem_tail,
      Prod.mk.injEq, Option.mem_def]
    by_cases ht : t = s
    · subst ht
      simp only [Function.update_self, Option.some.injEq, true_and, hr, exists_eq_left']
      have : i = n ∨ n + 1 ≤ i ↔ n ≤ i := by omega
      rw [or_assoc, this]
    · simp only [Function.update_of_ne ht, ht, false_and, or_false]

theorem srun_valid {g g' : Grade σ} {w : List (SupSig S).Act} (hg : g.Valid)
    (h : srun S g w = some g') : g'.Valid := by
  induction w generalizing g with
  | nil =>
    simp only [srun, Option.some.injEq] at h
    exact h ▸ hg
  | cons a w ih =>
    obtain ⟨g₁, h₁, hw⟩ := srun_cons.mp h
    exact ih (step_valid hg h₁) hw

theorem srun_tail_sub {g g' : Grade σ} {w : List (SupSig S).Act} (h : srun S g w = some g') :
    tail g'.supply ⊆ tail g.supply := by
  induction w generalizing g with
  | nil =>
    simp only [srun, Option.some.injEq] at h
    exact h ▸ subset_rfl
  | cons a w ih =>
    obtain ⟨g₁, h₁, hw⟩ := srun_cons.mp h
    exact (ih hw).trans (step_tail_sub h₁)

theorem srun_expose {g g' : Grade σ} {w : List (SupSig S).Act} (hg : g.Valid)
    (h : srun S g w = some g') : expose g' ⊆ expose g := by
  induction w generalizing g with
  | nil =>
    simp only [srun, Option.some.injEq] at h
    exact h ▸ subset_rfl
  | cons a w ih =>
    obtain ⟨g₁, h₁, hw⟩ := srun_cons.mp h
    exact (ih (step_valid hg h₁) hw).trans ((step_expose hg h₁).symm ▸ Set.sdiff_subset)

/-! ## Freshness -/

theorem mintedOf_cons (a : (SupSig S).Act) (w : List (SupSig S).Act) :
    (SupSig S).mintedOf (a :: w) = (SupSig S).mint a ∪ (SupSig S).mintedOf w := rfl

/-- Every minted label comes from the tail of the start supply. -/
theorem srun_minted_tail {g g' : Grade σ} {w : List (SupSig S).Act} (h : srun S g w = some g') :
    ↑((SupSig S).mintedOf w) ⊆ tail g.supply := by
  induction w generalizing g with
  | nil => simp [MintSig.mintedOf]
  | cons a w ih =>
    obtain ⟨g₁, h₁, hw⟩ := srun_cons.mp h
    rw [mintedOf_cons, Finset.coe_union]
    exact Set.union_subset (step_mint_tail h₁).1 ((ih hw).trans (step_tail_sub h₁))

/-- Every minted label lies outside the tail of the final supply. -/
theorem srun_minted_off {g g' : Grade σ} {w : List (SupSig S).Act} (h : srun S g w = some g') :
    Disjoint (↑((SupSig S).mintedOf w)) (tail g'.supply) := by
  induction w generalizing g with
  | nil => simp [MintSig.mintedOf]
  | cons a w ih =>
    obtain ⟨g₁, h₁, hw⟩ := srun_cons.mp h
    rw [mintedOf_cons, Finset.coe_union, Set.disjoint_union_left]
    exact ⟨Set.disjoint_of_subset_right (srun_tail_sub hw) (step_mint_tail h₁).2, ih hw⟩

/-- No minted label is a start owner. -/
theorem srun_minted_fresh {g g' : Grade σ} {w : List (SupSig S).Act} (hg : g.Valid)
    (h : srun S g w = some g') : Disjoint g.owners ((SupSig S).mintedOf w) := by
  rw [← Finset.disjoint_coe]
  exact Set.disjoint_of_subset_right (srun_minted_tail h) hg.disjoint_tail

/-- No minted label is owned by a compatible frame. -/
theorem srun_minted_frame {g g' f : Grade σ} {w : List (SupSig S).Act} (hc : Compat g f)
    (h : srun S g w = some g') : Disjoint ((SupSig S).mintedOf w) f.owners := by
  rw [← Finset.disjoint_coe]
  refine Set.disjoint_of_subset_left (srun_minted_tail h) (Set.disjoint_right.mpr ?_)
  intro l hl ht
  exact below_iff_not_tail.mp (hc.2.2.1 l hl) ht

/-- No label is minted twice along a path. -/
theorem srun_mint_once {g g' : Grade σ} {w₁ w₂ : List (SupSig S).Act}
    (h : srun S g (w₁ ++ w₂) = some g') :
    Disjoint ((SupSig S).mintedOf w₁) ((SupSig S).mintedOf w₂) := by
  rw [srun_append, Option.bind_eq_some_iff] at h
  obtain ⟨g₁, h₁, h₂⟩ := h
  rw [← Finset.disjoint_coe]
  exact Set.disjoint_of_subset_right (srun_minted_tail h₂) (srun_minted_off h₁)


/-! ## The bridge to the landed minting step -/

/-- A supply run is a run of `MintSig.mrun` from any seen set that contains the start owners and
lies outside the start tail. The seen set grows by the minted labels. -/
theorem srun_mrun {g g' : Grade σ} {w : List (SupSig S).Act} (h : srun S g w = some g')
    {V : Finset (σ × ℕ)} (hV : g.owners ⊆ V) (hd : Disjoint (↑V) (tail g.supply)) :
    (SupSig S).mrun (g.owners, V) w = some (g'.owners, V ∪ (SupSig S).mintedOf w) := by
  induction w generalizing g V with
  | nil =>
    simp only [srun, Option.some.injEq] at h
    subst h
    simp [MintSig.mrun, MintSig.mintedOf]
  | cons a w ih =>
    obtain ⟨g₁, h₁, hw⟩ := srun_cons.mp h
    obtain ⟨hreq, hown⟩ := step_owners h₁
    obtain ⟨hmt, hmo⟩ := step_mint_tail h₁
    have hmV : (SupSig S).mint a ∩ V = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty, ← Finset.disjoint_coe]
      exact Set.disjoint_of_subset_left hmt hd.symm
    simp only [MintSig.mrun, if_pos (And.intro hreq hmV)]
    rw [← hown, mintedOf_cons, ← Finset.union_assoc]
    refine ih hw ?_ ?_
    · rw [hown]
      exact Finset.union_subset_union (Finset.sdiff_subset.trans hV) subset_rfl
    · rw [Finset.coe_union, Set.disjoint_union_left]
      exact ⟨Set.disjoint_of_subset_right (step_tail_sub h₁) hd, hmo⟩

/-- The exact frame of the landed minting step for a supply run. This instantiates
`MintSig.mrun_frame` at `SupSig S`. Its hypothesis `Disjoint (mintedOf w) F` comes from `Compat`
(`srun_minted_frame`). -/
theorem srun_mrun_frame {g g' f : Grade σ} {w : List (SupSig S).Act} (hc : Compat g f)
    (h : srun S g w = some g') {V : Finset (σ × ℕ)} (hV : g.owners ⊆ V)
    (hd : Disjoint V f.owners) (ht : Disjoint (↑V) (tail g.supply)) :
    (SupSig S).mrun (g.owners ∪ f.owners, V ∪ f.owners) w =
      some (g'.owners ∪ f.owners, (V ∪ (SupSig S).mintedOf w) ∪ f.owners) :=
  MintSig.mrun_frame (SupSig S) w hV hd (srun_minted_frame hc h) (srun_mrun h hV ht)

/-- `srun_mrun_frame` from the seen set of a valid root: the start owners. -/
theorem srun_mrun_frame_root {g g' f : Grade σ} {w : List (SupSig S).Act} (hg : g.Valid)
    (hc : Compat g f) (h : srun S g w = some g') :
    (SupSig S).mrun (g.owners ∪ f.owners, g.owners ∪ f.owners) w =
      some (g'.owners ∪ f.owners, (g.owners ∪ (SupSig S).mintedOf w) ∪ f.owners) :=
  srun_mrun_frame hc h subset_rfl hc.1 hg.disjoint_tail

/-! ## Accounting -/

/-- Terminal form, from the landed `MintSig.mint_partition`: the start owners and the minted
labels are disjoint, and together they are the disjoint union of the final owners, the
transferred labels and the consumed labels. -/
theorem srun_partition {g g' : Grade σ} {w : List (SupSig S).Act} (hg : g.Valid)
    (h : srun S g w = some g') :
    Disjoint g.owners ((SupSig S).mintedOf w) ∧
      Partition3 (g.owners ∪ (SupSig S).mintedOf w) g'.owners ((SupSig S).transferredOf w)
        ((SupSig S).consumedOf w) := by
  obtain ⟨_, hD, hP⟩ := (SupSig S).mint_partition w (srun_mrun h subset_rfl hg.disjoint_tail)
  exact ⟨hD, hP⟩

/-- Prefix form, by its own induction from the back: after every prefix of a supply path the
ledger `H₀ ⊎ Mint(p) = Hⱼ ⊎ Trans(p) ⊎ Cons(p)` holds. It does not use `srun_partition`. -/
theorem srun_prefix_partition {g g' : Grade σ} (τ : SPath S g g') (hg : g.Valid)
    (w₁ w₂ : List (SupSig S).Act) (h : τ.1 = w₁ ++ w₂) :
    ∃ g₁, srun S g w₁ = some g₁ ∧ Disjoint g.owners ((SupSig S).mintedOf w₁) ∧
      Partition3 (g.owners ∪ (SupSig S).mintedOf w₁) g₁.owners ((SupSig S).transferredOf w₁)
        ((SupSig S).consumedOf w₁) := by
  obtain ⟨w, hw⟩ := τ
  simp only at h
  subst h
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil =>
    refine ⟨g, rfl, by simp [MintSig.mintedOf], ?_⟩
    simp only [MintSig.mintedOf, List.foldr_nil, Finset.union_empty]
    exact ⟨fun l => by simp [Sig.transferredOf, Sig.consumedOf], fun l _ => by
      simp [Sig.transferredOf], fun l _ => by simp [Sig.consumedOf], fun l _ => by
      simp [Sig.consumedOf]⟩
  | append_singleton w₁ a ih =>
    rw [List.append_assoc, List.singleton_append] at hw
    obtain ⟨g₁, h₁, hD, hP⟩ := ih (a :: w₂) hw
    rw [srun_append, h₁, Option.bind_some] at hw
    obtain ⟨g₂, h₂, _⟩ := srun_cons.mp hw
    obtain ⟨hreq, hown⟩ := step_owners h₂
    have hmt := (step_mint_tail h₂).1
    have hm : Disjoint ((SupSig S).mint a) (g.owners ∪ (SupSig S).mintedOf w₁) := by
      rw [Finset.disjoint_union_right]
      refine ⟨?_, ?_⟩ <;> rw [← Finset.disjoint_coe]
      · exact Set.disjoint_of_subset_left (hmt.trans (srun_tail_sub h₁)) hg.disjoint_tail.symm
      · exact Set.disjoint_of_subset_left hmt (srun_minted_off h₁).symm
    have e1 : (SupSig S).mintedOf (w₁ ++ [a]) = (SupSig S).mintedOf w₁ ∪ (SupSig S).mint a := by
      rw [MintSig.mintedOf_append]
      simp [MintSig.mintedOf]
    have e2 : (SupSig S).transferredOf (w₁ ++ [a]) =
        (SupSig S).transferredOf w₁ ∪ (SupSig S).transfer a := by
      rw [Sig.transferredOf_append]
      simp [Sig.transferredOf]
    have e3 : (SupSig S).consumedOf (w₁ ++ [a]) =
        (SupSig S).consumedOf w₁ ∪ (SupSig S).consume a := by
      rw [Sig.consumedOf_append]
      simp [Sig.consumedOf]
    refine ⟨g₂, ?_, ?_, ?_⟩
    · rw [srun_append, h₁, Option.bind_some, srun, h₂, Option.bind_some]
      rfl
    · rw [e1, Finset.disjoint_union_right]
      exact ⟨hD, (Finset.disjoint_union_right.mp hm).1.symm⟩
    · rw [e1, e2, e3, hown, ← Finset.union_assoc]
      exact hP.mint_step hreq hm

/-! ## The frame law -/

/-- L2: a step lifts exactly by a compatible frame, and the frame stays compatible. -/
theorem step_frame {g g₁ f : Grade σ} {a : (SupSig S).Act} (hc : Compat g f)
    (h : step S g a = some g₁) : step S (comp g f) a = some (comp g₁ f) ∧ Compat g₁ f := by
  obtain ⟨hd, hdom, hfb, hgb⟩ := hc
  cases a with
  | base b =>
    simp only [step] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst h
    have hr' : S.req b ⊆ (comp g f).owners := hr.trans Finset.subset_union_left
    simp only [step, if_pos hr', Option.some.injEq]
    refine ⟨?_, Finset.disjoint_of_subset_left Finset.sdiff_subset hd, hdom, hfb,
      fun l hl => hgb l (Finset.mem_sdiff.mp hl).1⟩
    ext1
    · ext l
      have h1 : l ∈ S.drop b → l ∈ g.owners := fun hl => hr (S.drop_sub b hl)
      have h2 : l ∈ g.owners → l ∉ f.owners := fun hl => Finset.disjoint_left.mp hd hl
      simp only [comp, Finset.mem_sdiff, Finset.mem_union]
      grind
    · rfl
  | alloc s n =>
    simp only [step] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst h
    have hfs : f.supply s = none := by
      rcases hdom s with h' | h'
      · simp [hr] at h'
      · exact h'
    have hr' : (comp g f).supply s = some n := by simp [comp, hr]
    simp only [step, if_pos hr', Option.some.injEq]
    have hsn : (s, n) ∉ f.owners := fun hl => by
      have := hfb _ hl n hr
      simp at this
    refine ⟨?_, ?_, fun t => ?_, fun l hl => ?_, fun l hl => ?_⟩
    · ext1
      · simp only [comp]
        rw [Finset.union_assoc, Finset.union_comm f.owners, ← Finset.union_assoc]
      · funext t
        by_cases ht : t = s
        · subst ht
          simp [comp]
        · simp [comp, Function.update_of_ne ht]
    · rw [Finset.disjoint_union_left]
      exact ⟨hd, Finset.disjoint_singleton_left.mpr hsn⟩
    · by_cases ht : t = s
      · subst ht
        exact Or.inr hfs
      · simp only [Function.update_of_ne ht]
        exact hdom t
    · intro m hm
      dsimp only at hm
      by_cases ht : l.1 = s
      · rw [ht, Function.update_self, Option.mem_def, Option.some.injEq] at hm
        have := hfb l hl n (ht ▸ hr)
        omega
      · rw [Function.update_of_ne ht] at hm
        exact hfb l hl m hm
    · simp only [Finset.mem_union, Finset.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact hgb l hl
      · intro m hm
        simp [hfs] at hm

/-- The frame law: a frame compatible with the start grade lifts the run with the same word. The
result is the composition with the frame, and the frame stays compatible. There is no additional
run-dependent freshness premise. -/
theorem srun_frame {g g' f : Grade σ} {w : List (SupSig S).Act} (hc : Compat g f)
    (h : srun S g w = some g') : srun S (comp g f) w = some (comp g' f) ∧ Compat g' f := by
  induction w generalizing g with
  | nil =>
    simp only [srun, Option.some.injEq] at h
    subst h
    exact ⟨rfl, hc⟩
  | cons a w ih =>
    obtain ⟨g₁, h₁, hw⟩ := srun_cons.mp h
    obtain ⟨hs, hc₁⟩ := step_frame hc h₁
    exact ⟨srun_cons.mpr ⟨_, hs, (ih hc₁ hw).1⟩, (ih hc₁ hw).2⟩

/-- The frame law at every prefix: the framed prefix ends at the composition with the frame, and
the frame is compatible there. -/
theorem srun_frame_prefix {g g' f : Grade σ} {w₁ w₂ : List (SupSig S).Act} (hc : Compat g f)
    (h : srun S g (w₁ ++ w₂) = some g') :
    ∃ g₁, srun S g w₁ = some g₁ ∧ srun S (comp g f) w₁ = some (comp g₁ f) ∧ Compat g₁ f := by
  rw [srun_append, Option.bind_eq_some_iff] at h
  obtain ⟨g₁, h₁, _⟩ := h
  exact ⟨g₁, h₁, srun_frame hc h₁⟩

/-- A supply path lifted by a compatible frame. It has the same word. -/
def SPath.lift {g g' f : Grade σ} (τ : SPath S g g') (hc : Compat g f) :
    SPath S (comp g f) (comp g' f) :=
  ⟨τ.1, (srun_frame hc τ.2).1⟩

theorem SPath.lift_val {g g' f : Grade σ} (τ : SPath S g g') (hc : Compat g f) :
    (τ.lift hc).1 = τ.1 := rfl

/-- `m` successive allocations in namespace `s` from index `n`. -/
def allocs (s : σ) : ℕ → ℕ → List (SupSig S).Act
  | _, 0 => []
  | n, m + 1 => .alloc s n :: allocs s (n + 1) m

/-- The allocations from the counter run. -/
theorem srun_allocs {g : Grade σ} {s : σ} {n : ℕ} (m : ℕ) (hg : g.supply s = some n) :
    ∃ g', srun S g (allocs (S := S) s n m) = some g' := by
  induction m generalizing g n with
  | zero => exact ⟨g, rfl⟩
  | succ m ih =>
    have h₁ : step S g (.alloc s n) =
        some ⟨g.owners ∪ {(s, n)}, Function.update g.supply s (some (n + 1))⟩ := by
      simp [step, hg]
    obtain ⟨g', hg'⟩ := ih (g := ⟨g.owners ∪ {(s, n)}, Function.update g.supply s (some (n + 1))⟩)
      (n := n + 1) (by simp)
    exact ⟨g', srun_cons.mpr ⟨_, h₁, hg'⟩⟩

/-- The allocations from index `n` mint every index below `n + m`. -/
theorem mem_minted_allocs {s : σ} {n k : ℕ} (m : ℕ) (h1 : n ≤ k) (h2 : k < n + m) :
    (s, k) ∈ (SupSig S).mintedOf (allocs (S := S) s n m) := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    change (s, k) ∈ (SupSig S).mint (.alloc s n) ∪ (SupSig S).mintedOf (allocs (S := S) s (n + 1) m)
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_right _ (ih h (by omega))

/-- Q112 probe: exposure forgets the state of a label. An allocation changes the owners and keeps
the exposure. -/
theorem alloc_same_exposure {g : Grade σ} {s : σ} {n : ℕ} (hg : g.Valid)
    (hs : g.supply s = some n) :
    ∃ g₁, step S g (.alloc s n) = some g₁ ∧ expose g₁ = expose g ∧ (s, n) ∈ g₁.owners ∧
      (s, n) ∉ g.owners := by
  have h₁ : step S g (.alloc s n) =
      some ⟨g.owners ∪ {(s, n)}, Function.update g.supply s (some (n + 1))⟩ := by
    simp only [step, if_pos hs]
  refine ⟨_, h₁, ?_, by simp, fun h => ?_⟩
  · rw [step_expose hg h₁]
    change expose g \ ↑((∅ : Finset (σ × ℕ)) ∪ ∅) = expose g
    simp
  · have := hg _ h n hs
    simp at this

end SupSig

/-! ## Pins -/

/-- A seen label that a word mints stops the landed minting step. -/
theorem MintSig.mrun_none_of_seen {L : Type u} [DecidableEq L] (M : MintSig L) {K V : Finset L}
    {l : L} (w : List M.Act) (hl : l ∈ V) (hm : l ∈ M.mintedOf w) : M.mrun (K, V) w = none := by
  induction w generalizing K V with
  | nil => simp [MintSig.mintedOf] at hm
  | cons a w ih =>
    change l ∈ M.mint a ∪ M.mintedOf w at hm
    simp only [MintSig.mrun]
    split_ifs with hc
    · rcases Finset.mem_union.mp hm with h | h
      · have : l ∈ M.mint a ∩ V := Finset.mem_inter.mpr ⟨h, hl⟩
        simp [hc.2] at this
      · exact ih (Finset.mem_union_left _ hl) h
    · rfl

namespace Grade

/-- The supply that holds only namespace `s`, at counter `n`. -/
def supplyAt (s : σ) (n : ℕ) : σ → Option ℕ := Function.update (fun _ => none) s (some n)

omit [DecidableEq σ] in
/-- No supply. -/
def noSupply : σ → Option ℕ := fun _ => none

end Grade

open Grade SupSig

/-- The situation of `mint_frame_fails` in supply grades: the grade owns `(true, 0)` with counter
`1`, and the frame owns `(true, 1)`. `Compat` rejects the frame. The landed minting step mints
`(true, 1)` alone and fails with the frame. -/
theorem at_counter_incompatible :
    ¬ Compat (⟨{(true, 0)}, supplyAt true 1⟩ : Grade Bool) ⟨{(true, 1)}, noSupply⟩ ∧
      ((SupSig (ud : Sig (Bool × ℕ))).mrun ({(true, 0)}, {(true, 0)}) [.alloc true 1]).isSome
        = true ∧
      ((SupSig (ud : Sig (Bool × ℕ))).mrun ({(true, 0)} ∪ {(true, 1)}, {(true, 0)} ∪ {(true, 1)})
        [.alloc true 1]).isSome = false := by
  decide

/-- Two supplies of one namespace do not compose, even with unequal counters. Supplies of two
namespaces compose. -/
theorem one_space_pin :
    ¬ Compat (⟨∅, supplyAt true 0⟩ : Grade Bool) ⟨∅, supplyAt true 3⟩ ∧
      Compat (⟨∅, supplyAt true 0⟩ : Grade Bool) ⟨∅, supplyAt false 0⟩ := by
  decide

/-- A frame may own a label of a namespace below its counter. The allocation then lifts exactly. -/
theorem below_counter_frame :
    Compat (⟨∅, supplyAt true 1⟩ : Grade Bool) ⟨{(true, 0)}, noSupply⟩ ∧
      ∃ g', srun ud ⟨∅, supplyAt true 1⟩ [.alloc true 1] = some g' ∧
        srun ud (comp ⟨∅, supplyAt true 1⟩ ⟨{(true, 0)}, noSupply⟩) [.alloc true 1] =
          some (comp g' ⟨{(true, 0)}, noSupply⟩) ∧ Compat g' ⟨{(true, 0)}, noSupply⟩ := by
  have hc : Compat (⟨∅, supplyAt true 1⟩ : Grade Bool) ⟨{(true, 0)}, noSupply⟩ := by decide
  obtain ⟨g', hg'⟩ := srun_allocs (S := (ud : Sig (Bool × ℕ)))
    (g := (⟨∅, supplyAt true 1⟩ : Grade Bool)) (s := true) (n := 1) 1 (by decide)
  exact ⟨hc, g', hg', srun_frame hc hg'⟩

/-- S2: the counter bound is the largest uniform frame allowance. Take the counter `s ↦ n` and a
frame owner `(s, k)` with `n ≤ k`. The `k - n + 1` allocations from the counter run and mint
`(s, k)`. The frame is not compatible, the composition is not valid, and the landed minting step
fails on the framed state. -/
theorem tail_necessary (S : Sig (σ × ℕ)) (s : σ) {n k : ℕ} (hnk : n ≤ k) :
    (∃ g', srun S ⟨∅, supplyAt s n⟩ (allocs (S := S) s n (k - n + 1)) = some g') ∧
      (s, k) ∈ (SupSig S).mintedOf (allocs (S := S) s n (k - n + 1)) ∧
      ¬ Compat (⟨∅, supplyAt s n⟩ : Grade σ) ⟨{(s, k)}, noSupply⟩ ∧
      ¬ (comp (⟨∅, supplyAt s n⟩ : Grade σ) ⟨{(s, k)}, noSupply⟩).Valid ∧
      (SupSig S).mrun (∅ ∪ {(s, k)}, ∅ ∪ {(s, k)}) (allocs (S := S) s n (k - n + 1)) = none := by
  have hs : supplyAt s n s = some n := by simp [supplyAt]
  have hm := mem_minted_allocs (S := S) (s := s) (k - n + 1) hnk (by omega)
  refine ⟨srun_allocs _ hs, hm, fun hc => ?_, fun hv => ?_,
    MintSig.mrun_none_of_seen _ _ (by simp) hm⟩
  · have := hc.2.2.1 (s, k) (Finset.mem_singleton_self _) n hs
    simp only at this
    omega
  · have := hv (s, k) (by simp [comp]) n (by simp [comp, hs])
    simp only at this
    omega

/-- N2: a minting answer indexed by the live set only is not closed under sequencing. From the
empty seen set, `alloc true 0; dispose (true, 0)` ends with no live owner, and `alloc true 0` runs
from the reset seen set, but the concatenation fails. The supply grade keeps the counter: after
the first part the counter is `1`, so the continuation allocates `(true, 1)`. -/
theorem live_only_bind_not_closed :
    (SupSig (ud : Sig (Bool × ℕ))).mrun (∅, ∅) [.alloc true 0, .base (.dispose (true, 0))] =
        some (∅, {(true, 0)}) ∧
      ((SupSig (ud : Sig (Bool × ℕ))).mrun (∅, ∅) [.alloc true 0]).isSome = true ∧
      ((SupSig (ud : Sig (Bool × ℕ))).mrun (∅, ∅)
        [.alloc true 0, .base (.dispose (true, 0)), .alloc true 0]).isSome = false ∧
      (srun ud ⟨∅, supplyAt true 0⟩
        [.alloc true 0, .base (.dispose (true, 0)), .alloc true 0]).isSome = false ∧
      (srun ud ⟨∅, supplyAt true 0⟩
        [.alloc true 0, .base (.dispose (true, 0)), .alloc true 1]).isSome = true := by
  decide

end Minerva.Affect.Trajectory

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.Trajectory.Grade' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade

/-- info: 'Minerva.Affect.Trajectory.Grade.Below' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.Below

/-- info: 'Minerva.Affect.Trajectory.Grade.Valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.Valid

/-- info: 'Minerva.Affect.Trajectory.Grade.tail' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.tail

/-- info: 'Minerva.Affect.Trajectory.Grade.expose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.expose

/-- info: 'Minerva.Affect.Trajectory.Grade.Compat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.Compat

/-- info: 'Minerva.Affect.Trajectory.Grade.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.comp

/-- info: 'Minerva.Affect.Trajectory.Grade.unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.unit

/-- info: 'Minerva.Affect.Trajectory.Grade.mem_tail' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.mem_tail

/-- info: 'Minerva.Affect.Trajectory.Grade.mem_expose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.mem_expose

/-- info: 'Minerva.Affect.Trajectory.Grade.below_iff_not_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.below_iff_not_tail

/-- info: 'Minerva.Affect.Trajectory.Grade.Valid.disjoint_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.Valid.disjoint_tail

/-- info: 'Minerva.Affect.Trajectory.Grade.compat_iff_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.compat_iff_disjoint

/-- info: 'Minerva.Affect.Trajectory.Grade.compat_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.compat_symm

/-- info: 'Minerva.Affect.Trajectory.Grade.compat_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.compat_unit

/-- info: 'Minerva.Affect.Trajectory.Grade.comp_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.comp_unit

/-- info: 'Minerva.Affect.Trajectory.Grade.unit_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.unit_comp

/-- info: 'Minerva.Affect.Trajectory.Grade.comp_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.comp_comm

/-- info: 'Minerva.Affect.Trajectory.Grade.comp_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.comp_assoc

/-- info: 'Minerva.Affect.Trajectory.Grade.expose_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.expose_comp

/-- info: 'Minerva.Affect.Trajectory.Grade.compat_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.compat_assoc

/-- info: 'Minerva.Affect.Trajectory.Grade.comp_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.comp_cancel

/-- info: 'Minerva.Affect.Trajectory.Grade.valid_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.valid_unit

/-- info: 'Minerva.Affect.Trajectory.Grade.valid_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.valid_comp

/-- info: 'Minerva.Affect.Trajectory.Grade.same_space_not_compat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.same_space_not_compat

/-- info: 'Minerva.Affect.Trajectory.SupAct' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupAct

/-- info: 'Minerva.Affect.Trajectory.SupSig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig

/-- info: 'Minerva.Affect.Trajectory.SupSig.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.step

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun

/-- info: 'Minerva.Affect.Trajectory.SupSig.SPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.SPath

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_cons

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_append

/-- info: 'Minerva.Affect.Trajectory.SupSig.step_owners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.step_owners

/-- info: 'Minerva.Affect.Trajectory.SupSig.step_tail_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.step_tail_sub

/-- info: 'Minerva.Affect.Trajectory.SupSig.step_mint_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.step_mint_tail

/-- info: 'Minerva.Affect.Trajectory.SupSig.step_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.step_valid

/-- info: 'Minerva.Affect.Trajectory.SupSig.step_expose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.step_expose

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_valid

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_tail_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_tail_sub

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_expose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_expose

/-- info: 'Minerva.Affect.Trajectory.SupSig.mintedOf_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.mintedOf_cons

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_minted_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_minted_tail

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_minted_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_minted_off

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_minted_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_minted_fresh

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_minted_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_minted_frame

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_mint_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_mint_once

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_mrun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_mrun

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_mrun_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_mrun_frame

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_mrun_frame_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_mrun_frame_root

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_partition

/-- info: 'Minerva.Affect.Trajectory.Partition3.mint_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Partition3.mint_step

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_prefix_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_prefix_partition

/-- info: 'Minerva.Affect.Trajectory.SupSig.step_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.step_frame

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_frame

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_frame_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_frame_prefix

/-- info: 'Minerva.Affect.Trajectory.SupSig.SPath.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.SPath.lift

/-- info: 'Minerva.Affect.Trajectory.SupSig.SPath.lift_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.SPath.lift_val

/-- info: 'Minerva.Affect.Trajectory.SupSig.allocs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.allocs

/-- info: 'Minerva.Affect.Trajectory.SupSig.srun_allocs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.srun_allocs

/-- info: 'Minerva.Affect.Trajectory.SupSig.mem_minted_allocs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.mem_minted_allocs

/-- info: 'Minerva.Affect.Trajectory.SupSig.alloc_same_exposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.SupSig.alloc_same_exposure

/-- info: 'Minerva.Affect.Trajectory.MintSig.mrun_none_of_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.MintSig.mrun_none_of_seen

/-- info: 'Minerva.Affect.Trajectory.Grade.supplyAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.supplyAt

/-- info: 'Minerva.Affect.Trajectory.Grade.noSupply' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.Grade.noSupply

/-- info: 'Minerva.Affect.Trajectory.at_counter_incompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.at_counter_incompatible

/-- info: 'Minerva.Affect.Trajectory.one_space_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.one_space_pin

/-- info: 'Minerva.Affect.Trajectory.below_counter_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.below_counter_frame

/-- info: 'Minerva.Affect.Trajectory.tail_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.tail_necessary

/-- info: 'Minerva.Affect.Trajectory.live_only_bind_not_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.live_only_bind_not_closed
